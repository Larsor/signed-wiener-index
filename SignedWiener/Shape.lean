import SignedWiener.Orders
/-! Existence by path truncation. Uniqueness by the component after removing a vertex. -/
namespace SignedWiener
variable {n k : Nat} {a : Fin k → Nat} {G : Graph n} {u v w : Fin n} {xs : List (Fin n)}

theorem path_suffix (p : Path G u v xs) (h : w ∈ u::xs) :
    ∃ ys, Path G w v ys := by
  induction p with
  | nil => simp at h; subst w; exact ⟨_,.nil _⟩
  | step e q f ih =>
    rcases List.mem_cons.mp h with eq|mem
    · subst w; exact ⟨_,.step e q f⟩
    · exact ih mem

theorem reach_step (e : G.adj u w) (h : ∃ ys, Path G w v ys) : ∃ ys, Path G u v ys := by
  obtain ⟨ys,p⟩ := h
  by_cases m : u ∈ w::ys
  · exact path_suffix p m
  · exact ⟨_,.step e p m⟩

theorem path_end (p : Path G u v xs) : v ∈ u::xs := by
  induction p with
  | nil => simp
  | step _ _ _ ih => exact .tail _ ih

theorem path_constant {β : Type} (f : Fin n → β) (z : Fin n)
    (stable : ∀ x y, G.adj x y → z ≠ x → z ≠ y → f x = f y)
    (p : Path G u v xs) (h : z ∉ u::xs) : f u = f v := by
  induction p with
  | nil => rfl
  | step e _ _ ih =>
    simp only [List.mem_cons,not_or] at h
    exact (stable _ _ e h.1 h.2.1).trans (ih (by simp [h.2.1,h.2.2]))

theorem unique_by_gate (f : Fin n → Fin n → Fin n)
    (near : ∀ x y, G.adj x y → f x y = y)
    (stable : ∀ z x y, G.adj x y → z ≠ x → z ≠ y → f z x = f z y)
    (p : Path G u v xs) {ys} (q : Path G u v ys) : xs = ys := by
  induction p generalizing ys with
  | nil =>
    cases q with
    | nil => rfl
    | step _ r fresh => exact (fresh (path_end r)).elim
  | @step x y t tail e r fresh ih =>
    cases q with
    | nil => exact (fresh (path_end r)).elim
    | @step _ b _ bs d s fr =>
      have eq : y = b := (near x y e).symm.trans ((path_constant (f x) x (stable x) r fresh).trans
        ((path_constant (f x) x (stable x) s fr).symm.trans (near x b d)))
      subst b
      rw [ih s]

variable (l : Layout a n)

theorem label_eq {x y : Role a} : l.label x = l.label y ↔ x = y :=
  ⟨l.injective x y,congrArg _⟩

noncomputable def decode (v : Fin n) := Classical.choose (l.onto v)

@[simp] theorem decode_label (r : Role a) : decode l (l.label r) = r :=
  l.injective _ _ (Classical.choose_spec (l.onto _))

def shapeGraph : Graph n where
  adj x y := ParentEdge l x y ∨ ParentEdge l y x
  symm h := h.symm
  loopless x h := by
    have e := or_self_iff.mp h
    rcases e with ⟨i,⟨r,s⟩|⟨r,j,s⟩⟩ <;> have := l.injective _ _ (r.symm.trans s) <;> contradiction

theorem shape_reach (x y : Fin n) : ∃ ys, Path (shapeGraph l) x y ys := by
  have rb (i) : (shapeGraph l).adj (l.label .root) (l.label (.branch i)) :=
    .inl ⟨i,.inl ⟨rfl,rfl⟩⟩
  have bl (i j) : (shapeGraph l).adj (l.label (.branch i)) (l.label (.leaf i j)) :=
    .inl ⟨i,.inr ⟨rfl,j,rfl⟩⟩
  have h : ∃ ys, Path (shapeGraph l) (l.label .root) y ys := by
    obtain ⟨r,rfl⟩ := l.onto y
    cases r with
    | root => exact ⟨_,.nil _⟩
    | branch i => exact reach_step (rb i) ⟨_,.nil _⟩
    | leaf i j => exact reach_step (rb i) (reach_step (bl i j) ⟨_,.nil _⟩)
  obtain ⟨r,rfl⟩ := l.onto x
  cases r with
  | root => exact h
  | branch i => exact reach_step ((shapeGraph l).symm (rb i)) h
  | leaf i j =>
    exact reach_step ((shapeGraph l).symm (bl i j))
      (reach_step ((shapeGraph l).symm (rb i)) h)

def gate : Role a → Role a → Role a
  | .root, .leaf i _ => .branch i
  | .root, x => x
  | .branch i, .leaf j t => if i = j then .leaf j t else .root
  | .branch _, _ => .root
  | .leaf i _, _ => .branch i

noncomputable def port (x y : Fin n) := l.label (gate (decode l x) (decode l y))

theorem port_near (x y) (e : (shapeGraph l).adj x y) : port l x y = y := by
  rcases e with ⟨i,⟨rfl,rfl⟩|⟨rfl,j,rfl⟩⟩ | ⟨i,⟨rfl,rfl⟩|⟨rfl,j,rfl⟩⟩ <;>
    simp [port,gate]

theorem port_parent (z x y) (e : ParentEdge l x y) (hx : z ≠ x) (hy : z ≠ y) :
    port l z x = port l z y := by
  obtain ⟨r,rfl⟩ := l.onto z
  rcases e with ⟨i,⟨rfl,rfl⟩|⟨rfl,j,rfl⟩⟩ <;> cases r <;>
    simp_all [port,gate,label_eq]

def shapeTree : Tree n where
  toGraph := shapeGraph l
  inhabitedOrder := Nat.zero_lt_of_lt (l.label .root).isLt
  paths x y := by
    obtain ⟨xs,p⟩ := shape_reach l x y
    refine ⟨xs,p,fun _ q => unique_by_gate (port l) (port_near l) ?_ q p⟩
    intro z u v h hu hv
    exact Or.elim h (fun e => port_parent l z u v e hu hv)
      (fun e => (port_parent l z v u e hv hu).symm)

theorem shape_valid : HasShape l (shapeTree l) := fun _ _ => Iff.rfl

end SignedWiener
