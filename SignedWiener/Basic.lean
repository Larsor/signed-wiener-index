import Std

/-! Signed paths and their costs on finite graphs. Trees have unique simple paths.
See Guo, Wang and Wang (GWW), §1, and Spiro, Definition 1. -/

namespace SignedWiener

variable {n : Nat}

structure Graph (n : Nat) where
  adj : Fin n → Fin n → Prop
  symm : ∀ {u v}, adj u v → adj v u
  loopless : ∀ u, ¬ adj u u

/-- Values away from edges are immaterial. True means positive. -/
structure Signing (G : Graph n) where
  positive : Fin n → Fin n → Bool
  symm : ∀ u v, positive u v = positive v u

structure SignedGraph (n : Nat) where
  graph : Graph n
  signing : Signing graph

/-- The list omits the start and includes every subsequent vertex. -/
inductive Path (G : Graph n) : Fin n → Fin n → List (Fin n) → Prop where
  | nil (u) : Path G u u []
  | step {u w v xs} : G.adj u w → Path G w v xs → u ∉ w :: xs →
      Path G u v (w :: xs)

/-- Unique simple paths characterize nonempty trees. -/
structure Tree (n : Nat) extends Graph n where
  inhabitedOrder : 0 < n
  paths : ∀ u v, ∃ xs, Path toGraph u v xs ∧ ∀ ys, Path toGraph u v ys → ys = xs

variable {G : Graph n}

def sign (s : Signing G) (u v : Fin n) : Int :=
  if s.positive u v then 1 else -1

theorem sign_symm (s : Signing G) (u v : Fin n) : sign s u v = sign s v u := by
  unfold sign
  rw [s.symm u v]

def pathSum (s : Signing G) : Fin n → List (Fin n) → Int
  | _, [] => 0
  | u, w :: xs => sign s u w + pathSum s w xs

def signedLength (s : Signing G) (u : Fin n) (xs : List (Fin n)) : Nat :=
  (pathSum s u xs).natAbs

/-- Relational version on graphs. Disconnected endpoints have no finite value. -/
def IsDistance (s : Signing G) (u v : Fin n) (d : Nat) : Prop :=
  (∃ xs, Path G u v xs ∧ signedLength s u xs = d) ∧
  ∀ xs, Path G u v xs → d ≤ signedLength s u xs

noncomputable def route (T : Tree n) (u v : Fin n) := Classical.choose (T.paths u v)

theorem route_eq (T : Tree n) {u v : Fin n} {xs} (h : Path T.toGraph u v xs) :
    route T u v = xs :=
  ((Classical.choose_spec (T.paths u v)).2 xs h).symm

noncomputable def distance (T : Tree n) (s : Signing T.toGraph) (u v : Fin n) :=
  signedLength s u (route T u v)

theorem distance_spec (T : Tree n) (s : Signing T.toGraph) (u v : Fin n) :
    IsDistance s u v (distance T s u v) := by
  refine ⟨⟨route T u v, (Classical.choose_spec (T.paths u v)).1, rfl⟩, ?_⟩
  intro xs h
  unfold distance
  rw [route_eq T h]
  exact Nat.le_refl _

theorem edge_distance (T : Tree n) (s : Signing T.toGraph) {u v}
    (h : T.adj u v) : distance T s u v = 1 := by
  have ne : u ≠ v := by
    intro e
    subst v
    exact T.loopless u h
  unfold distance
  rw [route_eq T (Path.step h (.nil v) (by simp [ne]))]
  unfold signedLength
  simp [pathSum, sign]
  split <;> rfl

def vertices (n : Nat) := List.ofFn (fun i : Fin n => i)

theorem mem_vertices (u : Fin n) : u ∈ vertices n :=
  List.mem_ofFn.mpr ⟨u, rfl⟩

theorem vertices_nodup (n : Nat) : (vertices n).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt
  unfold vertices
  simp only [List.getElem_ofFn]
  intro e
  exact (Nat.ne_of_lt lt) (congrArg Fin.val e)

def pairSum (d : Fin n → Fin n → Nat) :=
  ((vertices n).map fun u =>
    (((vertices n).filter fun v => decide (u < v)).map (d u)).sum).sum

noncomputable def wiener (T : Tree n) (s : Signing T.toGraph) :=
  pairSum (distance T s)

theorem sum_positive {l : List Nat} {x} (hx : x ∈ l) (p : 0 < x) : 0 < l.sum := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp hx with h | h
    · omega
    · have := ih h
      omega

theorem wiener_pos (T : Tree n) (s : Signing T.toGraph) (hn : 2 ≤ n) :
    0 < wiener T s := by
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨1, by omega⟩
  have hab : a ≠ b := by simp [a, b]
  obtain ⟨w, hw⟩ : ∃ w, T.adj a w := by
    obtain ⟨xs, hp, _⟩ := T.paths a b
    generalize ea : a = i at hp
    generalize eb : b = j at hp
    cases hp with
    | nil => exact (hab (ea.trans eb.symm)).elim
    | step h _ _ => exact ⟨_, h⟩
  have lt : a < w := by
    have ne : a ≠ w := fun e => T.loopless a (e.symm ▸ hw)
    have ha : a.val = 0 := rfl
    omega
  unfold wiener pairSum
  apply sum_positive (List.mem_map.mpr ⟨a, mem_vertices a, rfl⟩)
  apply sum_positive (List.mem_map.mpr ⟨w, List.mem_filter.mpr
    ⟨mem_vertices w, decide_eq_true lt⟩, rfl⟩)
  rw [edge_distance T s hw]
  decide

end SignedWiener

namespace SignedWiener
variable {n : Nat} {G : Graph n}

theorem path_nodup {u v : Fin n} {xs} (h : Path G u v xs) :
    (u :: xs).Nodup := by
  induction h with
  | nil => simp
  | step _ _ fresh ih => exact List.nodup_cons.mpr ⟨fresh,ih⟩

theorem sign_unit (s : Signing G) (u v : Fin n) :
    sign s u v = 1 ∨ sign s u v = -1 := by
  unfold sign
  split <;> simp

theorem distance_self (T : Tree n) (s : Signing T.toGraph) (u : Fin n) :
    distance T s u u = 0 := by
  unfold distance
  rw [route_eq T (.nil u)]
  rfl

theorem one_zero (T : Tree 1) (s : Signing T.toGraph) : wiener T s = 0 := by
  unfold wiener pairSum vertices
  simp [List.ofFn_succ]

end SignedWiener
