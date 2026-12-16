import SignedWiener.Independence

/-! Rooted paths, orientation of edges and the parity of signed path sums. -/

namespace SignedWiener
noncomputable section
open Classical
variable {n : Nat} {T : Tree n} {u v w z : Fin n} {xs : List (Fin n)}

theorem actual (T : Tree n) (u v : Fin n) : Path T.toGraph u v (route T u v) :=
  (Classical.choose_spec (T.paths u v)).1

theorem reversePath {G : Graph n} (s : Signing G) (p : Path G u v xs) :
    ∃ ys, Path G v u ys ∧ pathSum s v ys = pathSum s u xs ∧
      ∀ a, a ∈ v::ys → a ∈ u::xs := by
  suffices H : ∀ {z ys}, Path G u z ys → (∀ a, a ∈ xs → a ∉ u::ys) →
      ∃ bs, Path G v z bs ∧ pathSum s v bs = pathSum s u xs + pathSum s u ys ∧
        ∀ a, a ∈ v::bs → a ∈ xs ∨ a ∈ u::ys by
    obtain ⟨bs,h,e,m⟩ := H (.nil u) (by
      have := (List.nodup_cons.mp (path_nodup p)).1
      intro a ha eq; simp at eq; subst a; exact this ha)
    exact ⟨bs,h,by simpa [pathSum] using e, by simpa [or_comm] using m⟩
  induction p with
  | nil => intro z ys h _; exact ⟨_,h,by simp [pathSum],fun _ m => Or.inr m⟩
  | @step x y t l e q _ ih =>
    intro z ys h sep
    obtain ⟨bs,b,r,m⟩ := ih (.step (G.symm e) h (sep y (.head _))) (by
      have := (List.nodup_cons.mp (path_nodup q)).1
      intro a ha mem
      rcases List.mem_cons.mp mem with eq|m
      · subst a; exact this ha
      exact sep a (.tail _ ha) m)
    refine ⟨bs,b,?_,?_⟩
    · rw [r,pathSum,pathSum,sign_symm s y x]; omega
    · intro a ha
      rcases m a ha with b|b
      · exact Or.inl (.tail _ b)
      rcases List.mem_cons.mp b with eq|d
      · subst a; exact Or.inl (.head _)
      exact Or.inr d

theorem dsymm (T : Tree n) (s : Signing T.toGraph) (u v) :
    distance T s u v = distance T s v u := by
  obtain ⟨ys,p,e,_⟩ := reversePath s (actual T u v)
  unfold distance signedLength
  rw [route_eq T p,e]

theorem keepHead {l k : List (Fin n)} (h : ∀ a, a ∈ l → a ∈ k) (m : u ∈ v::l) :
    u ∈ v::k := List.mem_cons.mpr ((List.mem_cons.mp m).imp_right (h u))

theorem prefixPath {G : Graph n} (p : Path G u v xs) (m : z ∈ u::xs) :
    ∃ ys, Path G u z ys ∧ ∀ a, a ∈ ys → a ∈ xs := by
  induction p with
  | nil => simp at m; subst z; exact ⟨_,.nil _,by simp⟩
  | @step x y t l e _ f ih =>
    rcases List.mem_cons.mp m with eq|m
    · subst z; exact ⟨_,.nil _,by simp⟩
    obtain ⟨ys,q,h⟩ := ih m
    exact ⟨_,.step e q (fun m => f (keepHead h m)),fun _ => keepHead h⟩

def up (T : Tree n) (z u v : Fin n) := ∃ l, route T u z = v::l

theorem upEq (h : up T z u v) :
    route T u z = v :: route T v z ∧ T.adj u v := by
  obtain ⟨l,e⟩ := h
  have p := actual T u z
  rw [e] at p
  cases p with
  | step a q _ => exact ⟨by rw [route_eq T q,e],a⟩

theorem orient (z) (a : T.adj u v) : up T z u v ∨ up T z v u := by
  have p := actual T v z
  by_cases h : u ∈ v::route T v z
  · right
    have ne : v ≠ u := by intro e; subst v; exact T.loopless _ a
    generalize er : route T v z = ls at p h
    cases p with
    | nil => simp [ne,Ne.symm ne] at h
    | step b r f =>
      obtain ⟨l,t,sub⟩ := prefixPath r (List.mem_cons.mp h |>.resolve_left (Ne.symm ne))
      have eq := (route_eq T (.step b t (fun m => f (keepHead sub m)))).symm.trans (route_eq T (.step (T.symm a) (.nil u) (by simp [ne])))
      simp at eq
      exact ⟨_,by rw [er,eq.1]⟩
  · exact .inl ⟨_,route_eq T (.step a p h)⟩

theorem firstUp (h : u ≠ z) : ∃ v, up T z u v := by
  have p := actual T u z
  generalize e : route T u z = l at p
  cases p with
  | nil => contradiction
  | step a _ _ => exact ⟨_,_,e⟩

def LeafAt (T : Tree n) (u v : Fin n) := T.adj u v ∧ ∀ w, T.adj u w → w = v

theorem leafRoute (l : LeafAt T u v) (h : u ≠ z) :
    route T u z = v :: route T v z := by
  obtain ⟨w,b⟩ := firstUp (T:=T) h
  rw [← l.2 w (upEq b).2]
  exact (upEq b).1

def col (T : Tree n) (z u : Fin n) := (route T u z).length % 2

theorem flipEdge (z) (a : T.adj u v) : col T z u ≠ col T z v := by
  unfold col
  rcases orient z a with h|h <;> rw [(upEq h).1,List.length_cons] <;> omega

theorem oddCost (s : Signing T.toGraph) (h : col T z u ≠ col T z v) :
    1 ≤ distance T s u v := by
  suffices H : ∀ {i j l}, Path T.toGraph i j l →
      (pathSum s i l + col T z j) % 2 = col T z i by
    have e := H (actual T u v)
    unfold distance signedLength
    unfold col at *
    omega
  intro i j l p
  induction p with
  | nil => simp only [pathSum,col]; omega
  | @step x y t l a _ _ ih =>
    have ne := flipEdge (T:=T) z a
    rw [pathSum]
    unfold col at *
    rcases sign_unit s x y with e|e <;> omega
end
end SignedWiener
