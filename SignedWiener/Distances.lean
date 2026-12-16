import SignedWiener.Existence
/-! Actual simple paths for GWW Theorem 2. The cost table is proved below. -/
namespace SignedWiener
variable {n k : Nat} {a : Fin k → Nat} {l : Layout a n} {T : Tree n}
  {s : Signing T.toGraph}

def rootBits (l : Layout a n) {G : Graph n} (s : Signing G) (i : Fin k) :=
  s.positive (l.label .root) (l.label (.branch i))

def bb (b : Fin k → Bool) (i j : Fin k) :=
  if i = j then 0 else if b i = b j then 2 else 0

def ll (i : Fin k) (x : Nat) (j : Fin k) (y : Nat) :=
  if i = j then (if x = y then 0 else 2) else 0

def cost (b : Fin k → Bool) : Role a → Role a → Nat
  | .branch i, .branch j => bb b i j
  | .leaf i x, .leaf j y => ll i x.val j y.val
  | .branch _, _ | _, .branch _ => 1
  | _, _ => 0

theorem cost_symm (b : Fin k → Bool) (x y : Role a) :
    cost b x y = cost b y x := by
  cases x <;> cases y <;> simp [cost,bb,ll,eq_comm]

theorem root_edge (h : HasShape l T) (i) :
    T.adj (l.label .root) (l.label (.branch i)) :=
  (h _ _).mpr (.inl ⟨i,.inl ⟨rfl,rfl⟩⟩)

theorem leaf_edge (h : HasShape l T) (i j) :
    T.adj (l.label (.branch i)) (l.label (.leaf i j)) :=
  (h _ _).mpr (.inl ⟨i,.inr ⟨rfl,j,rfl⟩⟩)

theorem root_forward (l : Layout a n) {G : Graph n} (s : Signing G) (i) :
    sign s (l.label .root) (l.label (.branch i)) = if rootBits l s i then 1 else -1 := rfl

theorem root_backward (l : Layout a n) {G : Graph n} (s : Signing G) (i) :
    sign s (l.label (.branch i)) (l.label .root) = if rootBits l s i then 1 else -1 :=
  sign_symm s _ _

theorem leaf_forward (nice : Nice l (T:=T) s) (i j) :
    sign s (l.label (.branch i)) (l.label (.leaf i j)) =
      if rootBits l s i then -1 else 1 := by
  unfold sign
  rw [nice.2 i j]
  unfold rootBits
  dsimp only
  cases s.positive (l.label .root) (l.label (.branch i)) <;> rfl

theorem leaf_backward (nice : Nice l (T:=T) s) (i j) :
    sign s (l.label (.leaf i j)) (l.label (.branch i)) =
      if rootBits l s i then -1 else 1 :=
  (sign_symm s _ _).trans (leaf_forward nice i j)

theorem distance_roles (h : HasShape l T) (nice : Nice l (T:=T) s) (u v : Role a) :
    distance T s (l.label u) (l.label v) = cost (rootBits l s) u v := by
  cases u <;> cases v
  case root.root => exact distance_self T s _
  case root.branch i => exact edge_distance T s (root_edge h i)
  case branch.root i => exact edge_distance T s (T.symm (root_edge h i))
  case root.leaf i x =>
    have p : Path T.toGraph (l.label .root) (l.label (.leaf i x))
        [l.label (.branch i),l.label (.leaf i x)] :=
      .step (root_edge h i) (.step (leaf_edge h i x) (.nil _) (by simp [label_eq]))
        (by simp [label_eq])
    unfold distance signedLength
    rw [route_eq T p]
    simp only [pathSum,root_forward,leaf_forward nice,cost]
    cases rootBits l s i <;> rfl
  case leaf.root i x =>
    have p : Path T.toGraph (l.label (.leaf i x)) (l.label .root)
        [l.label (.branch i),l.label .root] :=
      .step (T.symm (leaf_edge h i x)) (.step (T.symm (root_edge h i)) (.nil _)
        (by simp [label_eq])) (by simp [label_eq])
    unfold distance signedLength
    rw [route_eq T p]
    simp only [pathSum,leaf_backward nice,root_backward,cost]
    cases rootBits l s i <;> rfl
  case branch.branch i j =>
    by_cases e : i = j
    · subst j; simp [distance_self,cost,bb]
    have p : Path T.toGraph (l.label (.branch i)) (l.label (.branch j))
        [l.label .root,l.label (.branch j)] :=
      .step (T.symm (root_edge h i)) (.step (root_edge h j) (.nil _) (by simp [label_eq]))
        (by simp [label_eq,e])
    unfold distance signedLength
    rw [route_eq T p]
    simp only [pathSum,root_backward,root_forward,cost,bb,e,if_false]
    cases rootBits l s i <;> cases rootBits l s j <;> rfl
  case branch.leaf i j y =>
    by_cases e : i = j
    · subst i; exact edge_distance T s (leaf_edge h j y)
    have p : Path T.toGraph (l.label (.branch i)) (l.label (.leaf j y))
        [l.label .root,l.label (.branch j),l.label (.leaf j y)] :=
      .step (T.symm (root_edge h i)) (.step (root_edge h j)
        (.step (leaf_edge h j y) (.nil _) (by simp [label_eq])) (by simp [label_eq]))
        (by simp [label_eq,e])
    unfold distance signedLength
    rw [route_eq T p]
    simp only [pathSum,root_backward,root_forward,leaf_forward nice,cost]
    cases rootBits l s i <;> cases rootBits l s j <;> rfl
  case leaf.branch i x j =>
    by_cases e : i = j
    · subst j; exact edge_distance T s (T.symm (leaf_edge h i x))
    have p : Path T.toGraph (l.label (.leaf i x)) (l.label (.branch j))
        [l.label (.branch i),l.label .root,l.label (.branch j)] :=
      .step (T.symm (leaf_edge h i x)) (.step (T.symm (root_edge h i))
        (.step (root_edge h j) (.nil _) (by simp [label_eq])) (by simp [label_eq,e]))
        (by simp [label_eq])
    unfold distance signedLength
    rw [route_eq T p]
    simp only [pathSum,root_backward,root_forward,leaf_backward nice,cost]
    cases rootBits l s i <;> cases rootBits l s j <;> rfl
  case leaf.leaf i x j y =>
    by_cases e : i = j
    · subst j
      by_cases ex : x = y
      · subst y; simp [distance_self,cost,ll]
      have ne : x.val ≠ y.val := fun z => ex (Fin.ext z)
      have p : Path T.toGraph (l.label (.leaf i x)) (l.label (.leaf i y))
          [l.label (.branch i),l.label (.leaf i y)] :=
        .step (T.symm (leaf_edge h i x)) (.step (leaf_edge h i y) (.nil _)
          (by simp [label_eq])) (by simp [label_eq,ex])
      unfold distance signedLength
      rw [route_eq T p]
      simp only [pathSum,leaf_backward nice,leaf_forward nice,cost,ll,ne,if_false,if_true]
      cases rootBits l s i <;> rfl
    have p : Path T.toGraph (l.label (.leaf i x)) (l.label (.leaf j y))
        [l.label (.branch i),l.label .root,l.label (.branch j),l.label (.leaf j y)] :=
      .step (T.symm (leaf_edge h i x)) (.step (T.symm (root_edge h i))
        (.step (root_edge h j) (.step (leaf_edge h j y) (.nil _) (by simp [label_eq]))
          (by simp [label_eq])) (by simp [label_eq,e])) (by simp [label_eq,e])
    unfold distance signedLength
    rw [route_eq T p]
    simp only [pathSum,root_backward,root_forward,leaf_backward nice,leaf_forward nice,cost,ll,e,if_false]
    cases rootBits l s i <;> cases rootBits l s j <;> rfl

end SignedWiener
