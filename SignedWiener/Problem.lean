import SignedWiener.Minimum

/-! GWW Definitions 2–3 and Problem 1. The ratio is indexed by orders at least two. -/

namespace SignedWiener

variable {k n : Nat}

/-- Two rows in Definition 3, with the last s entries increased by one. -/
def InFamily (a : Fin k → Nat) : Prop :=
  ∃ s : Nat, s ≤ k ∧
    ((∀ i, a i = if i.val < k - s then k - 1 else k) ∨
     (∀ i, a i = if i.val < k - s then k else k + 1))

inductive Role (a : Fin k → Nat) where
  | root
  | branch (i : Fin k)
  | leaf (i : Fin k) (j : Fin (a i))

/-- Exhaustive labelling without identifications. -/
structure Layout (a : Fin k → Nat) (n : Nat) where
  label : Role a → Fin n
  injective : ∀ x y, label x = label y → x = y
  onto : ∀ v, ∃ x, label x = v

def ParentEdge {a : Fin k → Nat} (l : Layout a n) (u v : Fin n) : Prop :=
  ∃ i, (u = l.label .root ∧ v = l.label (.branch i)) ∨
    (u = l.label (.branch i) ∧ ∃ j, v = l.label (.leaf i j))

def HasShape {a : Fin k → Nat} (l : Layout a n) (T : Tree n) : Prop :=
  ∀ u v, T.adj u v ↔ ParentEdge l u v ∨ ParentEdge l v u

def Nice {a : Fin k → Nat} (l : Layout a n) {T : Tree n}
    (s : Signing T.toGraph) : Prop :=
  let b := fun i => s.positive (l.label .root) (l.label (.branch i))
  let p := (vertices k).countP b
  let m := (vertices k).countP (fun i => !(b i))
  (p ≤ m + 1 ∧ m ≤ p + 1) ∧
  ∀ i j, s.positive (l.label (.branch i)) (l.label (.leaf i j)) = !(b i)

/-- A certified GWW numerator at exactly order n. -/
structure Prescribed (n : Nat) where
  k : Nat
  counts : Fin k → Nat
  family : InFamily counts
  layout : Layout counts n
  tree : Tree n
  shape : HasShape layout tree
  signing : Signing tree.toGraph
  nice : Nice layout (T := tree) signing

/-- Exact nonnegative fraction, without reduction or rounding. -/
structure Ratio where
  num : Nat
  den : Nat
  pos : 0 < den

abbrev Order := {n : Nat // 2 ≤ n}
abbrev Family := (n : Order) → Prescribed n.val

noncomputable def ratio (f : Family) (n : Order) : Ratio :=
  ⟨wiener (f n).tree (f n).signing, minimum (n := n.val) (by have := n.property; omega),
    minimum_pos n.property⟩

/-- Exact |a/b - 1| < 1/q when q is positive. -/
def WithinOne (r : Ratio) (q : Nat) : Prop :=
  q * r.num < q * r.den + r.den ∧ q * r.den < q * r.num + r.den

def TendsToOne (r : Order → Ratio) : Prop :=
  ∀ q : Nat, 0 < q → ∃ N : Nat, ∀ n : Order, N ≤ n.val → WithinOne (r n) q

/-- Direct limit for an arbitrary fixed choice of nice representatives. -/
def SourceLimit (f : Family) : Prop := TendsToOne (ratio f)

/-- GWW p. 6. The existence clause protects the choice of a nice family.
The limit must hold for every such choice. -/
def Problem1 : Prop :=
  Nonempty Family ∧ ∀ f : Family, SourceLimit f

end SignedWiener
