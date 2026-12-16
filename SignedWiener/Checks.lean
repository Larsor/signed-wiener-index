import SignedWiener.Problem

/-! Small examples for the distance and unordered pair sum. -/

namespace SignedWiener
namespace Checks

theorem star_wiener {n} (c : Fin n) (s : Signing (star c).toGraph) :
    wiener (star c) s = pairSum (fun u v => signedLength s u (starRoute c u v)) := by
  unfold wiener
  apply congrArg pairSum
  funext u v
  unfold distance
  rw [route_eq (star c) (star_path c u v)]

def opposite : Signing (star (0 : Fin 3)).toGraph where
  positive u v := decide (u.val + v.val = 1)
  symm u v := by rw [Nat.add_comm]

theorem single_edge : wiener (star (0 : Fin 2)) (allPlus _) = 1 := by
  rw [star_wiener]
  decide

theorem same_siblings : wiener (star (0 : Fin 3)) (allPlus _) = 4 := by
  rw [star_wiener]
  decide

theorem alternating : wiener (star (0 : Fin 3)) opposite = 2 := by
  rw [star_wiener]
  decide

theorem order_two_min : minimum (n := 2) (by decide) = 1 := by
  have hi := minimum_le (by decide : 0 < 2) (star 0) (allPlus _)
  rw [single_edge] at hi
  have lo := minimum_pos (by decide : 2 ≤ 2)
  omega

theorem six_pairs : pairSum (fun (_ _ : Fin 4) => 1) = 6 := by decide

theorem strict_boundary : ¬ WithinOne ⟨3,2,by decide⟩ 2 := by unfold WithinOne; decide

def zeroLeaves : Fin 1 → Nat := fun _ => 0

def twoLayout : Layout zeroLeaves 2 where
  label
    | .root => 0
    | .branch _ => 1
    | .leaf _ j => Fin.elim0 j
  injective := by
    intro x y
    cases x <;> cases y <;> try (rename_i j; exact Fin.elim0 j)
    all_goals try (rename_i j _; exact Fin.elim0 j)
    all_goals simp_all [zeroLeaves] <;> omega
  onto := by
    intro v
    match v with
    | ⟨0, _⟩ => exact ⟨.root,rfl⟩
    | ⟨1, _⟩ => exact ⟨.branch 0,rfl⟩

theorem two_shape : HasShape twoLayout (star 0) := by
  have h : ParentEdge twoLayout 0 1 := ⟨0,.inl ⟨rfl,rfl⟩⟩
  have noSelf (u) : ¬ ParentEdge twoLayout u u := by
    rintro ⟨i, ⟨e,f⟩ | ⟨_,j,_⟩⟩
    · exact (by decide : (0 : Fin 2) ≠ 1) (e.symm.trans f)
    · exact Fin.elim0 j
  intro u v
  by_cases e : u = v
  · subst v
    simp [noSelf, Tree.toGraph, star, starGraph]
  have cases2 : (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) := by omega
  rcases cases2 with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact iff_of_true ⟨by decide,.inl rfl⟩ (.inl h)
  · exact iff_of_true ⟨by decide,.inr rfl⟩ (.inr h)

def prescribedTwo : Prescribed 2 where
  k := 1
  counts := zeroLeaves
  family := ⟨0,by decide,.inl (by intro i; simp [zeroLeaves, i.isLt])⟩
  layout := twoLayout
  tree := star 0
  shape := two_shape
  signing := allPlus _
  nice := by
    constructor
    · decide
    · intro i j
      exact Fin.elim0 j

end Checks
end SignedWiener
