import SignedWiener
open SignedWiener
#print SignedWiener.Problem1
#print SignedWiener.problem1Solved
#print axioms SignedWiener.problem1Solved
example : Nonempty Family ∧ ∀ f : Family, ∀ q : Nat, 0 < q →
    ∃ N : Nat, ∀ n : Order, N ≤ n.val →
      q*(ratio f n).num < q*(ratio f n).den + (ratio f n).den ∧
      q*(ratio f n).den < q*(ratio f n).num + (ratio f n).den := problem1Solved
example : 2*((2+1)*(2+1)) ≤ 2*(2*2)+1*(2*1)+6*(2*min 2 1) :=
  recoverLoss (by decide)
example : 4*(2*(0+0)) ≤ 0*(2*0)+0*(2*0)+24*(2*min 0 0)+2*(2*2) :=
  localBound 2 0 0 24 (by decide)
example : 4*(2*(12+12)) ≤ 12*(2*12)+12*(2*12)+0*(2*min 12 12)+2*(2*2) :=
  localBound 2 12 12 0 (by decide)
example : ¬ WithinOne ⟨3,2,by decide⟩ 2 := by unfold WithinOne; decide
example : WithinOne ⟨4,3,by decide⟩ 2 := by unfold WithinOne; decide
