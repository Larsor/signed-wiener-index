import SignedWiener.Parts

/-! Bound each binomial term in the prescribed index using the branch count. -/

namespace SignedWiener
noncomputable section
open Classical
variable {n : Nat} {T : Tree n} {A B : List (Fin n)}

theorem chooseBound {a r : Nat} (h : a ≤ r+1) :
    2*chooseTwo a ≤ r*a := by
  rw [twice_choose,Nat.mul_comm r]
  exact Nat.mul_le_mul_left _ (by omega)

theorem upperBound (P : Prescribed n) :
    wiener P.tree P.signing ≤ 2*(P.k*n) + 2*n := by
  have c (i) : P.counts i ≤ P.k+1 := by
    obtain ⟨t,_,h|h⟩ := P.family <;> rw [h] <;> split <;> omega
  have h := monoSum (vertices P.k) (fun i => 2*chooseTwo (P.counts i))
    (fun i => P.k*P.counts i) (fun i _ => chooseBound (c i))
  rw [tot_mul,tot_mul] at h
  change 2 * fs (fun i => chooseTwo (P.counts i)) ≤ P.k * fs P.counts at h
  have sz := layout_size P.layout
  have lo := (prescribed_parameters P).1.1
  have b (a : Nat) (ha : a ≤ P.k) : 2*chooseTwo a ≤ P.k*P.k :=
    Nat.le_trans (chooseBound (by omega : a ≤ P.k+1)) (Nat.mul_le_mul_left _ ha)
  have x := b (P.k/2) (by omega)
  have y := b ((P.k+1)/2) (by omega)
  have d := Nat.mul_le_mul_left P.k (show 1 + fs P.counts ≤ n by omega)
  have e := Nat.mul_le_mul_left P.k (show fs P.counts ≤ n by omega)
  rw [prescribed_value]
  unfold gwwValue
  omega
end
end SignedWiener
