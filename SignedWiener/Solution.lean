import SignedWiener.Upper
import SignedWiener.Leaves

/-! Compare an attained minimum with an arbitrary prescribed representative.
Here r is the branch count and k in the cut estimates is the smaller part size. -/

namespace SignedWiener
variable {n : Nat}

theorem smallPart {k b r m : Nat} (size : n = k+b) (le : k ≤ b)
    (split : k*b ≤ m) (upper : m ≤ 2*(r*n)+2*n) (hr : 24 ≤ r) (hn : 2 ≤ n) :
    k ≤ 6*r := by
  have e := Nat.mul_le_mul_left k le
  have f : k*n = k*k+k*b := by rw [size,Nat.mul_add]
  have g := Nat.mul_le_mul_right n (show 4 ≤ 2*r by omega)
  rw [Nat.mul_assoc] at g
  apply Nat.le_of_mul_le_mul_right _ (show 0 < n by omega)
  rw [Nat.mul_assoc]
  omega

theorem combineLower {k b r m L D : Nat}
    (size : n = k+b) (small : k ≤ 6*r) (sq : r*r < n)
    (split : 2*(k*b)+D ≤ 2*m) (leaves : n+1 ≤ L+2*k) (cap : L ≤ b)
    (leaf : 4*(r*L) ≤ D+2*L+2*(k*(r*r))) :
    2*(r*n) ≤ m + 61*n := by
  have e := Nat.mul_le_mul_left r leaves
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_left_comm r 2] at e
  have g := Nat.mul_le_mul_left r small
  rw [Nat.mul_left_comm r 6] at g
  have f := Nat.mul_le_mul small small
  rw [Nat.mul_assoc,Nat.mul_left_comm r 6] at f
  have h := Nat.mul_le_mul_left k (Nat.le_of_lt sq)
  have j : k*n = k*k+k*b := by rw [size,Nat.mul_add]
  omega

/-- Lower bound for the global minimum, expressed without natural subtraction. -/
theorem minimumLower (P : Prescribed n) (hn : 2 ≤ n) (hr : 24 ≤ P.k) :
    2*(P.k*n) ≤ minimum (n:=n) (by omega) + 61*n := by
  have pos : 0 < n := by omega
  obtain ⟨T,s,e⟩ := minimum_attained pos
  obtain ⟨A,B,c,le⟩ := cutExists T
  have u := Nat.le_trans (minimum_le pos P.tree P.signing) (upperBound P)
  rw [e] at u ⊢
  have d := splitCost c s
  have sz := c.size
  have small := smallPart sz le (show A.length*B.length ≤ wiener T s by omega) u hr hn
  have sq := (prescribed_parameters P).1.1
  have g := Nat.mul_le_mul_right P.k hr
  have big : 12*P.k ≤ B.length := by omega
  have l := leafSize c hn
  exact combineLower sz small sq d l.1 l.2 (leafBound c s P.k big)

theorem strictRatio {q r a b : Nat} (hn : 2 ≤ n) (hr : 63*q+62 ≤ r)
    (lo : 2*(r*n) ≤ b+61*n) (hi : a ≤ 2*(r*n)+2*n) (ord : b ≤ a) :
    q*a < q*b+b ∧ q*b < q*a+b := by
  have h := Nat.mul_le_mul_right n hr
  rw [Nat.add_mul,Nat.mul_assoc] at h
  have e := Nat.mul_le_mul_left q (show a ≤ b+63*n by omega)
  rw [Nat.mul_add,Nat.mul_left_comm q 63] at e
  have g := Nat.mul_le_mul_left q ord
  omega

/-- The threshold (63q + 62)² + 1 works for every choice of representatives. -/
theorem converges (f : Family) : SourceLimit f := by
  intro q _
  let t := 63*q+62
  refine ⟨t*t+1,?_⟩
  intro N h
  let P := f N
  have sq := (prescribed_parameters P).1.2
  have hr : t ≤ P.k := by
    apply Nat.le_of_not_gt
    intro lt
    have e := Nat.mul_le_mul (show P.k+1 ≤ t by omega) (show P.k+1 ≤ t by omega)
    omega
  have hn := N.property
  have low := minimumLower P hn (by unfold t at hr; omega)
  exact strictRatio (q:=q) hn hr low (upperBound P) (minimum_le (by omega) P.tree P.signing)

/-- Problem 1 of Guo, Wang and Wang (arXiv:2208.01984v1), with family existence. -/
theorem problem1Solved : Problem1 := ⟨family_exists, converges⟩
end SignedWiener
