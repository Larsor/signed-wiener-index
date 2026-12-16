import SignedWiener.Parts

/-! Sum ordered costs from leaves in the larger part. The auxiliary charge counts
two on the diagonal, which must be accounted for once per leaf. -/

namespace SignedWiener
noncomputable section
open Classical
variable {n : Nat} {T : Tree n} {A B : List (Fin n)}

def charge (s : Signing T.toGraph) (v z u : Fin n) :=
  (sign s u v + pathSum s v (route T v z)).natAbs

def mass (s : Signing T.toGraph) (B : List (Fin n)) (v z : Fin n) :=
  tot (grp T B v) (charge (T:=T) s v z)

theorem chargeTotal (s : Signing T.toGraph) (v : Fin n) (nd : B.Nodup) :
    tot B (mass (T:=T) s B v) = box (grp T B v) B (distance T s) +
      (grp T B v).length * 2 := by
  unfold mass box
  rw [tot_swap,← tot_const,← tot_add]
  apply eqSum
  intro u a
  obtain ⟨b,l⟩ := inSub.mp a
  have e (z) : charge (T:=T) s v z u = distance T s u z + if z = u then 2 else 0 := by
    unfold charge
    by_cases h : z = u
    · subst z
      have ne : v ≠ u := by intro eq; subst v; exact T.loopless u l.1
      rw [distance_self,route_eq T (.step (T.symm l.1) (.nil u) (by simp [ne])),
        pathSum,pathSum,sign_symm s v u]
      rcases sign_unit s u v with g|g <;> rw [g] <;> simp
    unfold distance signedLength
    rw [leafRoute l (Ne.symm h),pathSum,if_neg h,Nat.add_zero]
  simp only [e,tot_add]
  rw [select_sum B nd u (fun _ => 2),if_pos b]

theorem signSplit (l : List (Fin n)) (s : Signing T.toGraph) (v : Fin n)
    (a b : Nat) (f : Fin n → Nat)
    (pos : ∀ u ∈ l, sign s u v = 1 → f u = a)
    (neg : ∀ u ∈ l, sign s u v = -1 → f u = b) :
    tot l f = (subL l (fun u => sign s u v = 1)).length * a +
      (subL l (fun u => ¬ sign s u v = 1)).length * b := by
  rw [splitSum l (fun u => sign s u v = 1) f,← tot_const,← tot_const]
  congr 1
  · apply eqSum; intro u h; exact pos u (inSub.mp h).1 (inSub.mp h).2
  · apply eqSum; intro u h
    exact neg u (inSub.mp h).1 ((sign_unit s u v).resolve_left (inSub.mp h).2)

theorem weighted (p q : Nat) (x : Int) :
    2*min p q ≤ p*(1+x).natAbs + q*(-1+x).natAbs := by
  have a : 2 ≤ (1+x).natAbs + (-1+x).natAbs := by omega
  rw [Nat.mul_comm]
  apply Nat.le_trans (Nat.mul_le_mul_left (min p q) a)
  rw [Nat.mul_add]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.min_le_left _ _))
    (Nat.mul_le_mul_right _ (Nat.min_le_right _ _))

theorem groupRaw (s : Signing T.toGraph) (v : Fin n) (nd : B.Nodup) :
    ∃ p q o : Nat, (grp T B v).length = p+q ∧ B.length = p+q+o ∧
      p*(2*p)+q*(2*q)+o*(2*min p q) ≤
      box (grp T B v) B (distance T s) + (grp T B v).length*2 := by
  let l := grp T B v
  let P := fun u => sign s u v = 1
  let p := (subL l P).length
  let q := (subL l (fun u => ¬ P u)).length
  let O := subL B fun u => ¬ LeafAt T u v
  let F := mass (T:=T) s B v
  have E (z) : F z = p*(1+pathSum s v (route T v z)).natAbs +
      q*(-1+pathSum s v (route T v z)).natAbs := by
    apply signSplit (T:=T) l s v <;> intro u _ h <;> simp [charge,h]
  have D (z) (h : z ∈ l) : pathSum s v (route T v z) = sign s z v := by
    have a := (inSub.mp h).2.1
    have ne : v ≠ z := by intro e; subst v; exact T.loopless _ a
    rw [route_eq T (.step (T.symm a) (.nil z) (by simp [ne])),pathSum,pathSum,
      sign_symm s v z,Int.add_zero]
  have I : tot l F = p*(2*p)+q*(2*q) := by
    apply signSplit (T:=T) l s v
    · intro z h e; rw [E,D z h,e]; simp; omega
    · intro z h e; rw [E,D z h,e]; simp; omega
  have J := monoSum O (fun _ => 2*min p q) F (by
    intro z _
    rw [E]
    exact weighted p q _)
  rw [tot_const] at J
  have len : l.length = p+q := splitLen l P
  have size : B.length = l.length + O.length := splitLen B (fun u => LeafAt T u v)
  refine ⟨p,q,O.length,len,by omega,?_⟩
  rw [← chargeTotal (T:=T) s v nd,splitSum B (fun u => LeafAt T u v)]
  exact Nat.add_le_add (Nat.le_of_eq I.symm) J

theorem tangent (a b : Nat) : 2*(a*b) ≤ a*a+b*b := by
  have aux (x y : Nat) (h : x ≤ y) : 2*(x*y) ≤ x*x+y*y := by
    have e := Nat.mul_le_mul_right (y-x) h
    rw [Nat.mul_sub,Nat.mul_sub,Nat.mul_comm y x] at e
    have g := Nat.mul_le_mul_left x h
    have j := Nat.mul_le_mul_right y h
    omega
  rcases Nat.le_total a b with h|h
  · exact aux _ _ h
  rw [Nat.mul_comm a b,Nat.add_comm]
  exact aux _ _ h

theorem recoverLoss {p q o : Nat} (h : 2*(p+q) ≤ o) :
    2*((p+q)*(p+q)) ≤ p*(2*p)+q*(2*q)+o*(2*min p q) := by
  have e : 2*(p*q) ≤ o*min p q := by
    rcases Nat.le_total p q with g|g
    · rw [Nat.min_eq_left g,Nat.mul_comm p q,← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (by omega)
    rw [Nat.min_eq_right g,← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  rw [Nat.mul_left_comm p 2,Nat.mul_left_comm q 2,Nat.mul_left_comm o 2,
    Nat.add_mul,Nat.mul_add p p q,Nat.mul_add q p q,Nat.mul_comm q p]
  omega

theorem localBound (r p q o : Nat) (big : 12*r ≤ p+q+o) :
    4*(r*(p+q)) ≤ p*(2*p)+q*(2*q)+o*(2*min p q)+2*(r*r) := by
  have e := tangent r (p+q)
  by_cases h : 2*(p+q) ≤ o
  · have := recoverLoss h; omega
  have f := Nat.mul_le_mul_right (p+q) (show 4*r ≤ p+q by omega)
  rw [Nat.mul_assoc] at f
  have g := tangent p q
  rw [Nat.add_mul,Nat.mul_add p p q,Nat.mul_add q p q,Nat.mul_comm q p] at f
  rw [Nat.mul_left_comm p 2,Nat.mul_left_comm q 2]
  omega

theorem leafBound (c : Cut T A B) (s : Signing T.toGraph) (r : Nat)
    (big : 12*r ≤ B.length) :
    4*(r*leafN T B A) ≤ box B B (distance T s) + 2*leafN T B A + 2*(A.length*(r*r)) := by
  let f := fun u => tot B (distance T s u)
  let L := fun v => (grp T B v).length
  have h := monoSum A (fun v => 4*(r*L v))
    (fun v => tot (grp T B v) f + 2*L v + 2*(r*r)) (by
      intro v _
      dsimp only
      obtain ⟨p,q,o,e,d,g⟩ := groupRaw (T:=T) s v c.ndB
      have y := localBound r p q o (by omega)
      unfold L f
      unfold box at g
      rw [Nat.mul_comm (grp T B v).length 2] at g
      rw [e] at g ⊢
      omega)
  rw [tot_mul,tot_mul,tot_add,tot_add,tot_mul,tot_const,groupSum c,
    Nat.mul_left_comm A.length 2] at h
  have e := monoSum B (fun u => if ∃ v, LeafAt T u v then f u else 0) f
    (by intro u _; dsimp only; split <;> omega)
  exact Nat.le_trans h (Nat.add_le_add (Nat.add_le_add e (Nat.le_refl _)) (Nat.le_refl _))
end
end SignedWiener
