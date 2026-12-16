import SignedWiener.Formula
/-! Same-order invariance including the two descriptions of the all-k row. -/
namespace SignedWiener
variable {k n : Nat} {a : Fin k → Nat}

def canonicalCounts (k n : Nat) : Fin k → Nat :=
  if n ≤ 1+k*k+k then row k (k-1) (n-(1+k*k))
  else row k k (n-(1+k*k+k))

theorem meeting_rows (k : Nat) : row k k 0 = row k (k-1) k := by
  funext i
  simp [row,i.isLt]
  have := i.isLt
  omega

theorem family_row (h : InFamily a) :
    ∃ s, s ≤ k ∧ (a = row k (k-1) s ∨ a = row k k s) := by
  obtain ⟨s,hs,g|g⟩ := h
  · refine ⟨s,hs,.inl (funext fun i => ?_)⟩
    have e : k-1+1 = k := by have := i.isLt; omega
    rw [g i,row,e]
  · exact ⟨s,hs,.inr (funext g)⟩

theorem family_parameters (h : InFamily a) (sz : 1+k+fs a = n) :
    (k*k < n ∧ n ≤ (k+1)*(k+1)) ∧ a = canonicalCounts k n := by
  obtain ⟨s,hs,rfl|rfl⟩ := family_row h
  · rw [lower_size k s hs] at sz
    constructor
    · rw [Nat.succ_mul,Nat.mul_succ]; omega
    · unfold canonicalCounts
      rw [if_pos (by omega),show n-(1+k*k) = s by omega]
  · rw [upper_size k s hs] at sz
    constructor
    · rw [Nat.succ_mul,Nat.mul_succ]; omega
    · unfold canonicalCounts
      split
      · have e : s = 0 := by omega
        subst s
        rw [show n-(1+k*k) = k by omega,meeting_rows]
      · rw [show n-(1+k*k+k) = s by omega]

theorem window_unique {j : Nat} (u : k*k < n ∧ n ≤ (k+1)*(k+1))
    (v : j*j < n ∧ n ≤ (j+1)*(j+1)) : k = j := by
  by_cases e : k < j
  · have h : (k+1)*(k+1) ≤ j*j := Nat.mul_le_mul e e
    omega
  by_cases f : j < k
  · have h : (j+1)*(j+1) ≤ k*k := Nat.mul_le_mul f f
    omega
  omega

theorem prescribed_parameters (P : Prescribed n) :
    (P.k*P.k < n ∧ n ≤ (P.k+1)*(P.k+1)) ∧ P.counts = canonicalCounts P.k n :=
  family_parameters P.family (layout_size P.layout)

theorem same_branches (P Q : Prescribed n) : P.k = Q.k :=
  window_unique (prescribed_parameters P).1 (prescribed_parameters Q).1

theorem same_counts (P Q : Prescribed n) : HEq P.counts Q.counts := by
  rw [(prescribed_parameters P).2,(prescribed_parameters Q).2]
  exact (congrArg (fun j => Sigma.mk (β:=fun t => Fin t → Nat) j (canonicalCounts j n))
    (same_branches P Q) |> Sigma.mk.inj).2

theorem same_order_wiener (P Q : Prescribed n) :
    wiener P.tree P.signing = wiener Q.tree Q.signing := by
  rw [prescribed_value,prescribed_value,(prescribed_parameters P).2,(prescribed_parameters Q).2]
  exact congrArg (fun j => gwwValue (canonicalCounts j n)) (same_branches P Q)

theorem family_ratio_eq (f g : Family) : ratio f = ratio g := by
  funext m
  unfold ratio
  rw [same_order_wiener (f m) (g m)]

theorem source_limit_eq (f g : Family) : SourceLimit f = SourceLimit g :=
  congrArg TendsToOne (family_ratio_eq f g)

end SignedWiener
