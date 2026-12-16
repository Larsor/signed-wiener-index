import SignedWiener.Enumeration
/-! GWW Definition 3. Both rows meet at the all-k list. -/
namespace SignedWiener
variable {k n : Nat} {a : Fin k → Nat}

theorem cutoff (k t : Nat) (h : t ≤ k) :
    fs (fun i : Fin k => if i.val < t then 1 else 0) = t := by
  induction k generalizing t with
  | zero => have : t = 0 := by omega
            subst t; rfl
  | succ k ih =>
    cases t with
    | zero => simp [fs_const]
    | succ t =>
      rw [fs_succ]
      simp [ih t (by omega),Nat.add_comm]

theorem complement_count (b : Fin k → Bool) :
    (vertices k).countP b + (vertices k).countP (fun i => !(b i)) = k := by
  rw [← tot_count,← tot_count,← tot_add]
  have e (i) : (if b i then 1 else 0) + (if !(b i) then 1 else 0) = 1 := by
    cases b i <;> decide
  simp only [e,tot_const,vlen,Nat.mul_one]

def row (k d s : Nat) (i : Fin k) := if i.val < k-s then d else d+1

theorem row_sum (k d s : Nat) (h : s ≤ k) : fs (row k d s) = k*d + s := by
  have e (i : Fin k) : row k d s i + (if i.val < k-s then 1 else 0) = d+1 := by
    unfold row; split <;> omega
  have eq : fs (row k d s) + fs (fun i : Fin k => if i.val < k-s then 1 else 0) =
      fs (n:=k) (fun _ => d+1) := by
    unfold fs
    rw [← tot_add]
    simp only [e]
  rw [cutoff _ _ (by omega),fs_const,Nat.mul_succ] at eq
  omega

theorem square_window (n : Nat) : ∃ k, k*k ≤ n ∧ n < (k+1)*(k+1) := by
  induction n with
  | zero => exact ⟨0,by decide⟩
  | succ n ih =>
    obtain ⟨k,h,g⟩ := ih
    by_cases e : n+1 < (k+1)*(k+1)
    · exact ⟨k,by omega,e⟩
    · refine ⟨k+1,by omega,?_⟩
      rw [Nat.succ_mul (k+1),Nat.mul_succ (k+1) (k+1)]
      omega

theorem lower_size (k s : Nat) (hs : s ≤ k) :
    1+k+fs (row k (k-1) s) = 1+k*k+s := by
  rw [row_sum _ _ _ hs]
  cases k with
  | zero => simp
  | succ k =>
    rw [Nat.succ_sub_one, Nat.mul_succ (k+1) k]
    omega

theorem upper_size (k s : Nat) (hs : s ≤ k) :
    1+k+fs (row k k s) = 1+k*k+k+s := by
  rw [row_sum _ _ _ hs]; omega

theorem counts_exist (hn : 2 ≤ n) : ∃ k, ∃ a : Fin k → Nat,
    InFamily a ∧ 1+k+fs a = n := by
  obtain ⟨k,h,g⟩ := square_window (n-1)
  rw [Nat.succ_mul,Nat.mul_succ] at g
  have hk : k-1+1 = k := by
    by_cases e : k = 0
    · subst k; simp at g; omega
    · omega
  by_cases e : n ≤ 1+k*k+k
  · let s := n-(1+k*k)
    have hs : s ≤ k := by omega
    refine ⟨k,row k (k-1) s,⟨s,hs,.inl ?_⟩,?_⟩
    · intro i; simp only [row,hk]
    · rw [lower_size k s hs]; omega
  · let s := n-(1+k*k+k)
    have hs : s ≤ k := by omega
    refine ⟨k,row k k s,⟨s,hs,.inr (fun _ => rfl)⟩,?_⟩
    rw [upper_size k s hs]; omega

end SignedWiener
