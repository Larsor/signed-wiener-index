import SignedWiener.Distances
/-! Transfer finite sums across a layout and prove the exact factor of two. -/
namespace SignedWiener
variable {n k : Nat} {a : Fin k → Nat} {α : Type}

theorem layout_sum (l : Layout a n) (f : Fin n → Nat) :
    fs f = tot (roles a) (fun r => f (l.label r)) := by
  classical
  let F := fun (v : Fin n) (r : Role a) => if v = l.label r then f v else 0
  have rowEq (v) : tot (roles a) (F v) = f v := by
    obtain ⟨x,rfl⟩ := l.onto v
    have h := role_once x
    calc
      _ = tot (roles a) (fun y => f (l.label x) * (if y = x then 1 else 0)) := by
        apply congrArg (tot _)
        funext y
        simp only [F,label_eq]
        by_cases e : y = x <;> simp [e,Ne.symm,eq_comm]
      _ = _ := by rw [tot_mul,h,Nat.mul_one]
  have colEq (r) : tot (vertices n) (fun v => F v r) = f (l.label r) :=
    fs_select (l.label r) f
  have h := tot_swap (vertices n) (roles a) F
  simp only [rowEq,colEq] at h
  exact h

theorem layout_size (l : Layout a n) : 1+k+fs a = n := by
  have h := layout_sum l (fun _ => 1)
  simpa [fs_const,tot_const,roles_length] using h.symm

theorem tot_filter (xs : List α) (p : α → Bool) (f : α → Nat) :
    tot (xs.filter p) f = tot xs (fun x => if p x then f x else 0) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : p x <;> simp [h,ih]

theorem double_pairs (d : Fin n → Fin n → Nat) (sym : ∀ i j, d i j = d j i)
    (diag : ∀ i, d i i = 0) :
    2 * pairSum d = fs (fun i => fs (d i)) := by
  let F := fun i j => if i < j then d i j else 0
  have e : pairSum d = tot (vertices n) (fun i => tot (vertices n) (F i)) := by
    change tot (vertices n) (fun i => tot ((vertices n).filter fun j => decide (i < j)) (d i)) = _
    simp only [tot_filter,decide_eq_true_eq,F]
  have point (i j) : F i j + F j i = d i j := by
    by_cases h : i < j
    · have g : ¬ j < i := by omega
      simp [F,h,g]
    by_cases g : j < i
    · simp [F,h,g,sym j i]
    have eq : i = j := by omega
    subst j; simp [F,diag]
  rw [Nat.two_mul,e]
  conv => lhs; rhs; rw [tot_swap]
  rw [← tot_add]
  simp only [← tot_add,point,fs]

theorem double_wiener {l : Layout a n} {T : Tree n} {s : Signing T.toGraph}
    (h : HasShape l T) (nice : Nice l (T:=T) s) :
    2 * wiener T s =
      tot (roles a) (fun u => tot (roles a) (cost (rootBits l s) u)) := by
  have sym (i j) : distance T s i j = distance T s j i := by
    obtain ⟨u,rfl⟩ := l.onto i
    obtain ⟨v,rfl⟩ := l.onto j
    rw [distance_roles h nice,distance_roles h nice,cost_symm]
  rw [wiener,double_pairs _ sym (distance_self T s),layout_sum l]
  apply congrArg (tot _)
  funext u
  rw [layout_sum l]
  apply congrArg (tot _)
  funext v
  exact distance_roles h nice u v

end SignedWiener
