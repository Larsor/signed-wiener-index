import SignedWiener.Counting
/-! Same-sign branches and sibling pairs. -/
namespace SignedWiener
variable {k : Nat} {a : Fin k → Nat}

def chooseTwo (t : Nat) := t*(t-1)/2

theorem twice_choose (t : Nat) : 2 * chooseTwo t = t*(t-1) := by
  unfold chooseTwo
  cases t with
  | zero => rfl
  | succ t =>
    rw [Nat.succ_sub_one]
    rcases Nat.mod_two_eq_zero_or_one t with e|e
    · have h : t = 2*(t/2) := by omega
      have g : (t+1)*t = 2*((t+1)*(t/2)) := by
        conv => lhs; rhs; rw [h]
        rw [Nat.mul_left_comm]
      omega
    · have h : t+1 = 2*((t+1)/2) := by omega
      have g : (t+1)*t = 2*(((t+1)/2)*t) := by
        conv => lhs; lhs; rw [h]
        rw [Nat.mul_assoc]
      omega

theorem square_choose (t : Nat) : t*t = 2 * chooseTwo t + t := by
  rw [twice_choose]
  cases t with
  | zero => rfl
  | succ t => rw [Nat.succ_sub_one,Nat.mul_succ (t+1) t]

theorem fs_add (f g : Fin k → Nat) :
    fs (fun i => f i + g i) = fs f + fs g := tot_add _ _ _
theorem fs_mul (f : Fin k → Nat) (v : Nat) :
    fs (fun i => v * f i) = v * fs f := tot_mul _ _ _

theorem fs_if (b : Fin k → Bool) (u v : Nat) :
    fs (fun i => if b i then u else v) =
      u * (vertices k).countP b + v * (vertices k).countP (fun i => !(b i)) := by
  rw [← tot_count,← tot_count,← tot_mul,← tot_mul,← tot_add]
  apply congrArg (tot _)
  funext i
  cases b i <;> simp

theorem bb_row (b : Fin k → Bool) (i : Fin k) :
    fs (bb b i) + 2 =
    2 * (if b i then (vertices k).countP b else (vertices k).countP (fun j => !(b j))) := by
  have pick : fs (fun j => if j = i then 2 else 0) = 2 := fs_select i (fun _ => 2)
  have point (j) : bb b i j + (if j = i then 2 else 0) =
      2 * (if b i = b j then 1 else 0) := by
    by_cases e : i = j
    · subst j; simp [bb]
    · simp [bb,e,Ne.symm e]; split <;> rfl
  calc
    _ = fs (fun j => bb b i j + (if j = i then 2 else 0)) := by rw [fs_add,pick]
    _ = _ := by
      simp only [point,fs_mul]
      cases h : b i
      · simp only [Bool.false_eq_true,if_false]
        rw [← tot_count]
        apply congrArg (Nat.mul 2)
        apply congrArg (tot _)
        funext j
        cases b j <;> rfl
      · simp only [if_true]
        rw [← tot_count]
        apply congrArg (Nat.mul 2)
        apply congrArg (tot _)
        funext j
        cases b j <;> rfl

theorem bb_total (b : Fin k → Bool) :
    fs (fun i => fs (bb b i)) =
      4 * (chooseTwo ((vertices k).countP b) +
           chooseTwo ((vertices k).countP (fun j => !(b j)))) := by
  have h := congrArg (@fs k) (funext (bb_row b))
  rw [fs_add, fs_const,fs_mul,fs_if] at h
  have g := complement_count b
  rw [square_choose ((vertices k).countP b),
    square_choose ((vertices k).countP (fun j => !(b j)))] at h
  omega

theorem ll_row (a : Fin k → Nat) (i : Fin k) (x : Fin (a i)) :
    fs (fun j => fs (fun y : Fin (a j) => ll i x.val j y.val)) = 2*((a i)-1) := by
  let f := fun j => fs (fun y : Fin (a j) => ll i x.val j y.val)
  have e (j) : f j = if j = i then f j else 0 := by
    by_cases h : i = j
    · simp [h]
    · simp [f,ll,h,Ne.symm h,fs_const]
  change fs f = _
  rw [funext e,fs_select]
  have pick : fs (fun y => if y = x then 2 else 0) = 2 := fs_select x (fun _ => 2)
  have point (y : Fin (a i)) : ll i x.val i y.val + (if y = x then 2 else 0) = 2 := by
    by_cases h : y = x
    · subst y; simp [ll]
    · have g : x.val ≠ y.val := fun e => h (Fin.ext e.symm)
      simp [ll,h,g]
  have h := congrArg (@fs (a i)) (funext point)
  rw [fs_add,pick,fs_const] at h
  unfold f
  omega

theorem ll_total (a : Fin k → Nat) :
    fs (fun i => fs (fun x : Fin (a i) =>
      fs (fun j => fs (fun y : Fin (a j) => ll i x.val j y.val)))) =
    4 * fs (fun i => chooseTwo (a i)) := by
  simp only [ll_row,fs_const]
  rw [← fs_mul]
  apply congrArg fs
  funext i
  rw [Nat.mul_left_comm,← twice_choose]
  omega

end SignedWiener
