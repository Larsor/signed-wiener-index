import SignedWiener.Categories
/-! Explicit unordered branch pair counts using the original pairSum on branch indices. -/
namespace SignedWiener
variable {k : Nat}

def agrees (b : Fin k → Bool) (i j : Fin k) :=
  if i = j then 0 else if b i = b j then 1 else 0

def differs (b : Fin k → Bool) (i j : Fin k) :=
  if b i = b j then 0 else 1

theorem count_agree (b : Fin k → Bool) :
    pairSum (agrees b) =
      chooseTwo ((vertices k).countP b) +
      chooseTwo ((vertices k).countP (fun i => !(b i))) := by
  have e (i j) : bb b i j = 2 * agrees b i j := by
    simp only [bb,agrees,scale_bit]
  have h := bb_total b
  change fs (fun i => fs (fun j => bb b i j)) = _ at h
  simp only [e,fs_mul] at h
  have g := double_pairs (agrees b) (by intro i j; simp [agrees,eq_comm])
    (by intro i; simp [agrees])
  change 2 * fs (fun i => fs (agrees b i)) = 4 * _ at h
  omega

theorem count_differ (b : Fin k → Bool) :
    pairSum (differs b) + pairSum (agrees b) = chooseTwo k := by
  have e (i j) : differs b i j + agrees b i j = if i = j then 0 else 1 := by
    by_cases h : i = j
    · subst j; simp [differs,agrees]
    · simp [differs,agrees,h]; split <;> rfl
  have g := double_pairs (agrees b) (by intro i j; simp [agrees,eq_comm])
    (by intro i; simp [agrees])
  have d := double_pairs (differs b) (by intro i j; simp [differs,eq_comm])
    (by intro i; simp [differs])
  have t : fs (fun i => fs (fun j => differs b i j + agrees b i j)) = k*(k-1) := by
    simp only [e,off_one,fs_const]
  simp only [fs_add] at t
  have := twice_choose k
  omega

end SignedWiener
