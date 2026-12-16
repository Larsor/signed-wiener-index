import SignedWiener.Blocks
/-! GWW Theorem 2 on the original index for any shaped tree with a nice signing. -/
namespace SignedWiener
variable {n k : Nat} {a : Fin k → Nat}

def balanced (b : Fin k → Bool) : Prop :=
  let p := (vertices k).countP b
  let m := (vertices k).countP (fun i => !(b i))
  p ≤ m+1 ∧ m ≤ p+1

theorem balanced_counts (b : Fin k → Bool) (h : balanced b) :
    let p := (vertices k).countP b
    let m := (vertices k).countP (fun i => !(b i))
    (p = k/2 ∧ m = (k+1)/2) ∨ (p = (k+1)/2 ∧ m = k/2) := by
  have := complement_count b
  unfold balanced at h
  dsimp at h ⊢
  omega

theorem balanced_bb (b : Fin k → Bool) (h : balanced b) :
    fs (fun i => fs (bb b i)) =
      4 * (chooseTwo (k/2) + chooseTwo ((k+1)/2)) := by
  rw [bb_total]
  rcases balanced_counts b h with ⟨e,g⟩|⟨e,g⟩
  · rw [e,g]
  · rw [e,g,Nat.add_comm (chooseTwo _)]

theorem root_total (a : Fin k → Nat) (b : Fin k → Bool) :
    tot (roles a) (cost b .root) = k := by
  rw [role_sum]
  simp [cost,fs_const]

theorem branch_total (a : Fin k → Nat) (b : Fin k → Bool) :
    fs (fun i => tot (roles a) (cost b (.branch i))) =
    k + (fs (fun i => fs (bb b i)) + k * fs a) := by
  have rowEq (i : Fin k) : tot (roles a) (cost b (.branch i)) =
      1 + (fs (bb b i) + fs a) := by
    rw [role_sum]
    simp [cost,fs_const]
  simp only [rowEq,fs_add,fs_const,Nat.mul_one]

theorem leaf_total (a : Fin k → Nat) (b : Fin k → Bool) :
    fs (fun i => fs (fun x : Fin (a i) => tot (roles a) (cost b (.leaf i x)))) =
      k * fs a + 4 * fs (fun i => chooseTwo (a i)) := by
  have rowEq (i : Fin k) (x : Fin (a i)) : tot (roles a) (cost b (.leaf i x)) =
      k + fs (fun j => fs (fun y : Fin (a j) => ll i x.val j y.val)) := by
    rw [role_sum]
    simp [cost,fs_const]
  simp only [rowEq,fs_add,ll_total,fs_const]
  rw [← fs_mul a k]
  exact congrArg (fun z => z + 4 * fs (fun i => chooseTwo (a i)))
    (congrArg fs (funext fun i => Nat.mul_comm (a i) k))

def gwwValue (a : Fin k → Nat) :=
  2 * fs (fun i => chooseTwo (a i)) + 2 * chooseTwo (k/2) +
    2 * chooseTwo ((k+1)/2) + k * (1 + fs a)

theorem gww_theorem_two {l : Layout a n} {T : Tree n} {s : Signing T.toGraph}
    (h : HasShape l T) (nice : Nice l (T:=T) s) : wiener T s = gwwValue a := by
  have bal : balanced (rootBits l s) := nice.1
  have e := double_wiener h nice
  rw [role_sum,root_total,branch_total,leaf_total,balanced_bb _ bal] at e
  unfold gwwValue
  rw [Nat.mul_add,Nat.mul_one]
  omega

theorem prescribed_value (P : Prescribed n) :
    wiener P.tree P.signing = gwwValue P.counts :=
  gww_theorem_two P.shape P.nice

end SignedWiener
