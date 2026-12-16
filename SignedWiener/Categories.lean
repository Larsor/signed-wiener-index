import SignedWiener.Independence
/-! Disjoint path categories, including zero-contribution pairs. -/
namespace SignedWiener
variable {n k : Nat} {a : Fin k → Nat}

inductive Category where
  | diagonal | rootBranch | rootLeaf | branches | own | other | siblings | cross
  deriving DecidableEq

def classify : Role a → Role a → Category
  | .root, .root => .diagonal
  | .root, .branch _ | .branch _, .root => .rootBranch
  | .root, .leaf _ _ | .leaf _ _, .root => .rootLeaf
  | .branch i, .branch j => if i = j then .diagonal else .branches
  | .branch i, .leaf j _ | .leaf j _, .branch i => if i = j then .own else .other
  | .leaf i x, .leaf j y =>
    if i = j then (if x.val = y.val then .diagonal else .siblings) else .cross

theorem class_symm (x y : Role a) : classify x y = classify y x := by
  cases x <;> cases y <;> simp [classify,eq_comm]

theorem class_diag (x y : Role a) : classify x y = .diagonal ↔ x = y := by
  cases x <;> cases y <;> simp [classify] <;> split <;> simp_all
  subst_vars; simp [Fin.ext_iff]

theorem unique_class (x y : Role a) (h : x ≠ y) :
    ∃ c, c ≠ Category.diagonal ∧ classify x y = c ∧ ∀ d, classify x y = d → d = c :=
  ⟨_,fun e => h ((class_diag x y).mp e),rfl,fun _ e => e.symm⟩

def hit (c : Category) (x y : Role a) : Nat := if classify x y = c then 1 else 0

noncomputable def multiplicity (l : Layout a n) (c : Category) :=
  pairSum (fun i j => hit c (decode l i) (decode l j))

theorem count_roles (l : Layout a n) (c : Category) (hc : c ≠ .diagonal) :
    2 * multiplicity l c = tot (roles a) (fun u => tot (roles a) (hit c u)) := by
  unfold multiplicity
  rw [double_pairs,layout_sum l]
  · apply congrArg (tot _)
    funext x
    rw [layout_sum l]
    simp [decode_label]
  · intro i j; unfold hit; rw [class_symm]
  · intro i; simp [hit,(class_diag _ _).mpr rfl,Ne.symm hc]

theorem hit_split (p : Prop) [Decidable p] (x y c : Category) :
    (if (if p then x else y) = c then 1 else 0 : Nat) =
    if p then (if x = c then 1 else 0) else (if y = c then 1 else 0) := by split <;> simp_all

theorem scale_bit (m : Nat) (p : Prop) [Decidable p] (u v : Nat) :
    m * (if p then u else v) = if p then m*u else m*v := by split <;> rfl

theorem count_root_branch (l : Layout a n) : multiplicity l .rootBranch = k := by
  have h := count_roles l .rootBranch (by decide)
  simp only [role_sum,hit,classify,hit_split] at h
  simp [fs_const,scale_bit] at h
  omega

theorem count_root_leaf (l : Layout a n) : multiplicity l .rootLeaf = fs a := by
  have h := count_roles l .rootLeaf (by decide)
  change multiplicity l .rootLeaf = fs (fun i => a i)
  simp only [role_sum,hit,classify,hit_split] at h
  simp [fs_const,scale_bit] at h
  omega


theorem omit_one (f : Fin k → Nat) (i : Fin k) :
    fs (fun j => if i = j then 0 else f j) + f i = fs f := by
  have e := fs_select i f
  calc
    _ = fs (fun j => (if i = j then 0 else f j) + (if j = i then f j else 0)) := by
      rw [fs_add,e]
    _ = _ := by
      apply congrArg fs; funext j; by_cases h : i = j <;> simp [h,eq_comm]

theorem off_one (i : Fin k) :
    fs (fun j => if i = j then 0 else 1) = k-1 := by
  have h := omit_one (fun _ => 1) i
  rw [fs_const,Nat.mul_one] at h
  omega

theorem count_branches (l : Layout a n) : multiplicity l .branches = chooseTwo k := by
  have h := count_roles l .branches (by decide)
  simp only [role_sum,hit,classify,hit_split] at h
  simp [fs_const,scale_bit,off_one] at h
  have := twice_choose k
  omega

theorem count_own (l : Layout a n) : multiplicity l .own = fs a := by
  have h := count_roles l .own (by decide)
  have e (i : Fin k) : fs (fun j => if j = i then 1 else 0) = 1 := fs_select i (fun _ => 1)
  have g (i : Fin k) : fs (fun j => if i = j then a j else 0) = a i := by
    simp only [eq_comm (a:=i)]
    exact fs_select i a
  simp only [role_sum,hit,classify,hit_split] at h
  simp [fs_const,scale_bit,e,g] at h
  change multiplicity l .own = fs (fun i => a i)
  omega

theorem count_other (l : Layout a n) :
    multiplicity l .other + fs a = k * fs a := by
  have h := count_roles l .other (by decide)
  have e (i : Fin k) : fs (fun j => if j = i then 0 else 1) + 1 = k := by
    simp only [eq_comm (b:=i)]
    simpa [fs_const] using omit_one (fun _ => 1) i
  have g := congrArg (@fs k) (funext (omit_one a))
  rw [fs_add,fs_const] at g
  have t := congrArg (@fs k) (funext fun i => congrArg (fun z => a i * z) (e i))
  simp only [Nat.mul_add,Nat.mul_one,fs_add] at t
  have mul : fs (fun i => a i * k) = k * fs a := by
    simp only [Nat.mul_comm _ k,fs_mul]
  rw [mul] at t
  simp only [role_sum,hit,classify,hit_split] at h
  simp [fs_const,scale_bit] at h
  change 2 * multiplicity l .other = (fs (fun i => fs (fun j => if i = j then 0 else a j))) + fs (fun i => a i * fs (fun j => if j = i then 0 else 1)) at h
  change fs (fun i => a i * fs (fun j => if j = i then 0 else 1)) + fs a = k * fs a at t
  omega

theorem count_siblings (l : Layout a n) :
    multiplicity l .siblings = fs (fun i => chooseTwo (a i)) := by
  have h := count_roles l .siblings (by decide)
  simp only [role_sum,hit,classify,hit_split] at h
  simp [fs_const,scale_bit] at h
  have g := ll_total a
  have e (i : Fin k) (x : Fin (a i)) (j : Fin k) (y : Fin (a j)) :
      ll i x.val j y.val = 2 * (if i = j then (if x.val = y.val then 0 else 1) else 0) := by
    unfold ll; split; · split <;> rfl
    · rfl
  simp only [e,fs_mul] at g
  omega

theorem count_cross (l : Layout a n) :
    2 * multiplicity l .cross + fs (fun i => a i * a i) = fs a * fs a := by
  have h := count_roles l .cross (by decide)
  simp only [role_sum,hit,classify,hit_split] at h
  simp [fs_const,scale_bit] at h
  have g := congrArg (@fs k) (funext fun i => congrArg (fun z => a i * z) (omit_one a i))
  simp only [Nat.mul_add,fs_add] at g
  have mul : fs (fun i => a i * fs a) = fs a * fs a := by
    simp only [Nat.mul_comm _ (fs a),fs_mul]
  rw [mul] at g
  omega

end SignedWiener
