import SignedWiener.Problem

/-! Finite sums and exact enumeration. -/

namespace SignedWiener
variable {α β : Type} {k n : Nat} {a : Fin k → Nat}

def tot (xs : List α) (f : α → Nat) := (xs.map f).sum

@[simp] theorem tot_nil (f : α → Nat) : tot [] f = 0 := rfl
@[simp] theorem tot_cons (x : α) (xs : List α) (f : α → Nat) :
    tot (x::xs) f = f x + tot xs f := by simp [tot]
theorem tot_map (xs : List α) (g : α → β) (f : β → Nat) :
    tot (xs.map g) f = tot xs (fun x => f (g x)) := by simp [tot, Function.comp_def]
theorem tot_append (xs ys : List α) (f : α → Nat) :
    tot (xs ++ ys) f = tot xs f + tot ys f := by
  induction xs <;> simp [*,Nat.add_assoc]
theorem tot_flat (xs : List α) (g : α → List β) (f : β → Nat) :
    tot (xs.flatMap g) f = tot xs (fun x => tot (g x) f) := by
  induction xs <;> simp [*,tot_append]
theorem tot_add (xs : List α) (f g : α → Nat) :
    tot xs (fun x => f x + g x) = tot xs f + tot xs g := by
  induction xs <;> simp only [tot_nil,tot_cons, *] <;> omega
theorem tot_const (xs : List α) (v : Nat) : tot xs (fun _ => v) = xs.length * v := by
  induction xs <;> simp [*,Nat.succ_mul,Nat.add_comm]
theorem tot_mul (xs : List α) (f : α → Nat) (v : Nat) :
    tot xs (fun x => v * f x) = v * tot xs f := by
  induction xs <;> simp [*,Nat.mul_add]
theorem tot_swap (xs : List α) (ys : List β) (f : α → β → Nat) :
    tot xs (fun x => tot ys (f x)) = tot ys (fun y => tot xs (fun x => f x y)) := by
  induction xs <;> simp [*,tot_const,tot_add]
theorem tot_count (xs : List α) (b : α → Bool) :
    tot xs (fun x => if b x then 1 else 0) = xs.countP b := by
  induction xs <;> simp [*,List.countP_cons,Nat.add_comm]

def fs (f : Fin n → Nat) := tot (vertices n) f
@[simp] theorem vlen (n : Nat) : (vertices n).length = n := by simp [vertices]
theorem fs_const (v : Nat) : fs (n:=n) (fun _ => v) = n * v := by simp [fs,tot_const]
theorem fs_succ (f : Fin (n+1) → Nat) :
    fs f = f 0 + fs (fun i : Fin n => f i.succ) := by
  have e : List.ofFn (fun i : Fin n => i.succ) = (vertices n).map Fin.succ := by
    apply List.ext_getElem <;> simp [vertices]
  unfold fs vertices
  rw [List.ofFn_succ]
  change tot (0 :: List.ofFn (fun i : Fin n => i.succ)) f = _
  rw [e,tot_cons,tot_map]
  rfl

theorem select_sum [DecidableEq α] (xs : List α) (nd : xs.Nodup) (x : α) (f : α → Nat) :
    tot xs (fun y => if y = x then f y else 0) = if x ∈ xs then f x else 0 := by
  induction xs with
  | nil => simp
  | cons y ys ih =>
    obtain ⟨h,t⟩ := List.nodup_cons.mp nd
    rw [tot_cons,ih t]
    by_cases e : y = x
    · subst y; simp [h]
    · simp [e,Ne.symm e]

theorem fs_select (i : Fin n) (f : Fin n → Nat) :
    fs (fun j => if j = i then f j else 0) = f i := by
  rw [fs,select_sum _ (vertices_nodup n),if_pos (mem_vertices i)]

def roles (a : Fin k → Nat) : List (Role a) :=
  .root :: ((vertices k).map Role.branch ++
    (vertices k).flatMap fun i => (vertices (a i)).map (Role.leaf i))

theorem role_sum (f : Role a → Nat) :
    tot (roles a) f = f .root + (fs (fun i => f (.branch i)) +
      fs (fun i => fs (fun j => f (.leaf i j)))) := by
  simp only [roles,tot_cons,tot_append,tot_flat,tot_map,fs]

theorem roles_length (a : Fin k → Nat) : (roles a).length = 1 + k + fs a := by
  have h := role_sum (a:=a) (fun _ => 1)
  simp only [tot_const,fs_const,Nat.mul_one] at h
  exact h.trans (Nat.add_assoc _ _ _).symm

theorem roles_all (x : Role a) : x ∈ roles a := by
  cases x with
  | root => exact .head _
  | branch i => exact .tail _ (List.mem_append.mpr (.inl (List.mem_map.mpr ⟨i,mem_vertices i,rfl⟩)))
  | leaf i j => exact .tail _ (List.mem_append.mpr (.inr (List.mem_flatMap.mpr
      ⟨i,mem_vertices i,List.mem_map.mpr ⟨j,mem_vertices j,rfl⟩⟩)))

theorem role_once (x : Role a) [DecidableEq (Role a)] :
    tot (roles a) (fun y => if y = x then 1 else 0) = 1 := by
  rw [role_sum]
  cases x with
  | root => simp [fs_const]
  | branch i =>
    simp only [Role.branch.injEq, reduceCtorEq, if_false,fs_const,Nat.mul_zero,Nat.zero_add,Nat.add_zero]
    exact fs_select i (fun _ => 1)
  | leaf i j =>
    have h (u : Fin k) :
        fs (fun v => if Role.leaf (a:=a) u v = .leaf i j then 1 else 0) =
        if u = i then 1 else 0 := by
      by_cases e : u = i
      · subst u
        simp only [Role.leaf.injEq,heq_eq_eq,true_and,if_true]
        exact fs_select j (fun _ => 1)
      · simp [e,fs_const]
    simp only [h,reduceCtorEq,if_false,fs_const,Nat.mul_zero,Nat.zero_add]
    exact fs_select i (fun _ => 1)

theorem nodup_unit [DecidableEq α] (xs : List α)
    (h : ∀ x, tot xs (fun y => if y = x then 1 else 0) ≤ 1) : xs.Nodup := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    refine List.nodup_cons.mpr ⟨?_,ih (fun y => ?_)⟩
    · intro hx
      have pos : 0 < tot xs (fun y => if y = x then 1 else 0) :=
        sum_positive (List.mem_map.mpr ⟨x,hx,if_pos rfl⟩) (by decide : 0 < 1)
      have := h x
      simp at this
      omega
    · have := h y
      rw [tot_cons] at this
      omega

theorem layout_exists (a : Fin k → Nat) (size : 1 + k + fs a = n) :
    Nonempty (Layout a n) := by
  classical
  have len := (roles_length a).trans size
  rw [← len]
  have nd := nodup_unit (roles a) (fun x => Nat.le_of_eq (role_once x))
  have index (x : Role a) := List.get_of_mem (roles_all x)
  let lab := fun x => Classical.choose (index x)
  have get (x) : (roles a).get (lab x) = x := Classical.choose_spec (index x)
  refine ⟨⟨lab,?_,?_⟩⟩
  · intro x y e
    exact (get x).symm.trans ((congrArg (roles a).get e).trans (get y))
  · intro v
    refine ⟨(roles a).get v,?_⟩
    have eq := get ((roles a).get v)
    have pw := List.pairwise_iff_getElem.mp nd
    apply Fin.ext
    apply Nat.le_antisymm
    · exact Nat.le_of_not_gt (fun lt => pw _ _ v.isLt (lab ((roles a).get v)).isLt lt eq.symm)
    · exact Nat.le_of_not_gt (fun lt => pw _ _ (lab ((roles a).get v)).isLt v.isLt lt eq)

end SignedWiener
