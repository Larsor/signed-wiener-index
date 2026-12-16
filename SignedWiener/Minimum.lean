import SignedWiener.Basic

/-! Attainment of the unrestricted minimum for every positive order. -/

namespace SignedWiener
variable {n : Nat}

def starGraph (c : Fin n) : Graph n where
  adj u v := u ≠ v ∧ (u = c ∨ v = c)
  symm h := ⟨Ne.symm h.1, h.2.symm⟩
  loopless _ h := h.1 rfl

def starRoute (c u v : Fin n) : List (Fin n) :=
  if u = v then [] else if u = c ∨ v = c then [v] else [c,v]

theorem star_path (c u v : Fin n) : Path (starGraph c) u v (starRoute c u v) := by
  unfold starRoute
  split
  · subst v
    exact .nil _
  next ne =>
    split
    next h => exact .step ⟨ne,h⟩ (.nil _) (by simp [ne])
    next h =>
      have hu : u ≠ c := fun e => h (.inl e)
      have hv : v ≠ c := fun e => h (.inr e)
      exact .step ⟨hu,.inr rfl⟩ (.step ⟨Ne.symm hv,.inl rfl⟩ (.nil _)
        (by simp [Ne.symm hv])) (by simp [hu,ne])

theorem star_unique {c u v : Fin n} {xs} (p : Path (starGraph c) u v xs) :
    xs = starRoute c u v := by
  cases p with
  | nil => simp [starRoute]
  | @step u w v xs h q fresh =>
    change u ≠ w ∧ (u = c ∨ w = c) at h
    cases q with
    | nil => simp [starRoute, h.1, h.2]
    | @step _ z v ys j r fresh' =>
      change w ≠ z ∧ (w = c ∨ z = c) at j
      simp only [List.mem_cons, not_or] at fresh
      have hw : w = c := by
        rcases j.2 with e | e
        · exact e
        exact h.2.resolve_left (fun f => fresh.2.1 (f.trans e.symm))
      subst w
      cases r with
      | nil => simp [starRoute, fresh.2.1, h.1, Ne.symm j.1]
      | step k _ _ =>
        have eq := k.2.resolve_left (Ne.symm j.1)
        exact (fresh' (by simp [eq])).elim

def star (c : Fin n) : Tree n where
  toGraph := starGraph c
  inhabitedOrder := Nat.zero_lt_of_lt c.isLt
  paths u v := ⟨_, star_path c u v, fun _ => star_unique⟩

def allPlus (G : Graph n) : Signing G := ⟨fun _ _ => true, fun _ _ => rfl⟩

/-- Least element by descent on an attained cost. -/
theorem attained {A : Type} (f : A → Nat) (a : A) :
    ∃ b, ∀ x, f b ≤ f x := by
  generalize h : f a = m
  induction m using Nat.strongRecOn generalizing a with
  | ind m ih =>
    by_cases h' : ∃ x, f x < m
    · obtain ⟨x,hx⟩ := h'
      exact ih _ hx x rfl
    · exact ⟨a, fun x => by rw [h]; exact Nat.le_of_not_gt (fun e => h' ⟨x,e⟩)⟩

noncomputable def bestSigning (T : Tree n) :=
  Classical.choose (attained (wiener T) (allPlus T.toGraph))

noncomputable def minSigning (T : Tree n) := wiener T (bestSigning T)

theorem minSigning_le (T : Tree n) (s : Signing T.toGraph) :
    minSigning T ≤ wiener T s :=
  Classical.choose_spec (attained (wiener T) (allPlus T.toGraph)) s

noncomputable def bestTree (hn : 0 < n) :=
  Classical.choose (attained minSigning (star ⟨0, hn⟩))

noncomputable def minimum (hn : 0 < n) := minSigning (bestTree hn)

theorem minimum_le (hn : 0 < n) (T : Tree n) (s : Signing T.toGraph) :
    minimum hn ≤ wiener T s :=
  Nat.le_trans (Classical.choose_spec (attained minSigning (star ⟨0,hn⟩)) T)
    (minSigning_le T s)

theorem minimum_attained (hn : 0 < n) :
    ∃ T : Tree n, ∃ s : Signing T.toGraph, minimum hn = wiener T s :=
  ⟨bestTree hn, bestSigning _, rfl⟩

theorem minimum_pos (hn : 2 ≤ n) : 0 < minimum (n := n) (by omega) :=
  wiener_pos _ _ hn

end SignedWiener
