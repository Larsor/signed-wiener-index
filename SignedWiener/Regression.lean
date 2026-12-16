import SignedWiener.Categories
/-! The tests quantify over every witness, including labelling and signing choices. -/
namespace SignedWiener

theorem known_window {n k : Nat} (P : Prescribed n)
    (h : k*k < n ∧ n ≤ (k+1)*(k+1)) :
    wiener P.tree P.signing = gwwValue (canonicalCounts k n) := by
  rw [prescribed_value,(prescribed_parameters P).2]
  exact congrArg (fun j => gwwValue (canonicalCounts j n))
    (window_unique (prescribed_parameters P).1 h)

theorem singleton_family_member : Nonempty (Prescribed 1) := by
  let a := fun _ : Fin 0 => 0
  obtain ⟨l⟩ := layout_exists a (n:=1) rfl
  exact ⟨⟨0,a,⟨0,by decide,.inl (fun i => Fin.elim0 i)⟩,l,shapeTree l,shape_valid l,
    induced l _ plusHalf,induced_nice l _⟩⟩

theorem sign_choice_three :
    balanced (fun i : Fin 3 => decide (i.val = 2)) ∧
    balanced (fun i : Fin 3 => decide (i.val ≠ 1)) ∧
    ¬ balanced (fun _ : Fin 3 => true) := by
  unfold balanced
  decide

theorem branch_cost_check :
    bb (fun i : Fin 3 => decide (i.val = 2)) 0 1 = 2 ∧
    bb (fun i : Fin 3 => decide (i.val = 2)) 0 2 = 0 := by decide

theorem test_order_1 (P : Prescribed 1) : wiener P.tree P.signing = 0 := by
  rw [known_window (k:=0) P (by decide)]
  decide

theorem test_order_2 (P : Prescribed 2) : wiener P.tree P.signing = 1 := by
  rw [known_window (k:=1) P (by decide)]
  decide

theorem test_order_4 (P : Prescribed 4) : wiener P.tree P.signing = 5 := by
  rw [known_window (k:=1) P (by decide)]
  decide

theorem test_order_5 (P : Prescribed 5) : wiener P.tree P.signing = 6 := by
  rw [known_window (k:=2) P (by decide)]
  decide

theorem test_order_6 (P : Prescribed 6) : wiener P.tree P.signing = 10 := by
  rw [known_window (k:=2) P (by decide)]
  decide

theorem test_order_7 (P : Prescribed 7) : wiener P.tree P.signing = 14 := by
  rw [known_window (k:=2) P (by decide)]
  decide

theorem test_order_8 (P : Prescribed 8) : wiener P.tree P.signing = 20 := by
  rw [known_window (k:=2) P (by decide)]
  decide

theorem test_order_9 (P : Prescribed 9) : wiener P.tree P.signing = 26 := by
  rw [known_window (k:=2) P (by decide)]
  decide

theorem test_order_10 (P : Prescribed 10) : wiener P.tree P.signing = 29 := by
  rw [known_window (k:=3) P (by decide)]
  decide

theorem test_order_30 (P : Prescribed 30) : wiener P.tree P.signing = 225 := by
  rw [known_window (k:=5) P (by decide)]
  decide

theorem test_order_31 (P : Prescribed 31) : wiener P.tree P.signing = 238 := by
  rw [known_window (k:=5) P (by decide)]
  decide

theorem test_order_36 (P : Prescribed 36) : wiener P.tree P.signing = 313 := by
  rw [known_window (k:=5) P (by decide)]
  decide

theorem test_order_37 (P : Prescribed 37) : wiener P.tree P.signing = 318 := by
  rw [known_window (k:=6) P (by decide)]
  decide

end SignedWiener
