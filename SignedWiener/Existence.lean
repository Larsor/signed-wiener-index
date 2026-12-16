import SignedWiener.Shape
/-! General construction. No conditions on the distribution of leaf counts for signing. -/
namespace SignedWiener
variable {n k : Nat} {a : Fin k → Nat}

def plusHalf (i : Fin k) : Bool := decide (i.val < k/2)

theorem half_count (k : Nat) : (vertices k).countP plusHalf = k/2 := by
  rw [← tot_count]
  simp only [plusHalf,decide_eq_true_eq]
  exact cutoff k (k/2) (by omega)

def roleSign (b : Fin k → Bool) : Role a → Role a → Bool
  | .root, .branch i | .branch i, .root => b i
  | .branch i, .leaf _ _ | .leaf _ _, .branch i => !(b i)
  | _, _ => false

theorem role_sign_symm (b : Fin k → Bool) (x y : Role a) :
    roleSign b x y = roleSign b y x := by cases x <;> cases y <;> rfl

noncomputable def induced (l : Layout a n) (T : Tree n) (b : Fin k → Bool) :
    Signing T.toGraph where
  positive u v := roleSign b (decode l u) (decode l v)
  symm _ _ := role_sign_symm _ _ _

theorem induced_nice (l : Layout a n) (T : Tree n) :
    Nice l (T:=T) (induced l T plusHalf) := by
  have h := complement_count (k:=k) plusHalf
  have g := half_count k
  simp only [Nice,induced,decode_label,roleSign]
  have b : (vertices k).countP (fun i => plusHalf i) = k/2 := g
  exact ⟨by omega,fun _ _ => trivial⟩

theorem prescribed_exists (hn : 2 ≤ n) : Nonempty (Prescribed n) := by
  obtain ⟨k,a,h,sz⟩ := counts_exist hn
  obtain ⟨l⟩ := layout_exists a sz
  exact ⟨⟨k,a,h,l,shapeTree l,shape_valid l,induced l _ plusHalf,induced_nice l _⟩⟩

theorem family_exists : Nonempty Family :=
  ⟨fun n => Classical.choice (prescribed_exists n.property)⟩

end SignedWiener
