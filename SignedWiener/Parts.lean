import SignedWiener.Rooted

/-! Bipartition costs and the edge count. Group leaves in the larger part by neighbour. -/

namespace SignedWiener
noncomputable section
open Classical
variable {n : Nat} {T : Tree n} {A B : List (Fin n)} {α : Type}

def subL (l : List α) (P : α → Prop) := l.filter fun x => decide (P x)

@[simp] theorem inSub {x : α} {l : List α} {P : α → Prop} :
    x ∈ subL l P ↔ x ∈ l ∧ P x := by simp [subL]

theorem subSum (l : List α) (P : α → Prop) (f : α → Nat) :
    tot (subL l P) f = tot l (fun x => if P x then f x else 0) := by
  simp [subL,tot_filter]

theorem splitSum (l : List α) (P : α → Prop) (f : α → Nat) :
    tot l f = tot (subL l P) f + tot (subL l fun x => ¬ P x) f := by
  rw [subSum,subSum,← tot_add]
  apply congrArg (tot l)
  funext x; split <;> simp_all

theorem splitLen (l : List α) (P : α → Prop) :
    l.length = (subL l P).length + (subL l fun x => ¬ P x).length := by
  simpa only [tot_const,Nat.mul_one] using splitSum l P (fun _ => 1)

theorem monoSum (l : List α) (f g : α → Nat) (h : ∀ x ∈ l, f x ≤ g x) :
    tot l f ≤ tot l g := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons a l ih =>
    rw [tot_cons,tot_cons]
    exact Nat.add_le_add (h a (.head _)) (ih fun x m => h x (.tail _ m))

theorem eqSum (l : List α) (f g : α → Nat) (h : ∀ x ∈ l, f x = g x) :
    tot l f = tot l g :=
  Nat.le_antisymm (monoSum l f g fun x m => Nat.le_of_eq (h x m))
    (monoSum l g f fun x m => Nat.le_of_eq (h x m).symm)

structure Cut (T : Tree n) (A B : List (Fin n)) : Prop where
  ndA : A.Nodup
  ndB : B.Nodup
  cover : ∀ u, u ∈ A ∨ u ∈ B
  sums : ∀ f, fs f = tot A f + tot B f
  size : n = A.length + B.length
  sep : ∀ u ∈ A, ∀ v ∈ B, ∀ s, 1 ≤ distance T s u v
  across : ∀ u ∈ B, ∀ v, T.adj u v → v ∈ A
  back : ∀ u ∈ A, ∀ v, T.adj u v → v ∈ B

theorem cutExists (T : Tree n) : ∃ A B, Cut T A B ∧ A.length ≤ B.length := by
  let z : Fin n := ⟨0,T.inhabitedOrder⟩
  let P := fun u => col T z u = 0
  let X := subL (vertices n) P
  let Y := subL (vertices n) (fun u => ¬ P u)
  have hx (u) : u ∈ X ↔ col T z u = 0 := by simp [X,P,mem_vertices]
  have hy (u) : u ∈ Y ↔ col T z u ≠ 0 := by simp [Y,P,mem_vertices]
  have H : Cut T X Y := by
    refine ⟨(vertices_nodup n).filter _,(vertices_nodup n).filter _,?_,splitSum _ P,
      by simpa only [vlen] using splitLen (vertices n) P,?_,?_,?_⟩
    · intro u; rw [hx,hy]; exact Classical.em _
    · intro u a v b s; exact oddCost (z:=z) s (by rw [(hx u).mp a]; exact Ne.symm ((hy v).mp b))
    · intro u a v e
      have := (hy u).mp a
      have h := flipEdge (T:=T) z e
      rw [hx]; unfold col at *; omega
    · intro u a v e
      exact (hy v).mpr (by rw [← (hx u).mp a]; exact Ne.symm (flipEdge (T:=T) z e))
  by_cases h : X.length ≤ Y.length
  · exact ⟨X,Y,H,h⟩
  refine ⟨Y,X,⟨H.ndB,H.ndA,fun u => (H.cover u).symm,
    fun f => (H.sums f).trans (Nat.add_comm _ _),H.size.trans (Nat.add_comm _ _),
    ?_,H.back,H.across⟩,by omega⟩
  intro u a v b s; rw [dsymm]; exact H.sep v b u a s

def box (A B : List (Fin n)) (d : Fin n → Fin n → Nat) :=
  tot A fun u => tot B (d u)

theorem splitCost (c : Cut T A B) (s : Signing T.toGraph) :
    2*(A.length*B.length) + box B B (distance T s) ≤ 2*wiener T s := by
  let d := distance T s
  have ab : A.length*B.length ≤ box A B d := by
    have e := monoSum A (fun _ => B.length) (fun u => tot B (d u)) (by
      intro u a
      simpa only [tot_const,Nat.mul_one] using
        monoSum B (fun _ => 1) (d u) (fun v b => c.sep u a v b s))
    rw [tot_const] at e; exact e
  have ba : box B A d = box A B d := by
    unfold box
    rw [tot_swap]
    exact congrArg (tot A) (funext fun u => congrArg (tot B) (funext fun v => dsymm T s v u))
  rw [wiener,double_pairs _ (dsymm T s) (distance_self T s),c.sums]
  simp only [c.sums,tot_add]
  unfold box at *
  unfold d at *
  omega

def bitP (p : Prop) := if p then 1 else 0

theorem unitRow (l : List α) (nd : l.Nodup) (p : α → Prop) (x : α)
    (m : x ∈ l) (h : ∀ y ∈ l, p y ↔ y = x) :
    tot l (fun y => bitP (p y)) = 1 := by
  rw [eqSum l _ (fun y => if y = x then 1 else 0) (by
    intro y b; simp [bitP,h y b])]
  simpa [m] using select_sum l nd x (fun _ => 1)

theorem parentCount (c : Cut T A B) (z u) :
    tot B (fun v => bitP (up T z u v)) + bitP (u = z) = 1 ∨ u ∉ A := by
  by_cases a : u ∈ A
  · left
    by_cases e : u = z
    · subst u
      have no (v) : ¬ up T z z v := by simp [up,route_eq T (.nil z)]
      simp [bitP,no,tot_const]
    obtain ⟨v,b⟩ := firstUp (T:=T) e
    rw [unitRow B c.ndB _ v (c.back u a v (upEq b).2) (by
      intro y _
      constructor
      · intro d
        exact (List.cons.inj ((upEq d).1.symm.trans (upEq b).1)).1
      · intro h; subst y; exact b)]
    simp [bitP,e]
  exact .inr a

theorem swapCut (c : Cut T A B) : Cut T B A := by
  refine ⟨c.ndB,c.ndA,fun u => (c.cover u).symm,
    fun f => (c.sums f).trans (Nat.add_comm _ _),c.size.trans (Nat.add_comm _ _),
    ?_,c.back,c.across⟩
  intro u a v b s; rw [dsymm]; exact c.sep v b u a s

theorem arcTotal (c : Cut T A B) (z) :
    box A B (fun u v => bitP (up T z u v)) + tot A (fun u => bitP (u=z)) = A.length := by
  unfold box
  rw [← tot_add,eqSum A _ (fun _ => 1) (fun u a => (parentCount c z u).resolve_right (fun h => h a)),
    tot_const,Nat.mul_one]

def degB (T : Tree n) (A : List (Fin n)) (u : Fin n) := tot A fun v => bitP (T.adj u v)

theorem edgeCount (c : Cut T A B) : tot B (degB T A) + 1 = n := by
  let z : Fin n := ⟨0,T.inhabitedOrder⟩
  have point (u v) : bitP (T.adj u v) = bitP (up T z u v) + bitP (up T z v u) := by
    by_cases h : T.adj u v
    · have no : ¬ (up T z u v ∧ up T z v u) := by
        intro ⟨p,q⟩
        have x := congrArg List.length (upEq p).1
        have y := congrArg List.length (upEq q).1
        simp only [List.length_cons] at x y; omega
      rcases orient (T:=T) z h with e|e
      · simp [bitP,h,e,show ¬ up T z v u from fun d => no ⟨e,d⟩]
      · simp [bitP,h,e,show ¬ up T z u v from fun d => no ⟨d,e⟩]
    · simp [bitP,h,show ¬ up T z u v from fun d => h (upEq d).2,
        show ¬ up T z v u from fun d => h (T.symm (upEq d).2)]
  have e := arcTotal c z
  have f := arcTotal (swapCut c) z
  have g : fs (fun u => bitP (u=z)) = 1 :=
    unitRow _ (vertices_nodup n) _ z (mem_vertices z) (by simp)
  rw [c.sums] at g
  unfold box at e f
  rw [tot_swap] at e
  unfold degB
  simp only [degB,point,tot_add]
  have := c.size
  dsimp only at f
  omega

theorem hasNbr (T : Tree n) (hn : 2 ≤ n) (u : Fin n) : ∃ v, T.adj u v := by
  let z : Fin n := if u.val = 0 then ⟨1,by omega⟩ else ⟨0,by omega⟩
  have ne : u ≠ z := by intro h; have e := congrArg Fin.val h; unfold z at e; split at e <;> simp at e <;> omega
  obtain ⟨v,b⟩ := firstUp (T:=T) ne
  exact ⟨v,(upEq b).2⟩

def grp (T : Tree n) (B : List (Fin n)) (v : Fin n) := subL B fun u => LeafAt T u v

def leafN (T : Tree n) (B A : List (Fin n)) := tot A fun v => (grp T B v).length

theorem groupSum (c : Cut T A B) (f : Fin n → Nat) :
    tot A (fun v => tot (grp T B v) f) =
    tot B (fun u => if ∃ v, LeafAt T u v then f u else 0) := by
  simp only [grp,subSum]
  rw [tot_swap]
  apply eqSum
  intro u b
  split
  · next h =>
      obtain ⟨v,l⟩ := h
      rw [eqSum A _ (fun y => if y = v then f u else 0) (by
        intro y _
        have e : LeafAt T u y ↔ y = v :=
          ⟨fun d => l.2 y d.1,by intro e; subst y; exact l⟩
        simp [e])]
      simpa [c.across u b v l.1] using select_sum A c.ndA v (fun _ => f u)
  · next h =>
      have no (y) : ¬ LeafAt T u y := fun l => h ⟨y,l⟩
      simp [no,tot_const]

theorem leafSize (c : Cut T A B) (hn : 2 ≤ n) :
    n+1 ≤ leafN T B A + 2*A.length ∧ leafN T B A ≤ B.length := by
  have e := groupSum c (fun _ => 1)
  simp only [tot_const,Nat.mul_one] at e
  unfold leafN
  rw [e]
  have h := monoSum B (fun _ => 2)
    (fun u => degB T A u + if ∃ v, LeafAt T u v then 1 else 0) (by
      intro u b
      dsimp only
      obtain ⟨v,a⟩ := hasNbr T hn u
      have m := c.across u b v a
      have one (x) (mx : x ∈ A) : tot A (fun y => bitP (y=x)) = 1 :=
        unitRow A c.ndA _ x mx (by simp)
      by_cases l : ∀ w, T.adj u w → w = v
      · rw [if_pos (show ∃ w, LeafAt T u w from ⟨v,a,l⟩)]
        have d : degB T A u = 1 := unitRow A c.ndA _ v m
          (fun y _ => ⟨l y,by intro eq; subst y; exact a⟩)
        omega
      obtain ⟨w,d,ne⟩ : ∃ w, T.adj u w ∧ w ≠ v := by
        apply Classical.byContradiction; intro r
        exact l fun w h => Classical.byContradiction fun k => r ⟨w,h,k⟩
      have g := monoSum A (fun y => bitP (y=v) + bitP (y=w))
        (fun y => bitP (T.adj u y)) (by
          intro y _
          by_cases t : y = v
          · subst y; simp [bitP,a,Ne.symm ne]
          by_cases j : y = w
          · subst y; simp [bitP,d,ne]
          simp [bitP,t,j])
      rw [tot_add,one v m,one w (c.across u b w d)] at g
      unfold degB; omega)
  have j := monoSum B (fun u => if ∃ v, LeafAt T u v then 1 else 0) (fun _ => 1)
    (by intro u _; dsimp only; split <;> omega)
  rw [tot_const,tot_add] at h
  rw [tot_const] at j
  have := c.size
  have g := edgeCount c
  omega

theorem bothNonempty (c : Cut T A B) (hn : 2 ≤ n) :
    0 < A.length ∧ 0 < B.length := by
  let x : Fin n := ⟨0,by omega⟩
  obtain ⟨y,a⟩ := hasNbr T hn x
  rcases c.cover x with m|m
  · exact ⟨List.length_pos_of_mem m,List.length_pos_of_mem (c.back x m y a)⟩
  · exact ⟨List.length_pos_of_mem (c.across x m y a),List.length_pos_of_mem m⟩

theorem degreeTotal (c : Cut T A B) :
    tot B (degB T A) + tot A (degB T B) + 2 = 2*n := by
  have h := edgeCount c
  have g := edgeCount (swapCut c)
  omega
end
end SignedWiener
