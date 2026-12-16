import SignedWiener.Minimum

/-! Spiro's connected graph definitions specialized to trees. -/

namespace SignedWiener

variable {n : Nat} {G : Graph n}

def Connected (G : Graph n) : Prop :=
  0 < n ∧ ∀ u v, ∃ xs, Path G u v xs

theorem tree_connected (T : Tree n) : Connected T.toGraph := by
  refine ⟨T.inhabitedOrder, ?_⟩
  intro u v
  obtain ⟨xs,h,_⟩ := T.paths u v
  exact ⟨xs,h⟩

theorem distance_exists (h : Connected G) (s : Signing G) (u v : Fin n) :
    ∃ d, IsDistance s u v d := by
  obtain ⟨xs,hx⟩ := h.2 u v
  obtain ⟨p,hp⟩ := attained (fun t : {ys // Path G u v ys} => signedLength s u t.val)
    ⟨xs,hx⟩
  exact ⟨_, ⟨p.val,p.property,rfl⟩, fun ys hy => hp ⟨ys,hy⟩⟩

noncomputable def graphDistance (h : Connected G) (s : Signing G) (u v : Fin n) :=
  Classical.choose (distance_exists h s u v)

noncomputable def graphWiener (h : Connected G) (s : Signing G) :=
  pairSum (graphDistance h s)

noncomputable def graphMinSigning (h : Connected G) :=
  graphWiener h (Classical.choose (attained (graphWiener h) (allPlus G)))

theorem graph_min_spec (h : Connected G) :
    ∃ s, graphMinSigning h = graphWiener h s ∧ ∀ t, graphMinSigning h ≤ graphWiener h t :=
  ⟨_,rfl,Classical.choose_spec (attained (graphWiener h) (allPlus G))⟩

theorem graph_wiener_tree (T : Tree n) (s : Signing T.toGraph) :
    graphWiener (tree_connected T) s = wiener T s := by
  unfold graphWiener wiener
  apply congrArg pairSum
  funext u v
  obtain ⟨xs,hx,he⟩ := (Classical.choose_spec (distance_exists (tree_connected T) s u v)).1
  unfold distance
  rw [route_eq T hx]
  exact he.symm

theorem graph_min_tree (T : Tree n) :
    graphMinSigning (tree_connected T) = minSigning T := by
  obtain ⟨s,he,hl⟩ := graph_min_spec (tree_connected T)
  apply Nat.le_antisymm
  · rw [minSigning, ← graph_wiener_tree]
    exact hl _
  · rw [he, graph_wiener_tree]
    exact minSigning_le T s

end SignedWiener
