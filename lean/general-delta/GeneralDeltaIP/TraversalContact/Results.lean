import GeneralDeltaChallenges.TraversalMesh

/-! # Contact forced by potential decompositions -/

namespace GroupOptimization.GeneralDeltaIP.Traversal

open Relations
open scoped Classical

variable {E V : Type} {a b : E → V} {X Y : Set E} {A D : Set V} {x y z : Bits V}

/-- Give value one to every component of the specified edge set meeting
the target, and zero to every other component. -/
private theorem mark (a b : E → V) (X : Set E) (B : Set V) :
    ∃ h ∈ resting a b X, (∀ v ∈ B, h v = 1) ∧
      ∀ u, (∀ v ∈ B, ¬together a b X u v) → h u = 0 := by
  let T := {u | ∃ v ∈ B, together a b X u v}
  refine ⟨T.indicator 1,?_,?_,?_⟩
  · intro e he
    have eq : a e ∈ T ↔ b e ∈ T := by
      constructor
      · rintro ⟨v,hv,same⟩
        exact ⟨v,hv,fun w hw ↦ (hw e he).symm.trans (same w hw)⟩
      rintro ⟨v,hv,same⟩
      exact ⟨v,hv,fun w hw ↦ (hw e he).trans (same w hw)⟩
    simp [Set.indicator,eq]
  · intro v hv
    exact Set.indicator_of_mem (show v ∈ T from ⟨v,hv,fun _ _ ↦ rfl⟩) _
  intro u away
  exact Set.indicator_of_notMem (show u ∉ T by
    rintro ⟨v,hv,same⟩
    exact away v hv same) _

private theorem flat (cmp : CompareOn) (cover : X ∪ Y = Set.univ)
    (hx : x ∈ resting a b X) (hy : y ∈ resting a b Y)
    (agree : ∀ u ∉ D, x u + y u = z u) (conn : whole a b A) (clean : Disjoint A D)
    (zero : ∀ u ∈ A, z u = 0) : ∀ u ∈ A, ∀ v ∈ A, x u = x v := by
  have eq := cmp a b X Y A cover conn x hx y hy 0 (fun _ _ ↦ rfl) 0 (fun _ _ ↦ rfl)
    (fun u hu ↦ by
      rw [agree u (Set.disjoint_left.mp clean hu),zero u hu]
      simp)
  simpa only [Pi.zero_apply,add_zero] using eq

/-- Without contact on either side, localize the two component indicators
to C. The other three sets force the same first potential at both ends
of C, while comparison on C forces different values. -/
theorem shared_of_compare (cmp : CompareOn) : Shared := by
  intro E V a b X Y D A B C H cover solve wa wb wc wh ch ad bd cd hd ac ah bc bh
  by_contra! none
  obtain ⟨h,hx,hb,off⟩ := mark a b X B
  obtain ⟨g,gy,gb,out⟩ := mark a b Y B
  have ha (u) (hu : u ∈ A) : h u = 0 :=
    off u fun v hv same ↦ none.1 ⟨u,hu,v,hv,same⟩
  have ga (u) (hu : u ∈ A) : g u = 0 :=
    out u fun v hv same ↦ none.2 ⟨u,hu,v,hv,same⟩
  obtain ⟨x,rx,y,ry,eq⟩ := solve (C.indicator (h+g))
  have fa := flat cmp cover rx ry eq wa ad (fun u hu ↦ by
    by_cases hit : u ∈ C <;> simp [hit,ha u hu,ga u hu])
  have fb := flat cmp cover rx ry eq wb bd (fun u hu ↦ by
    by_cases hit : u ∈ C <;> simp [hit,hb u hu,gb u hu,CharTwo.add_self_eq_zero])
  have fh := flat cmp cover rx ry eq wh hd
    (fun _ hu ↦ Set.indicator_of_notMem (Set.disjoint_right.mp ch hu) _)
  have fc := cmp a b X Y C cover wc x rx y ry h hx g gy (fun u hu ↦
    (eq u (Set.disjoint_left.mp cd hu)).trans (Set.indicator_of_mem hu _))
  obtain ⟨s,sa,sc⟩ := ac
  obtain ⟨t,ta,th⟩ := ah
  obtain ⟨u,ub,uc⟩ := bc
  obtain ⟨v,vb,vh⟩ := bh
  have same := (fa s sa t ta).trans ((fh t th v vh).trans (fb v vb u ub))
  have diff := fc s sc u uc
  rw [ha s sa,hb u ub,same] at diff
  exact zero_ne_one (add_left_cancel diff)

/-- If the component through u avoided C, marking just its portion in A
would force a jump between u and v, contrary to their shared component. -/
theorem pass_of_compare (cmp : CompareOn) : Pass := by
  intro E V a b X Y D A B C u v cover solve wa wb wc ab ad bd cd ac bc ua vb same
  by_contra! none
  obtain ⟨h,hx,one,off⟩ := mark a b X {u}
  have miss (w) (hw : w ∈ C) : h w = 0 := by
    apply off w
    rintro _ (rfl : _ = u) hit
    exact none w hw (fun x h ↦ (hit x h).symm)
  obtain ⟨x,rx,y,ry,eq⟩ := solve (A.indicator h)
  have fb := flat cmp cover rx ry eq wb bd
    (fun _ hw ↦ Set.indicator_of_notMem (Set.disjoint_right.mp ab hw) _)
  have fc := flat cmp cover rx ry eq wc cd (fun w hw ↦ by
    by_cases hit : w ∈ A <;> simp [hit,miss w hw])
  have fa := cmp a b X Y A cover wa x rx y ry h hx 0 (fun _ _ ↦ rfl) (fun w hw ↦ by
    rw [eq w (Set.disjoint_left.mp ad hw),Set.indicator_of_mem hw,Pi.zero_apply,add_zero])
  obtain ⟨s,sa,sc⟩ := ac
  obtain ⟨t,tb,tc⟩ := bc
  have diff := fa u ua s sa
  rw [one u rfl,miss s sc,same x rx,fb v vb t tb,fc t tc s sc] at diff
  exact one_ne_zero (add_left_cancel diff)

end GroupOptimization.GeneralDeltaIP.Traversal
