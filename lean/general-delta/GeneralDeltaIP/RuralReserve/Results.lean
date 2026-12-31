import GeneralDeltaChallenges.Rural
import GeneralDeltaIP.Torso.Results

/-! # Reserving the vertices that can reach the rim away from an exposed path -/

namespace GroupOptimization.GeneralDeltaIP.Rural

open WallGraph Torso

private theorem singleton_tied {E V : Type} (a b : E → V) (H : Set E) (x : V) :
    Tied a b H {x} := by
  rintro _ _ _ rfl _ rfl
  rfl

theorem reserve : Reserve := by
  intro E V _ a b H A W s t inside joins
  let family := {D | Available a b H A W s t D}
  have initial : W ∈ family := by
    refine ⟨inside,Set.Subset.rfl,?_,joins⟩
    intro x hx
    exact ⟨{x},Set.singleton_subset_iff.mpr hx,singleton_tied a b H x,
      Set.mem_singleton _,x,Set.mem_singleton _,hx⟩
  obtain ⟨D,hD,best⟩ := Set.exists_max_image family Set.ncard family.toFinite ⟨W,initial⟩
  change Available a b H A W s t D at hD
  refine ⟨D,hD,?_⟩
  rintro x hx ⟨y,hy,adj⟩ path
  have more : insert x D ∈ family := by
    refine ⟨Set.insert_subset hx.1 hD.inside,fun _ hw ↦ Or.inr (hD.contains hw),?_,?_⟩
    · rintro z (rfl | hz)
      · obtain ⟨S,sub,tied,ys,w,ws,ww⟩ := hD.feeds y hy
        exact ⟨_,Set.insert_subset_insert sub,tied.adjoin ys adj.flip,Set.mem_insert _ _,
          w,Or.inr ws,ww⟩
      obtain ⟨S,sub,tied,zs,hit⟩ := hD.feeds z hz
      exact ⟨S,fun _ hi ↦ Or.inr (sub hi),tied,zs,hit⟩
    have eq : A \ insert x D = (A \ D) \ {x} := by ext; simp; tauto
    rwa [eq]
  have bound := best _ more
  rw [Set.ncard_insert_of_notMem hx.2] at bound
  omega

theorem exhaustOf (two : Two) : Exhaust := by
  intro E V _ a b H A W s t D four avail closed x hx
  let K := necessary a b H (A \ D) s t
  by_contra notNeeded
  obtain ⟨T,reg,_⟩ := (maximal a b H (A \ D) K).1 {x}
    (Set.singleton_subset_iff.mpr ⟨hx,notNeeded⟩) (Set.singleton_nonempty x)
    (singleton_tied a b H x)
  have avoid : T ⊆ A \ insert s (insert t W) := by
    intro z hz
    obtain ⟨zd,out⟩ := reg.inside hz
    refine ⟨zd.1,?_⟩
    rintro (rfl | rfl | hw)
    · apply out
      refine ⟨zd,?_⟩
      rintro ⟨P,sub,_,hs,_⟩
      exact (sub hs).2 (Set.mem_singleton _)
    · apply out
      refine ⟨zd,?_⟩
      rintro ⟨P,sub,_,_,ht⟩
      exact (sub ht).2 (Set.mem_singleton _)
    exact zd.2 (avail.contains hw)
  have sub : fringe a b H (A \ T) T ⊆ fringe a b H K T := by
    rintro y ⟨⟨ya,yt⟩,z,hz,edge⟩
    refine ⟨?_,z,hz,edge⟩
    have yd : y ∉ D := fun hy ↦ (reg.inside hz).2
      ⟨(reg.inside hz).1,closed z (reg.inside hz).1 ⟨y,hy,edge⟩⟩
    by_contra outside
    exact yt (reg.full z hz y ⟨⟨ya,yd⟩,outside⟩ edge)
  have bound := (four T avoid reg.live).trans ((Set.ncard_le_ncard sub).trans
    (two a b H (A \ D) s t avail.joins T reg.inside reg.tied))
  exact (by decide : ¬ 4 ≤ (2 : ℕ)) bound

theorem exposeOf (two : Two) (straight : Straight) : Expose := by
  intro E V _ a b H A W s t four inside ne joins
  obtain ⟨D,avail,closed⟩ := reserve a b H A W s t inside joins
  have all := exhaustOf two a b H A W s t D four avail closed
  obtain ⟨n,p,path,start,finish,eq⟩ := straight a b H (A \ D) s t ne avail.joins all
  refine ⟨n,p,path,start,finish,?_⟩
  have restore : A \ (A \ D) = D := by
    exact Set.Subset.antisymm (fun _ hz ↦ Classical.byContradiction fun h ↦ hz.2 ⟨hz.1,h⟩)
      (fun _ hz ↦ ⟨avail.inside hz,fun h ↦ h.2 hz⟩)
  rw [eq,restore]
  exact ⟨fun _ hx ↦ ⟨hx.1,fun hw ↦ hx.2 (avail.contains hw)⟩,avail.feeds⟩

end GroupOptimization.GeneralDeltaIP.Rural
