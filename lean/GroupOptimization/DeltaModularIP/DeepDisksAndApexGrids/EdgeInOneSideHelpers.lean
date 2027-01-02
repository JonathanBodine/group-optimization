import GroupOptimization.DeltaModularIP.DeepDisksAndApexGrids.ConnectedSubgraphInOneSideHelpers

noncomputable section

namespace GroupOptimization.DeltaModularIP

open scoped Classical Sym2
open Deep
open PlaneWall (Sphere)

variable {α β ι : Type}

open Relation (ReflTransGen)
open Real (pi)
open Topology

lemma edgeInOneSide_aux_general (R : RuralCompass α β ι) (D : Drawing R.nodeGraph)
    (Q : Graph α (NodeEdge α ι)) (hQ : Q ≤ R.nodeGraph)
    (e : NodeEdge α ι) (x y : α) (he : R.nodeGraph.IsLink e x y) (off : e ∉ Q.edgeSet) :
    ∃ U, Side (D.image Q) U ∧ D.edge e \ {D.pos x, D.pos y} ⊆ U ∧
      D.pos x ∈ closure U ∧ D.pos y ∈ closure U := by
  obtain ⟨p, inj, hp⟩ := D.joins e x y he
  let f : unitInterval → Sphere := fun t ↦ ↑(p t)
  have cf : Continuous f := OnePoint.continuous_coe.comp p.continuous
  have fx : f 0 = D.pos x := congrArg (fun z : ℂ ↦ (z : Sphere)) p.source
  have fy : f 1 = D.pos y := congrArg (fun z : ℂ ↦ (z : Sphere)) p.target
  have eq : f '' Set.Ioo 0 1 = D.edge e \ {D.pos x, D.pos y} := by
    rw [Drawing.edge, ← hp, ← fx, ← fy]
    have hf : Function.Injective f := OnePoint.coe_injective.comp inj
    ext z
    constructor
    · rintro ⟨t, ht, rfl⟩
      refine ⟨⟨_, ⟨t, rfl⟩, rfl⟩, ?_⟩
      rintro (h | h)
      · exact ht.1.ne (hf h).symm
      · exact ht.2.ne (hf h)
    rintro ⟨⟨_, ⟨t, rfl⟩, rfl⟩, h⟩
    exact ⟨t, ⟨lt_of_le_of_ne bot_le (fun a ↦ h (Or.inl (congrArg f a.symm))),
      lt_of_le_of_ne le_top (fun a ↦ h (Or.inr (congrArg f a)))⟩, rfl⟩
  have lt : (0 : unitInterval) < 1 := bot_lt_top
  obtain ⟨t, ht⟩ := Set.nonempty_Ioo.mpr lt
  have sub := edgeInOneSide_aux_interior D hQ he off
  rw [← eq] at sub ⊢
  let U := connectedComponentIn (D.image Q)ᶜ (f t)
  have s : f '' Set.Ioo 0 1 ⊆ U :=
    (isPreconnected_Ioo.image f cf.continuousOn).subset_connectedComponentIn
      (Set.mem_image_of_mem _ ht) sub
  have cl := (image_closure_subset_closure_image cf (s := Set.Ioo 0 1)).trans (closure_mono s)
  rw [closure_Ioo lt.ne] at cl
  exact ⟨U, ⟨_, sub ⟨t, ht, rfl⟩, rfl⟩, s, cl ⟨0, ⟨le_rfl, lt.le⟩, fx⟩,
    cl ⟨1, ⟨lt.le, le_rfl⟩, fy⟩⟩

end GroupOptimization.DeltaModularIP
end
