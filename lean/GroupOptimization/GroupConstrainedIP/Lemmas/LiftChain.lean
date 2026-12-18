import GroupOptimization.GroupConstrainedIP.Lemmas.LiftCycle

noncomputable section
namespace GroupOptimization.GroupConstrainedIP.Residual

open GainGraphs DirectedPaths
open scoped Classical

variable {V E : Type} {D : GainMultidigraph V E Unit} {w l : ℕ}
  {H : _root_.Digraph V} {F : Region V E} [DecidableEq V]

/-- Lift the consecutive links, leaving the link at the last cluster empty. -/
theorem liftChain (hf : F.Subgraph D) (he : H ≤ graph D F)
    (hl : 0 < l) (P : WallBridge.Chain H w l) :
    ∃ Q : Chain D w l false, Q.graph.inside F ∧
      Q.first = (P.cluster ⟨0,hl⟩).inputs ∧ Q.last = (P.cluster ⟨l-1,by omega⟩).outputs := by
  let C := fun i ↦ liftCluster hf he (P.cluster i)
  choose L hs ht hv ha using fun (i : Fin l) (h : i.val+1 < l) ↦
    liftLinkage (S := F.edges) (D := D) (H := H)
      (fun _ _ h ↦ he h) (P.link i (.inr h))
  let join := fun i : Fin l ↦ if h : i.val+1 < l then some (L i h) else none
  have spec {i U} (h : join i = some U) : ∃ g, U = L i g := by
    unfold join at h
    split at h
    · exact ⟨_,(Option.some.inj h).symm⟩
    · contradiction
  have ends (i g) : (L i g).starts = (C i).O ∧ (L i g).ends = (C (finRotate l i)).I :=
    ⟨(hs i g).trans (P.from_out _ _), (ht i g).trans (by rw [P.to_in,next]; rfl)⟩
  have uses (i g v) (h : (L i g).UsesVertex v) : (P.link i (.inr g)).UsesVertex v := by
    obtain ⟨j,hj⟩ := h
    exact ⟨j,hv i g j ▸ hj⟩
  let Q : Chain D w l false := {
    pos := hl
    cluster := C
    apart := fun i j hij ↦ (P.distinct hij).mono Set.inter_subset_left Set.inter_subset_left
    join := join
    existsJoin := by intro i; unfold join; split <;> simp_all only [Option.isSome_some,
      Option.isSome_none, Bool.false_eq_true, false_or]
    ends := by
      intro i U hu
      obtain ⟨g,rfl⟩ := spec hu
      exact ends i g
    separate := by
      intro i j U W hij hu hw
      obtain ⟨g,rfl⟩ := spec hu
      obtain ⟨k,rfl⟩ := spec hw
      exact Set.disjoint_left.mpr fun v hi hj ↦
        P.separate i _ j _ hij v (uses i g v hi) (uses j k v hj)
    interiors := by
      intro i U hu
      obtain ⟨g,rfl⟩ := spec hu
      intro a j v hv' hmem
      rw [hv] at hv'
      exact P.avoids i _ a j v hv' hmem.1 }
  refine ⟨Q,⟨?_,?_⟩,rfl,rfl⟩
  · rintro x (⟨i,_,hx⟩|⟨i,_,U,h,hu⟩)
    · exact hx.2
    · obtain ⟨g,rfl⟩ := spec h
      apply (containsTrack hf (ha i g) ?_).1 hu
      rw [(ends i g).1]
      exact fun _ h _ ↦ (terminals (C := C i) (.inr h)).2
  · rintro a (⟨i,_,hx⟩|⟨i,_,U,h,hu⟩)
    · exact hx.1
    · obtain ⟨g,rfl⟩ := spec h
      exact ha i g hu

end GroupOptimization.GroupConstrainedIP.Residual
