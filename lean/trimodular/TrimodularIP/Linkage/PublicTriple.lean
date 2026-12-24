import TrimodularChallenges.PropagationTriple
import TrimodularIP.Linkage.PublicMasks
import TrimodularIP.Linkage.Triple

/-! # Lemma 6.5 with the prescribed rows for single and difference certificates -/
namespace GroupOptimization.TrimodularIP
open Sites Sites.Projection Linkage
open scoped Classical

theorem universalHitPropagation : UniversalHitPropagation := by
  intro A h hn i hi j hj a ha hm
  have nt := h.noTwo_iff.mp hn
  have ht := (h.marked_iff _).mp hm
  have lift {k} (hs : Spans A.D A.I (centered A.F k) i j) : A.Spans k i j := by
    refine ⟨(h.universal_iff hi _).mpr hs.1,(h.universal_iff hj _).mpr hs.2.1,?_⟩
    intro b hb
    have hb' := (h.marked_iff _).mp hb
    have hbi : b ∈ A.I := (three_of_marked hb').inside 2
    exact (h.universal_iff hbi _).mpr (hs.2.2 b hb')
  refine ⟨?_,?_,?_,?_⟩
  · intro P hp
    have hc : CenteredCertificate A.D A.F A.I i j := by
      rcases hp with ⟨k,rfl,hf,hu,hv⟩|⟨hs,hp⟩
      · exact .inl ((h.single_iff hi hj).mp ⟨k,hf,hu,hv⟩)
      exact .inr ⟨P,hs,hp⟩
    obtain ⟨k,hk⟩ := triple_forward h.localData nt ht hc
    exact ⟨k,lift hk⟩
  · intro k hf hu hv
    exact lift (spans_single (k := k) h.localData nt hf
      ((h.universal_iff hi _).mp hu) ((h.universal_iff hj _).mp hv))
  · rintro k l ⟨hf,hu,hv⟩
    exact lift (spans_diff (k := k) (l := l) h.localData nt hf hu hv)
  intro k hu hv hc
  exact (h.universal_iff ha _).mpr (triple_converse (k := k) h.localData nt ht
    ((h.universal_iff hi _).mp hu) ((h.universal_iff hj _).mp hv) ((h.certificate_iff hi ha).mp hc))

end GroupOptimization.TrimodularIP
