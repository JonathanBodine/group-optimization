import GeneralDeltaChallenges.Paper3Replacement
import GeneralDeltaIP.Paper3.Join
import GeneralDeltaIP.Paper3.Representative
import GeneralDeltaIP.One.Reduction
import GeneralDeltaIP.Replication.Spectrum
import GeneralDeltaIP.Cost.Local

/-!
# Local comparison and exact finite-size replacement (Lemma 3.4)

Use the stronger local bounds available in the earlier formalization.
For rational replacement, record the Schur residuals and private minor
magnitudes. Equality of these data determines the full spectrum, not just
the cap. The existing comparison profiles preserve the minimum cost.
-/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

open Binary Panel Replication Cap Saturation Separation

theorem localComparison : LocalComparison := by
  intro E _ X R A _ hp hr hc
  obtain ⟨_, _, hs, hp', hq⟩ := (comparisonCost.2.2.2 X).2.2.2.2 R A hr hc hp
  exact ⟨by omega, hp', by omega⟩

theorem finiteReplacement : FiniteReplacement := by
  classical
  intro D b _
  obtain ⟨n, size⟩ := representative_size D b
  refine ⟨n, ?_⟩
  intro E _ L A _ _ hd he hq hsec hproj
  let e := Equiv.Set.sumCompl A
  have hs := (One.exact_of_order_eq L A he.symm).1
  have hs' := (One.exact_of_order_eq L Aᶜ (by simpa only [cutOrder_compl] using he.symm)).1
  obtain ⟨P, Q, ext, hL, hP, hQ, hp, hq'⟩ := coordinates _ _
    (exact_relabel L A hs hs') (rank_relabel L A)
  rw [modTwo_copies e.surjective, copies_inl_relabel] at hp
  rw [modTwo_copies e.surjective, copies_inr_relabel] at hq'
  rw [left_relabel] at hP
  rw [right_relabel] at hQ
  have hp' : admissible D P := by
    refine ⟨recorded_of_cap P Q ext ?_, hp.symm ▸ hproj, ?_⟩
    · rwa [← rho_le_iff, hL, rho_copies e.surjective]
    rw [P.section_eq, hP, ← hs]
    exact hsec
  obtain ⟨X, inst, P', ha, hlabel, hn⟩ := size _ hq P hp'
  have hprof := profile_of_label hlabel
  have hw : weighted P' = weighted P := congrArg Prod.fst hlabel
  have hρ : rho (P'.join Q) = rho (P.join Q) := by
    rw [rho, rho, weighted_spectrum P' Q P hw ext]
  have hc : regularCost (modTwo (P'.join Q)) = regularCost (modTwo (P.join Q)) := by
    rw [modTwo_join, modTwo_join]
    exact le_antisymm (transfer_minimum Q hp'.2.1 hprof.symm) (transfer_minimum Q ha.2.1 hprof)
  refine ⟨X, inst, P'.join Q, hn, ?_, ?_, (rational_interface P' Q).2,
    (binary_order P' Q).trans he, ?_, (rational_interface P' Q).1.trans hQ,
    ?_, ?_, ?_, ?_⟩
  · rw [hρ, hL, rho_copies e.surjective]
  · rw [hc, hL, modTwo_copies e.surjective, regularCost_equiv]
  · rw [right_projection, ← right_projection P Q, hL, copies_inr_relabel]
  · rw [modTwo_join, Trace.copies_glue_inr, hq']
  · rw [binary_right, Q.section_eq, hQ, ← hs']
  · rw [modTwo_join, Trace.copies_glue_inl]
    exact ha.2.1
  · rw [binary_left]
    exact ha.2.2

theorem comparisonReplacement : ComparisonReplacement := ⟨localComparison, finiteReplacement⟩

end GroupOptimization.GeneralDeltaIP.Paper.S3
