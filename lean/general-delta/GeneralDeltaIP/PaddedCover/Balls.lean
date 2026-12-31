import GeneralDeltaIP.TraceCover.Results
import GeneralDeltaIP.Mirror.Packing

/-!
# Coherent balls and deletion

A violation of coherence inside a ball of radius b gives a walk of
length at most 2b+1 to the reverse of its starting point. When a
smaller ball avoids the deletion set, all its witnessing walks remain.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Gain.Mirror

open Finset
open scoped Classical

variable {V : Type} {G : Mirror V} {S D C : Finset V} {n b r l q : ℕ} {u v w : V}

theorem coherent_ball (hs : G.Stable S) (short : ¬ G.Short S (2*b+1))
    (u : V) : G.Coherent (G.ball S b u) := by
  constructor
  · intro v hv ne hrev
    have near := (mem_ball.mp hv).symm.trans (mem_ball.mp hrev)
    exact short ⟨v, ne, near.mono Subset.rfl (by omega)⟩
  intro v hv w edge hrev
  have near := (mem_ball.mp hv).symm.trans (mem_ball.mp hrev)
  have hw : w ∈ S := by simpa using hs _ near.right
  have step : G.Near S 1 w v := ⟨1, le_rfl, .step hw (G.symm edge) (.here near.left)⟩
  exact short ⟨w, G.free (G.symm edge), (step.trans near).mono Subset.rfl (by omega)⟩

theorem ball_avoid (far : Disjoint (G.ball S r v) D) :
    G.ball S r v ⊆ G.ball (S \ D) r v := by
  have sub : G.ball S r v ⊆ S \ D := fun _ h ↦
    mem_sdiff.mpr ⟨(mem_ball.mp h).right, disjoint_left.mp far h⟩
  intro w hw
  obtain ⟨n, le, p⟩ := mem_ball.mp hw
  have start : G.Near S 0 v v := ⟨0, le_rfl, .here p.left⟩
  exact mem_ball.mpr ⟨n, le, (p.in_ball start (by omega : 0+n ≤ r)).mono sub⟩

theorem enlarge (touch : w ∈ G.ball S r v) (near : G.Near S b u w) :
    G.ball S r v ⊆ G.ball S (b+2*r) u := by
  intro x hx
  have walk := (near.trans (mem_ball.mp touch).symm).trans (mem_ball.mp hx)
  exact mem_ball.mpr (walk.mono Subset.rfl (by omega))

/-- Add one enlarged ball per center to handle every ball meeting D. -/
theorem Padded.extend (base : G.Padded (S \ D) r l) (hs : G.Stable S)
    (short : ¬ G.Short S (2*(b+2*r)+1)) (size : C.card ≤ 14)
    (cover : ∀ w ∈ D, ∃ c ∈ C, G.Near S b c w) : G.Padded S r (l+14) := by
  obtain ⟨A, bound, good, hit⟩ := base
  refine ⟨A ∪ C.image (G.ball S (b+2*r)), ?_, ?_, ?_⟩
  · exact (card_union_le _ _).trans (Nat.add_le_add bound (card_image_le.trans size))
  · intro X hx
    rcases mem_union.mp hx with old | new
    · exact ⟨(good X old).1.trans sdiff_subset, (good X old).2⟩
    obtain ⟨c, _, rfl⟩ := mem_image.mp new
    exact ⟨filter_subset _ _, coherent_ball hs short c⟩
  intro v hv
  by_cases far : Disjoint (G.ball S r v) D
  · have mem : v ∈ G.ball S r v := mem_ball.mpr ⟨0, Nat.zero_le _, .here hv⟩
    obtain ⟨X, hx, sub⟩ := hit v (mem_sdiff.mpr ⟨hv, disjoint_left.mp far mem⟩)
    exact ⟨X, mem_union_left _ hx, (ball_avoid far).trans sub⟩
  obtain ⟨w, touch, hw⟩ := not_disjoint_iff.mp far
  obtain ⟨c, hc, near⟩ := cover w hw
  exact ⟨_, mem_union_right _ (mem_image_of_mem _ hc), enlarge touch near⟩

end GroupOptimization.GeneralDeltaIP.Gain.Mirror
