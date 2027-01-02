import TrimodularChallenges.Linkage
import TrimodularIP.Structure.Extreme
import TrimodularIP.Obstruction.Linked
import TrimodularIP.Caps.Complete
import TrimodularIP.Sites.ResidueGrid

/-! # Theorems 6.12 and 7.1 in the common physical-slack formulation -/

noncomputable section
namespace GroupOptimization.TrimodularIP

open Matrix Circuits Filter Finset Sites Sites.Projection
open scoped Classical

namespace SiteSystem

variable (A : SiteSystem)

theorem physicalSlack_eq (a : Index A.ι A.κ) (y : Fin A.n → ℝ) :
    A.physicalSlack a y = slack A.D A.F (atom a) y := by
  rcases a with ⟨i|j,b⟩ <;> rw [slack_atom] <;> simp [physicalSlack]

theorem slackSum_eq (q : Index A.ι A.κ → ℤ) (y : Fin A.n → ℝ) :
    A.slackSum q y = slack A.D A.F q y := by
  rw [slack_sum]
  simp only [slackSum,physicalSlack_eq,realVec_apply]

theorem weight_eq : A.Wstar = wt A.D A.I A.μ := (wt_eval _ _ _).symm

namespace GloballyMinimizing

variable {A} (h : A.GloballyMinimizing)
include h

theorem localData : LocalData A.D A.F A.γ A.I := by
  refine ⟨h.rows,?_,h.character⟩
  intro i hi
  obtain ⟨r,hr,he,hz⟩ := h.lifts i hi
  exact ⟨r,(positionRay_iff h.rows.rounding).mpr hr,he,hz⟩

theorem thirdVertex_iff (v : Fin A.n → ℝ) :
    A.ThirdVertex v ↔ Positive.Vertex A.D A.F v ∧ Positive.Chart A.D A.F A.γ v 3 := by
  have grid : (∀ a, ∃ k : ℤ, 3 * A.physicalSlack a v = (k : ℝ)) ↔ Grid A.D A.F 3 v := by
    simp only [physicalSlack_eq,Grid,Int.cast_ofNat]
  rw [ThirdVertex,grid]
  exact ⟨fun ⟨hv,he,hg⟩ ↦ ⟨⟨hv,he⟩,grid_three h.rows h.excludes ⟨hv,he⟩ hg⟩,
    fun ⟨⟨hv,he⟩,hc⟩ ↦ ⟨hv,he,chart_grid hc⟩⟩

theorem globalData : Global h.localData A.μ := by
  refine ⟨h.excludes,?_,?_,?_⟩
  · intro a
    rw [← physicalSlack_eq]
    exact h.interior a
  · intro a
    rw [← physicalSlack_eq]
    exact h.grid a
  intro v q c
  rw [← weight_eq,← slackSum_eq]
  apply h.minimum v ((h.thirdVertex_iff v).mpr ⟨c.vertex,c.chart⟩) q c.nonneg
  · rw [slackSum_eq]
    exact c.tight
  intro r hr
  rw [slackSum_eq]
  exact c.target r hr

theorem lift_iff {i : A.ι} (hi : i ∈ A.I) (r : Fin A.n → ℤ) :
    A.Lift i r ↔ IsLift A.D A.I i r := by
  rw [Lift,← positionRay_iff h.rows.rounding]
  constructor
  · rintro ⟨hr,he,hz⟩
    refine ⟨hr,?_⟩
    ext j
    rw [mem_footprint,mem_singleton]
    exact ⟨fun ⟨hj,hn⟩ ↦ by_contra fun hne ↦ hn (hz j hj hne),
      fun e ↦ e.symm ▸ (show i ∈ A.I ∧ (A.D *ᵥ r) i ≠ 0 from ⟨hi,by omega⟩)⟩
  rintro ⟨hr,hf⟩
  have hn := (mem_footprint.mp (hf.symm ▸ mem_singleton_self i :
    i ∈ footprint A.D A.I r)).2
  refine ⟨hr,(hr.binary h.rows.tu i).resolve_left hn,?_⟩
  intro j hj hne
  by_contra hne'
  exact hne (mem_singleton.mp (hf ▸ mem_footprint.mpr ⟨hj,hne'⟩))

/-- In particular the witness criterion in the challenge and the minimal
projected hit inequalities defining linkage give the same graph. -/
theorem linked_iff {i j : A.ι} (hi : i ∈ A.I) (hj : j ∈ A.I) (hn : i ≠ j) :
    A.Linked i j ↔ Hit h.localData {i,j} := by
  have hs : ({i,j} : Finset A.ι) ⊆ A.I :=
    insert_subset hi (singleton_subset_iff.mpr hj)
  have hc : ({i,j} : Finset A.ι).card = 2 := by simp [hn]
  rw [hit_iff h.localData hs (no_two h.localData h.excludes) (by omega)
    (fun hm ↦ by have := hm.1; omega)]
  constructor
  · rintro ⟨a,hf,hu⟩
    refine ⟨a,fun y hy ↦ hf y hy.1 (fun k hk ↦ ?_),?_⟩
    · simpa [bit] using hy.2 k hk
    exact fun k hk r hr ↦ hu k hk r ((h.lift_iff (hs hk) r).mpr hr)
  rintro ⟨a,hf,hu⟩
  refine ⟨a,fun y hy he ↦ hf y ⟨hy,fun k hk ↦ ?_⟩,?_⟩
  · simpa [bit] using he k hk
  exact fun k hk r hr ↦ hu k hk r ((h.lift_iff (hs hk) r).mp hr)

theorem complete_iff : A.AllLinked ↔ Caps.Complete h.localData :=
  ⟨fun l i hi j hj hn ↦ (h.linked_iff hi hj hn).mp (l i hi j hj hn),
   fun l i hi j hj hn ↦ (h.linked_iff hi hj hn).mpr (l i hi j hj hn)⟩

end GloballyMinimizing
end SiteSystem

theorem completeLinkage : CompleteLinkage := by
  intro A h hw
  simp only [SiteSystem.weight_eq] at hw
  exact (Obstruction.eventually_linked (fun t ↦ (h t).localData)
    (fun t ↦ (h t).globalData) hw).mono fun t ht ↦ (h t).complete_iff.mpr ht

theorem exclusionOfCompleteLinkage : ExclusionOfCompleteLinkage := by
  rintro ⟨A,h,hw,hc⟩
  simp only [SiteSystem.weight_eq] at hw
  exact Caps.cap (fun t ↦ (h t).localData) (fun t ↦ (h t).globalData)
    (fun t ↦ (h t).complete_iff.mp (hc t)) hw

end GroupOptimization.TrimodularIP
