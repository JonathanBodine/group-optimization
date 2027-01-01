import GeneralDeltaChallenges.AstraPackingMarked
import GeneralDeltaIP.Paper7.Flatness
import GeneralDeltaIP.FlatHits.Results
import Mathlib.Topology.Maps.Proper.Basic

/-! # Every translate of the threshold dilation contains a lattice point -/
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraPacking
open Matrix Finset Gain Paper.S7
open scoped Classical

variable {N h r m : ℕ} {G : Type} [AddCommGroup G]
  {T : Matrix (Fin h) (Fin N) ℤ} {W : Matrix (Fin r) (Fin N) ℤ}
  {γ : Fin N → G}

namespace Marks
variable {p d : ℕ} {w : ℝ} {a : Fin r → ℤ} {c z q : Fin N → ℤ}

open Topology
open private image_hull wide_image from GeneralDeltaIP.FlatHits.Results

variable {S C : Set (Fin r → ℝ)} {E : Set (Fin r → ℤ)}

def Meeting (C : Set (Fin r → ℝ)) (E : Set (Fin r → ℤ)) (q : ℝ) (u : Fin r → ℝ) :=
  ∃ y ∈ C, ∃ z ∈ E, u + q • y = realGain z

theorem closed_meeting {X : Type} [TopologicalSpace X] (hc : IsCompact C)
    {u : X → Fin r → ℝ} {q : X → ℝ} (hu : Continuous u) (hq : Continuous q) :
    IsClosed {x | Meeting C E (q x) (u x)} := by
  let : CompactSpace C := isCompact_iff_compactSpace.mp hc
  have emb : IsClosedEmbedding (realGain : (Fin r → ℤ) → Fin r → ℝ) :=
    IsClosedEmbedding.piMap (f := fun _ ↦ ((↑) : ℤ → ℝ)) (fun _ ↦ Int.isClosedEmbedding_coe_real)
  let f : X × C → Fin r → ℝ := fun p ↦ u p.1 + q p.1 • p.2.val
  have cf : Continuous f := (hu.comp continuous_fst).add
    ((hq.comp continuous_fst).smul (continuous_subtype_val.comp continuous_snd))
  have hc' := isClosedMap_fst_of_compactSpace _
    ((emb.isClosedMap E (isClosed_discrete _)).preimage cf)
  convert hc' using 1
  ext x
  constructor
  · rintro ⟨y,h,z,hz,e⟩
    exact ⟨(x,⟨y,h⟩),⟨z,hz,e.symm⟩,rfl⟩
  rintro ⟨⟨x,⟨y,h⟩⟩,⟨z,hz,e⟩,rfl⟩
  exact ⟨y,h,z,hz,e.symm⟩

theorem all_shifts (fin : S.Finite) (ne : S.Nonempty) (rat : RationalPoints S)
    (wide : Wide S w) (hw : 0 < w) (u : Fin r → ℝ) :
    Meeting (convexHull ℝ S) Set.univ (flatConstant r / w) u := by
  let C := convexHull ℝ S
  have hc : IsCompact C := fin.isCompact_convexHull ℝ
  let t := flatConstant r / w
  have nn : 0 ≤ t := by
    unfold t flatConstant
    exact div_nonneg (div_nonneg (sub_nonneg.mpr (one_le_pow₀ (by norm_num))) (by norm_num)) hw.le
  have rational (q : ℚ) (h : t < q) : Meeting C Set.univ q u := by
    have dense : DenseRange (fun v : Fin r → ℚ ↦ fun i ↦ (v i : ℝ)) :=
      DenseRange.piMap (f := fun _ ↦ ((↑) : ℚ → ℝ)) (fun _ ↦ Rat.denseRange_cast)
    refine dense.induction_on u (p := fun u ↦ Meeting C Set.univ q u)
      (closed_meeting hc continuous_id continuous_const) ?_
    intro v
    let a := fun i ↦ (v i : ℝ)
    have pos := nn.trans_lt h
    have le : flatConstant r / q ≤ w := (div_le_iff₀' pos).mpr ((div_lt_iff₀ hw).mp h).le
    obtain ⟨z,hz⟩ := elementaryFlat r _ (fin.image _) (ne.image _) (by
      rintro _ ⟨x,hx,rfl⟩ i
      obtain ⟨b,e⟩ := rat x hx i
      exact ⟨v i + q*b,by simp [a,e]⟩) (wide_image pos (wide.lower le) a)
    obtain ⟨y,h,e⟩ := image_hull S a q hz
    exact ⟨y,h,z,Set.mem_univ _,e⟩
  by_contra no
  have open' : IsOpen {q | Meeting C Set.univ q u}ᶜ :=
    (closed_meeting hc continuous_const continuous_id).isOpen_compl
  obtain ⟨δ,hδ,b⟩ := Metric.mem_nhds_iff.mp (open'.mem_nhds (show t ∈ _ from no))
  obtain ⟨q,h,k⟩ := exists_rat_btwn (lt_add_of_pos_right t hδ)
  exact b (show (q : ℝ) ∈ Metric.ball t δ by
    rw [Metric.mem_ball,Real.dist_eq,abs_of_pos (sub_pos.mpr h)];linarith) (rational q h)

end Marks
end GroupOptimization.GeneralDeltaIP.AstraPacking