import GeneralDeltaIP.WeightedGap.Basic
import GeneralDeltaIP.TwoColors.Results
import GeneralDeltaIP.CheapBias.Results
import GeneralDeltaIP.RoadMap.Results
import GeneralDeltaIP.FourCenters.Results

/-! # Decreasing the odd-walk packing parameter -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Stable

open Finset
open scoped Classical

variable {V : Type} [Fintype V] {G : Graph V} {A B C S U : Finset V}
    {a : V → ℤ} {d g r : ℕ} {μ : V → V → ℚ}

private theorem selectColor (R : Roads G A a g) (C : Finset V) (t : ℕ)
    (S : Bool → Finset V) (w : V → ℚ)
    (count : ∀ x, bit A x - bit B x - bit (S false) x - bit (S true) x = R.bias C t x) :
    ∃ b, total w A - total w B - 2*total w (S b) ≤ ∑ x, w x * R.bias C t x := by
  obtain ⟨b,hb⟩ := bestOfTwo w S
  refine ⟨b,?_⟩
  simp only [← count,mul_sub,sum_sub_distrib,bitSum]
  linarith

theorem peelStep (pack : Pack G A (r+1)) (hd : 0 < d) (nn : Nonneg G U a)
    (large : Girth G U a (2*d)) (h : Loads G U μ) (inside : A ⊆ U)
    (guard : Guarded G U A a) (odd : Odd G A) :
    ∃ B S, B ⊆ A ∧ Guarded G U B a ∧ Pack G B r ∧ S ⊆ A \ B ∧
      Independent G S ∧ (∀ x ∈ S, ∀ y ∈ B, ¬ G.adj x y) ∧
      (d : ℚ) * (total (mass μ) A - total (mass μ) B - 2*total (mass μ) S)
        ≤ 16 * price μ a := by
  obtain ⟨g,small,x,path⟩ := shortest odd a
  have le := large.mono inside x g path
  obtain ⟨R⟩ := roadMap G A a g small
  obtain ⟨C,L,sub,few,inL,bad,near⟩ := fourCenters G A a g (by omega) x path R
  obtain ⟨t,ht,cheap⟩ := bias_cost R C sub few inside nn guard h hd le
  have localNN : Nonneg G A a := fun _ hx _ hy ↦ nn (inside hx) (inside hy)
  obtain ⟨B,S,sm,new,far,layers,eq⟩ := twoColors R C sub localNN guard t ht
  obtain ⟨b,hb⟩ := selectColor R C t S (mass μ) eq
  refine ⟨B,S b,sm,new,Pack.mono (pack.peel L inL bad) ?_,(layers b).1,(layers b).2.1,
    (layers b).2.2,(mul_le_mul_of_nonneg_left hb (by positivity)).trans cheap⟩
  intro v hv
  refine mem_sdiff.mpr ⟨sm hv,?_⟩
  intro onL
  obtain ⟨z,hz,close⟩ := near v onL
  exact (far v hv z hz).not_ge close

end GroupOptimization.GeneralDeltaIP.Stable
