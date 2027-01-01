import GeneralDeltaIP.AstraPotentials.Lift

/-! # Comparing the original and expanded input sizes -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Potentials

open Matrix Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

open Finset Paper.S6 Paper.S6.Potential FlowPrivate ResiduePatterns Stable Stable.Box

theorem intervalSize (l : ℤ) (m : ℕ) :
    (Value.pair (.rat l) (.idx m)).words ≤ (line l m).input.words + 2 := by
  rw [Rows.input,Menu.input,Value.words]
  simp only [Value.words,Rows.menu,line]
  omega

theorem partSize (J : Part) :
    J.data.words ≤ J.expand.data.words + 2 * J.expand.size := by
  have v := sum_le_sum (s := univ) fun i _ ↦ intervalSize (J.l i) (J.len i)
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at v
  simp only [Value.words] at v
  simp only [Part.data,Part.expand,Component.data,Value.words,Component.size]
  omega

theorem size_bound {Ω : Type} {P : Ω → Pairs} :
    Time (fun i ↦ (P i).size) (fun i ↦ (P i).input.words) := by
  have e : Time (fun i ↦ (P i).size) (fun i ↦ (P i).expand.input.words) :=
    Cluster.words (P := fun i ↦ (P i).expand)
  refine (e.add ((Small.const 2).mul Small.base)).mono fun i ↦ ?_
  have t := sum_le_sum (s := univ) fun j _ ↦ partSize ((P i).block j)
  rw [sum_add_distrib,← Finset.mul_sum] at t
  simp only [Pairs.input,Pairs.expand,Cluster.input,Value.words]
  change _ ≤ _ + 2 * ((P i).r + ∑ j, ((P i).block j).expand.size)
  omega

end GroupOptimization.GeneralDeltaIP.Astra.Potentials
