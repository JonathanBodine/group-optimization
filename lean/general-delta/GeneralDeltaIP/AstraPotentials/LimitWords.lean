import GeneralDeltaIP.AstraPotentials.LimitCode
import GeneralDeltaIP.AstraPotentials.Program

/-! # Size of the input with optional bounds and explicit trace coordinates -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Potentials

open Matrix Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

open Finset Paper.S6 Paper.S6.Potential FlowPrivate ResiduePatterns Stable Stable.Box
open Stable.Clause (Literal)

variable {n : ℕ}


theorem Limits.words (A : Limits n) (t : Entries) :
    (A.input t).words ≤ 6 * (raw (A.system t)).words + 2*t.m := by
  simp only [input,field,list,raw,Numbering.weights,Numbering.loads,Numbering.table,
    Value.words,Value.integerMatrix,Value.integerVector,Value.rats_words,
    sum_const,card_univ,Fintype.card_fin,smul_eq_mul,Numbering.node,Numbering.prod,
    Numbering.fin,Numbering.binary]
  nlinarith

theorem ReadBlock.words (J : ReadBlock) :
    J.data.words ≤ 6 * J.part.data.words + 6*J.part.expand.size := by
  have a := J.A.words J.extra
  change (J.A.input J.extra).words ≤ _ + 2*(2*J.s) at a
  simp only [ReadBlock.data,Part.data,Value.words,part,Part.expand,Component.size]
  omega

theorem TableBlock.words (J : TableBlock) :
    J.data.words ≤ 6 * J.block.data.words + 6*J.block.size := by
  have a := J.A.words J.extra
  have v : J.extra.m = (∑ i, (J.T i).m) * 3 := by
    simp only [extra,Slot,Fintype.card_sigma,Fintype.card_prod,Fintype.card_fin,sum_mul]
  rw [v] at a
  simp only [TableBlock.data,Component.data,Value.words,block]
  change _ ≤ 6 * _ + 6*(J.n + J.s + ∑ i, (J.T i).m)
  omega

theorem Reads.words {Ω : Type} {P : Ω → Reads} :
    Time (fun i ↦ (P i).pairs.size) (fun i ↦ (P i).input.words) := by
  have x : Time (fun i ↦ (P i).pairs.size) (fun i ↦ (P i).pairs.input.words) :=
    size_bound (P := fun i ↦ (P i).pairs)
  refine (((Small.const 6).mul x).add ((Small.const 6).mul Small.base)).mono fun i ↦ ?_
  have a := sum_le_sum (s := univ) fun j _ ↦ ((P i).J j).words
  rw [sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum] at a
  simp only [input,pairs,Pairs.input,Value.words]
  change _ ≤ 6 * _ + 6 * ((P i).r + ∑ j, ((P i).J j).part.expand.size)
  omega

theorem Menus.words {Ω : Type} {P : Ω → Menus} :
    Time (fun i ↦ (P i).cluster.size) (fun i ↦ (P i).input.words) := by
  have x : Time (fun i ↦ (P i).cluster.size) (fun i ↦ (P i).cluster.input.words) :=
    Cluster.words (P := fun i ↦ (P i).cluster)
  refine (((Small.const 6).mul x).add ((Small.const 6).mul Small.base)).mono fun i ↦ ?_
  have a := sum_le_sum (s := univ) fun j _ ↦ ((P i).J j).words
  rw [sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum] at a
  simp only [input,cluster,Cluster.input,Value.words]
  change _ ≤ 6 * _ + 6 * ((P i).r + ∑ j, ((P i).J j).block.size)
  omega

end GroupOptimization.GeneralDeltaIP.Astra.Potentials
