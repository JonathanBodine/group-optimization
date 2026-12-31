import GeneralDeltaIP.TrialList.Basic
import GeneralDeltaIP.WalkGap.Results

/-! # Capturing all low-deficit targets in one list -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Stable.Scan

open Finset
open scoped Classical

open WalkLP

variable {V : Type} [Fintype V] (L : Numbering V) {G : Graph V} {A : Finset V}
    {w : V → ℤ} {Z : Solution V} {z : V} {S : Finset V} {K r : ℕ}

theorem capture (cert : (model G A w).Cert Z) (ind : Independent G S)
    (pos : 0 < ∑ z, amount Z z)
    (le : (Z.q : ℤ) * deficit w A S ≤ 2 * (K : ℤ) * ∑ z, amount Z z) :
    ∃ i, (array L G A Z K i).ready ∧
      (array L G A Z K i).chosen = S ∩ (array L G A Z K i).block := by
  obtain ⟨z,hz,bound⟩ := cheapRoot G A w Z cert S ind K pos le
  obtain ⟨j,hj,low⟩ := Peel.extractPath L ((routed G A w Z cert).1 z) K S hz bound
  let D := Peel.path L z (current L G A Z z j.val).2
  obtain ⟨thin,active⟩ := path_info L cert (z := z) (j := j.val) hj
  have card : (dropSet D S).card ≤ K := by
    have u : ((dropSet D S).card : ℤ) ≤ K := (dropCount D S).2.trans_le low
    exact_mod_cast u
  obtain ⟨a,e⟩ := (smallSets (arcs L) K).2 _ card
  refine ⟨(trials L K).e.symm (z,j,a,decide (z ∈ S)),?_⟩
  simp only [array, Equiv.apply_symm_apply]
  refine ⟨hj,?_⟩
  change pattern D z (smallSet (arcs L) K a) _ = S ∩ touched D
  rw [e]
  exact walkPattern thin active S ind

theorem nonnegative (cert : (model G A w).Cert Z) (ind : Independent G S) :
    0 ≤ deficit w A S := by
  have h : (Z.q : ℤ) * deficit w A S = 2 * ∑ z, misses (traffic G A Z z) S :=
    missedArcs G A w Z cert S ind
  have pos : 0 < (Z.q : ℤ) := by exact_mod_cast cert.denom
  apply le_of_mul_le_mul_left _ pos
  rw [mul_zero,h]
  refine mul_nonneg (by decide) (sum_nonneg fun z _ ↦ ?_)
  refine sum_nonneg fun u _ ↦ sum_nonneg fun v _ ↦ ?_
  split
  · exact ((routed G A w Z cert).1 z).2.1 u v
  exact le_rfl

theorem cover (cert : (model G A w).Cert Z) (pack : Pack G A r)
    (sat : Supported G A w) (ind : Independent G S) (good : near G A w S)
    (pos : 0 < ∑ z, amount Z z) :
    ∃ i, (array L G A Z (48*r) i).ready ∧
      (array L G A Z (48*r) i).chosen = S ∩ (array L G A Z (48*r) i).block := by
  obtain ⟨T,sub,free,le⟩ := paidGap G A w r pack sat Z cert
  refine capture L cert ind pos ?_
  have h := mul_le_mul_of_nonneg_left (good T sub free) (Int.natCast_nonneg Z.q)
  simp only [deficit, Nat.cast_mul] at h ⊢
  norm_num
  linarith only [h,le]

end GroupOptimization.GeneralDeltaIP.Stable.Scan
