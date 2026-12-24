import TrimodularIP.Caps.Round

/-! # The inductive fiber bound in Lemma 7.2 -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Caps

open Circuits Representatives Sites Sites.Projection Linkage Matrix Finset Function
open scoped Classical

variable {ι κ τ : Type} [Fintype ι] {n : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ : Fin n → ℤ} {I J S T : Finset ι}
  {u : τ → Fin n → ℝ} {x y z d : Fin n → ℝ}


variable {P : Form n} {i : ι} {r : Fin n → ℤ}

def meets (J S : Finset ι) : ℤ := if ∃ i ∈ S, i ∈ J then 1 else 0

def quota (J S : Finset ι) : ℤ := meets J S - (S.card : ℤ) / 3

omit [Fintype ι] in
theorem splitQuota (J : Finset ι) (ht : T ⊆ S) :
    quota J S ≤ quota J T + quota J (S \ T) := by
  have hle : meets J S ≤ meets J T + meets J (S \ T) := by
    unfold meets
    split
    · next h =>
        obtain ⟨i,hi,hj⟩ := h
        by_cases hm : i ∈ T
        · rw [ite_eq_left (show ∃ j ∈ T, j ∈ J from ⟨i,hm,hj⟩)]
          split <;> omega
        · rw [ite_eq_left (show ∃ j ∈ S \ T, j ∈ J from
            ⟨i,mem_sdiff.mpr ⟨hi,hm⟩,hj⟩)]
          split <;> omega
    split <;> split <;> omega
  unfold quota
  rw [card_sdiff_of_subset ht]
  have := card_le_card ht
  omega

omit [Fintype ι] in
theorem eraseQuota (J : Finset ι) (hs : S.Nonempty) (hm : S.card % 3 = 0) :
    ∃ i ∈ S, quota J S = quota J (S.erase i) - 1 := by
  have hc := card_pos.mpr hs
  have ex : ∃ i ∈ S, meets J S = meets J (S.erase i) := by
    by_cases hn : ∃ j ∈ S, j ∈ J
    · obtain ⟨j,hj,hj'⟩ := hn
      obtain ⟨i,hi,hne⟩ := exists_mem_notMem_of_card_lt_card
        (show ({j} : Finset ι).card < S.card by simp;omega)
      have hji : j ≠ i := Ne.symm (by simpa using hne)
      exact ⟨i,hi,by simp only [meets,ite_eq_left,show ∃ k ∈ S, k ∈ J from ⟨j,hj,hj'⟩,
        show ∃ k ∈ S.erase i, k ∈ J from ⟨j,mem_erase.mpr ⟨hji,hj⟩,hj'⟩]⟩
    obtain ⟨i,hi⟩ := hs
    have hn' : ¬ ∃ j ∈ S.erase i, j ∈ J := by
      rintro ⟨j,hj,hj'⟩
      exact hn ⟨j,(mem_erase.mp hj).2,hj'⟩
    exact ⟨i,hi,by simp only [meets,hn,hn',ite_false]⟩
  obtain ⟨i,hi,he⟩ := ex
  exact ⟨i,hi,by unfold quota; rw [he,card_erase_of_mem hi]; omega⟩

/-- Directly on the whole fiber. The hypotheses on a single ray are
needed only for heights not divisible by three. -/
theorem fiberBound (h : LocalData D F γ I) (hf : Free D I P)
    (hp : ∀ i ∈ I, ∀ r, Circuit (columns D) (D *ᵥ r) →
      (∀ j ∈ I, (D *ᵥ r) j = if j = i then 1 else 0) → -1 ≤ P (realVec r))
    (hr : ∀ r, PositionRay D r → (footprint D I r).card % 3 ≠ 0 →
      (quota J (footprint D I r) : ℝ) ≤ P (realVec r))
    (hs : S ⊆ I) (hx : x ∈ fiber D I S) : (quota J S : ℝ) ≤ P x := by
  induction S using Finset.strongInductionOn generalizing x with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|hne
    · simpa [quota,meets] using hf _ hx
    by_cases hm : S.card % 3 = 0
    · obtain ⟨i,hi,hq⟩ := eraseQuota J hne hm
      obtain ⟨y,hy,hle⟩ := restoreSite h hf hs hi hx (hp i (hs hi))
      rw [hq,Int.cast_sub,Int.cast_one]
      exact le_trans (sub_le_sub (ih _ (erase_ssubset hi)
        ((erase_subset i S).trans hs) hy) le_rfl) hle
    obtain ⟨i,hi⟩ := hne
    obtain ⟨r,hrr,hxr⟩ := roundFiber h hx P
    obtain ⟨q,hq,hi',ht,hy⟩ := peelFiber h hrr hs hi
    have hs' : S \ footprint D I q ⊂ S := ⟨sdiff_subset,
      fun he ↦ (mem_sdiff.mp (he hi)).2 hi'⟩
    have h₁ := ih _ hs' (hs'.1.trans hs) hy
    have h₂ : (quota J (footprint D I q) : ℝ) ≤ P (realVec q) := by
      by_cases he : footprint D I q = S
      · exact hr q hq (he.symm ▸ hm)
      exact ih _ (Finset.ssubset_iff_subset_ne.mpr ⟨ht,he⟩) (ht.trans hs)
        ((ray_fiber h hq (ht.trans hs)).mpr rfl)
    rw [map_sub] at h₁
    have h₃ : (quota J S : ℝ) ≤ (quota J (footprint D I q) : ℝ) +
        (quota J (S \ footprint D I q) : ℝ) := by exact_mod_cast splitQuota J ht
    linarith

end GroupOptimization.TrimodularIP.Caps
