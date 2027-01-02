import TrimodularIP.Obstruction.RayPrice

/-! # Claim 6.B. The marked triples among sites hit by one centered row -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Obstruction

open Circuits Representatives Sites Sites.Projection Linkage Matrix Finset Function
open scoped Classical

variable {ι κ τ : Type} [Fintype ι] {n : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ r e u : Fin n → ℤ} {I J S T U : Finset ι}
  {x y z d : Fin n → ℝ} {i j a b : ι} {k : κ} {P Q : Form n}
  {h : LocalData D F γ I}

theorem rate_two (h : U.card ≤ 4) :
    ∃ T ⊆ U, T.card ≤ 3 ∧ ¬ Marked D I T ∧ (1/2:ℝ) * U.card ≤ T.card := by
  obtain ⟨T,ht,hc⟩ := Finset.exists_subset_card_eq (min_le_left U.card 2)
  have hh : U.card ≤ 2 * T.card := by omega
  refine ⟨T,ht,by omega,fun hm ↦ ?_,?_⟩
  · have := hm.1; omega
  have : (U.card:ℝ) ≤ 2 * (T.card:ℝ) := by exact_mod_cast hh
  linarith

theorem free_five (h : LocalData D F γ I) (hn : NoTwo D I) (hv : AvoidFive D I)
    (hf : Free D I (centered F k)) (hs : S ⊆ I)
    (hu : ∀ i ∈ S, Universal D I (centered F k) i) (hc : S.card = 5) :
    ∃ T ⊆ S, T.card = 3 ∧ ¬ Marked D I T := by
  have hr : Rate D I S (1/2) := by
    intro r hp ht
    exact rate_two (by have := hv r hp;have := card_le_card ht;omega)
  obtain ⟨W,hw,hclear,hm⟩ := hr.select h hn hf hs hu (a := bit S)
    (fun i _ ↦ by simp [bit];split <;> norm_num) (fun i hi ↦ by simp [bit,hi])
  have hc' : 3 ≤ W.card := by
    simp [bit,inter_eq_right.mpr hs,inter_eq_left.mpr hw,hc] at hm
    exact_mod_cast (show (3:ℝ) ≤ W.card by
      by_contra! ha
      have : W.card < 3 := by exact_mod_cast ha
      have : (W.card:ℝ) ≤ 2 := by exact_mod_cast (show W.card ≤ 2 by omega)
      linarith)
  obtain ⟨T,ht,hc''⟩ := Finset.exists_subset_card_eq hc'
  exact ⟨T,ht.trans hw,hc'',hclear T ht⟩


theorem rate_three (hs : S.card = 4) (ht : T ⊆ S) (hc : T.card = 3) (hn : ¬ Marked D I T) :
    Rate D I S (2/3) := by
  intro r hp hu
  by_cases he : S ⊆ footprint D I r
  · refine ⟨T,ht.trans he,hc.le,hn,?_⟩
    rw [Subset.antisymm hu he,hc,hs]
    norm_num
  have hh := card_lt_card (show footprint D I r ⊂ S from ⟨hu,he⟩)
  let U := footprint D I r
  obtain ⟨W,hw,hc'⟩ := Finset.exists_subset_card_eq (s := U) (min_le_left U.card 2)
  have hm : 2 * U.card ≤ 3 * W.card := by unfold U at *;omega
  refine ⟨W,hw,by omega,fun h ↦ ?_,?_⟩
  · have := h.1; omega
  have : 2 * (U.card:ℝ) ≤ 3 * (W.card:ℝ) := by exact_mod_cast hm
  change (2/3:ℝ) * U.card ≤ W.card
  linarith

theorem free_four (h : LocalData D F γ I) (hn : NoTwo D I)
    (hf : Free D I (centered F k)) (hs : S ⊆ I)
    (hu : ∀ i ∈ S, Universal D I (centered F k) i) (hc : S.card = 4)
    (ht : T ⊆ S) (h3 : T.card = 3)
    (hm : ∀ U ⊆ S, U.card = 3 → U ≠ T → Marked D I U) : Marked D I T := by
  by_contra hno
  obtain ⟨i,hi,hne⟩ := not_subset.mp (show ¬ S ⊆ T from fun h ↦ by have := card_le_card h;omega)
  let w := bit S + bit {i}
  have he (W : Finset ι) :
      ∑ j ∈ W, w j = ((W ∩ S).card:ℝ) + (if i ∈ W then 1 else 0) := by
    simp [w,bit,sum_add_distrib]
  obtain ⟨W,hw,hclear,hv⟩ := (rate_three hc ht h3 hno).select h hn hf hs hu (a := w)
    (fun j _ ↦ by simp [w,bit];split_ifs <;> norm_num)
    (fun j hj ↦ by
                    have : j ≠ i := by rintro rfl; contradiction
                    simp [w,bit,hj,this])
  rw [he,he,inter_eq_right.mpr hs,inter_eq_left.mpr hw,ite_eq_left (hs hi),hc] at hv
  have hle : W.card ≤ 4 := (card_le_card hw).trans_eq hc
  have hge : 3 ≤ W.card := by
    by_contra! hh
    have : (W.card:ℝ) ≤ 2 := by exact_mod_cast (show W.card ≤ 2 by omega)
    split at hv <;> linarith
  have hi' : i ∈ W := by
    by_contra hn
    rw [ite_eq_right hn] at hv
    have hl : W.card < S.card := card_lt_card ⟨hw,fun h ↦ hn (h hi)⟩
    have : (W.card:ℝ) ≤ 3 := by exact_mod_cast (show W.card ≤ 3 by omega)
    linarith
  obtain ⟨V,hv',hc'⟩ := Finset.exists_subset_card_eq (s := W.erase i)
    (show 2 ≤ (W.erase i).card by rw [card_erase_of_mem hi'];omega)
  have hsub := insert_subset hi' (hv'.trans (erase_subset i W))
  apply hclear (insert i V) hsub
  apply hm _ (hsub.trans hw)
  · rw [card_insert_of_notMem (fun h ↦ notMem_erase i W (hv' h)),hc']
  intro he
  exact hne (he ▸ mem_insert_self i V)


/-- Claim 6.B, with arbitrary subsets of the universally hit sites. -/
theorem five (h : LocalData D F γ I) (hex : Excludes D F γ) (hs : S ⊆ I)
    (hu : ∀ i ∈ S, Universal D I (centered F k) i) :
    (∀ T ⊆ S, T.card = 5 → ∃ U ⊆ T, U.card = 3 ∧ ¬ Marked D I U) ∧
    (∀ T ⊆ S, T.card = 4 → ∀ U ⊆ T, U.card = 3 →
      (∀ V ⊆ T, V.card = 3 → V ≠ U → Marked D I V) → Marked D I U) := by
  by_cases hi : I.Nonempty
  · obtain ⟨s,D',F',γ',h',hn,hv,hf,hu',he⟩ :=
      free_system h (no_two h hex) (avoid_five h hex) hi hs hu
    constructor
    · intro T ht hc
      obtain ⟨U,hU,h3,hno⟩ := free_five h' hn hv hf (ht.trans hs) (fun i hi ↦ hu' i (ht hi)) hc
      exact ⟨U,hU,h3,mt (he U (hU.trans ht)).mp hno⟩
    intro T ht hc U hU h3 hm
    exact (he U (hU.trans ht)).mpr (free_four h' hn hf (ht.trans hs)
      (fun i hi ↦ hu' i (ht hi)) hc hU h3
      (fun V hV hV3 hne ↦ (he V (hV.trans ht)).mp (hm V hV hV3 hne)))
  constructor <;> intro T ht hc <;>
    exact (hi ((card_pos.mp (show 0 < T.card by omega)).mono (ht.trans hs))).elim

end GroupOptimization.TrimodularIP.Obstruction
