import TrimodularIP.Rounding.MultiplierFace
import TrimodularIP.Representatives.Marks

/-!
# Rainbow coloring of marked coordinates (lem:rainbow)

Restrict to the support obtained by price reduction and apply the
marked-coordinate consequence of Proposition 4.7(a). All omitted marks
receive a default color and never occur on a cheap circuit.
-/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP

open Circuits Sites Representatives Marked Finset Function
open scoped Classical

namespace Marked

variable {ι κ : Type} [Fintype ι] [Fintype κ] {V : Submodule ℝ (ι → ℝ)}
  {X : κ → ι} {p : ℕ} {c : (ι → ℝ) →ₗ[ℝ] ℝ}

omit [Fintype ι] in
private theorem sum_kept {J : Set κ} {f : κ → ℤ} (hf : ∀ i, f i ≠ 0 → i ∈ J) :
    ∑ i : J, f i = ∑ i, f i := by
  rw [← sum_image (f := f) (g := (Subtype.val : J → κ))
    (Set.injOn_of_injective Subtype.val_injective)]
  refine sum_subset (subset_univ _) fun i _ hi ↦ ?_
  by_contra hne
  exact hi (mem_image.mpr ⟨⟨i, hf i hne⟩, mem_univ _, rfl⟩)

/-- The kernel of the mark character. -/
def charZero (X : κ → ι) (p : ℕ) : AddSubgroup (ι → ℤ) where
  carrier := {q | (p : ℤ) ∣ ∑ i, q (X i)}
  zero_mem' := by simp
  add_mem' := by
    intro q r hq hr
    change (p : ℤ) ∣ ∑ i, (q + r) (X i)
    simp only [Pi.add_apply, sum_add_distrib]
    exact dvd_add hq hr
  neg_mem' := by
    intro q hq
    change (p : ℤ) ∣ ∑ i, (-q) (X i)
    simp only [Pi.neg_apply, sum_neg_distrib]
    exact dvd_neg.mpr hq

theorem switch_on_face (hswitch : ColoringSwitchMarks) (hv : UnitSpace V)
    (h : Marked.Bounded V X) (hp : p = 2 ∨ p = 3)
    (hc : Price V c) {u : ι → ℝ} (hu : u ∈ V) (hup : 0 ≤ u) (hcu : c u = 0)
    (hpay : ∀ q, Circuit V q → 0 ≤ q → ¬ (p : ℤ) ∣ ∑ k, q (X k) →
      (1 : ℝ) / 2 ≤ c (realVec q)) :
    ∃ color : κ → Fin p, ∀ q, Circuit V q → 0 ≤ q →
      (∀ k ∈ indices X q, X k ∈ support u) →
      (indices X q).card = p → c (realVec q) < delta →
      ∀ j, ∃ i ∈ indices X q, color i = j := by
  let J : Set κ := {i | X i ∈ support u}
  let Y : J → ι := fun i ↦ X i
  let W := inside V (allowed X J)
  have hum : u ∈ W := mem_inside.mpr ⟨hu, fun e he k hk ↦
    show X k ∈ support u from hk.symm ▸ he⟩
  obtain ⟨w, hw, hwp, hcov⟩ := cover_positive W
  let U := inside W (support w)
  have hu' : u ∈ U := mem_inside.mpr ⟨hum, hcov u hum hup⟩
  have hw' : w ∈ U := mem_inside.mpr ⟨hw, Set.Subset.rfl⟩
  have hUV : U ≤ V := fun _ hx ↦ (mem_inside.mp (mem_inside.mp hx).1).1
  have hsum (r : ι → ℤ) (hr : realVec r ∈ U) :
      ∑ k, r (Y k) = ∑ k, r (X k) := by
    apply sum_kept (J := J) (f := fun i ↦ r (X i))
    intro i hi
    exact (mem_inside.mp (mem_inside.mp hr).1).2 (show realVec r (X i) ≠ 0 by simpa using hi)
      i rfl
  have huV : UnitSpace U := unit_inside (unit_inside hv _) _
  have hlift (r) (hr : Circuit U r) : Circuit V r := circuit_inside (circuit_inside hr)
  have hp' (r) (hr : Circuit U r) (hn : 0 ≤ r) :
      ¬ (p : ℤ) ∣ ∑ k, r (Y k) → (1 : ℝ) / 2 ≤ c (realVec r) := by
    rw [hsum _ hr.elementary.mem]
    exact hpay r (hlift r hr) hn
  have hc' : Price U c := fun x hx ↦ hc x (hUV hx)
  have hzero := hc'.vanish_on_inside hu' hup hcu
  have hchar (r : ι → ℤ) (hr : realVec r ∈ inside U (support u)) :
      (p : ℤ) ∣ ∑ k, r (Y k) := by
    obtain ⟨hr, hs⟩ := mem_inside.mp hr
    apply fromSupportedPositive huV hu' hup hr (by simpa using hs) (G := charZero Y p)
    intro q hq hn hsub
    change (p : ℤ) ∣ ∑ k, q (Y k)
    by_contra he
    have hh := hp' q hq hn he
    rw [hzero _ (mem_inside.mpr ⟨hq.elementary.mem, by simpa using hsub⟩)] at hh
    norm_num at hh

  have hpos (i) (hi : ∃ y ∈ U, y i ≠ 0) : 0 < w i := by
    obtain ⟨y, hy, hi⟩ := hi
    exact lt_of_le_of_ne (hwp i) (Ne.symm ((mem_inside.mp hy).2 hi))
  have hb (r) (hr : Circuit U r) : |∑ k, r (Y k)| ≤ 3 := by
    rw [hsum _ hr.elementary.mem]
    exact h r (hlift r hr)
  obtain ⟨color, hcolor⟩ := hswitch huV hp hb ⟨w, hw', hwp, hpos⟩
    (D := support u) (fun k ↦ k.property) ⟨u, hu', hup, rfl⟩ hchar hc' hzero hp'
    (show 0 < delta by unfold delta; positivity) (by norm_num [delta])
  have hp0 : 0 < p := by omega
  let χ : κ → Fin p := fun k ↦ if hk : k ∈ J then color ⟨k, hk⟩ else ⟨0, hp0⟩
  refine ⟨χ, fun q hq hq0 hqS hqp hqδ j ↦ ?_⟩
  have hwq : Circuit W q := circuit_allowed.mpr ⟨hq, fun i hi ↦ hqS i hi⟩
  have huq : realVec q ∈ U :=
    mem_inside.mpr ⟨hwq.elementary.mem, hcov _ hwq.elementary.mem (fun i ↦ by simpa using hq0 i)⟩
  have eq := hcolor q huq hq0 hqδ j
  rw [hsum _ huq, sum_eq_card hv hq hq0 X, hqp] at eq
  by_contra hn
  have hz (k : J) : (if color k = j then q (Y k) else 0) = 0 := by
    split
    · next hkj =>
      by_contra hk
      exact hn ⟨k, mem_indices.mpr hk, by simpa [χ, k.property] using hkj⟩
    · rfl
  rw [sum_eq_zero (fun i _ ↦ hz i), mul_zero] at eq
  omega

end Marked

/-- **Rainbow coloring of marked coordinates** (lem:rainbow), relative
to the marked-coordinate consequence of Proposition 4.7(a). -/
theorem rainbowColoring (hswitch : ColoringSwitchMarks) : RainbowLemma := by
  intro ι κ _ _ V X c p hv h hc hp hpay
  obtain ⟨a, u, ha, hd, hu, hup, hdu, _, hout⟩ := multiplier_face hv hc X
  let d := adjusted X c a
  have hcost := adjusted_bounds ha X c
  have hpay' (q) (hq : Circuit V q) (hn : 0 ≤ q) (hnd : ¬ (p : ℤ) ∣ ∑ k, q (X k)) :
      (1 : ℝ)/2 ≤ d (realVec q) := by
    rw [sum_eq_card hv hq hn] at hnd
    have h1 := hpay q hq hn (by exact_mod_cast hnd)
    have hle : ∑ k, realVec q (X k) ≤ (3 : ℝ) := by
      simp only [realVec_apply]
      exact_mod_cast (abs_le.mp (h q hq)).2
    have h2 := (hcost (realVec q) (fun i ↦ by simpa using hn i)).1
    have hgap : 1 - 3 / 10^6 ≤ d (realVec q) := by
      unfold d
      linarith
    exact le_trans (by norm_num) hgap
  obtain ⟨color, hcolor⟩ := switch_on_face hswitch hv h hp hd hu hup hdu hpay'
  refine ⟨color, fun q hq hn hqp hcheap ↦ hcolor q hq hn ?_ hqp ?_⟩
  · intro i hi
    by_contra hx
    exact (lt_of_le_of_lt (unused_price hv ha hd (hout i hx) hq hn (mem_indices.mp hi))
      hcheap).not_ge (by norm_num [delta])
  · exact (hcost (realVec q) (fun i ↦ by simpa using hn i)).2.trans_lt hcheap

end GroupOptimization.TrimodularIP
