import TrimodularIP.Representatives.Coloring

/-! # Descended color forms and their circuit bounds, Lemma 4.3(b) -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Representatives

open Matrix Finset Function Circuits Sites
open scoped Classical

variable {ι : Type} [Fintype ι] {V : Submodule ℝ (ι → ℝ)}
  {I : Finset ι} {p : ℕ} {r q : ι → ℤ}
  {c : ι → Fin p} {a : Fin p} {h k : ι → ℤ}

def colorRow (I : Finset ι) (r : ι → ℤ) (c : ι → Fin p) (a : Fin p) :=
  gain I r - (p : ℤ) • indicatorRow (part I c a)

theorem color_eval (I : Finset ι) (r : ι → ℤ) (c : ι → Fin p) (a : Fin p) (q : ι → ℤ) :
    colorRow I r c a ⬝ᵥ q = gain I r ⬝ᵥ q - (p : ℤ) * ∑ i ∈ part I c a, q i := by
  rw [colorRow, sub_dotProduct, smul_dotProduct, smul_eq_mul, indicator_dot]

/-- Real and integral equality on every fiber. -/
structure Realizes (V : Submodule ℝ (ι → ℝ)) (I : Finset ι) (h k : ι → ℤ) : Prop where
  exterior : ∀ i ∈ I, k i = 0
  eq : ∀ x ∈ V, realVec k ⬝ᵥ x = realVec h ⬝ᵥ x

theorem Realizes.eval (e : Realizes V I h k) (hq : realVec q ∈ V) :
    k ⬝ᵥ hide (I : Set ι) q = h ⬝ᵥ q := by
  rw [dot_hide (k := k) (S := (I : Set ι)) e.exterior q]
  apply Int.cast_injective (α := ℝ)
  rw [← realVec_dot, ← realVec_dot, e.eq _ hq]

omit [Fintype ι] in
theorem sum_parts (I : Finset ι) (c : ι → Fin p) (q : ι → ℤ) :
    ∑ a, ∑ i ∈ part I c a, q i = ∑ i ∈ I, q i := by
  simp only [part, sum_filter]
  rw [sum_comm]
  simp

theorem sum_color (I : Finset ι) (r : ι → ℤ) (c : ι → Fin p) (q : ι → ℤ) :
    ∑ a, colorRow I r c a ⬝ᵥ q = (p : ℤ) * (r ⬝ᵥ q) := by
  simp only [color_eval, sum_sub_distrib, ← mul_sum, sum_parts, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, gain, add_dotProduct, indicator_dot]
  ring

theorem Valid.hit (hc : Valid V I c) (hq : Circuit (inside V I) q) (hn : 0 ≤ q)
    {i : ι} (hi : i ∈ part I c a) (hqi : q i = 1) :
    ∀ j ∈ part I c a, j ≠ i → q j = 0 := by
  intro j hj hji
  have hz := sum_erase_add (part I c a) q hi
  rw [hc q hq hn a, hqi] at hz
  exact (sum_eq_zero_iff_of_nonneg (fun k _ ↦ hn k)).mp
    (show ∑ k ∈ (part I c a).erase i, q k = 0 by omega) _ (mem_erase.mpr ⟨hji, hj⟩)

theorem Valid.unique (hc : Valid V I c) (hq : Circuit (inside V I) q) (hn : 0 ≤ q)
    (a : Fin p) :
    ∃ i ∈ part I c a, q i = 1 ∧ ∀ j ∈ part I c a, j ≠ i → q j = 0 := by
  obtain ⟨i, hi, hne⟩ := exists_ne_zero_of_sum_ne_zero ((hc q hq hn a).trans_ne one_ne_zero)
  have hl : q i ≤ ∑ j ∈ part I c a, q j := single_le_sum (fun j _ ↦ hn j) hi
  rw [hc q hq hn a] at hl
  have hu : q i = 1 := by have : 0 ≤ q i := hn i; omega
  exact ⟨i, hi, hu, hc.hit hq hn hi hu⟩

namespace ColoringSetup

variable (s : ColoringSetup V I p r)
include s

theorem vanish (hh : ∀ q, Circuit (inside V I) q → 0 ≤ q → h ⬝ᵥ q = 0)
    (x : ι → ℝ) (hx : x ∈ inside V I) : realVec h ⬝ᵥ x = 0 := by
  obtain ⟨u, hu, hn, hs⟩ := s.positive
  obtain ⟨l, hl⟩ := decomposition (unit_inside s.unit I).stable hx
  change x ∈ LinearMap.ker (row (realVec h))
  rw [← hl.sum, total]
  apply list_sum_mem
  intro v hv
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hv
  have ⟨hm, hsub⟩ := mem_inside.mp (hl.terms _ ht).2.1.elementary.mem
  have he : (↑(0 : ℕ) : ℤ) ∣ h ⬝ᵥ t.dir := by
    apply fromSupportedPositive s.unit hu hn hm (G := Representatives.neutral 0 h)
    · simpa [hs] using hsub
    intro q hq hp hsub'
    rw [hs] at hsub'
    change (↑(0 : ℕ) : ℤ) ∣ h ⬝ᵥ q
    rw [hh q (circuit_restrict hq hsub') hp]
    exact dvd_zero _
  apply Submodule.smul_mem
  change realVec h ⬝ᵥ realVec t.dir = 0
  simpa [realVec_dot] using he

theorem descend (hh : ∀ q, Circuit (inside V I) q → 0 ≤ q → h ⬝ᵥ q = 0) :
    ∃ k, Realizes V I h k := by
  obtain ⟨k, hk, he⟩ := visibleRow s.unit (s.vanish hh)
  exact ⟨k, hk, he⟩

theorem color_descent (hc : Valid V I c) (a : Fin p) :
    ∃ k, Realizes V I (colorRow I r c a) k := by
  apply s.descend
  intro q hq hn
  rw [color_eval, s.internal hq.elementary.mem, s.size hq hn, hc _ hq hn, mul_one, sub_self]

/-- Independent positions in a single color can be cleared simultaneously. -/
theorem clear_color (hc : Valid V I c) (a : Fin p) (x : ι → ℝ) (hx : x ∈ V) :
    ∃ y ∈ V, hide (I : Set ι) y = hide (I : Set ι) x ∧ ∀ i ∈ part I c a, y i = 0 := by
  have clear (J : Finset ι) (hj : J ⊆ part I c a) :
      ∃ y ∈ V, hide (I : Set ι) y = hide (I : Set ι) x ∧ ∀ i ∈ J, y i = 0 := by
    induction J using Finset.induction_on with
    | empty => exact ⟨x, hx, rfl, by simp⟩
    | @insert i J hi ih =>
      obtain ⟨y, hy, he, hz⟩ := ih (subset_insert i J |>.trans hj)
      have hi' := hj (mem_insert_self i J)
      obtain ⟨v, hv, hn, hv'⟩ := s.through (mem_filter.mp hi').1
      obtain ⟨hm, hs⟩ := mem_inside.mp hv.elementary.mem
      refine ⟨y - y i • realVec v, V.sub_mem hy (V.smul_mem _ hm), ?_, ?_⟩
      · rw [hide_sub, hide_smul, hide_eq_zero.mpr hs, smul_zero, sub_zero, he]
      intro j hj'
      rcases mem_insert.mp hj' with rfl | hj'
      · simp [hv']
      · have hne : j ≠ i := by rintro rfl; contradiction
        simp [hz j hj', hc.hit hv hn hi' hv' j (hj (mem_insert_of_mem hj')) hne]
  exact clear _ (by rfl)

theorem color_bound (hc : Valid V I c) (e : Realizes V I (colorRow I r c a) k)
    (hq : Circuit (project V I) q) : |k ⬝ᵥ q| ≤ 3 := by
  obtain ⟨x, hx, he⟩ := mem_project.mp hq.elementary.mem
  obtain ⟨y, hy, hy', hz⟩ := s.clear_color hc a x hx
  obtain ⟨v, hv, rfl, hconf⟩ := conformalLift s.unit hq hy (hy'.trans he)
  have hz' : ∑ i ∈ part I c a, v i = 0 :=
    sum_eq_zero fun i hi ↦ by simpa using (hconf i).1 (hz i hi)
  rw [e.eval hv.elementary.mem, color_eval, hz', mul_zero, sub_zero]
  exact s.bound _ hv

end ColoringSetup

/-- All color forms represented by exterior integral rows. -/
def ColorForms (V : Submodule ℝ (ι → ℝ)) (I : Finset ι) (r : ι → ℤ) (c : ι → Fin p)
    (G : Fin p → ι → ℤ) : Prop := ∀ a, Realizes V I (colorRow I r c a) (G a)

namespace ColorForms

variable {G : Fin p → ι → ℤ} (e : ColorForms V I r c G)
include e

theorem congr (a : Fin p) : Descends V I p (gain I r) (G a) := by
  intro v hv
  rw [(e a).eval hv, color_eval, Int.modEq_iff_dvd, sub_sub_cancel]
  exact dvd_mul_right _ _

theorem total (s : ColoringSetup V I p r) (hq : realVec q ∈ project V I) :
    ∑ a, G a ⬝ᵥ q = (p : ℤ) * (r ⬝ᵥ q) := by
  obtain ⟨v, hv, rfl⟩ := latticeLift s.unit hq
  rw [dot_hide (k := r) (S := (I : Set ι)) s.exterior v, ← sum_color I r c v]
  exact sum_congr rfl fun a _ ↦ (e a).eval hv

theorem exterior_bound (s : ColoringSetup V I p r) (hc : Valid V I c)
    (hq : Circuit (project V I) q) : |r ⬝ᵥ q| ≤ 3 := by
  have hp : (0 : ℤ) < p := by exact_mod_cast s.pos
  apply le_of_mul_le_mul_left _ hp
  rw [← abs_of_pos hp, ← abs_mul, ← e.total s hq.elementary.mem]
  calc
    _ ≤ ∑ a, |G a ⬝ᵥ q| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _a : Fin p, (3 : ℤ) := sum_le_sum fun a _ ↦ s.color_bound hc (e a) hq
    _ = _ := by simp [abs_of_pos hp]

end ColorForms

/-- Lemma 4.3(b), including descent on all lifts and bounds for every base circuit. -/
theorem colorForms (s : ColoringSetup V I p r) (hc : Valid V I c) :
    ∃ G, ColorForms V I r c G ∧
      (∀ a, Descends V I p (gain I r) (G a)) ∧
      (∀ q, realVec q ∈ project V I → ∑ a, G a ⬝ᵥ q = (p : ℤ) * (r ⬝ᵥ q)) ∧
      ∀ q, Circuit (project V I) q → (∀ a, |G a ⬝ᵥ q| ≤ 3) ∧ |r ⬝ᵥ q| ≤ 3 := by
  choose G he using s.color_descent hc
  have e : ColorForms V I r c G := he
  exact ⟨G, e, e.congr, fun _ hq ↦ e.total s hq,
    fun _ hq ↦ ⟨fun a ↦ s.color_bound hc (e a) hq, e.exterior_bound s hc hq⟩⟩

end GroupOptimization.TrimodularIP.Representatives
