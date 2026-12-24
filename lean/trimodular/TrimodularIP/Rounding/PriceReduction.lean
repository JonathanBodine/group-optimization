import TrimodularIP.Rounding.Marks
import TrimodularIP.Representatives.Lattice

/-!
# Constructing the zero-price face (lem:rainbow)

Process marked coordinates on cheap positive circuits one at a time.
At each such coordinate, lower its price by the least current circuit
price among positive circuits using it. Binarity makes this the largest
admissible decrease and gives a new zero-price witness. All old witnesses
remain free. The accumulated change is at most δ times the mark sum.
-/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Marked

open Circuits Sites Representatives Finset Function Matrix
open scoped Classical

variable {ι κ : Type} [Fintype ι] {V : Submodule ℝ (ι → ℝ)}
  {c d : (ι → ℝ) →ₗ[ℝ] ℝ} {i : ι}

/-- Testing nonnegativity on positive circuits suffices. -/
theorem price_of_circuits (hv : UnitSpace V)
    (hc : ∀ q, Circuit V q → 0 ≤ q → 0 ≤ c (realVec q)) : Price V c := by
  intro x hx hp
  obtain ⟨l, hl⟩ := decomposition hv.stable hx
  have aux (u : List (Term ι)) (hs : ∀ t ∈ u, t ∈ l) : 0 ≤ c (total u) := by
    induction u with
    | nil => simp
    | cons t u ih =>
      obtain ⟨hw, hq, hconf⟩ := hl.terms t (hs t List.mem_cons_self)
      rw [total_cons, map_add, Term.value, map_smul, smul_eq_mul]
      exact add_nonneg (mul_nonneg hw.le (hc _ hq (nonneg_of_conforms hp hconf)))
        (ih fun a ha ↦ hs _ (List.mem_cons_of_mem _ ha))
  rw [← hl.sum]
  exact aux l fun _ ht ↦ ht

/-- Each positive circuit is determined by its support. -/
theorem finite_through (hv : UnitSpace V) (i : ι) :
    {q | Circuit V q ∧ 0 ≤ q ∧ q i ≠ 0}.Finite := by
  refine Set.Finite.of_finite_image (f := support) (Set.toFinite _) ?_
  intro q hq r hr he
  ext j
  have hh : q j ≠ 0 ↔ r j ≠ 0 := Set.ext_iff.mp he j
  rcases binary hv hq.1 hq.2.1 j with h | h <;>
    rcases binary hv hr.1 hr.2.1 j with g | g <;> omega

/-- A coordinate is relevant if some circuit using it costs less than δ. -/
def CheapAt (V : Submodule ℝ (ι → ℝ)) (c : (ι → ℝ) →ₗ[ℝ] ℝ) (i : ι) : Prop :=
  ∃ q, Circuit V q ∧ 0 ≤ q ∧ q i ≠ 0 ∧ c (realVec q) < delta

theorem reduce_one (hv : UnitSpace V) (hc : Price V c) (hi : CheapAt V c i) :
    ∃ (d : (ι → ℝ) →ₗ[ℝ] ℝ) (u : ι → ℝ), Price V d ∧ u ∈ V ∧ 0 ≤ u ∧ d u = 0 ∧
      0 < u i ∧ ∀ x, 0 ≤ x → c x - delta * x i ≤ d x ∧ d x ≤ c x := by
  obtain ⟨q, hq, hp, hqi, hδ⟩ := hi
  obtain ⟨r, ⟨hr, hrp, hri⟩, hmin⟩ := Set.exists_min_image _ (fun r ↦ c (realVec r))
    (finite_through hv i) ⟨q, hq, hp, hqi⟩
  have hri' := (binary hv hr hrp i).resolve_left hri
  let a := c (realVec r)
  have hu : 0 ≤ realVec r := fun j ↦ by simpa using hrp j
  have ha : 0 ≤ a := hc _ hr.elementary.mem hu
  have ha' : a ≤ delta := (hmin q ⟨hq, hp, hqi⟩).trans hδ.le
  let d := c - a • (LinearMap.proj i : (ι → ℝ) →ₗ[ℝ] ℝ)
  have he (x : ι → ℝ) : d x = c x - a * x i := rfl
  refine ⟨d, realVec r, price_of_circuits hv ?_, hr.elementary.mem, hu, ?_, ?_, ?_⟩
  · intro s hs hsp
    rw [he, realVec_apply]
    by_cases hz : s i = 0
    · simpa [hz] using hc _ hs.elementary.mem (fun j ↦ by simpa using hsp j)
    · rw [(binary hv hs hsp i).resolve_left hz, Int.cast_one, mul_one]
      exact sub_nonneg.mpr (hmin s ⟨hs, hsp, hz⟩)
  · rw [he, realVec_apply, hri', Int.cast_one, mul_one]
    exact sub_self _
  · simp [hri']
  · intro x hx
    rw [he]
    exact ⟨sub_le_sub_left (mul_le_mul_of_nonneg_right ha' (hx i)) _,
      sub_le_self _ (mul_nonneg ha (hx i))⟩

/-- Process each mark in a finite set at most once. A single vector
witnesses all the zero-price incidences created so far. -/
theorem reduce_marks (hv : UnitSpace V) (hc : Price V c) (X : κ → ι) (S : Finset κ) :
    ∃ (d : (ι → ℝ) →ₗ[ℝ] ℝ) (u : ι → ℝ), Price V d ∧ u ∈ V ∧ 0 ≤ u ∧ d u = 0 ∧
      (∀ k ∈ S, CheapAt V c (X k) → 0 < u (X k)) ∧
      ∀ x, 0 ≤ x → c x - delta * (∑ k ∈ S, x (X k)) ≤ d x ∧ d x ≤ c x := by
  induction S using Finset.induction_on with
  | empty => exact ⟨c, 0, hc, V.zero_mem, le_rfl, map_zero _, by simp, by simp⟩
  | @insert k S hk ih =>
    obtain ⟨d, u, hd, hu, hup, hdu, hS, hb⟩ := ih
    by_cases h : CheapAt V c (X k)
    · have h' : CheapAt V d (X k) := by
        obtain ⟨q, hq, hp, hqk, hδ⟩ := h
        exact ⟨q, hq, hp, hqk, (hb _ (fun j ↦ by simpa using hp j)).2.trans_lt hδ⟩
      obtain ⟨d', v, hd', hv', hvp, hdv, hkv, hb'⟩ := reduce_one hv hd h'
      have hdu' : d' u = 0 := le_antisymm ((hb' u hup).2.trans_eq hdu) (hd' u hu hup)
      refine ⟨d', u + v, hd', V.add_mem hu hv', add_nonneg hup hvp, ?_, ?_, ?_⟩
      · rw [map_add, hdu', hdv, add_zero]
      · intro j hj hjcheap
        rw [Pi.add_apply]
        rcases mem_insert.mp hj with rfl | hjs
        · exact add_pos_of_nonneg_of_pos (hup _) hkv
        · exact add_pos_of_pos_of_nonneg (hS j hjs hjcheap) (hvp _)
      · intro x hx
        rw [sum_insert hk]
        obtain ⟨h1, h2⟩ := hb x hx
        obtain ⟨h3, h4⟩ := hb' x hx
        exact ⟨by linarith, h4.trans h2⟩
    · refine ⟨d, u, hd, hu, hup, hdu, ?_, ?_⟩
      · intro j hj hcheap
        rcases mem_insert.mp hj with rfl | hjs
        · exact (h hcheap).elim
        · exact hS _ hjs hcheap
      · intro x hx
        rw [sum_insert hk]
        obtain ⟨h1, h2⟩ := hb x hx
        have hpos : 0 ≤ delta * x (X k) := mul_nonneg (by unfold delta; positivity) (hx _)
        exact ⟨by linarith, h2⟩

/-- A price vanishing at a nonnegative vector annihilates the entire
subspace supported on that vector, including signed directions. -/
theorem Price.vanish_on_inside (hc : Price V c) {u : ι → ℝ}
    (hu : u ∈ V) (hp : 0 ≤ u) (hz : c u = 0) :
    ∀ x ∈ inside V (support u), c x = 0 := by
  obtain ⟨a, ha, he⟩ := nonneg_dual c hc
  intro x hx
  obtain ⟨hx, hs⟩ := mem_inside.mp hx
  rw [← he _ hx]
  rw [← he _ hu, dotProduct] at hz
  refine sum_eq_zero fun i _ ↦ ?_
  by_cases hi : x i = 0
  · rw [hi, mul_zero]
  have hu' : u i ≠ 0 := hs hi
  have hi' := (sum_eq_zero_iff_of_nonneg
    (fun j _ ↦ mul_nonneg (show 0 ≤ a j from ha j) (show 0 ≤ u j from hp j))).mp hz i (mem_univ _)
  rw [(mul_eq_zero.mp hi').resolve_right hu', zero_mul]

end GroupOptimization.TrimodularIP.Marked
