import TrimodularIP.Negative.Rep

/-!
# Rainbow colors on a pure face

For each of the three colors we bound the total P count on *every*
nonnegative vector, with a charge for leaving the pure face or paying
the price. The three resulting subclasses may overlap.
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.Negative

open Circuits Matrix Sites Representatives Marked Finset Function
open scoped Classical

variable {ι κ τ : Type} [Fintype ι] {V : Submodule ℝ (ι → ℝ)}
  {a b q : ι → ℤ} {x : ι → ℝ} {c : (ι → ℝ) →ₗ[ℝ] ℝ}
variable {P Q h : ι → ℤ} {B C : ℝ}

def factor : ℝ := 3 * 10^7

theorem factor_pos : 0 < factor := by unfold factor; positivity

theorem zero_support (hQ : 0 ≤ Q) (hn : 0 ≤ q) (he : Q ⬝ᵥ q = 0) :
    support q ⊆ (support Q)ᶜ := by
  intro i hi hQ'
  have e : pay Q (realVec q) = 0 := by rw [pay_cast,he,Int.cast_zero]
  have h := (dot_zero hQ (cast_nn hn) e i).resolve_left hQ'
  exact hi (by simpa using h)

theorem zero_dot (hs : support q ⊆ (support Q)ᶜ) : Q ⬝ᵥ q = 0 := by
  apply sum_eq_zero
  intro i _
  by_cases hi : q i = 0
  · simp [hi]
  have h : Q i = 0 := not_ne_iff.mp (hs hi)
  simp [h]

/-- The three color counts sum to the original P count, and on each
cheap positive three-mark circuit of the Q=0 face all are positive. -/
theorem rainbow_rows (hsw : ColoringSwitchMarks) (hv : UnitSpace V)
    (hb : ∀ q, Circuit V q → |h ⬝ᵥ q| ≤ 3) (hr : Rep V h P Q)
    (hc : Price V c)
    (hprice : ∀ q : Dir V, live h q ∧ Q ⬝ᵥ q.vec = 0 → 1 ≤ c (realVec q.vec)) :
    ∃ U : Fin 3 → ι → ℤ, (∀ j, 0 ≤ U j) ∧
      (∀ q, ∑ j, U j ⬝ᵥ q = P ⬝ᵥ q) ∧
      ∀ q, Circuit V q → 0 ≤ q → Q ⬝ᵥ q = 0 → P ⬝ᵥ q = 3 →
        c (realVec q) < delta → ∀ j, 1 ≤ U j ⬝ᵥ q := by
  let S := (support Q)ᶜ
  let W := inside V S
  have hw : UnitSpace W := unit_inside hv S
  obtain ⟨κ,inst,X,hX⟩ := copies hr.left
  have hQ (q) (hq : Circuit W q) : Q ⬝ᵥ q = 0 := by
    apply zero_dot
    simpa [S] using (mem_inside.mp hq.elementary.mem).2
  have he (q) (hq : Circuit W q) : |P ⬝ᵥ q| = |h ⬝ᵥ q| := by
    simpa [hQ q hq] using hr.eq_abs (circuit_inside hq).elementary.mem
  have hbound : Marked.Bounded W X := fun q hq ↦ by
    rw [hX,he q hq]
    exact hb q (circuit_inside hq)
  have hpay (q) (hq : Circuit W q) (hn : 0 ≤ q) (hnd : ¬3 ∣ (indices X q).card) :
      1 ≤ c (realVec q) := by
    refine hprice ⟨q,circuit_inside hq,hn⟩ ⟨?_,hQ q hq⟩
    change ¬ (3 : ℤ) ∣ h ⬝ᵥ q
    have h' : ¬ (3 : ℤ) ∣ P ⬝ᵥ q := by
      rw [← hX, sum_eq_card hw hq hn]
      exact_mod_cast hnd
    have e := he q hq
    rw [abs_eq_abs] at e
    omega
  obtain ⟨color,hcol⟩ := rainbowColoring hsw hw hbound (hc.restrict S) (Or.inr rfl) hpay
  let J := fun j ↦ univ.filter fun i ↦ color i = j
  refine ⟨fun j ↦ markRow X (J j),fun j ↦ markRow_nn _ _,?_,?_⟩
  · intro q
    simp only [markRow_dot,J,sum_filter]
    rw [sum_comm,← hX]
    simp
  intro q hq hn hz h3 hcheap j
  have hwq : Circuit W q := circuit_restrict hq (zero_support hr.right hn hz)
  have hcard : (indices X q).card = 3 := by
    exact_mod_cast (sum_eq_card hw hwq hn X).symm.trans ((hX q).trans h3)
  obtain ⟨i,hi,he'⟩ := hcol q hwq hn hcard hcheap j
  have hpos := card_pos.mpr (show (indices X q ∩ J j).Nonempty from
    ⟨i, mem_inter.mpr ⟨hi,mem_filter.mpr ⟨mem_univ _,he'⟩⟩⟩)
  rw [markRow_card hv hq hn]
  omega
/-- The pointwise linear inequality extends from positive circuits to
the cone by conformal decomposition. The deficit of one is obtained on
each ray individually, without subdividing by its precise P count. -/
theorem color_estimate (hsw : ColoringSwitchMarks) (hv : UnitSpace V)
    (hb : ∀ q, Circuit V q → |h ⬝ᵥ q| ≤ 3) (hr : Rep V h P Q)
    (hc : Price V c)
    (hprice : ∀ q : Dir V, live h q ∧ Q ⬝ᵥ q.vec = 0 → 1 ≤ c (realVec q.vec)) :
    ∃ U : Fin 3 → ι → ℤ, (∀ j, 0 ≤ U j) ∧
      (∀ j, ∀ y ∈ V, 0 ≤ y → pay P y ≤ 4 * pay Q y + 3 * pay (U j) y + factor * c y) ∧
      ∀ q : Dir V, live P q → ∃ j, 3 * (U j ⬝ᵥ q.vec) + 1 ≤ P ⬝ᵥ q.vec := by
  obtain ⟨U,hU,hs,hcol⟩ := rainbow_rows hsw hv hb hr hc hprice
  refine ⟨U,hU,?_,?_⟩
  · intro j
    let f := (4:ℝ) • pay Q + (3:ℝ) • pay (U j) + factor • c - pay P
    have e (y) : f y = 4 * pay Q y + 3 * pay (U j) y + factor * c y - pay P y := rfl
    suffices hf : Price V f by
      intro y hy hp
      exact sub_nonneg.mp (hf y hy hp)
    apply price_of_circuits hv
    intro q hq hn
    rw [e,pay_cast,pay_cast,pay_cast]
    have h3 : |P ⬝ᵥ q - Q ⬝ᵥ q| ≤ 3 := (hr.eq_abs hq.elementary.mem).trans_le (hb _ hq)
    have hu3 := (abs_le.mp h3).2
    have hP : 0 ≤ P ⬝ᵥ q := dotProduct_nonneg_of_nonneg hr.left hn
    have hQ : 0 ≤ Q ⬝ᵥ q := dotProduct_nonneg_of_nonneg hr.right hn
    have hu : (0:ℝ) ≤ ↑(U j ⬝ᵥ q) := by
      exact_mod_cast dotProduct_nonneg_of_nonneg (hU j) hn
    have hcp := mul_nonneg factor_pos.le (hc _ hq.elementary.mem (cast_nn hn))
    by_cases hle : P ⬝ᵥ q ≤ 4 * (Q ⬝ᵥ q)
    · have : (↑(P ⬝ᵥ q):ℝ) ≤ 4 * ↑(Q ⬝ᵥ q) := by exact_mod_cast hle
      linarith
    have hz : Q ⬝ᵥ q = 0 := by omega
    have h3' : (↑(P ⬝ᵥ q):ℝ) ≤ 3 := by exact_mod_cast (show P ⬝ᵥ q ≤ 3 by omega)
    rw [hz,Int.cast_zero]
    by_cases hcheap : c (realVec q) < delta
    · have ht : P ⬝ᵥ q = 3 := by
        by_contra hne
        have he := hr.eq_abs hq.elementary.mem
        rw [abs_eq_abs] at he
        have hc' : 1 ≤ c (realVec q) := hprice ⟨q,hq,hn⟩ ⟨show ¬ (3:ℤ) ∣ h ⬝ᵥ q by omega, hz⟩
        unfold delta at hcheap
        linarith
      have hu' : (1:ℝ) ≤ ↑(U j ⬝ᵥ q) := by exact_mod_cast hcol q hq hn hz ht hcheap j
      linarith
    unfold factor
    unfold delta at hcheap
    linarith
  intro q hl
  have he := hs q.vec
  simp [Fin.sum_univ_succ] at he
  unfold live at hl
  by_contra! h
  have h₀ := h 0
  have h₁ := h 1
  have h₂ := h 2
  omega

end GroupOptimization.TrimodularIP.Negative
