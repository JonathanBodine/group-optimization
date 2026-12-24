import TrimodularIP.Positive.Tangent
import TrimodularIP.Negative.Colors
import TrimodularIP.Rounding.CliqueBound

/-!
# Lemma 10.3, first step. The zero-anchor face

The marked old units designate leaves on a tangent face. Those units
themselves need not be tangent rays.
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.Positive

open Circuits Matrix Sites Representatives Marked Negative Finset Function
open scoped Classical

variable {ι κ τ : Type} [Fintype ι] [Fintype κ] {V : Submodule ℝ (ι → ℝ)}
  {O : Set ι} {ℓ : ι → ℝ} {t : (ι → ℝ) →ₗ[ℝ] ℝ} {X : κ → ι}

omit [Fintype ι] in
theorem LatticeForm.restrict (h : LatticeForm V t) (S : Set ι) :
    LatticeForm (inside V S) t := fun q hq ↦ h q (mem_inside.mp hq).1

omit [Fintype ι] in
theorem LatticeForm.sub {f : (ι → ℝ) →ₗ[ℝ] ℝ}
    (h : LatticeForm V t) (hf : LatticeForm V f) : LatticeForm V (t - f) := by
  intro q hq
  obtain ⟨a,ha⟩ := h _ hq
  obtain ⟨b,hb⟩ := hf _ hq
  exact ⟨a-b, by rw [LinearMap.sub_apply,ha,hb,Int.cast_sub]⟩

/-- A nonnegative integral form cuts out a coordinate face and
vanishes on the entire supporting subspace of that face. -/
theorem zero_face (hv : UnitSpace V) (ht : LatticeForm V t) (hn : Price V t) :
    ∃ S : Set ι, (∀ x ∈ inside V S, t x = 0) ∧
      ∀ x ∈ V, 0 ≤ x → t x = 0 → support x ⊆ S := by
  obtain ⟨a,ha⟩ := row_of_form t
  have hi : IntegralOn V a := fun q hq ↦ by rw [ha]; exact ht _ hq
  obtain ⟨k,_,hk,_⟩ := integralSignedMinimum hv hi (x := 0) le_rfl
  have hke (x) (hx : x ∈ V) : pay k x = t x := (hk x hx).trans (ha x)
  obtain ⟨b,hb,hbe⟩ := pay_nonneg_row hv (a := k)
    (fun x hx hp ↦ by rw [hke x hx]; exact hn _ hx hp)
  have h (x) (hx : x ∈ V) : pay b x = t x := (hbe x hx).trans (hke x hx)
  refine ⟨(support b)ᶜ,?_,?_⟩
  · intro x hx
    obtain ⟨hx,hs⟩ := mem_inside.mp hx
    rw [← h _ hx]
    apply sum_eq_zero
    intro i _
    by_cases hi : x i = 0
    · simp [hi]
    have e : b i = 0 := not_ne_iff.mp (hs hi)
    simp [e]
  intro x hx hp he i hi
  exact fun hn ↦ hi ((dot_zero hb hp ((h x hx).trans he) i).resolve_left hn)

/-- The leaf row, retaining all mark indices. -/
def leaves (X : κ → ι) : ι → ℝ := realVec (markRow X univ)

theorem leaves_eval (X : κ → ι) (x : ι → ℝ) :
    leaves X ⬝ᵥ x = ∑ i, x (X i) := by
  have e : leaves X = ∑ i, (Pi.single (X i) 1 : ι → ℝ) := by
    ext j
    simp [leaves,markRow,Finset.sum_apply,Pi.single_apply]
  simp [e,sum_dotProduct,single_dotProduct]

theorem leaves_count (X : κ → ι) (q : ι → ℤ) :
    leaves X ⬝ᵥ realVec q = ((∑ i, q (X i) : ℤ) : ℝ) := by
  simp [leaves_eval]

omit [Fintype ι] in
theorem leaves_old (ho : ∀ i, X i ∈ O) : Old O (leaves X) := by
  refine ⟨cast_nn (markRow_nn _ _),fun i hi ↦ ?_⟩
  by_contra hn
  have he : ∀ j, i ≠ X j := fun j h ↦ hn (h.symm ▸ ho j)
  exact hi (by simp [leaves,markRow,Finset.sum_apply,he])

theorem leaves_form (V : Submodule ℝ (ι → ℝ)) (X : κ → ι) :
    LatticeForm V (row (leaves X)) := fun q _ ↦ ⟨_,leaves_count X q⟩

/-- Bounds on tangent primitives required in the height-one argument. -/
structure Height (V : Submodule ℝ (ι → ℝ)) (X : κ → ι) (ℓ : ι → ℝ)
    (t : (ι → ℝ) →ₗ[ℝ] ℝ) : Prop where
  integral : LatticeForm V t
  price : Price V t
  anchor : ∀ q, Circuit V q → |t (realVec q)| ≤ 2
  gain : ∀ q, Circuit V q → |leaves X ⬝ᵥ realVec q - t (realVec q)| ≤ 3
  singleton : ∀ q, Circuit V q → 0 ≤ q → t (realVec q) = 0 →
    leaves X ⬝ᵥ realVec q = 1 → 1 < 2 * (ℓ ⬝ᵥ realVec q)

/-- Select leaves so all positive circuits confined to them satisfy
the price inequality, including circuits outside the face t = 0. -/
theorem Height.select [Fintype τ] [Nonempty τ] (h : Height V X ℓ t)
    (hsw : ColoringSwitchMarks) (hv : UnitSpace V) (hl : 0 ≤ ℓ) (f : τ → κ) :
    ∃ (A : Finset τ) (J : Finset κ), A.Nonempty ∧ J = A.image f ∧
      Real.sqrt ((Fintype.card τ : ℝ) * Real.log (2 * Fintype.card τ)) ≤ 48 * A.card ∧
      ∀ x ∈ inside V (allowed X (J : Set κ)), 0 ≤ x →
        (1/5) * (leaves X ⬝ᵥ x) ≤ t x + (2/eta) * (ℓ ⬝ᵥ x) := by
  obtain ⟨S,hzero,hs⟩ := zero_face hv h.integral h.price
  let c := (2:ℝ) • row ℓ
  have hc : Price (inside V S) c := fun x _ hn ↦
    mul_nonneg (by norm_num) (dotProduct_nonneg_of_nonneg hl hn)
  have hb : Marked.Bounded (inside V S) X := by
    intro q hq
    have e := h.gain _ (circuit_inside hq)
    rw [hzero _ hq.elementary.mem,sub_zero,leaves_count] at e
    exact_mod_cast e
  have h1 (q) (hq : Circuit (inside V S) q) (hn : 0 ≤ q) (he : (indices X q).card = 1) :
      1 < c (realVec q) := by
    apply h.singleton q (circuit_inside hq) hn (hzero _ hq.elementary.mem)
    rw [leaves_count,sum_eq_card (unit_inside hv S) hq hn,he]
    norm_num
  obtain ⟨A,J,hA,hJ,hsize,_,hexp⟩ := colorClassSelection fourMarkObstruction hsw
    (unit_inside hv S) hb hc h1 f
  refine ⟨A,J,hA,hJ,hsize,?_⟩
  let g := t + (2/eta) • row ℓ - (1/5:ℝ) • row (leaves X)
  suffices hp : Price (inside V (allowed X (J : Set κ))) g by
    exact fun x hx hn ↦ sub_nonneg.mp (hp _ hx hn)
  apply price_of_circuits (unit_inside hv _)
  intro q hq hn
  obtain ⟨hq',hsub⟩ := circuit_allowed.mp hq
  have ht := h.price _ hq'.elementary.mem (cast_nn hn)
  have hℓ := dotProduct_nonneg_of_nonneg hl (cast_nn hn)
  have ha := (abs_le.mp (h.anchor q hq')).2
  have hg := (abs_le.mp (h.gain q hq')).2
  change 0 ≤ t (realVec q) + 2/eta * (ℓ ⬝ᵥ realVec q) - 1/5 * (leaves X ⬝ᵥ realVec q)
  by_cases hz : t (realVec q) = 0
  · have hq0 := circuit_restrict hq' (S := S)
      (by simpa using hs _ hq'.elementary.mem (cast_nn hn) hz)
    rcases (indices X q).eq_empty_or_nonempty with he|he
    · rw [leaves_count,sum_eq_card hv hq' hn,he]
      unfold eta
      norm_num
      linarith
    have hc' : eta ≤ 2 * (ℓ ⬝ᵥ realVec q) := hexp q hq0 hn hsub he
    unfold eta at hc' ⊢
    linarith
  obtain ⟨a,he⟩ := h.integral q hq'.elementary.mem
  have hpos : 1 ≤ t (realVec q) := by
    rw [he] at ht hz ⊢
    have hp : 0 < a := by exact_mod_cast (lt_of_le_of_ne ht (Ne.symm hz))
    exact_mod_cast (show 1 ≤ a by omega)
  unfold eta
  linarith

end GroupOptimization.TrimodularIP.Positive
