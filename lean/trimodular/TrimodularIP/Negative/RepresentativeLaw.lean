import TrimodularIP.Representatives.Integral

/-!
# Finite laws on sign-compatible representatives (§9)

Separation by nonnegative prices supplies a single probability distribution
working in every coordinate, including the zero positions of the given row.
-/

noncomputable section
namespace GroupOptimization.TrimodularIP.Negative
open Circuits Matrix Sites Representatives Finset Function
open scoped Classical

variable {ι τ : Type} [Fintype ι] {V : Submodule ℝ (ι → ℝ)} {a : ι → ℝ}

/-- Dualize the largest uniform improvement attainable by nonnegative prices. -/
theorem dominated_law [Fintype τ] (R : τ → ι → ℝ) (b : ι → ℝ)
    (h : ∀ x : ι → ℝ, 0 ≤ x → ∃ t, R t ⬝ᵥ x ≤ b ⬝ᵥ x) :
    ∃ p : τ → ℝ, 0 ≤ p ∧ ∑ t, p t = 1 ∧ ∀ i, ∑ t, p t * R t i ≤ b i := by
  let X := LinearMap.fst ℝ (ι → ℝ) ℝ
  let f := LinearMap.snd ℝ (ι → ℝ) ℝ
  let A : ((ι → ℝ) × ℝ) →ₗ[ℝ] (τ ⊕ ι → ℝ) := LinearMap.pi fun j ↦ j.elim
    (fun t ↦ f - (row (R t - b)).comp X)
    (fun i ↦ -(LinearMap.proj i).comp X)
  have bound (z) (hz : A z ≤ 0) : f z ≤ 0 := by
    obtain ⟨t,ht⟩ := h z.1 (fun i ↦ neg_nonpos.mp (hz (.inr i)))
    have e : f z - (R t - b) ⬝ᵥ z.1 ≤ 0 := hz (.inl t)
    rw [sub_dotProduct] at e
    linarith
  obtain ⟨_,y,_,hy,he,_⟩ := finiteLPDuality A 0 f ⟨0, by simp⟩ ⟨0,bound⟩
  let p := y ∘ Sum.inl
  let s := y ∘ Sum.inr
  have dual (x : ι → ℝ) (u : ℝ) :
      (∑ t, p t * (u - (R t - b) ⬝ᵥ x)) + s ⬝ᵥ (-x) = u := by
    have e := he (x,u)
    rw [dotProduct,Fintype.sum_sum_type] at e
    exact e
  have mass : ∑ t, p t = 1 := by simpa using dual 0 1
  refine ⟨p,fun t ↦ hy (.inl t),mass,fun i ↦ ?_⟩
  have e := dual (Pi.single i 1) 0
  simp only [dotProduct_neg,dotProduct_single_one,Pi.sub_apply,zero_sub,mul_neg,
    sum_neg_distrib,mul_sub,sum_sub_distrib,← sum_mul,mass,one_mul] at e
  have hs : 0 ≤ s i := hy (.inr i)
  linarith

/-- Finite probability weights on integral representatives with independent
support. The prices are coordinatewise absolute values. -/
structure RepresentativeLaw (V : Submodule ℝ (ι → ℝ)) (a : ι → ℝ) (τ : Type)
    [Fintype τ] where
  r : τ → ι → ℤ
  p : τ → ℝ
  nn : 0 ≤ p
  mass : ∑ t, p t = 1
  signs : ∀ t, Conforms (realVec (r t)) a
  represents : ∀ t, ∀ v ∈ V, realVec (r t) ⬝ᵥ v = a ⬝ᵥ v
  independent : ∀ t, IndependentPositions V (support (r t))
  bound : ∀ i, ∑ t, p t * |realVec (r t) i| ≤ |a i|

/-- The signed polyhedron has only finitely many independent rows, by the
same support injection as in `signedMinimum`. TU makes them integral. -/
theorem representative_law (hv : UnitSpace V) (ha : IntegralOn V a) :
    ∃ (τ : Type) (_ : Fintype τ), Nonempty (RepresentativeLaw V a τ) := by
  let R := {r : ι → ℝ // Conforms r a ∧ (∀ v ∈ V, r ⬝ᵥ v = a ⬝ᵥ v) ∧
    IndependentPositions V (support r)}
  have inj : Injective (fun v : R ↦ support v.val) := by
    intro u v h
    change support u.val = support v.val at h
    apply Subtype.ext
    apply sub_eq_zero.mp
    apply u.property.2.2
    · intro i hi
      by_contra hn
      have hz : u.val i = 0 := not_ne_iff.mp hn
      have hz' : v.val i = 0 := not_ne_iff.mp (show i ∉ support v.val by rw [← h]; exact hn)
      exact hi (by simp [hz, hz'])
    · intro z hz
      rw [sub_dotProduct, u.property.2.1 _ hz, v.property.2.1 _ hz, sub_self]
  let : Finite R := Finite.of_injective _ inj
  let : Fintype R := Fintype.ofFinite R
  obtain ⟨p,hp,hm,hb⟩ := dominated_law (fun t : R ↦ fun i ↦ |t.val i|) (fun i ↦ |a i|)
    (fun x hx ↦ by
      obtain ⟨r,hc,he,hle,hi⟩ := reduceSupport V a x hx
      exact ⟨⟨r,hc,he,hi⟩,hle⟩)
  have integral (t : R) : ∃ r : ι → ℤ, realVec r = t.val := by
    apply t.property.2.2.integral hv
    intro q hq
    rw [t.property.2.1 _ hq]
    exact ha q hq
  choose r hr using integral
  refine ⟨R,inferInstance,⟨⟨r,p,hp,hm,?_,?_,?_,?_⟩⟩⟩
  · intro t
    rw [hr]
    exact t.property.1
  · intro t
    rw [hr]
    exact t.property.2.1
  · intro t
    rw [← support_realVec,hr]
    exact t.property.2.2
  · simp only [hr]
    exact hb

end GroupOptimization.TrimodularIP.Negative
