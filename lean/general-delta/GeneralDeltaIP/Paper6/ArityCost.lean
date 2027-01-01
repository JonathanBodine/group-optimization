import GeneralDeltaChallenges.Paper6ArityBundle
import GeneralDeltaIP.Paper6.Renders

/-! # Signed links, endpoint prices and signed incidence -/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Arity.Local.Splice

open Finset Matrix Module Function Polyhedra Binary PortMinor PortSign
open Gain.Reading Stable.Clause
open scoped Classical

variable {I Y : Type} {s t w r : ℕ} {h m n v : I → ℕ}
  {A : Panel Y t h m n} {R : ∀ i, Network (m i) (n i) (v i)}
  {e : Fin t ⊕ Fresh R ≃ Fin s}

theorem unit_neg (a : Literal (Fin t)) :
    -Gain.Reading.unit a = Gain.Reading.unit (a.1,!a.2) := by
  rcases a with ⟨j,_|_⟩ <;> ext k <;> simp [Gain.Reading.unit,Stable.Box.act,apply_ite Neg.neg]

theorem simple_link (a b : Flag t) (h : Legal (a,b)) : Gain.Reading.Simple (link a b) := by
  by_cases eq : site a = site b
  · have ab : a = b := h eq
    exact Or.inl (by simp [link,ab])
  cases a with
  | none =>
    cases b with
    | none => exact (eq rfl).elim
    | some j =>
      exact Or.inr (Or.inl ⟨(j.1,!j.2),by simp only [link,sign,zero_sub,unit_neg]⟩)
  | some i =>
    cases b with
    | none => exact Or.inr (Or.inl ⟨i,by simp [link,sign]⟩)
    | some j =>
      exact Or.inr (Or.inr ⟨i,(j.1,!j.2),fun he ↦ eq (congrArg some he),
        by simp only [link,sign,sub_eq_add_neg,unit_neg]⟩)

theorem price_site (x : Fin t → ℚ) (i : Literal (Fin t)) :
    price x (some i) = x i.1 * (Stable.Box.act i.2 (1 : ℤ) : ℚ) := by
  rcases i with ⟨j,_|_⟩ <;> simp [price,sign,dotProduct,Gain.Reading.unit,Stable.Box.act]

theorem price_lift (f : Fin t → Fin s) (x : Fin s → ℚ) (a : Flag t) :
    price x (lift f a) = price (x ∘ f) a := by
  cases a with
  | none => simp [lift,price,sign]
  | some i => simp [lift,price_site]

theorem price_link (x : Fin t → ℚ) (a b : Flag t) :
    x ⬝ᵥ (fun j ↦ (link a b j : ℚ)) = price x a - price x b := by
  unfold link price
  rw [← dotProduct_sub]
  simp [Pi.sub_def]

theorem price_native (D : Y → Flag t × Flag t) (x : Fin t → ℚ) (y : Y) :
    (x ᵥ* native D) y = price x (D y).1 - price x (D y).2 := price_link x _ _

theorem price_fixed (x : Fin s → ℚ) : x ᵥ* native (fixed A R e) =
    (x ∘ e ∘ Sum.inl) ᵥ* native A.fixed := by
  ext y
  simp only [price_native,fixed,Prod.map,price_lift]

theorem price_basis (x : Fin t → ℚ) (i : I) :
    x ᵥ* A.basis i = pin (price x ∘ A.labels i) := by
  ext j
  exact price_link x _ _

theorem price_rows (x : Fin t → ℚ) (i : I) :
    x ᵥ* A.readings i = pin (price x ∘ A.labels i) ᵥ* rat (A.block i).P := by
  rw [Panel.readings,← vecMul_vecMul,price_basis]

end GroupOptimization.GeneralDeltaIP.Paper.S6.Arity.Local.Splice
