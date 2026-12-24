import TrimodularIP.RepresentativeCode.Choice
import TrimodularIP.RepresentativeCode.PropagationSolve

/-! # A strongly polynomial arithmetic program for each list update -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.RepresentativeCode

open Matrix Finset Circuits Representatives Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

variable {m n p : ℕ} {M : Mat ℤ m n}

variable {V : Submodule ℝ (Fin n → ℝ)} {I : Finset (Fin n)} {S : Set (Fin n)}
    {r h : Fin n → ℤ} {c : Fin n → Fin p} {a b d : Fin p}
    {L : Fin n → Fin n} {σ : Fin n → ℤ} {G : Fin p → Fin n → ℤ}
    {b₀ : (Fin n → ℝ) →ₗ[ℝ] ℝ} {δ β : ℝ} {Z : Mat ℤ m n}


theorem ready (P : ColoringProblem V I p r h S b₀ δ β)
    (hc : Valid V I c) (hz : Listed V I S b₀ δ Z)
    (j : Fin m) (hold : ∀ i, i ≠ j → ∀ u, colorRow I r c u ⬝ᵥ Z i = 0) :
    ∃ d, Third I r c Z d := by
  obtain ⟨G,hg,_⟩ := colorForms P.toColoringSetup hc
  have ex : ∃ d : Fin p, p = 3 → G d ⬝ᵥ projected I Z j = 0 := by
    rcases (hz j).2 with hz0|hq
    · exact ⟨⟨0,by rcases P.modulus with e|e <;> omega⟩,fun _ ↦ by rw [hz0,dotProduct_zero]⟩
    obtain ⟨_,_,d,_,he⟩ := P.choose_pair hc hg hq
    exact ⟨d,fun hp ↦ (he hp).2.2⟩
  obtain ⟨d,hd⟩ := ex
  refine ⟨d,fun hp i ↦ ?_⟩
  by_cases hij : i = j
  · subst i
    exact ((hg d).eval (hz j).1).symm.trans (hd hp)
  exact hold i hij d

variable {Ω : Type*} {E : Env Ω} {m n p k : Ω → ℕ}
    {A : ∀ u, Mat ℚ (k u) (n u)} {I : ∀ u, Finset (Fin (n u))}
    {c : ∀ u, Fin (n u) → Fin (p u)} {a b : ∀ u, Fin (p u)}
    {L : ∀ u, Fin (n u) → Fin (n u)} {σ : ∀ u, Fin (n u) → ℤ}
    {Z : ∀ u, Mat ℤ (m u) (n u)} {r : ∀ u, Fin (n u) → ℤ} {d : ∀ u, Fin (p u)}

    {V : ∀ u, Submodule ℝ (Fin (n u) → ℝ)} {S : ∀ u, Set (Fin (n u))}
    {h : ∀ u, Fin (n u) → ℤ} {b₀ : ∀ u, (Fin (n u) → ℝ) →ₗ[ℝ] ℝ} {δ β : Ω → ℝ}

theorem correctCode (hp : SP E (fun u ↦ .idx (p u))) (hI : SP E (fun u ↦ .mask (I u)))
    (hr : SP E (fun u ↦ .integerVector (r u)))
    (hc : SP E (fun u ↦ .indices fun j ↦ (c u j).val))
    (hz : SP E (fun u ↦ .integerMatrix (Z u))) (hA : SP E (fun u ↦ .mat (A u)))
    (P : ∀ u, ColoringProblem (V u) (I u) (p u) (r u) (h u) (S u) (b₀ u) (δ u) (β u))
    (hvalid : ∀ u, Valid (V u) (I u) (c u)) (ha : ∀ u, Describes (A u) (inside (V u) (I u)))
    (hlist : ∀ u, Listed (V u) (I u) (S u) (b₀ u) (δ u) (Z u))
    (ex : ∀ u, ∃ d, Third (I u) (r u) (c u) (Z u) d) :
    ∃ c' : ∀ u, Fin (n u) → Fin (p u), SP E (fun u ↦ .indices fun i ↦ (c' u i).val) ∧
      ∀ u, Change (V u) (I u) (c u) (c' u) ∧ ∀ i j, colorRow (I u) (r u) (c' u) j ⬝ᵥ Z u i = 0 := by
  have hd := chooseThird hp hI hr hc hz ex
  obtain ⟨a,b,ha',hb',hab⟩ := chooseOther hp hd fun u ↦ (P u).modulus
  have hl := labelsCode hA hI hc ha' hb'
  have hl' (u) := labels_spec (ha u) (P u).toColoringSetup (hvalid u) (hab u).1
  have hs (u) := list_signs (P u) (hvalid u) (hl' u) (hab u).1 (hab u).2
    (hlist u) (Machine.pick_spec (ex u))
  have hm := readingsCode (exchangeCode hI hc ha' hb' hl) hz
  have hs' := Propagation.code hm hI.len
  exact ⟨_,switchedCode hc ha' hb' hl hs',fun u ↦ switch_list (P u) (hvalid u) (hl' u)
    (hab u).1 (hab u).2 (hlist u) (Machine.pick_spec (ex u)) (Propagation.solve (hs u).1 (hs u).2)⟩

end GroupOptimization.TrimodularIP.RepresentativeCode
