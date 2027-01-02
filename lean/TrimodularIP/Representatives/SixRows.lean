import TrimodularIP.Representatives.Heller
import TrimodularIP.Representatives.K4
import TrimodularIP.Toolkit.Basis

/-! # Six distinct nonzero coordinates exhaust a rank-three TU space -/
set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Representatives

open Circuits Matrix Sites Toolkit Function
open scoped Classical

variable {ι : Type} [Fintype ι] {V : Submodule ℝ (ι → ℝ)}
  {P : Triple →ₗ[ℝ] (ι → ℝ)}

theorem six_complete (hv : UnitSpace V) (hinj : Function.Injective P)
    (ho : LinearMap.range P = V) (e : Fin 6 ↪ ι) (u : Triple)
    (hn : ∀ k, P u (e k) ≠ 0) (hd : Function.Injective (fun k ↦ |P u (e k)|))
    (j : ι) : (∀ t, P t j = 0) ∨ ∃ k, SignedCopy P j (fun t ↦ P t (e k)) := by
  obtain ⟨B,_,H⟩ := chooseBasis hv (separates_all V)
  have card : Fintype.card B = 3 := by
    have dim := (LinearEquiv.ofBijective (restrictLinear V B) ((coord_iff hv).mp H)).finrank_eq
    rw [Module.finrank_pi,← ho,LinearMap.finrank_range_of_inj hinj,
      Module.finrank_pi,Fintype.card_fin] at dim
    exact dim.symm
  let f := (Fintype.equivFinOfCardEq card).symm
  let M := (coord H).submatrix id f
  have htu : M.IsTotallyUnimodular := (coord_tu H hv).submatrix _ _
  have ev (i : ι) (t : Triple) : P t i = realVec (coord H i) ⬝ᵥ (fun b : B ↦ P t b.val) := by
    have hm : P t ∈ V := ho ▸ LinearMap.mem_range_self P t
    exact (congrFun (rebuild H hm) i).symm
  have zero (i : ι) (hz : M i = 0) (t : Triple) : P t i = 0 := by
    have he : coord H i = 0 := by
      ext b
      obtain ⟨a,rfl⟩ := f.surjective b
      exact congrFun hz a
    rw [ev,he]
    simp [dotProduct]
  have copy (a b : ι) (he : M a = M b ∨ M a = -M b) :
      SignedCopy P a (fun t ↦ P t b) := by
    rcases he with he|he
    · have eq : coord H a = coord H b := by
        ext c
        obtain ⟨d,rfl⟩ := f.surjective c
        exact congrFun he d
      left
      intro t
      change P t a = P t b
      rw [ev,ev b,eq]
    have eq : realVec (coord H a) = -realVec (coord H b) := by
      ext c
      obtain ⟨d,rfl⟩ := f.surjective c
      have hh : coord H a (f d) = -coord H b (f d) := congrFun he d
      simp [hh]
    right
    intro t
    change P t a = -P t b
    rw [ev,ev b,eq,neg_dotProduct]
  by_contra! bad
  let r : Option (Fin 6) → ι := fun k ↦ k.elim j e
  have nz (k : Option (Fin 6)) : M (r k) ≠ 0 := by
    intro hz
    cases k with
    | none => exact bad.1.choose_spec (zero j hz _)
    | some k => exact hn k (zero _ hz u)
  have no (k l : Option (Fin 6)) (hkl : k ≠ l) :
      M (r k) ≠ M (r l) ∧ M (r k) ≠ -M (r l) := by
    apply not_or.mp
    intro he
    have hc := copy _ _ he
    cases k with
    | none =>
      cases l with
      | none => exact hkl rfl
      | some l => exact bad.2 l hc
    | some k =>
      cases l with
      | none =>
        apply bad.2 k
        rcases hc with hc|hc
        · exact .inl fun t ↦ (hc t).symm
        exact .inr fun t ↦ (neg_neg (P t j)).symm.trans (congrArg Neg.neg (hc t).symm)
      | some l =>
        apply hkl
        apply congrArg some
        apply hd
        change |P u (e k)| = |P u (e l)|
        rcases hc with hc|hc
        · exact congrArg abs (hc u)
        exact (congrArg abs (hc u)).trans (abs_neg _)
  have h := heller_three (M.submatrix r id) (htu.submatrix _ _) nz no
  simp at h

end GroupOptimization.TrimodularIP.Representatives
