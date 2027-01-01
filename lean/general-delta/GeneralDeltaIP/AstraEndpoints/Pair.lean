import GeneralDeltaChallenges.AstraEndpoints
import GeneralDeltaIP.AstraSystems.Atoms
import GeneralDeltaIP.PortConnected.Results
import GeneralDeltaIP.PortAttain.Results

/-! # Lemma 11.1. Detect any two active coordinates on the same circuit. -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Endpoints

open Matrix Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

open Finset Module Function Binary Circuits PortSign PortMinor

variable {p n m r k : ℕ} {T : Matrix (Fin p) (Fin n) ℤ} {I : Fin p → Fin n}
  {P : Matrix (Fin m) (Fin n) ℚ} {a : Fin k → Fin m → ℚ}

theorem prescribe {V : Type} [AddCommGroup V] [Module ℚ V]
    (h : AffineIndependent ℚ a) (w : Fin k → V) :
    ∃ L : (Fin m → ℚ) →ₗ[ℚ] V, ∀ i j, L (a i - a j) = w i - w j := by
  by_cases hn : Nonempty (Fin k)
  · obtain ⟨i⟩ := hn
    let Y := {j : Fin k // j ≠ i}
    have ind : LinearIndependent ℚ (fun j : Y ↦ a j.val - a i) :=
      (affineIndependent_iff_linearIndependent_vsub ℚ a i).mp h
    obtain ⟨L,e⟩ := ((Basis.span ind).constr ℚ (fun j ↦ w j.val - w i)).exists_extend
    have eval (j) : L (a j - a i) = w j - w i := by
      by_cases eq : j = i
      · simp [eq]
      have h₀ := LinearMap.congr_fun e ((Basis.span ind) ⟨j,eq⟩)
      rw [Basis.constr_basis,Basis.span_apply] at h₀
      exact h₀
    exact ⟨L,fun j l ↦ by rw [← sub_sub_sub_cancel_right (a j) (a l) (a i),
      map_sub,eval,eval,sub_sub_sub_cancel_right]⟩
  exact ⟨0,fun i ↦ (hn ⟨i⟩).elim⟩

theorem Reads.reverse {x y : Fin m → ℚ} (h : Reads T P (x - y)) :
    Reads T P (y - x) := by
  obtain ⟨z,c,e⟩ := h
  have f : intVec ℚ (-z) = -intVec ℚ z := by ext; simp [intVec]
  exact ⟨-z,c.neg,by rw [f,mulVec_neg,e,neg_sub]⟩

theorem tag (ha : AffineIndependent ℚ a) {i} (hi : i ∈ used T P a) :
    ∃ f : Form (Fin n), active (dependencies (overQ T)) f ∧
      ∀ x, f x ≠ 0 → P *ᵥ x ≠ 0 ∧ ∀ j l, P *ᵥ x = a j - a l → i = j ∨ i = l := by
  obtain ⟨j,ne,z,c,e⟩ := hi
  obtain ⟨L,hL⟩ := prescribe ha (fun j ↦ if i = j then (1:ℚ) else 0)
  refine ⟨L.comp P.mulVecLin,⟨intVec ℚ z,?_,?_⟩,?_⟩
  · change overQ T *ᵥ intVec ℚ z = 0
    rw [Systems.cast_image,mem_null.mp c.elementary.mem]
    ext; simp [intVec]
  · change L (P *ᵥ intVec ℚ z) ≠ 0
    simp [e,hL,ne]
  intro x nz
  change L (P *ᵥ x) ≠ 0 at nz
  refine ⟨fun he ↦ nz (by rw [he,map_zero]),fun l q v ↦ ?_⟩
  by_contra! bad
  exact nz (by simp [v,hL,bad])

theorem pairs (tu : T.IsTotallyUnimodular) (piv : T.submatrix id I = 1)
    (ha : AffineIndependent ℚ a) (hp : Permitted T P a) (con : spans T I)
    (i) (hi : i ∈ used T P a) (j) (hj : j ∈ used T P a) (d : i ≠ j) :
    Reads T P (a i - a j) := by
  obtain ⟨f,fa,hf⟩ := tag ha hi
  obtain ⟨g,ga,hg⟩ := tag ha hj
  have lk := (chartLinked T I piv).mpr con
  rw [Cap.dual_rowSpace] at lk
  obtain ⟨x,hx,fi,gj⟩ := bothActive lk fa ga
  obtain ⟨l,hl⟩ := Function.ne_iff.mp hx.2.1
  change x l ≠ 0 at hl
  let y := (x l)⁻¹ • x
  obtain ⟨z,c,e⟩ := Systems.integer_atom tu y (hx.scale (inv_ne_zero hl))
    (j := l) (by simp [y,hl])
  have h := hf y (by simp [y,hl,fi])
  have t := hg y (by simp [y,hl,gj])
  have read : Reads T P (P *ᵥ y) := ⟨z,c,by rw [e]⟩
  obtain ⟨u,v,eq⟩ := (hp _ read).resolve_left h.1
  rw [eq] at read
  rcases h.2 u v eq with rfl|rfl <;> rcases t.2 _ _ eq with rfl|rfl
  · contradiction
  · exact read
  · exact read.reverse
  contradiction

end GroupOptimization.GeneralDeltaIP.Astra.Endpoints
