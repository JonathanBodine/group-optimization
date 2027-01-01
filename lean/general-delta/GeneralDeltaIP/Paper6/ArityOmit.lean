import GeneralDeltaChallenges.Paper6AritySparse
import GeneralDeltaIP.Paper6.ArityRestrict
import GeneralDeltaIP.Paper6.ArityBatch

/-! # Clipping a list of sites in the local rows -/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Arity.Local.Splice

open Finset Matrix Module Function Polyhedra Binary PortMinor PortSign
open Gain.Reading Stable.Clause
open scoped Classical

variable {I Y : Type} {s t w r : ℕ} {h m n v : I → ℕ}
  {A : Panel Y t h m n} {R : ∀ i, Network (m i) (n i) (v i)}
  {e : Fin t ⊕ Fresh R ≃ Fin s}

variable {p a b n : ℕ} {B : Raw p a n} (f : Fin b ↪ Fin a)

theorem include_inj : Injective (includeSites f) := by
  intro i j
  cases i using Fin.lastCases <;> cases j using Fin.lastCases <;>
    simp [includeSites,Fin.castSucc_ne_last]
  intro h; exact (Fin.castSucc_ne_last _ h.symm).elim

def collapseFlag (x : Site a) : Site b :=
  if h : ∃ i, (f i).castSucc = x then (Classical.choose h).castSucc else Fin.last b

theorem collapse_iff (i : Fin b) (x : Site a) :
    i.castSucc = collapseFlag f x ↔ (f i).castSucc = x := by
  unfold collapseFlag
  split
  next h =>
    have e := Classical.choose_spec h
    constructor
    · intro k
      rw [Fin.castSucc_inj.mp k,e]
    intro k
    exact congrArg Fin.castSucc (f.injective (Fin.castSucc_inj.mp (k.trans e.symm)))
  next h => exact iff_of_false (Fin.castSucc_ne_last i) (fun e ↦ h ⟨i,e⟩)

theorem select_image (x : Fin n → ℚ) :
    rat (select B f).P *ᵥ x = (rat B.P *ᵥ x) ∘ f := rfl

theorem select_ready (h : B.Ready) : (select B f).Ready := by
  refine ⟨h.tu,h.full,?_⟩
  intro x atom k
  obtain ⟨u,z,eq⟩ := h.coherent x atom k
  refine ⟨collapseFlag f u,collapseFlag f z,?_⟩
  change (overQ B.P *ᵥ x) ∘ f = _
  rw [eq]
  ext i
  simp only [root,Pi.sub_apply,Function.comp_apply,Local.unit,collapse_iff]

theorem absent (h : B.Ready) (hs : Supported B f)
    (x : Fin n → ℚ) (hx : x ∈ dependencies (rat B.M)) (i : Fin a) (hi : i ∉ Set.range f) :
    (rat B.P *ᵥ x) i = 0 := by
  let J := Normal.cols (H := B.M) h.full
  have basis : basisAt (rat B.M) J := (Normal.unit (H := B.M) h.full).ne_zero
  obtain ⟨zero,same,emit⟩ := PortMinor.clear _ (rat B.P) J basis
  have vanished (j : Fin n) : (Schur.residual (rat B.M) (rat B.P) J).col j i = 0 := by
    by_cases hj : j ∈ Set.range J
    · obtain ⟨j,rfl⟩ := hj
      rw [zero]
      rfl
    obtain ⟨z,hz,onb⟩ := fundamental _ J basis j hj
    rw [emit j z hz.1 onb]
    exact hs z hz ⟨j,onb.1⟩ i hi
  rw [← same x hx,mulVec,dotProduct]
  exact sum_eq_zero fun j _ ↦ by
    change (Schur.residual (rat B.M) (rat B.P) J).col j i * x j = _
    rw [vanished,zero_mul]

end GroupOptimization.GeneralDeltaIP.Paper.S6.Arity.Local.Splice
