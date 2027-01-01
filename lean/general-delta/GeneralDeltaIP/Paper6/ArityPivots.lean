import GeneralDeltaChallenges.Paper6ArityCharts
import GeneralDeltaIP.Paper6.ArityBatch

/-! # Recovering a displayed identity block and its complementary addresses -/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Arity.Local.Explicit

open Finset Matrix Function Polyhedra Binary PortMinor Charts
open GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates
open TrimodularIP.Program TrimodularIP.Margin
open PathTest (points)
open scoped Classical

variable {Ω : Type} {E : Env Ω} {src : Ω → Value} {p k n d v : Ω → ℕ}
  {T : ∀ i, Mat ℤ (p i) (n i)} {A : ∀ i, Mat ℤ (d i) (n i)}
  {U : ∀ i, Wing (v i) (n i)}

section

variable {n v : ℕ} {U : Wing v n}

def usable (U : Wing v n) (i : Fin U.p) (j : Fin n) :=
  (∀ b, U.T b j = if b = i then 1 else 0) ∧ ∀ a, U.A a j = 0

theorem some_col (hu : U.Valid) (i : Fin U.p) : ∃ j, usable U i j := by
  refine ⟨U.basis (.inl i),fun b ↦ ?_,fun a ↦ ?_⟩
  · have h := congrFun (congrFun hu.2.2.pivot b) i
    simpa [Matrix.one_apply] using h
  exact congrFun (congrFun hu.2.2.clear a) i

def pivot (hu : U.Valid) (i : Fin U.p) := Machine.pick (some_col hu i)

def rest (hu : U.Valid) := univ.filter (fun j : Fin n ↦ ∀ i, pivot hu i ≠ j)

theorem pivot_spec (hu : U.Valid) (i : Fin U.p) : usable U i (pivot hu i) :=
  pick_spec (some_col hu i)

theorem pivot_inj (hu : U.Valid) : Injective (pivot hu) := by
  intro i j h
  have k := (pivot_spec hu i).1 i
  rw [h,(pivot_spec hu j).1] at k
  by_contra hij
  simp [hij] at k

theorem rest_ne (hu : U.Valid) (i : Fin U.p) (j : Fin (rest hu).card) :
    pivot hu i ≠ (rest hu).orderEmbOfFin rfl j :=
  (mem_filter.mp ((rest hu).orderEmbOfFin_mem rfl j)).2 i

def order (hu : U.Valid) : Fin U.p ⊕ Fin (rest hu).card ≃ Fin n :=
  Equiv.ofBijective (Sum.elim (pivot hu) ((rest hu).orderEmbOfFin rfl)) (by
    constructor
    · rintro (i|i) (j|j) h
      · exact congrArg _ (pivot_inj hu h)
      · exact (rest_ne hu i j h).elim
      · exact (rest_ne hu j i h.symm).elim
      exact congrArg _ (((rest hu).orderEmbOfFin rfl).injective h)
    intro j
    by_cases h : ∃ i, pivot hu i = j
    · obtain ⟨i,rfl⟩ := h
      exact ⟨.inl i,rfl⟩
    have hm : j ∈ Set.range ((rest hu).orderEmbOfFin rfl) := by
      rw [range_orderEmbOfFin]
      simpa [rest] using h
    obtain ⟨i,h⟩ := hm
    exact ⟨.inr i,h⟩)

theorem prepared (hu : U.Valid) : Ready U.T U.A (order hu) := by
  refine ⟨?_,?_,hu.2.2.localData,hu.2.2.connected⟩
  · ext a i
    rw [Matrix.one_apply]
    exact (pivot_spec hu i).1 a
  ext a i
  exact (pivot_spec hu i).2 a

end

end GroupOptimization.GeneralDeltaIP.Paper.S6.Arity.Local.Explicit
