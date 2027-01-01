import GeneralDeltaIP.Paper6.ArityWingPrice
import GeneralDeltaIP.Paper6.ArityGlobal
import GeneralDeltaChallenges.Paper6ArityAssembly

/-! # Wingwise readings realize precisely the prescribed public prices -/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Arity.Local.Splice

open Finset Matrix Module Function Polyhedra Binary PortMinor PortSign
open Gain.Reading Stable.Clause
open scoped Classical

variable {I Y : Type} {s t w r : ℕ} {h m n v : I → ℕ}
  {A : Panel Y t h m n} {R : ∀ i, Network (m i) (n i) (v i)}
  {e : Fin t ⊕ Fresh R ≃ Fin s}

theorem good_all (ok : ∀ i, (R i).Replaces (A.block i)) (d : Bundle n) :
    (blocks A R e d).Good := good ((ok d.1).charts d.2) _

theorem simple_all [DecidableEq I] (hd : A.Ready)
    (ok : ∀ i, (R i).Replaces (A.block i)) (a : LinkCol n Y) :
    Gain.Reading.Simple (graphCol A R e a) := by
  rcases a with ⟨⟨i,j⟩,k⟩ | y
  · exact triangle_simple (distinct hd ok i) ((R i).piece j) k
  exact simple_fixed hd y

theorem catalogue {b : ℕ} (g : Fin b ≃ LinkCol n Y) :
    (compact (blocks A R e) (native (fixed A R e))).submatrix id g =
      (overQ (graph A R e g))ᵀ := by
  ext j a
  change ((compact (blocks A R e) (native (fixed A R e))) j (g a)) = (graphCol A R e (g a) j : ℚ)
  rcases g a with ⟨d,k⟩|y
  · fin_cases k
    · rfl
    · rfl
    exact (Int.cast_add _ _).symm
  rfl

variable [Fintype I] [DecidableEq I]

theorem expanded_mem (ok : ∀ i, (R i).Replaces (A.block i)) (z : Physical n Y → ℚ) :
    z ∘ physical R ∈ Display.space (expanded (blocks A R e) (native (fixed A R e))) ↔
    ∃ x, accepts A R e x z := by
  rw [renders]
  refine exists_congr fun x ↦ and_congr Iff.rfl ?_
  constructor
  · intro h i j
    exact (realizes _ ((ok i).charts j) x _).mpr (h ⟨i,j⟩)
  intro h d
  exact (realizes _ ((ok d.1).charts d.2) x _).mp (h d.1 d.2)

theorem full (hd : A.Ready) (ok : ∀ i, (R i).Replaces (A.block i)) :
    LinearIndependent ℚ (compact (blocks A R e) (native (fixed A R e))).row := by
  refine compact_full _ _ fun x hc he ↦ zero_extended (e := e) hd ok ⟨hc,?_⟩
  intro i j
  exact free _ ((ok i).charts j) (he ⟨i,j⟩)

end GroupOptimization.GeneralDeltaIP.Paper.S6.Arity.Local.Splice
