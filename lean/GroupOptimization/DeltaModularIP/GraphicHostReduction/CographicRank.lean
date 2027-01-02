import GroupOptimization.DeltaModularIP.GraphicHostReduction.CographicRankHelpers

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Matrix Module GroupSFM.Machine
open scoped Classical
open GraphicHost

section

open Shared.Binary

variable {m v h d : ℕ}

private theorem cographicRank_aux_components (H : Host m) (Γ : ArcEndpoints (Fin v) (Fin H.h))
    (connected : Γ.Connected)
    (tensions : ∀ x, H.C *ᵥ x = 0 ↔
      ∃ φ : Fin v → ℤ, ∀ c, x c = φ (Γ.head c) - φ (Γ.tail c))
    (A : Finset (Fin H.h)) :
    finrank ℚ (supportedKernel H A) + 1 = Nat.card (deleteArcs Γ A).ConnectedComponent := by
  let G := deleteArcs Γ A
  let q := G.connectedComponentMk
  let D := read ℚ (q ∘ Γ.head) - read ℚ (q ∘ Γ.tail)
  have ran : LinearMap.range D = supportedKernel H A := by
    ext x
    constructor
    · rintro ⟨φ,rfl⟩
      refine ⟨(cographicRank_aux_tensions _ _ tensions _).mpr ⟨φ ∘ q,fun _ ↦ rfl⟩,?_⟩
      apply LinearMap.mem_ker.mpr
      funext c
      change φ (q (Γ.head c.val)) - φ (q (Γ.tail c.val)) = 0
      apply sub_eq_zero.mpr
      apply congrArg φ
      by_cases eq : Γ.head c.val = Γ.tail c.val
      · rw [eq]
      apply SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj
      exact ⟨eq,Or.inr ⟨c.val,Finset.mem_compl.mp c.property,rfl,rfl⟩⟩
    rintro ⟨hx,hc⟩
    obtain ⟨φ,hφ⟩ := (cographicRank_aux_tensions _ _ tensions x).mp hx
    have edge (u w) (h : G.Adj u w) : φ u = φ w := by
      have zero (c) (h : c ∉ A) : φ (Γ.head c) = φ (Γ.tail c) := by
        apply sub_eq_zero.mp
        rw [← hφ]
        exact congrFun (LinearMap.mem_ker.mp hc) ⟨c,Finset.mem_compl.mpr h⟩
      rcases h.2 with ⟨c,mc,rfl,rfl⟩|⟨c,mc,rfl,rfl⟩
      · exact (zero c mc).symm
      · exact zero c mc
    exact ⟨SimpleGraph.ConnectedComponent.lift φ (fun _ _ p _ ↦
      cographicRank_aux_constant φ edge p),funext fun c ↦ (hφ c).symm⟩
  obtain ⟨u⟩ := connected.nonempty
  let one : G.ConnectedComponent → ℚ := fun _ ↦ 1
  have ker : LinearMap.ker D = Submodule.span ℚ {one} := by
    ext φ
    rw [LinearMap.mem_ker,Submodule.mem_span_singleton]
    constructor
    · intro zero
      refine ⟨φ (q u),?_⟩
      funext C
      induction C using SimpleGraph.ConnectedComponent.ind with
      | _ w =>
        obtain ⟨p⟩ := connected.preconnected u w
        change φ (q u) * 1 = φ (q w)
        rw [mul_one]
        refine cographicRank_aux_constant (φ ∘ q) ?_ p
        intro i j h
        have eq (c) : φ (q (Γ.head c)) = φ (q (Γ.tail c)) :=
          sub_eq_zero.mp (congrFun zero c)
        rcases h.2 with ⟨c,rfl,rfl⟩|⟨c,rfl,rfl⟩
        · exact (eq c).symm
        · exact eq c
    rintro ⟨a,rfl⟩
    funext c
    exact sub_self (a * (1 : ℚ))
  have nz : one ≠ 0 := fun e ↦ one_ne_zero (congrFun e (q u))
  let _ := Fintype.ofFinite G.ConnectedComponent
  have dim := D.finrank_range_add_finrank_ker
  rw [ran,ker,finrank_span_singleton nz,finrank_pi,← Nat.card_eq_fintype_card] at dim
  exact dim

end

/-- Equation (F.4) (Cographic rank). In Step 3 of the proof of Lemma F.7, assume
the final configuration and a connected loopless Γ₀ on the host labels whose
integral tensions are exactly the integral kernel. Deleting A counts all components,
including isolated vertices, in the formula for rank(A). -/
theorem cographicRank {b : Block} (K : Configuration b) (final : NoneBelow (overQ K.H.C) 3)
    {v : ℕ} (Γ₀ : ArcEndpoints (Fin v) (Fin K.H.h))
    (connected : Γ₀.Connected) (loopless : Γ₀.Loopless)
    (tensions : ∀ x, K.H.C *ᵥ x = 0 ↔
      ∃ φ : Fin v → ℤ, ∀ c, x c = φ (Γ₀.head c) - φ (Γ₀.tail c))
    (A : Finset (Fin K.H.h)) :
    let r : ℤ := rankOf (overQ K.H.C) A
    r = (A.card : ℤ) - finrank ℚ (supportedKernel K.H A) ∧
    r = (A.card : ℤ) + 1 - Nat.card (deleteArcs Γ₀ A).ConnectedComponent := by
  clear final loopless
  have dim := cographicRank_aux_nullity K.H A
  have comp := cographicRank_aux_components K.H Γ₀ connected tensions A
  dsimp only
  constructor <;> omega

end GroupOptimization.DeltaModularIP
end
