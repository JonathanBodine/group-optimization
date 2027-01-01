import GeneralDeltaChallenges.AstraLevels
import GeneralDeltaIP.WingCopies.Circuit
import GeneralDeltaIP.WingSigns.Circuit
import GeneralDeltaIP.WingSpace.Joint

/-! # Claim 18.A. Restriction to signed copies keeps the terminal lists. -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Levels

open Matrix Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

open Finset Module Function Binary Systems Paper.S7 Terrain Gain
open Terminals (Frame)
open Shore

variable {n k m r q D L h B P : ℕ} {F : Terminals.Frame n} {T : Mat ℤ k n}
    {W : Mat ℤ r n} {π : Fin m → Fin n} {σ τ : Fin m → ℤ}

open GroupOptimization.GeneralDeltaIP.Flow

/-- Deletions are permitted. The surviving blocks can be indexed by one
representative copy each. Empty index slots reuse one of the lists. -/
theorem onCopies [Nonempty (Fin m)] (hF : Coupled F) (pack : F.packing q)
    (row : Cap.rowSpace T = F.space) (π : Fin m → Fin n) (sign : ∀ i, |τ i| = 1) :
    ∃ G : Frame m, Coupled G ∧ G.packing q ∧ Cap.rowSpace (copied T π τ) = G.space := by
  let i : Fin m → Fin n := fun j ↦ (hF.partition (π j)).choose
  let b : Fin n → Fin m := invFun i
  let G : Frame m := ⟨F.f,F.t,copied F.M π τ,copied F.P π τ,
    fun a ↦ univ.filter fun j ↦ b (i j) = a, F.sites ∘ i,F.neg ∘ i⟩
  refine ⟨G,⟨?_,?_,?_,?_⟩,?_,Flow.sign_joint (Flow.read_joint row π) τ⟩
  · intro j
    exact ⟨b (i j),mem_filter.mpr ⟨mem_univ _,rfl⟩,fun _ e ↦ (mem_filter.mp e).2.symm⟩
  · intro a
    obtain ⟨l,own⟩ := hF.privateRows a
    refine ⟨b l,?_⟩
    intro j absent
    have no : π j ∉ F.S l := by
      intro present
      have eq : i j = l := ((hF.partition _).choose_spec.2 l present).symm
      exact absent (mem_filter.mpr ⟨mem_univ _,congrArg b eq⟩)
    change F.M a (π j) * τ j = 0
    rw [own _ no,zero_mul]
  · exact SignedCopies.orient_tu (hF.tu.submatrix _ _) sign
  · intro a z circ supp
    have read : G.P *ᵥ z = F.P.submatrix id π *ᵥ (τ*z) := SignedCopies.orient_mul _ τ z
    rw [read]
    by_cases zero : F.P.submatrix id π *ᵥ (τ*z) = 0
    · exact ⟨0,Set.mem_insert _ _,0,Set.mem_insert _ _,by rw [zero, sub_zero]⟩
    have c := WingCopies.circuit (unsign_circuit sign circ) zero
    rw [WingCopies.reading]
    refine hF.exports (i a) _ c ?_
    intro l hl
    by_contra nz
    obtain ⟨j,rfl,ne⟩ := WingCopies.source nz
    have mem : j ∈ G.S a := by
      by_contra hj
      exact ne (by simp [supp j hj])
    have eq : b (i j) = a := (mem_filter.mp mem).2
    have same : i a = i j := eq ▸ invFun_eq ⟨j,rfl⟩
    apply hl
    rw [same]
    exact (hF.partition _).choose_spec.1
  intro d V dis bad
  refine pack V dis fun a bal ↦ bad a ?_
  obtain ⟨η,sg,agree⟩ := bal
  exact ⟨η,sg,fun j ↦ agree (i j)⟩

end GroupOptimization.GeneralDeltaIP.Astra.Levels
