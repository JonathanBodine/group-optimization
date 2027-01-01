import GeneralDeltaIP.AstraApprox.Lift

/-! # Theorem B. Reconstructing a frame without increasing any of the three budgets. -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Approx.Hub

open Matrix IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

open Finset Module Function Binary Saturation DisplayTree Shore
open Terminals (Frame)
open Replication PortMinor PortMap
open PortChart (Bin)
open Terminals ThreeRead


variable {n r m b k g : ℕ} {L : Rational n} {V W : Space n} {S T : Shore.Family n}

def frame {t : ℕ} (S : Shore.Family n) (F : PortMap.Panel n (n*3) m)
    (A : Matrix (Fin (n*3)) (Fin t) ℤ) :=
  Terminals.make S F.M (F.back A) (rows A)

def nearFrame (L : Rational n) (q : ℕ) (B : Frame n) :=
  B.Valid q ∧ Cap.rho B.space ≤ 2^q ∧ ThreeRead.dyadic B.space ∧ distance L B.space ≤ q

def goodFrame (L : Rational n) (g : ℕ) (y : Value) :=
  ∃ (B : Frame n) (q : ℕ), y = B.encode ∧ q ≤ scale * g ∧ nearFrame L q B

open private allowed_of_respects from GeneralDeltaIP.PortFinish.Results

set_option maxHeartbeats 800000 in
theorem rebuildFrame {t q : ℕ} {p : Fin n → ℕ} {D : Boards (Domain S) p}
    {e : Fin n ≃ Cells S} {F : PortMap.Panel n (n*3) m}
    (H : Matrix (Fin r) (Fin n) ℤ) (A : Matrix (Fin (n*3)) (Fin t) ℤ)
    (part : Partition S) (ok : Correct (Cap.rowSpace H) S D)
    (phys : ⇑e.symm = physical S) (panel : panelMatches D (ports n) e F)
    (sol : SignedSolution (Cap.rowSpace (H * F.X)) A q) :
    nearFrame (Cap.rowSpace H) q (frame S F A) := by
  have val := fun i ↦ (ok i).1
  have fit := fittedSpace _ _ _ ok e phys
  let L := copies (Cap.rowSpace H) e.symm
  let σ := ports n
  rw [forward _ _ _ panel] at sol
  have undo : copies (PortMap.code ℚ D σ L) σ.symm = coefficients ℚ D L :=
    copies_leftInverse _ σ.apply_symm_apply
  have covered : PortMap.allowed ℚ D (copies (Actual.readings ℚ A) σ.symm) :=
    allowed_of_respects σ (by rw [undo]; exact (roundTrip val L fit).1) sol.exactAdd
  have layout := layoutOf S D e F A part val phys panel sol.simple covered
  have stacked := solid val σ e F A panel covered sol.simple sol.root
  have bound : bounded (rows A) q := pairBound A sol.packing fun j ↦ (layout.2.2.1 j).1
  refine ⟨describe _ _ _ _ part layout stacked.1 bound,?_⟩
  change Cap.rho (F.space A) ≤ 2^q ∧ dyadic (F.space A) ∧ distance _ (F.space A) ≤ q
  rw [backward σ e F panel A]
  refine ⟨?_,?_,?_⟩
  · rw [output,rho_copies e.surjective,(preserve val _ covered).2,
      rho_copies σ.symm.surjective]
    exact sol.cap
  · rw [output,dyadic,spectrum_copies e.surjective,(preserve val _ covered).1,
      spectrum_copies σ.symm.surjective]
    exact (powers A sol.simple sol.root).2
  have d := (distance_map_le _ _ (read ℚ σ.symm)).trans sol.near
  change distance (copies (PortMap.code ℚ D σ L) σ.symm)
    (copies (Actual.readings ℚ A) σ.symm) ≤ q at d
  rw [undo] at d
  have t := ((PortMap.near (D := D)).1 _ _).trans d
  rw [(roundTrip val L fit).2] at t
  have a := (distance_map_le _ _ (read ℚ e)).trans t
  change distance (copies L e) (output D σ e A) ≤ q at a
  rwa [show copies L e = Cap.rowSpace H from copies_leftInverse _ e.symm_apply_apply] at a

end GroupOptimization.GeneralDeltaIP.Astra.Approx.Hub
