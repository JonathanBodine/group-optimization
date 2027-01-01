import GeneralDeltaIP.AstraApprox.Plot
import GeneralDeltaIP.ShoreSound.Results
import GeneralDeltaIP.PortStart.Results

/-! # Theorem B. Recovering an exact graphic comparison for the coefficient space. -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Approx.Hub

open Matrix IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

open Finset Module Function Binary Saturation DisplayTree Shore
open Terminals (Frame)
open Replication PortMinor PortMap
open PortChart (Bin)
open Subdivision


variable {n r m b k g : ℕ} {L : Rational n} {V W : Space n} {S T : Shore.Family n}

variable {p : Fin n → ℕ} {D : Boards (Domain S) p}
    {e : Fin n ≃ Cells S} {F : PortMap.Panel n (n*3) m}

open private reading quiet from GeneralDeltaIP.ShoreCompatible.Results

theorem quietZero (ok : Correct L S D) (h : silentAt L W S) :
    coefficients Bin D (copies W (physical S)) = ⊥ := by
  refine eq_bot_iff.mpr ?_
  rintro _ ⟨_,⟨w,hw,rfl⟩,rfl⟩
  change pull Bin D (read Bin (physical S) w) = 0
  funext i
  rcases i with ⟨j,k⟩|i
  · exact h j (reading (D j) k) (quiet (ok j) k) w hw
  exact Empty.elim i

private theorem binaryRow (panel : panelMatches D (ports n) e F)
    (x : Fin n → ℤ) :
    (fun j ↦ ((x ᵥ* F.X) j : Bin)) = read Bin (ports n)
      (pull Bin D (read Bin e.symm (fun i ↦ (x i : Bin)))) := by
  let z := x ∘ e.symm
  have eq : x ᵥ* F.X = (pull ℤ D z) ∘ ports n := by
    funext j
    apply Int.cast_injective (α := ℚ)
    have a := congrFun (panel.2.1 fun i ↦ (x i : ℚ)) j
    have h := congrFun (pullCast ℚ D z) (ports n j)
    exact ((Int.castRingHom ℚ).map_vecMul F.X x j).trans (a.trans h.symm)
  rw [eq]
  exact funext fun i ↦ congrFun (pullCast Bin D z) (ports n i)

theorem binaryForward (panel : panelMatches D (ports n) e F)
    (A : Matrix (Fin r) (Fin n) ℤ) :
    Binary.rowSpace (A * F.X) = PortMap.code Bin D (ports n) (copies (Binary.rowSpace A) e.symm) := by
  unfold PortMap.code coefficients copies Binary.rowSpace
  simp only [Submodule.map_span,← Set.range_comp]
  apply congrArg (Submodule.span Bin)
  apply congrArg Set.range
  exact funext fun i ↦ binaryRow panel (A i)

private theorem graphic (ok : Correct L S D) (plot : Plot L V S g) :
    ∃ W, beta L W ≤ g ∧
      PortMap.code Bin D (ports n) (copies V (physical S)) = PortMap.code Bin D (ports n) (copies W (physical S)) ∧
      PathTest.IsGraphic (PortMap.code Bin D (ports n) (copies V (physical S))) := by
  obtain ⟨W,d,h⟩ := plot
  refine ⟨W,d,?_⟩
  rcases h with ⟨rfl,v⟩|⟨rfl,v⟩
  · obtain ⟨Y,_,a,z,hz⟩ := compatibleSpace _ _ _ _ ok v
    let u := Fintype.equivFin Y
    refine ⟨rfl,_,u ∘ a ∘ ports n,u ∘ z ∘ ports n,?_⟩
    rw [PortMap.code,hz,copies_tension,reindex_tension Bin (a ∘ ports n) (z ∘ ports n) u]
  have eq : PortMap.code Bin D (ports n) (copies (⊥ : Space n) (physical S)) = ⊥ := by
    simp [PortMap.code,copies,coefficients]
  rw [eq,PortMap.code,quietZero ok v,copies,Submodule.map_bot]
  refine ⟨rfl,1,fun _ ↦ 0,fun _ ↦ 0,?_⟩
  symm
  refine eq_bot_iff.mpr ?_
  rintro _ ⟨x,rfl⟩
  exact funext fun j ↦ sub_self _

theorem reducedPlot {s : ℕ} (H : Matrix (Fin r) (Fin n) ℤ) (A : Matrix (Fin s) (Fin n) ℤ)
    (ok : Correct (Cap.rowSpace H) S D) (phys : ⇑e.symm = physical S)
    (panel : panelMatches D (ports n) e F)
    (plot : Plot (Cap.rowSpace H) (Binary.rowSpace A) S g) :
    PathTest.IsGraphic (Binary.rowSpace (A * F.X)) ∧
    beta (Cap.rowSpace (H * F.X)) (Binary.rowSpace (A * F.X)) ≤ g := by
  obtain ⟨W,d,eq,gr⟩ := graphic ok plot
  rw [binaryForward panel,phys]
  refine ⟨gr,?_⟩
  rw [eq,← phys,forward _ _ _ panel]
  let L := Cap.rowSpace H
  have fit := fittedSpace _ _ _ ok e phys
  have val := fun i ↦ (ok i).1
  unfold beta at *
  rw [PortMap.code,PortMap.code,rho_copies (ports n).surjective,(compress val _ fit).2,
    rho_copies e.symm.surjective,modTwo_copies (ports n).surjective,saturated val _ fit,
    modTwo_copies e.symm.surjective]
  refine le_trans (Nat.add_le_add_right ?_ _) d
  exact (distance_map_le _ _ (read Bin (ports n))).trans
    (((near (K := Bin) (D := D) (Y := Empty)).2 _ _).trans (distance_map_le _ _ (read Bin e.symm)))

end GroupOptimization.GeneralDeltaIP.Astra.Approx.Hub
