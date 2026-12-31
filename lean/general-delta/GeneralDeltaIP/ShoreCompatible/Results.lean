import GeneralDeltaChallenges.ShoreBlocks
import GeneralDeltaIP.PortReadBlock.Results
import GeneralDeltaIP.Regularity.Lift

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Shore

open Matrix Binary PortMinor Saturation PortMap Replication DisplayTree Subdivision
open PortChart (Bin)

variable {n r : ℕ}

private theorem privateTU {T : Matrix (Fin r) (Fin n) ℤ} {a b : Fin n → ℤ}
    {x y : Fin 0 → ℚ} (given : Given T a b x y) : T.IsTotallyUnimodular := by
  cases given with
  | none tu _ => exact tu
  | edge _ _ tu _ => exact tu.submatrix Fin.succ id
  | pair _ _ _ _ tu _ => exact tu.submatrix (fun i : Fin r ↦ i.succ.succ) Sum.inl

private def reading (B : Board (Fin n) r) (j : Fin 3) : (Fin n → Bin) →ₗ[Bin] Bin where
  toFun w :=
    let x := w ⬝ᵥ (fun k ↦ (B.x k : Bin))
    let y := w ⬝ᵥ (fun k ↦ (B.y k : Bin))
    ![x,y,x+y] j
  map_add' := by
    intro x y
    fin_cases j <;> simp [add_dotProduct]
    abel
  map_smul' := by
    intro s x
    fin_cases j <;> simp [smul_dotProduct, mul_add]

private theorem quiet {B : Board (Fin n) r} {Q P : Submodule ℚ (Fin n → ℚ)}
    (h : PortChart.realizes B Q P) (j : Fin 3) (w : Fin n → Bin) (hw : w ∈ modTwo Q) :
    reading B j w = 0 := by
  have tu := privateTU (h.1.model (0 : Fin 0 → ℚ) 0 (fun _ ↦ rfl) (fun _ ↦ rfl))
  have eq : Cap.rowSpace B.T = Q := h.2.1
  rw [← eq, (tu_lift tu).2] at hw
  obtain ⟨left,right⟩ := private_zero (K := Bin) h.1 hw
  fin_cases j <;> simp [reading,left,right]

theorem compatibleSpace : Compatible := by
  rintro n S p D L W correct ⟨V,fin,R,view⟩
  choose a z law using fun i j ↦ view.read i (reading (D i) j) (quiet (correct i) j)
  let u : Ports (Fin n) Empty → V := Sum.elim (Function.uncurry a) Empty.elim
  let v : Ports (Fin n) Empty → V := Sum.elim (Function.uncurry z) Empty.elim
  have eq (w x) (h : R w x) :
      pull Bin D (read Bin (physical S) w) = diff Bin u v x := by
    funext e
    rcases e with ⟨i,j⟩ | e
    · exact law i j w x h
    exact Empty.elim e
  refine ⟨V,fin,u,v,?_⟩
  apply le_antisymm
  · rintro _ ⟨_,⟨w,hw,rfl⟩,rfl⟩
    obtain ⟨x,h⟩ := (view.covers w).mp hw
    exact ⟨x,(eq w x h).symm⟩
  rintro _ ⟨x,rfl⟩
  obtain ⟨w,h⟩ := view.extendsTo x
  exact ⟨_,⟨w,(view.covers w).mpr ⟨x,h⟩,rfl⟩,eq w x h⟩

end GroupOptimization.GeneralDeltaIP.Shore
