import GeneralDeltaIP.PanelChart.Results
import GeneralDeltaIP.ThinLift.Transfer
import GeneralDeltaIP.ThinTransport.Results
import GeneralDeltaChallenges.PanelSites

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Terrain.Sorted

open Matrix Gain Terminals PortMap GroupSFM GroupSFM.Machine
open scoped Classical

variable {n t f q : ℕ} {S : Shore.Family n} {p : Fin n → ℕ}
    {D : Boards (Shore.Domain S) p} {F : PortMap.Panel n (n*3) f}
    {A : Matrix (Fin (n*3)) (Fin t) ℤ} {P : Fin n → Placement t}

namespace SiteProof

variable {R : Matrix (Fin (t+f)) (Fin n) ℤ}

private theorem splitReal (H : Matrix (Fin t) (Fin n) ℤ) (M : Matrix (Fin f) (Fin n) ℤ)
    (u : Fin (t+f) → ℝ) : realMatrix (stack H M)ᵀ *ᵥ u =
    realMatrix Hᵀ *ᵥ (u ∘ Fin.castAdd f) + realMatrix Mᵀ *ᵥ (u ∘ Fin.natAdd t) := by
  funext j
  simp only [realMatrix,mulVec,dotProduct,Matrix.map_apply,transpose_apply,Fin.sum_univ_add,
    PanelProof.stack_left,PanelProof.stack_right,Pi.add_apply,Function.comp_apply]

private theorem realSub (x y : Fin n → ℤ) :
    realGain (x-y) = realGain x - realGain y := by ext i; simp [realGain]

private theorem realEq (x y : Fin n → ℤ) (eq : realGain x = realGain y) : x = y :=
  funext fun i ↦ Int.cast_injective (α := ℝ) (congrFun eq i)

theorem normalize (ok : PanelInverse F A R) (z : Fin n → ℤ) :
    R *ᵥ ((panelChart F A R).proj *ᵥ z) = 0 := by
  change R *ᵥ ((1 - (stack (F.back A) F.M)ᵀ * R) *ᵥ z) = 0
  rw [mulVec_mulVec,Matrix.mul_sub,Matrix.mul_one,← Matrix.mul_assoc,ok.left,
    Matrix.one_mul,sub_self,zero_mulVec]

theorem fixed (ok : PanelInverse F A R) (z : Fin n → ℤ) :
    (panelChart F A R).proj *ᵥ ((panelChart F A R).proj *ᵥ z) =
    (panelChart F A R).proj *ᵥ z := by
  let B := (panelChart F A R).proj *ᵥ z
  change (1 - (stack (F.back A) F.M)ᵀ * R) *ᵥ B = B
  rw [sub_mulVec,one_mulVec,← mulVec_mulVec,show R *ᵥ B = 0 from normalize ok z,mulVec_zero,sub_zero]

theorem decompose (x z : Fin n → ℤ)
    (eq : (panelChart F A R).proj *ᵥ x = z) :
    ∃ v, (realMatrix F.M)ᵀ *ᵥ v =
      realGain (x - z - (F.back A)ᵀ *ᵥ ((R *ᵥ x) ∘ Fin.castAdd f)) := by
  change (1 - (stack (F.back A) F.M)ᵀ * R) *ᵥ x = z at eq
  rw [sub_mulVec,one_mulVec,← mulVec_mulVec] at eq
  have comb : x - z = (stack (F.back A) F.M)ᵀ *ᵥ (R *ᵥ x) := by rw [← eq,sub_sub_cancel]
  refine ⟨realGain (R *ᵥ x) ∘ Fin.natAdd t,?_⟩
  rw [realSub,comb,← real_image (stack (F.back A) F.M)ᵀ,← real_image (F.back A)ᵀ,splitReal]
  rw [show realGain ((R *ᵥ x) ∘ Fin.castAdd f) = realGain (R *ᵥ x) ∘ Fin.castAdd f from rfl,
    add_sub_cancel_left]
  rfl

theorem canonical (ok : PanelInverse F A R) {x z : Fin n → ℤ} (zero : R *ᵥ z = 0)
    {h : Fin t → ℤ} (mem : ∃ v, (realMatrix F.M)ᵀ *ᵥ v = realGain (x - z - (F.back A)ᵀ *ᵥ h)) :
    (panelChart F A R).proj *ᵥ x = z ∧ (R *ᵥ x) ∘ Fin.castAdd f = h := by
  obtain ⟨v,hv⟩ := mem
  let M := (stack (F.back A) F.M)ᵀ
  let y := Fin.append (realGain h) v
  have rep : realMatrix M *ᵥ y = realGain (x-z) := by
    rw [splitReal,show y ∘ Fin.castAdd f = realGain h from funext (Fin.append_left _ _),
      show y ∘ Fin.natAdd t = v from funext (Fin.append_right _ _),real_image]
    change _ + (realMatrix F.M)ᵀ *ᵥ v = _
    rw [hv,realSub,add_sub_cancel]
  have left : realMatrix R * realMatrix M = 1 := by
    unfold realMatrix
    rw [← Matrix.map_mul,show R * M = 1 from ok.left,Matrix.map_one _ (map_zero _) (map_one _)]
  have eq : realGain (R *ᵥ x) = y := by
    have e := congrArg (realMatrix R *ᵥ ·) rep
    rw [mulVec_mulVec,left,one_mulVec,real_image,mulVec_sub,zero,sub_zero] at e
    exact e.symm
  constructor
  · have comb : M *ᵥ (R *ᵥ x) = x - z := by
      apply realEq
      rw [← real_image,eq,rep]
    change (1 - M * R) *ᵥ x = z
    rw [sub_mulVec,one_mulVec,← mulVec_mulVec,comb,sub_sub_cancel]
  apply realEq
  exact (congrArg (· ∘ Fin.castAdd f) eq).trans (funext (Fin.append_left _ _))

theorem equations {J : Base} {B : Reading.Chart J.n}
    (space : Cap.rowSpace J.T = Cap.rowSpace B.proj)
    {x y : Fin J.n → ℤ} (eq : B.proj *ᵥ x = B.proj *ᵥ y) : J.T *ᵥ x = J.T *ᵥ y := by
  have h : B.proj *ᵥ (x-y) = 0 := by rw [mulVec_sub,eq,sub_self]
  rw [← sub_eq_zero,← mulVec_sub]
  exact int_combined_kernel_mono (space.le.trans le_sup_left) h h

end SiteProof
end GroupOptimization.GeneralDeltaIP.Terrain.Sorted
