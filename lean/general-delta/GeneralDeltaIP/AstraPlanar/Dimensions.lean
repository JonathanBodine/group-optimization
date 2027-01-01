import GeneralDeltaChallenges.AstraPlanarNetworks
import GeneralDeltaIP.Paper6.PlanarSolve

/-! # Lexicographic base point and dimensions of the expanded networks -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Planar

open FlowScalar ResiduePatterns FlowPrivate Paper.S6.Tables Paper.S6.Planar GroupSFM GroupSFM.Machine
open GroupConstrainedIP
open scoped Classical
namespace Network
variable (D : Data)

open Finset

variable {T : Table} {L : Layout} {ρ : ℕ}

theorem first_key (L : Layout) : (data L).base 0 = L.l 0 + min L.p (L.d 0) := by
  have h : L.bucket (range L.p) 0 = range (min L.p (L.d 0)) := by
    ext i
    rw [Layout.bucket,mem_filter,mem_range,mem_range,Layout.block]
    split_ifs <;> simp <;> omega
  change L.l _ + ((L.bucket (range L.p) 0).card : ℤ) = _
  rw [h,card_range]

theorem second_key (L : Layout) :
    (data L).base 1 = L.l 1 + min (L.p-L.d 0) (L.d 1) := by
  have h : L.bucket (range L.p) 1 = Ico (L.d 0) (min L.p (L.d 0 + L.d 1)) := by
    ext i
    rw [Layout.bucket,mem_filter,mem_range,mem_Ico,Layout.block]
    split_ifs <;> simp <;> omega
  change L.l _ + ((L.bucket (range L.p) 1).card : ℤ) = _
  rw [h,Nat.card_Ico]
  omega

theorem lexicographic (h : L.Fits T) (q : Triple) (g : L.inside q) :
    q 0 ≤ (data L).base 0 ∧ (q 0 = (data L).base 0 → q 1 ≤ (data L).base 1) := by
  have a := g.2 0
  have b := g.2 1
  have c := (g.2 2).1
  have s : q 0 + q 1 + q 2 = 0 := g.1
  have t := h.balanced
  unfold Layout.upper at a b
  rw [first_key,second_key]
  omega

theorem sizes (h : L.Fits T) (d : ∀ i, L.d i ≤ 2*ρ) :
    (triangle (data L)).small ρ ∧ (corners (data L)).small ρ := by
  have sum : L.p + L.m ≤ 6*ρ := by
    rw [h.size]
    have := d 0
    have := d 1
    have := d 2
    omega
  have sm : L.p*L.m ≤ 9*ρ^2 := by
    nlinarith [Nat.mul_le_mul sum sum,sq_nonneg ((L.p : ℤ) - L.m)]
  unfold Paper.S6.Planar.Graph.small
  change (Fintype.card (Fin (3+L.p*(L.m*2))) ≤ _ ∧
    Fintype.card (Fin (L.p*(L.m*3)) ⊕ Fin 3) ≤ _) ∧
    Fintype.card (Fin (L.p+1) × Fin (L.m+1) ⊕ Fin 3) ≤ _ ∧
    Fintype.card ((Fin (L.p*(L.m*3)) ⊕ Fin 3) ⊕ Fin L.m ⊕ Fin L.p) ≤ _
  simp only [Fintype.card_prod,Fintype.card_fin,Fintype.card_sum]
  constructor <;> constructor <;> nlinarith

end Network

end GroupOptimization.GeneralDeltaIP.Astra.Planar
