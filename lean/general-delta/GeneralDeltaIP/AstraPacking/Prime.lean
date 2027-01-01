import GeneralDeltaIP.AstraPacking.Induction
import GeneralDeltaIP.Paper7.Packing

/-! # Integer values nonzero modulo a coprime prime -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraPacking.Word
open Matrix Finset Gain
open scoped Classical

variable {N h n e b l : ℕ} {G : Type} [AddCommGroup G]
  {T : Matrix (Fin h) (Fin N) ℤ}
open Paper.S7

def values (p : ℕ) (c : Fin N → ℤ) : (Fin N → ℤ) →+ ZMod p where
  toFun x := ((c ⬝ᵥ x : ℤ) : ZMod p)
  map_zero' := by simp
  map_add' _ _ := by simp [dotProduct_add]

theorem primeBound (h : WordBound) : PrimeBound := by
  intro q p prime
  letI : Fact p.Prime := ⟨prime⟩
  obtain ⟨b,bound⟩ := h (q*p)
  refine ⟨b,?_⟩
  intro G _ _ card cop N h T tu γ c vanish
  let f := γ.prod (values p c)
  let H : AddSubgroup (G × ZMod p) := (AddMonoidHom.snd G (ZMod p)).ker
  have size : Fintype.card (G × ZMod p) ≤ q*p := by
    rw [Fintype.card_prod,ZMod.card]
    exact Nat.mul_le_mul_right p card
  have groups : ContainsGroups (spectrum T f) H := by
    intro K sub y hy
    obtain ⟨x,hx,eq⟩ := sub (K.nsmul_mem hy (Fintype.card G))
    have eq₁ : γ x = Fintype.card G • y.1 := congrArg Prod.fst eq
    have eq₂ : ((c ⬝ᵥ x : ℤ) : ZMod p) = Fintype.card G • y.2 := congrArg Prod.snd eq
    rw [card_nsmul_eq_zero] at eq₁
    rw [vanish x hx eq₁,Int.cast_zero,nsmul_eq_mul,eq_comm] at eq₂
    have nz : (Fintype.card G : ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff _ _).mp cop
    exact (mul_eq_zero.mp eq₂).resolve_left nz
  obtain ⟨_,_,cp⟩ := circuitPacking 0
  intro I _ x w ok nn load
  refine bound size T tu f H groups x w (fun i ↦ ⟨⟨(cp T tu).1 _ (ok i).1,(ok i).1.1⟩,?_⟩)
    nn load
  exact fun hit ↦ (ok i).2 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hit)

end GroupOptimization.GeneralDeltaIP.AstraPacking.Word
