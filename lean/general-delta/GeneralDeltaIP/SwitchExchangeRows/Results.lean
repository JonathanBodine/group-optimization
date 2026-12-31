import GeneralDeltaChallenges.SwitchStrip
import GeneralDeltaIP.Binary.Duality

/-! # Applying an invertible change of row coordinates -/

namespace GroupOptimization.GeneralDeltaIP.Switch

open Relations Binary Matrix Function Finset
open scoped Classical

theorem onto : Onto := by
  intro I V _ _ A
  have pairing (c : Bits I) (x : Bits V) :
      (∑ i, c i • A i) ⬝ᵥ x = c ⬝ᵥ applyRows A x := by
    simp only [sum_dotProduct,smul_dotProduct,smul_eq_mul]
    rfl
  constructor
  · intro ind y
    change y ∈ LinearMap.range (applyRows A)
    rw [← dual_dual (LinearMap.range (applyRows A))]
    refine mem_dual.mpr fun c hc ↦ ?_
    have rel : ∑ i, c i • A i = 0 := by
      apply dotProduct_eq_zero
      intro x
      rw [pairing,dotProduct_comm]
      exact mem_dual.mp hc _ ⟨x,rfl⟩
    rw [show c = 0 from funext (Fintype.linearIndependent_iff.mp ind _ rel),zero_dotProduct]
  intro surj
  refine Fintype.linearIndependent_iff.mpr fun c rel i ↦ ?_
  obtain ⟨x,hx⟩ := surj (Pi.single i 1)
  have h := pairing c x
  rw [rel,zero_dotProduct,hx,dotProduct_single,mul_one] at h
  exact h.symm

private theorem by_columns {I V : Type} [Fintype V] (A C : I → Bits V)
    (M : Bits I →ₗ[ZMod 2] Bits I)
    (eq : ∀ v, M (fun i ↦ C i v) = fun i ↦ A i v) (x : Bits V) :
    M (applyRows C x) = applyRows A x := by
  have cols (B : I → Bits V) : applyRows B x = ∑ v, x v • (fun i ↦ B i v) := by
    funext i
    rw [Finset.sum_apply]
    exact dotProduct_comm (B i) x
  rw [cols,cols,map_sum]
  exact sum_congr rfl fun v _ ↦ by rw [map_smul,eq]

theorem exchangeRows : ExchangeRows := by
  intro I V _ _ A S M bij even ind
  let e := LinearEquiv.ofBijective M bij
  let C (i : I) (v : V) := e.symm (fun j ↦ A j v) i
  have cols (v : V) : M (fun i ↦ C i v) = fun i ↦ A i v :=
    e.apply_symm_apply _
  have eq := by_columns A C M cols
  refine ⟨C,?_,?_,eq⟩
  · have zero : applyRows A 1 = 0 := by
      funext i
      change A i ⬝ᵥ (1 : Bits V) = 0
      simpa [dotProduct] using even i
    have vanish := bij.1 ((eq 1).trans (zero.trans (map_zero M).symm))
    intro i
    have h : C i ⬝ᵥ (1 : Bits V) = 0 := congrFun vanish i
    simpa [dotProduct] using h
  apply (onto _).mpr
  intro y
  obtain ⟨x,hx⟩ := (onto _).mp ind (M y)
  exact ⟨x,bij.1 ((by_columns (restrictions A S) (restrictions C S) M
    (fun v ↦ cols v.val) x).trans hx)⟩

end GroupOptimization.GeneralDeltaIP.Switch
