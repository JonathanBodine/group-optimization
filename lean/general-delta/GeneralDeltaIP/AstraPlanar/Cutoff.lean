import GeneralDeltaIP.AstraPlanar.Changes

/-! # A counted dyadic cutoff for rational entries (12.2.iv) -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Planar

open Matrix Polyhedra Finset ResiduePatterns GroupConstrainedIP Ports
open Paper.S6.Tables
open scoped Classical

variable {G : Type} [AddCommGroup G] {C : Set (Entry G)}

open Flow.Tables.Limit

lemma scan_level {n} (w : Fin n → ℚ) (T : ℚ) (m : ℕ) :
    ∃ j ≤ m, (scan w T m).1 = T / 2^j := by
  induction m generalizing T with
  | zero => exact ⟨0,le_rfl,by simp [scan]⟩
  | succ m ih =>
    rw [scan]
    split
    · exact ⟨0,by omega,by simp⟩
    obtain ⟨j,u,v⟩ := ih (T/2)
    exact ⟨j+1,by omega,by dsimp; rw [v,pow_succ]; field_simp⟩

lemma Exchange.cutoff (h : Exchange C) (v : Valid C) : OneCutoff C := by
  intro f c T pos w nonneg m size e z R
  let g := fun i ↦ w (e i)
  obtain ⟨k,ok⟩ := gap univ g T pos (m := m) (by simpa using size)
  obtain ⟨low,high,cost,free⟩ := scan_ok g T pos m
    ⟨k.val,by omega,fun i ↦ ok i (mem_univ _)⟩
  have low' : T / 2^m ≤ z.1 := low
  have high' : z.1 ≤ T := high
  have skip (x) (u : x ∈ C) (l : w x ≤ 2*z.1) : w x ≤ z.1 := by
    obtain ⟨i,eq⟩ := e.surjective ⟨x,u⟩
    have eg : g i = w x := congrArg w (congrArg Subtype.val eq)
    rw [← eg] at l ⊢
    exact free i l
  refine ⟨scan_level g T m,?_,?_,fun _ x ↦ ⟨x.1,x.2.trans low'⟩,
    fun _ x ↦ ⟨x.1,x.2.trans high'⟩⟩
  · have b : z.2 ≤ m*(2*C.ncard+3) := cost
    nlinarith [Nat.mul_le_mul_left m size]
  apply h.retain v
  intro x _ y _ u mu r mr px py _ eq le
  apply skip u mu
  have e' := congrArg f eq
  rw [map_add,map_add] at e'
  have a := nonneg r mr
  simp only [w,tilt] at px py a ⊢
  linarith

end GroupOptimization.GeneralDeltaIP.Astra.Planar
