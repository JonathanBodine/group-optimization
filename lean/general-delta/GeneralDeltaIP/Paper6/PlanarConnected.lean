import GeneralDeltaIP.Paper6.PlanarFlow

/-! # Each split cell is joined to an exterior terminal along its row -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Planar

open Finset FlowScalar ResiduePatterns FlowPrivate GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical


variable (L : Layout)

theorem body_const (a : Fin (3+L.n) → ℤ) (base : ℤ)
    (ht : ∀ i : Fin 3, a (i.castAdd L.n) = base)
    (he : ∀ j, a (L.gadget.tail j) = a (L.gadget.head j)) :
    ∀ v, a v = base := by
  let z := fun u ↦ a (L.addr u)
  have edge (e : Arc L.p L.m) : z (tail e) = z (head e) := by
    simpa [z,Layout.gadget] using he (arcId L.p L.m e)
  have row (r : Fin L.p) (k : ℕ) (hk : k < L.m) (b : Bool) :
      z (.inr (b,r.val,k)) = base := by
    induction k generalizing b with
    | zero =>
      have first := edge (r,⟨0,hk⟩,0)
      have gate := edge (r,⟨0,hk⟩,2)
      simp [tail,head,west] at first gate
      have eq : z (.inr (false,r.val,0)) = base := first.symm.trans (ht _)
      cases b
      · exact eq
      exact gate.symm.trans eq
    | succ k ih =>
      have first := edge (r,⟨k+1,hk⟩,0)
      have gate := edge (r,⟨k+1,hk⟩,2)
      simp [tail,head,west] at first gate
      have eq := first.symm.trans (ih (by omega) true)
      cases b
      · exact eq
      exact gate.symm.trans eq
  intro v
  induction v using Fin.addCases with
  | left i => exact ht i
  | right i =>
    obtain ⟨⟨r,c,b⟩,rfl⟩ := (cellId L.p L.m).surjective i
    rw [← L.addr_at b r c]
    exact row r c c.isLt b

theorem flow_connected : (data L).flow.connected := by
  intro y h
  have eq : ∀ e, y ((data L).flow.t e) = y ((data L).flow.h e) :=
    fun e ↦ (sub_eq_zero.mp (congrFun h e)).symm
  have all (v) : y v = y none := by
    cases v with
    | none => rfl
    | some v =>
      exact body_const L (y ∘ some) (y none) (fun i ↦ (eq (.inr i)).symm)
        (fun j ↦ eq (.inl j)) v
  exact fun u v ↦ (all u).trans (all v).symm

theorem compact_connected : (data L).compact.connected := by
  intro y h
  have eq : ∀ e, y ((data L).compact.t e) = y ((data L).compact.h e) :=
    fun e ↦ (sub_eq_zero.mp (congrFun h e)).symm
  have all (v) : y v = y none := by
    cases v with
    | none => rfl
    | some v =>
      have ht (i : Fin 3) : y ((data L).collapse (i.castAdd (data L).n)) = y none := by
        simp [Data.collapse]
      have c := body_const L (y ∘ (data L).collapse) (y none) ht
        (fun j ↦ eq (.inl j)) (v.natAdd 3)
      change y ((data L).collapse (v.natAdd 3)) = y none at c
      simpa [Data.collapse] using c
  exact fun u v ↦ (all u).trans (all v).symm

end GroupOptimization.GeneralDeltaIP.Paper.S6.Planar
