import GeneralDeltaIP.AstraDisk.Systems
import GeneralDeltaIP.SignalEnds.Results

/-! # Equivalence of increment and potential systems -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Binary Relations Border Timed Signal
open scoped Classical

variable {R C S T : Type} {n m : ℕ}
    {P : Data R C S T} {Z : Set (R × Fin m)} {J : Set (C × Fin (m+1))}
    {p : Offset R T} {x : Bits R} {z : Bits T} {φ ψ : Fin (m+1) → Bits R}

def increments (φ : Fin (m+1) → Bits R) : Bits (R × Fin m) :=
  fun e ↦ φ e.2.castSucc e.1 + φ e.2.succ e.1

def lifted (a : Bits R) (ξ : Bits (R × Fin m)) (k : Fin (m+1)) := a + partialSum ξ k

lemma increments_lifted (a : Bits R) (ξ : Bits (R × Fin m)) :
    increments (lifted a ξ) = ξ := by
  funext e
  unfold increments lifted
  rw [Pi.add_apply,Pi.add_apply]
  rw [show ∀ u v w : ZMod 2, u + v + (u + w) = v + w by decide]
  exact (integrateStep (fun k ↦ ξ (e.1,k))).2 e.2

lemma lifted_zero (a : Bits R) (ξ : Bits (R × Fin m)) : lifted a ξ 0 = a := by
  ext i
  simp [lifted,partialSum]

lemma lifted_increments (φ : Fin (m+1) → Bits R) :
    lifted (φ 0) (increments φ) = φ := by
  funext k i
  induction k using Fin.induction with
  | zero => rw [lifted_zero]
  | succ j ih =>
    have h := congrFun (increments_lifted (φ 0) (increments φ)) (i,j)
    simp only [increments,ih] at h
    exact add_left_cancel h

variable [Fintype R] [Fintype T]

lemma layer_iff (P : Data R C S T) (p : Offset R T)
    (x : Bits R) (z : Bits T) (ξ : Bits (R × Fin m)) :
    layerRules P p Z J x z (lifted (p x z) ξ) ↔ x = totals ξ ∧ system P Z J z ξ := by
  have vertical (i : R) (l : Fin m) :
      lifted (p x z) ξ l.castSucc i = lifted (p x z) ξ l.succ i ↔ ξ (i,l) = 0 := by
    rw [show ∀ a b : ZMod 2, a = b ↔ a+b = 0 by decide]
    exact iff_of_eq (congrArg (· = 0) (congrFun (increments_lifted (p x z) ξ) (i,l)))
  have last : lifted (p x z) ξ (Fin.last m) = p x z + x ↔ x = totals ξ :=
    by change p x z + totals ξ = _ ↔ _; rw [add_right_inj,eq_comm]
  unfold layerRules
  rw [and_iff_right (lifted_zero _ _),last]
  apply and_congr_right
  rintro rfl
  have cancel (k) : lifted (p (totals ξ) z) ξ k + p (totals ξ) z = partialSum ξ k := by
    funext i
    exact (show ∀ u v : ZMod 2, u + v + u = v by decide) _ _
  simp only [system,vertical,value,cancel,Prod.forall]

lemma layer_to_system (h : layerRules P p Z J x z φ) :
    x = totals (increments φ) ∧ system P Z J z (increments φ) := by
  apply (layer_iff P p x z _).mp
  rw [← h.1,lifted_increments]
  exact h

lemma layerNonzero [Fintype C] (good : admissible P) (free : Zᶜ.Nonempty)
    (sol : ∀ z, ∃! x, ∃ φ, layerRules P p Z J x z φ)
    (unique : ∀ x z φ ψ, layerRules P p Z J x z φ → layerRules P p Z J x z ψ → φ = ψ) :
    ∃ x z φ, layerRules P p Z J x z φ ∧ evaluate P.out x ≠ 0 := by
  have ok {u} {z} (hu : system P Z J z u) :
      layerRules P p Z J (totals u) z (lifted (p (totals u) z) u) :=
    (layer_iff _ _ _ _ _).mpr ⟨rfl,hu⟩
  have inc (z) : ∃! u, system P Z J z u := by
    obtain ⟨x,⟨φ,hφ⟩,only⟩ := sol z
    refine ⟨increments φ,(layer_to_system hφ).2,?_⟩
    intro u hu
    have h := ok hu
    have eq := only (totals u) ⟨_,h⟩
    rw [eq] at h
    exact (increments_lifted _ u).symm.trans (congrArg increments (unique _ _ _ _ h hφ))
  obtain ⟨z,ξ,hξ,nz⟩ := systemNonzero good free inc
  exact ⟨_,_,_,ok hξ,nz⟩

end GroupOptimization.GeneralDeltaIP.Astra.Disk
