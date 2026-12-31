import GeneralDeltaIP.FiberCost.Bounds
import TrimodularIP.SearchCode.Compose

/-! # Removing the objective width restriction on exact pricing -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Gain

open GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates Pricing
open TrimodularIP.Margin TrimodularIP.PriceReduction

namespace FiberCost

variable {Ω : Type} {src : Ω → Value}

/-- Read the cutoff from the array length. The empty array needs no
compression and the positive branch uses the units in the task header. -/
theorem compress {n : Ω → ℕ} {c : ∀ i, Fin (n i) → ℤ}
    (seed : Binary src (fun _ ↦ Seed.seed true))
    (arg : Binary src (fun i ↦ .integerVector (c i))) :
    Binary src (fun i ↦ .integerVector (weights (c i))) := by
  refine Binary.split (C := fun i ↦ n i = 0) (Act.empty (Act.len arg)) ?_ ?_
  · exact (arg.pull Subtype.val).congr fun i ↦ by
      rw [weights, ite_eq_left i.property]
  let π := Subtype.val (p := fun i ↦ ¬ n i = 0)
  refine Binary.map (seed.pull π) (arg.pull π) fun D hw ↦ ?_
  have hp (i : {i // ¬ n i = 0}) : 0 < n (π i) := Nat.pos_of_ne_zero i.property
  have short := roundCode hw (hw.len.add (.one D)) hp (fun _ ↦ Nat.succ_pos _)
  exact short.congr fun i ↦ by rw [weights, ite_eq_right i.property]

/-- Reuse the complete answer, including the tag for an empty fiber. -/
theorem solve {J : Ω → Task} (h : ExactCode J) {Ξ : Type} (π : Ξ → Ω)
    (I : ∀ i, Box (J (π i)).n) (c : ∀ i, Fin (J (π i)).n → ℤ) :
    Procedure (fun i ↦ (J (π i)).query (I i) (c i))
      (fun i ↦ (J (π i)).optimal (I i) (c i)) := by
  obtain ⟨k, hk⟩ := degree
  obtain ⟨q, d, e, run⟩ := h k
  let x := fun i ↦ (J (π i)).query (I i) (c i)
  let a := fun i ↦ weights (c i)
  have arg : Binary x x := Binary.arg _ _
  have query : Binary x (fun i ↦ (J (π i)).query (I i) (a i)) :=
    arg.fst.pair (arg.snd.fst.pair (compress (c := c) arg.fst.fst arg.snd.snd))
  have short : Procedure (fun i ↦ (J (π i)).query (I i) (a i))
      (fun i ↦ (J (π i)).optimal (I i) (a i)) :=
    ⟨q, d, e, fun i ↦ run (π i) (I i) (a i) (hk _ (c i))⟩
  exact (short.pre query).mono fun i ↦ correct (J (π i)) (I i) (c i)

end FiberCost

theorem costReduction : CostReduction := by
  intro Ω J h
  let X := Σ i : Ω, Box (J i).n × (Fin (J i).n → ℤ)
  obtain ⟨q, d, e, run⟩ := FiberCost.solve h (fun i : X ↦ i.1)
    (fun i ↦ i.2.1) (fun i ↦ i.2.2)
  exact ⟨q, d, e, fun i I c ↦ run ⟨i, I, c⟩⟩

end GroupOptimization.GeneralDeltaIP.Gain
