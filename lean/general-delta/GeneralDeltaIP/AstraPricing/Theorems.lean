import GeneralDeltaIP.AstraPricing.Compiled
import GeneralDeltaIP.AstraPricing.Search

/-! # The oracle guarantees with no advance bound on the successful modulus -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Pricing

open Matrix Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

theorem exactSlices : ExactSlices := by
  intro k
  obtain ⟨d,r⟩ := Job.compiled k
  refine ⟨Job.policy,d,r,?_⟩
  intro J X h b oracle o
  have unit : ∀ i (m : ℕ) a, 1 ≤ m → m ≤ 1 → J.best (J.filter X m) a (oracle i a) := by
    intro i m a p q
    rw [le_antisymm q p,Job.unit]
    exact o _ _
  obtain ⟨j,A,c,t,w,run,_,s,l,u,_,calls,_,z,cost⟩ :=
    Job.search d h (Job.all_prices b) (fun _ ↦ true) (fun _ _ ↦ rfl) false
      (fun v ↦ (lt_irrefl _ v).elim) (fun i _ ↦ oracle i) unit 0 1 []
      (by simp [Job.Record]) le_rfl le_rfl
  have hj : j = 1 := le_antisymm u l
  have ht := z rfl
  subst j t
  have hc : c ≤ 1 + J.levels X := by omega
  refine ⟨A,c,w,run,s,hc,?_⟩
  simpa [Job.budget,add_assoc] using cost.trans (Nat.mul_le_mul_right _ hc)

theorem leastModulus : LeastModulus := by
  intro k
  obtain ⟨d,r⟩ := Job.compiled k
  refine ⟨Job.policy,d,r,?_⟩
  intro J X h M hm b test ht oracle o
  obtain ⟨j,A,c,t,w,run,cert,s,l,u,e,calls,tests,_,cost⟩ :=
    Job.search d h b test (fun x ↦ (ht x).mpr) true (fun _ x ↦ (ht x).mp) oracle o 0 1 []
      (by simp [Job.Record]) le_rfl hm
  have hc : c ≤ J.levels X + j := by omega
  exact ⟨j,A,c,t,w,run,cert,s,l,u,e,hc,by omega,cost.trans (Nat.mul_le_mul_right _ hc)⟩

end GroupOptimization.GeneralDeltaIP.Astra.Pricing
