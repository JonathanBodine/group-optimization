import GeneralDeltaIP.FlowTariff.Input

/-! # Decoding the exposed direction in the original edge order -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Cone.Tariff

open Finset Matrix
open scoped Classical

open Stable GroupSFM GroupSFM.Machine GroupConstrainedIP TrimodularIP.Margin

variable {Ω : Type} {E : Env Ω} {n m : Ω → ℕ} {src : Ω → Value}
  {f : ∀ i, Fin (m i) → Dart (Fin (n i))} {c : ∀ i, Fin (m i) → ℤ}

theorem readKey {I : Ω → Type} (L : ∀ i, Stable.Numbering (I i)) {x : ∀ i, I i → ℤ}
    (j : ∀ i, I i) (val : SP E (fun i ↦ (L i).weights (x i)))
    (key : SP E (fun i ↦ (L i).key (j i))) :
    SP E (fun i ↦ .rat (x i (j i))) :=
  (val.entry (j := fun i ↦ (L i).e.symm (j i)) key).congr fun i ↦
    by simp only [Equiv.apply_symm_apply]

theorem rateCode {x : ∀ i, Col (Fin (n i)) (Fin (m i)) → ℤ}
    (v : SP E (fun i ↦ (cN (n i) (m i)).weights (x i))) :
    SP E (fun i ↦ .rat (rate (x i) : ℤ)) :=
  readKey (fun i ↦ cN (n i) (m i)) (fun _ ↦ .inl 0) v (Run.zero E)

theorem usageCode {y : ∀ i, Row (Fin (m i)) → ℤ} (hm : SP E (fun i ↦ .idx (m i)))
    (v : SP E (fun i ↦ (rN (m i)).weights (y i))) :
    SP E (fun i ↦ .integerVector (usage (y i))) := by
  refine hm.vector fun D l j ↦ ?_
  exact readKey (E := D) (fun i ↦ rN (m i.1)) (fun i ↦ .inr (.inl i.2)) (v.pull l)
    ((Run.const D 2).add j)

theorem extractCode {a : Ω → ℤ} {z : ∀ i, Fin (m i) → ℤ}
    (r : SP E (fun i ↦ .rat (a i))) (p : SP E (fun i ↦ .integerVector (z i))) :
    SP E (fun i ↦ .integerVector (extract (z i) (a i))) := by
  refine p.len.vector fun D l j ↦ ?_
  have zero := Run.zeroQ D
  have yes := (((r.pull l).ltQ zero).conj (zero.ltQ ((p.pull l).entry j)))
  exact (yes.ite (Run.oneQ D) zero).congr fun i ↦ by simp [extract,apply_ite Value.rat]

end GroupOptimization.GeneralDeltaIP.Flow.Cone.Tariff
