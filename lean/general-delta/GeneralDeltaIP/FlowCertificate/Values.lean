import GeneralDeltaIP.FlowCertificate.Shore

/-! # Decoding the price vector, edge losses and the individual cut masks -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Cone.Tariff

open Finset Matrix
open scoped Classical

open Stable GroupSFM GroupSFM.Machine GroupConstrainedIP TrimodularIP.Margin

variable {Ω : Type} {E : Env Ω} {n m : Ω → ℕ} {src : Ω → Value}
  {f : ∀ i, Fin (m i) → Dart (Fin (n i))} {c : ∀ i, Fin (m i) → ℤ}

variable {x : ∀ i, Col (Fin (n i)) (Fin (m i)) → ℤ} {e : ∀ i, Fin (m i)}

theorem priceCode (hn : SP E (fun i ↦ .idx (n i)))
    (z : SP E (fun i ↦ (cN (n i) (m i)).weights (x i))) :
    SP E (fun i ↦ .integerVector (price (x i))) := by
  refine hn.vector fun D h v ↦ ?_
  exact readKey (E := D) (fun i ↦ cN (n i.1) (m i.1)) (fun i ↦ .inr (.inl i.2))
    (z.pull h) ((Run.one D).add v)

theorem heightCode (hn : SP E (fun i ↦ .idx (n i))) (hm : SP E (fun i ↦ .idx (m i)))
    (z : SP E (fun i ↦ (cN (n i) (m i)).weights (x i))) :
    SP E (fun i ↦ .integerVector (height (x i))) := by
  refine hm.vector fun D h j ↦ ?_
  have key := (Run.one D).add ((hn.pull h).add
    (((hm.mul hn).pull h).add ((hm.pull h).packIndex j j)))
  have val := readKey (E := D) (fun i ↦ cN (n i.1) (m i.1))
    (fun i ↦ .inr (.inr (.inr (i.2,i.2)))) (z.pull h) key
  exact val.negQ.congr fun _ ↦ by simp [height,charge]

theorem levelCode (hn : SP E (fun i ↦ .idx (n i)))
    (z : SP E (fun i ↦ (cN (n i) (m i)).weights (x i)))
    (j : SP E (fun i ↦ .idx (e i).val)) :
    SP E (fun i ↦ .integerVector (level (x i) (e i))) := by
  refine hn.vector fun D h v ↦ ?_
  exact readKey (E := D) (fun i ↦ cN (n i.1) (m i.1))
    (fun i ↦ .inr (.inr (.inl (e i.1,i.2)))) (z.pull h)
    ((Run.one D).add ((hn.pull h).add ((hn.pull h).packIndex (j.pull h) v)))

theorem cutCode {v : ∀ i, Fin (n i)} (table : SP E (fun i ↦ .integerVector (level (x i) (e i))))
    (key : SP E (fun i ↦ .idx (v i).val)) :
    SP E (fun i ↦ .mask (cut (x i) (e i) (level (x i) (e i) (v i)))) := by
  refine table.len.mask fun _ h w ↦ ?_
  exact (((table.entry key).pull h).leQ ((table.pull h).entry w)).iff fun _ ↦ by simp [cut]

end GroupOptimization.GeneralDeltaIP.Flow.Cone.Tariff
