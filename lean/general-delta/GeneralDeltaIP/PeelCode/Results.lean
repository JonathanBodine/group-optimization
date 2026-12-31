import GeneralDeltaIP.PeelCode.Update

/-! # Bounded storage throughout the path extraction loop -/

namespace GroupOptimization.GeneralDeltaIP.Stable.Peel

open Finset GroupSFM.Machine RationalTape
open scoped Classical

private theorem size_le {x y : ℤ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    ratSize (x : ℚ) ≤ ratSize (y : ℚ) := by
  have le : x.natAbs ≤ y.natAbs := by omega
  simp only [ratSize, Rat.num_intCast, Rat.den_intCast]
  exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.size_le_size le) _) _

private theorem residual_width (res : Residual) {m : ℕ} {z : Fin m} {k : ℤ}
    {f : Node (Fin m) → Node (Fin m) → ℤ} (flow : Flow f z k) (j : ℕ) :
    (encode (state (Numbering.fin m) z k f j)).width ≤ (encode (k,f)).width := by
  obtain ⟨current, le, sub, _⟩ := res (Numbering.fin m) flow j
  simp only [encode, Value.width, Numbering.loads, Value.integerMatrix,
    Value.integerVector, Value.rats, Matrix.of_apply]
  refine max_le_max (size_le current.1 le) ?_
  refine Finset.sup_le fun i hi ↦ le_trans ?_ (Finset.le_sup hi)
  refine Finset.sup_le fun t ht ↦ le_trans ?_ (Finset.le_sup ht)
  exact size_le (current.2.1 _ _) (sub _ _)

variable {Ω : Type} {E : Env Ω} {n : Ω → ℕ} {z : ∀ i, Fin (n i)}
    {k : Ω → ℤ} {f : ∀ i, Node (Fin (n i)) → Node (Fin (n i)) → ℤ} {j : Ω → ℕ}

theorem stateCode (res : Residual) (flow : ∀ i, Flow (f i) (z i) (k i))
    (first : SP E (fun i ↦ .idx (z i).val))
    (start : SP E (fun i ↦ Value.pair (.rat (k i)) ((Numbering.fin (n i)).node.loads (f i))))
    (count : SP E (fun i ↦ .idx (j i))) :
    SP E (fun i ↦
      let p := state (Numbering.fin (n i)) (z i) (k i) (f i) (j i)
      Value.pair (.rat p.1) ((Numbering.fin (n i)).node.loads p.2)) := by
  let p := fun i ↦ state (Numbering.fin (n i)) (z i) (k i) (f i)
  refine start.share fun F l init width ↦ ?_
  have store : Storage F j (fun i t ↦ encode (p i t)) (fun _ _ _ ↦ True) := by
    constructor
    · refine (init.words.pull Sigma.fst).mono fun i ↦ ?_
      simp [encode, Value.words, Numbering.loads, Value.integerMatrix,
        Value.integerVector, Value.rats]
    · exact ((width.pull Sigma.fst).restrict (fun _ _ h ↦ h.1)).mono
        fun i ↦ residual_width res (flow i.1) _
  refine (count.pull l).fold init store fun H r _ current ↦ ?_
  exact nextCode (E := H) (n := fun i ↦ n i.1) (z := fun i ↦ z i.1)
    (k := fun i ↦ (p i.1 i.2.val).1) (f := fun i ↦ (p i.1 i.2.val).2)
    (first.pull (r.trans l)) current

end GroupOptimization.GeneralDeltaIP.Stable.Peel
