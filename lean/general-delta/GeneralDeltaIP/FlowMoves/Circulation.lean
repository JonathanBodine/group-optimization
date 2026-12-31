import GeneralDeltaIP.FlowMoves.Residual

/-! # Binary circulation optimization with one bit per arc as state -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Cone.Moves

open Finset Matrix
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates
open TrimodularIP.Margin TrimodularIP.Program

variable {Ω : Type} {src : Ω → Value} {E : Env Ω} {n m : Ω → ℕ}
    {f : ∀ i, Fin (m i) → Dart (Fin (n i))}
    {c x z : ∀ i, Fin (m i) → ℤ}

private theorem bitsTime {N : Ω → ℕ} (len : Time N m) (hx : ∀ i, bits (x i)) :
    Time N (fun i ↦ size (.integerVector (x i))) := by
  have words : Time N (fun i ↦ (Value.integerVector (x i)).words) := by
    simp only [Value.integerVector,Value.rats_words]
    exact (len.add len).add (.const 1)
  refine words.add ((Small.const 3).mono fun i ↦ Value.rats_width fun j ↦ ?_)
  rcases hx i j with h | h <;> rw [h] <;> decide

private theorem power (k : ℕ) (len : SP E (fun i ↦ .idx (m i))) :
    SP E (fun i ↦ .idx ((m i)^k)) := by
  induction k with
  | zero => simpa using Run.one E
  | succ k ih => simpa only [pow_succ] using ih.mul len

private theorem loop {next : ∀ i, (Fin (m i) → ℤ) → Fin (m i) → ℤ}
    (seed : Binary src (fun _ ↦ Seed.seed true))
    (len : Binary src (fun i ↦ .idx (m i)))
    (count : Binary src (fun i ↦ .idx (n i)))
    (run : Binary (query src m) (fun i ↦ .integerVector (next i.1 i.2)))
    (hx : ∀ i t, bits (path (next i) t)) :
    Binary src (fun i ↦ .integerVector (path (next i) (n i))) := by
  let v := fun i t ↦ Value.integerVector (path (next i) t)
  refine Binary.loop (v := v) count ?_ ?_ ?_
  · refine Binary.map seed len fun _ h ↦ h.vector fun D _ _ ↦ ?_
    exact (Run.zeroQ D).congr fun _ ↦ by simp [path]
  · exact bitsTime ((indexBound len).pull Sigma.fst) fun i ↦ hx i.1 i.2.val
  let arg := Binary.arg (fun i : Steps n ↦ src i.1)
    (fun i ↦ .pair (.idx i.2.val) (v i.1 i.2.val))
  exact (arg.fst.pair arg.snd.snd).seq
    (run.pull (fun i : Steps n ↦ ⟨i.1,path (next i.1) i.2.val⟩))

theorem circulation (step : Step) (seed : Binary src (fun _ ↦ Seed.seed true))
    (g : Binary src (fun i ↦ graphCode (f i)))
    (hc : Binary src (fun i ↦ .integerVector (c i))) :
    ∃ x : ∀ i, Fin (m i) → ℤ, Binary src (fun i ↦ .integerVector (x i)) ∧
      ∀ i, good (f i) (x i) ∧ ∀ y, good (f i) y → c i ⬝ᵥ x i ≤ c i ⬝ᵥ y := by
  obtain ⟨k,hk⟩ := Gain.FiberCost.degree
  let w := fun i ↦ Pricing.weights (c i)
  let t := fun i ↦ (m i + 1) * (m i + 2)^k
  have len := Binary.map seed hc fun _ h ↦ h.len
  have count : Binary src (fun i ↦ .idx (t i)) :=
    Binary.map seed len fun D h ↦ (h.add (Run.one D)).mul (power k (h.add (Run.const D 2)))
  obtain ⟨next,run,h⟩ := update step seed g (Gain.FiberCost.compress seed hc)
  have ok (i j) := path_good (f i) (w i) (next i) (h i) j
  refine ⟨fun i ↦ path (next i) (t i),loop seed len count run (fun i j ↦ (ok i j).1),
    fun i ↦ ⟨ok i _,fun y hy ↦ ?_⟩⟩
  exact (compare _ _ _ (ok i _).1 hy.1).mp
    (path_best (f i) (w i) (next i) (h i) _ (hk _ (c i)) _ hy)

end GroupOptimization.GeneralDeltaIP.Flow.Cone.Moves
