import GeneralDeltaIP.FiberCode.Frame

/-! # Programs for the cutting loop's counter and list of words -/

namespace GroupOptimization.GeneralDeltaIP.Gain

open GroupSFM.Machine TrimodularIP.Margin

variable {Ω : Type} {src : Ω → Value} {J : Ω → Task}
  {I : ∀ i, Box (J i).n} {c : ∀ i, Fin (J i).n → ℤ} {V : Ω → ℤ}

theorem Task.countCode (R M : ℕ)
    (arg : Binary src (fun i ↦ (J i).test (I i) (c i) (V i))) :
    Binary src (fun i ↦ .idx ((J i).fuel R M)) := by
  refine Binary.map arg.fst.fst.fst arg.fst.snd.snd fun E h ↦ ?_
  exact ((((Run.const E 2).mul h.len).mul (.const E M)).add (.one E) |>.powIndex R).add (.one E)

theorem WordList.initial (n : Ω → ℕ) (seed : Binary src (fun _ ↦ Seed.seed true)) :
    Binary src (fun i ↦ .pair (.bit true) (encode ([] : List (Fin (n i) → ℤ)))) :=
  Binary.map seed seed fun E _ ↦
    (Run.yes E).both (Run.nil E (fun i ↦ @Value.integerVector (n i)))

theorem WordList.extend {n : Ω → ℕ} {xs : ∀ i, List (Fin (n i) → ℤ)}
    {x : ∀ i, Fin (n i) → ℤ} (seed : Binary src (fun _ ↦ Seed.seed true))
    (saved : Binary src (fun i ↦ encode (xs i)))
    (newWord : Binary src (fun i ↦ .integerVector (x i))) :
    Binary src (fun i ↦ .pair (.bit true) (encode (x i :: xs i))) := by
  refine Binary.map seed (newWord.pair saved) fun E a ↦ ?_
  have h := a.fst.singleton (e := fun i ↦ @Value.integerVector (n i)) (a := x)
  exact (Run.yes E).both (h.append (y := xs) a.snd)

end GroupOptimization.GeneralDeltaIP.Gain
