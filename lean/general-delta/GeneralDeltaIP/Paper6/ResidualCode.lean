import GeneralDeltaIP.Paper6.RayCode
import TrimodularIP.Program

/-! # Computing the at most n peels and the numbers of whole copies -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Peel

open Matrix Polyhedra IP GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates
open TrimodularIP.Program
open scoped Classical

def counts {m n Δ : ℕ} {A : Mat ℤ m n} (C : Covering A Δ) (x : State n) : Vec ℤ n :=
  fun j ↦ (pair C x j.val).1 / (pair C x j.val).2

variable {Ω : Type*} {E : Env Ω} {m n k Δ : Ω → ℕ}
    {A : ∀ i, Mat ℤ (m i) (n i)} {v : ∀ i, State (n i)} {C : ∀ i, Covering (A i) (Δ i)}

theorem nextCode (data : SP E (fun i ↦ (C i).data))
    (M : SP E (fun i ↦ .integerMatrix (A i))) (x : SP E (fun i ↦ (v i).view)) :
    SP E (fun i ↦ (next (C i) (v i)).view) := by
  have q := chooseCode data M x.fst
  have r := ratioCode (M.matrixVecZ x.fst) (M.matrixVecZ q)
  exact (shiftCode M x.fst q).both ((r.snd.mulQ x.snd).congr fun _ ↦ by simp [next,coeff])

theorem residualCode (data : SP E (fun i ↦ (C i).data))
    (M : SP E (fun i ↦ .integerMatrix (A i))) (x : SP E (fun i ↦ (v i).view))
    (count : SP E (fun i ↦ .idx (k i))) :
    SP E (fun i ↦ (residual (C i) (v i) (k i)).view) := by
  refine (M.both x).share fun D l arg width ↦ ?_
  have p := width.mono (fun i ↦ show (Value.integerMatrix (A i)).width ≤ _ from le_max_left ..)
  have b := width.mono (fun i ↦ show (v i).view.width ≤ _ from le_max_right ..)
  let s := fun i j ↦ (residual (C i) (v i) j).view
  refine (count.pull l).fold (s := s) arg.snd
    (stores (E := D) (s := s) (n := n) (k := k) arg.snd.fst.len.idx_time
      (count.pull l).idx_time b p arg.snd.words ?_ ?_) ?_
  · intro i j
    simp only [s,State.view,Value.words,Value.integerVector,Value.rats_words]
  · intro i j
    exact State.width (residual_fit (C i) (v i) (size_self _) (v i).self j)
  intro F t _ u
  exact nextCode (E := F) (v := fun i ↦ residual (C i.1) (v i.1) i.2.val)
    (data.pull (t.trans l)) (arg.fst.pull t) u

theorem vectorsCode (data : SP E (fun i ↦ (C i).data))
    (M : SP E (fun i ↦ .integerMatrix (A i))) (x : SP E (fun i ↦ (v i).view)) :
    SP E (fun i ↦ .integerMatrix (vectors (C i) (v i))) := by
  refine x.fst.len.vec fun F t j ↦ ?_
  have y := residualCode (data.pull t) (M.pull t) (x.pull t) j
  exact chooseCode (data.pull t) (M.pull t) y.fst

theorem countsCode (silentE : ∀ i, E.oracle i = silent)
    (data : SP E (fun i ↦ (C i).data)) (M : SP E (fun i ↦ .integerMatrix (A i)))
    (x : SP E (fun i ↦ (v i).view)) :
    ISP E (fun i ↦ .integerVector (counts (C i) (v i))) := by
  refine (x.fst.len.integer silentE).vec fun F t j ↦ ?_
  have y := residualCode (data.pull t) (M.pull t) (x.pull t) j
  have q := chooseCode (data.pull t) (M.pull t) y.fst
  have c := ratioCode ((M.pull t).matrixVecZ y.fst) ((M.pull t).matrixVecZ q)
  have z := nextCode (data.pull t) (M.pull t) y
  exact ISP.quotientZ (E := F) (a := fun i ↦ (pair (C i.1) (v i.1) i.2.val).1)
    (b := fun i ↦ (pair (C i.1) (v i.1) i.2.val).2) (t.silent silentE) c.fst z.snd

theorem decompose (seed : Act E (fun _ ↦ Seed.seed true))
    (data : Act E (fun i ↦ (C i).data)) (M : Act E (fun i ↦ .integerMatrix (A i)))
    (x : Act E (fun i ↦ (v i).view)) :
    Act E (fun i ↦ .pair (.integerMatrix (vectors (C i) (v i)))
      (.integerVector (counts (C i) (v i)))) :=
  (mapAct seed (data.pair (M.pair x)) fun _ h ↦
    vectorsCode h.fst h.snd.fst h.snd.snd).pair
      (computeAct seed (data.pair (M.pair x)) fun _ s h ↦
        countsCode s h.fst h.snd.fst h.snd.snd)

end GroupOptimization.GeneralDeltaIP.Paper.S6.Peel
