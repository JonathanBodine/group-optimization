import GeneralDeltaIP.Encoding.Shift
import GeneralDeltaIP.Pricing.Replicate

/-! # Encoding the translated box and its binary expansion -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Pivot.Data

open Matrix Polyhedra IP GroupConstrainedIP Certificates GroupSFM GroupSFM.Machine
open TrimodularIP.Program

variable {Δ : ℕ} {Ω : Type} {E : Env Ω} {I : Ω → Instance}
  {F : ∀ i, Data (I i)} {R : ∀ i, Labelling.{0} (I i).n}
  {Q : ∀ i, Window.Query (I i) Δ}

theorem boxCode (hs : ∀ i, E.oracle i = silent)
    (fp : SP E (fun i ↦ (F i).input)) (h : ∀ i, (F i).Valid Δ)
    (t : SP E (fun i ↦ (R i).input)) (q : SP E (fun i ↦ (Q i).input)) :
    ISP E (fun i ↦ ((F i).box (R i) (Q i)).input) := by
  have l := q.snd.snd.snd.fst
  have u := q.snd.snd.snd.snd.fst
  have lab := shiftedCode (F := F) hs t fp.snd.fst l
  have c := costCode h fp.fst fp.snd.fst l.len q.snd.snd.fst
  have rhs := negProgram (fp.snd.snd.matrixVecZ l)
  have lo : SP E (fun i ↦ .ends fun _ : Fin (I i).m ↦ some 0) := by
    refine l.len.vec fun D _ _ ↦ ?_
    exact ((Run.yes D).both (.zeroQ D)).congr fun _ ↦ by simp [Value.endpoint]
  have hi : SP E (fun i ↦ .ends fun j ↦ some ((Q i).upper j - (Q i).lower j)) := by
    refine l.len.vec fun D k j ↦ ?_
    exact ((Run.yes D).both (((u.subHeights l).pull k).entry j)).congr fun _ ↦ rfl
  exact lab.pair ((fp.snd.snd.both (rhs.both (lo.both (hi.both c)))).integer hs)

theorem boxAct (seed : Act E (fun _ ↦ Seed.seed true))
    (fp : Act E (fun i ↦ (F i).input)) (h : ∀ i, (F i).Valid Δ)
    (t : Act E (fun i ↦ (R i).input)) (q : Act E (fun i ↦ (Q i).input)) :
    Act E (fun i ↦ ((F i).box (R i) (Q i)).input) :=
  computeAct seed (fp.pair (t.pair q)) fun _ hs x ↦
    boxCode (R := R) (Q := Q) hs x.fst h x.snd.fst x.snd.snd

/-- Execute just the expansion, retaining the original costs. -/
theorem binaryAct (seed : Act E (fun _ ↦ Seed.seed true))
    (fp : Act E (fun i ↦ (F i).input)) (h : ∀ i, (F i).Valid Δ)
    (t : Act E (fun i ↦ (R i).input)) (q : Act E (fun i ↦ (Q i).input)) :
    Act E (fun i ↦ ((F i).binary (R i) (Q i)).input) :=
  Pricing.replicateAct (J := fun i ↦ (F i).box (R i) (Q i))
    (w := fun i ↦ GeneralDeltaIP.Lattice.width (Q i).lower (Q i).upper) seed
    q.snd.snd.snd.snd.snd (boxAct seed fp h t q)

end GroupOptimization.GeneralDeltaIP.Pivot.Data
