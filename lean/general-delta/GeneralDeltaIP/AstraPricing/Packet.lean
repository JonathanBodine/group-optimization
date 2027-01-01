import GeneralDeltaIP.AstraPricing.PolicyCode

/-! # A compiled interaction step for each of the two oracle problems -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Pricing

open Matrix Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

open Finset Certificates TrimodularIP.Program TrimodularIP.Margin

namespace Job

variable {k : ℕ} {Ω : Type} {E : Env Ω} {J : Ω → Job k} {m : Ω → ℕ}
  {X : ∀ i, (J i).Point} {L : ∀ i, List (J i).Point} {A : Ω → Quote k}

theorem packetCode (a : SP E (fun i ↦ (J i).input (m i) (L i) (X i)))
    (p : SP E (fun i ↦ (A i).encode))
    (y : SP E (fun i ↦ .integerVector ((J i).decode (A i)))) :
    SP E (fun i ↦ (J i).packet (m i) (L i) (A i) (X i)) := by
  have x := a.snd.snd.snd
  have q := askCode a.fst p
  have t := (residualCode (X := X) a.fst x).dot p.fst
  have s := profitCode (X := X) a.fst x
  have b : SP E (fun i ↦ .bit (decide ((J i).bad (A i) (X i)))) :=
    ((p.snd.fst.addQ t).ltQ (s.mulQ p.snd.snd)).iff fun _ ↦ by
      simp only [bad,dotProduct,← Int.cast_mul,← Int.cast_sum,← Int.cast_add,Int.cast_lt]
  have h := Paper.S1.Slice.match_code (a.fst.snd.fst.fst.matrixVecZ y) a.fst.snd.fst.snd
  have r := profitCode (X := fun i ↦ (J i).decode (A i)) a.fst y
  have v : SP E (fun i ↦ .bit (decide ((J i).valid (A i)))) :=
    (h.conj (p.snd.fst.eqQ (r.mulQ p.snd.snd))).iff fun _ ↦ by simp only [valid,← Int.cast_mul,Int.cast_inj]
  have more := Run.cons (xs := L) (a := X) (e := fun _ ↦ Value.integerVector) a.snd.snd.fst x
  exact p.both (q.both (b.both ((p.snd.fst.eqZ (.literalInt E 0)).both (y.both
    (v.both ((a.snd.fst.add (.one E)).both more))))))

theorem step (s : Act E (fun _ ↦ Seed.seed true))
    (a : Act E (fun i ↦ (J i).input (m i) (L i) (X i))) :
    Act E (fun i ↦ (J i).packet (m i) (L i) ((J i).policy (m i) (L i)) (X i)) := by
  refine computeAct s a fun _ hs u ↦ ?_
  have f := maskCode (J := J) (L := L) (m := m) hs u.fst u.snd.fst u.snd.snd.fst
  refine f.share hs fun _ l b ↦ ?_
  have v := u.pull l
  have p := policyCode (J := J) (L := L) (m := m) v.fst v.snd.snd.fst b
  have h := l.silent hs
  refine (readCode (J := J) h v.fst p).share h fun _ e y ↦ ?_
  exact (packetCode (J := J) (L := L) (X := X) (m := m) (v.pull e) (p.pull e) y).integer (e.silent h)

end Job

end GroupOptimization.GeneralDeltaIP.Astra.Pricing
