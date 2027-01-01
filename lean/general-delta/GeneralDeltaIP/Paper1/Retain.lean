import GeneralDeltaIP.Paper1.Filter

/-! # Build and price every retained slice -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S1

open Polyhedra IP Matrix GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

open Certificates TrimodularIP.Program TrimodularIP.Margin

namespace Layout

variable {Ω : Type} {n : Ω → ℕ} {E : Env Ω} {src : Ω → Value} {D g C K R L Z B : ℕ}
    {S : ∀ i, Source (n i)} {A : ∀ i, Layout (n i)}
    {s : ∀ i, Vec ℤ (A i).j} (a : ∀ i, Good (S i) (A i) K R L Z B)

theorem radix_code (arg : SP E fun i ↦ (S i).input) :
    SP E (fun i ↦ .pair (.rat (Radix.offset (S i).Q (S i).c (S i).u))
      (.integerVector (Radix.weights (S i).Q (S i).c))) := by
  have u := arg.snd.snd.snd.fst
  have w := arg.snd.snd.snd.snd.fst
  have q := arg.snd.snd.snd.snd.snd.castQ
  have r := q.powQ u.len
  have lo : SP E fun i ↦ .integerVector (fun j ↦ min 0 ((S i).c j * (S i).u j)) := by
    refine u.len.vector fun F l j ↦ ?_
    exact ((Run.zeroQ F).minQ (((w.pull l).entry j).mulQ ((u.pull l).entry j))).congr
      fun i ↦ by simp
  unfold Value.integerVector Value.rats at lo
  have m := lo.sumQArray
  have b : SP E fun i ↦ .rat (Radix.offset (S i).Q (S i).c (S i).u) :=
    ((Run.oneQ E).subQ (r.mulQ m)).congr fun i ↦ by simp [Radix.offset,Radix.low]
  refine b.both (u.len.vector fun _ l j ↦ ?_)
  exact (((r.pull l).mulQ ((w.pull l).entry j)).addQ ((q.pull l).powQ j)).congr fun i ↦
    by simp [Radix.weights]

theorem request_code (hs : SP E fun i ↦ (S i).input)
    (ha : SP E fun i ↦ (A i).input)
    (hf : SP E fun i ↦ .integerVector ((a i).f (s i)))
    (ht : SP E fun i ↦ .integerVector ((a i).t (s i))) :
    SP E fun i ↦ ((a i).request (s i)).input := by
  have reading := ha.snd.snd.both ht
  have tail := hs.snd.snd.fst.both (ha.fst.fst.both (hf.both (Run.no E)))
  have data := hs.fst.both (reading.both (hs.snd.snd.snd.snd.snd.both tail))
  exact data.both (hs.snd.snd.snd.fst.both (radix_code hs))

include a in
theorem one (hK : 0 < K) (hg : 0 < g) (hB : 0 < B)
    (v : ∀ i, (S i).Valid D g C)
    (arg : Binary src fun i ↦ (S i).input)
    (ha : Binary src fun i ↦ (A i).input)
    (hp : Binary src fun i ↦ .integerVector (s i)) :
    Procedure src fun i ↦ (S i).record (A i).T (A i).P (A i).W (Slice.ceiling R g B) (s i) := by
  have t := targets a arg ha hp
  let keep := fun i ↦ (a i).keep (s i) C
  have test : Binary src (fun i ↦ .bit (decide (keep i))) :=
    Binary.map arg.fst (arg.pair (ha.pair (hp.pair t))) fun _ x ↦
      filter_code (s := s) a C x.fst x.snd.fst x.snd.snd.fst x.snd.snd.snd.fst x.snd.snd.snd.snd
  refine Procedure.branch (C := keep) test ?_ ?_
  · let J := fun i : {i // keep i} ↦ (a i.1).request (s i.1)
    have code : Binary src (fun i ↦ ((a i).request (s i)).input) :=
      Binary.map arg.fst (arg.pair (ha.pair t)) fun _ x ↦
        request_code (s := s) a x.fst x.snd.fst x.snd.snd.fst x.snd.snd.snd
    have input := code.pull (Subtype.val (p := keep))
    obtain ⟨out,run,ok⟩ := Procedure.iff_binary.mp (Procedure.pre
      (Slice.local_program (F := J) hK hg hB (fun i ↦ (a i.1).accepted _ (v i.1) i.2)) input)
    have yes : Binary src (fun _ ↦ .bit true) := Act.bool arg.fst.fst true
    exact ((yes.pull (Subtype.val (p := keep))).pair (input.pair run)).result
      fun i ↦ (a i.1).report _ (v i.1) (.inr ⟨_,rfl,i.2,ok i⟩)
  have no : Binary src (fun _ ↦ .bit false) := Act.bool arg.fst.fst false
  exact ((no.pair no).pull (Subtype.val (p := fun i ↦ ¬ keep i))).result fun i ↦
    (a i.1).report _ (v i.1) (.inl ⟨rfl,i.2⟩)

end Layout

end GroupOptimization.GeneralDeltaIP.Paper.S1
