import GeneralDeltaIP.Paper1.Restricted
import GeneralDeltaIP.StepCode.Input
import GroupOptimization.GroupConstrainedIP.Lemmas.Normalization.RowDiv
import GroupOptimization.GroupConstrainedIP.Lemmas.BoundedTUProblem

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S1.Slice

open Matrix Finset GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

variable {I : Slice} {m M : ℕ} {xs : List I.Point} {qs : List I.Query} {p : I.Quote}

open Polyhedra IP Certificates Gain.PriceLP TrimodularIP.Program TrimodularIP.Margin
variable {Ω : Type} {E : Env Ω} {A : Ω → Slice} {k : Ω → ℕ}
    {ys : ∀ i, List (A i).Point} {vs : ∀ i, (A i).Point} {ps : ∀ i, (A i).Quote}

theorem prepend {n : Ω → ℕ} {x : Ω → Value} {f : ∀ i, Fin (n i) → Value}
    (a : SP E x) (b : SP E (fun i ↦ .vec (n i) (f i))) :
    SP E (fun i ↦ .vec (n i + 1) (Fin.cons (x i) (f i))) := by
  have ofFn {d} (v : Fin d → Value) : Value.list id (List.ofFn v) = .vec d v := by
    refine Value.vec_eq (by simp) fun i j h ↦ ?_
    simp [h]
  have h := b.congr fun i ↦ (ofFn (f i)).symm
  refine (Run.cons (e := fun _ ↦ id) (a := x) (xs := fun i ↦ List.ofFn (f i)) h a).congr fun i ↦ ?_
  rw [← ofFn,List.ofFn_succ]
  simp

theorem prependZ {n : Ω → ℕ} {x : Ω → ℤ} {v : ∀ i, Fin (n i) → ℤ}
    (a : SP E (fun i ↦ .rat (x i))) (b : SP E (fun i ↦ .integerVector (v i))) :
    SP E (fun i ↦ .integerVector (Fin.cons (x i) (v i))) := by
  refine (prepend a b).congr fun i ↦ ?_
  refine congrArg (Value.vec (n i+1)) (funext ?_)
  intro j
  cases j using Fin.cases <;> simp

theorem dev_code (a : SP E (fun i ↦ (A i).input))
    (x : SP E (fun i ↦ .integerVector (vs i))) :
    SP E (fun i ↦ .integerVector ((A i).dev (vs i))) := by
  have h := a.fst.snd.fst
  have z := h.fst.matrixVecZ x
  refine h.snd.len.vector fun _ l j ↦ ?_
  exact (((z.pull l).entry j).subQ ((h.snd.pull l).entry j)).congr fun _ ↦ by simp [dev]

theorem profit_code (a : SP E (fun i ↦ (A i).input))
    (x : SP E (fun i ↦ .integerVector (vs i))) :
    SP E (fun i ↦ .rat ((A i).profit (vs i))) := by
  exact (a.snd.snd.fst.addQ (a.snd.snd.snd.dot x)).congr fun _ ↦ by
    simp [profit,dotProduct]

theorem divides {y : I.Point} : I.congruent m y ↔ ∀ j, (m : ℤ) ∣ I.dev y j := by
  constructor
  · rintro ⟨z,h⟩ j
    exact ⟨z j,by simp [dev,h]⟩
  intro h
  choose z hz using h
  exact ⟨z,by rw [← sub_eq_iff_eq_add',show I.J.W *ᵥ y - I.J.t = (m : ℤ) • z from funext hz]⟩

def flags (I : Slice) (m : ℕ) (xs : List I.Point) : Value :=
  .vec xs.length fun i ↦ .bit (decide (I.congruent m (xs.get i)))

theorem flag_code (arg : Act E (fun i ↦ (A i).input))
    (km : Act E fun i ↦ .idx (k i))
    (rows : Act E fun i ↦ Gain.WordList.encode (ys i)) :
    Act E fun i ↦ (A i).flags (k i) (ys i) := by
  refine computeAct arg.fst.fst (arg.pair (km.pair rows)) fun _ hs u ↦ ?_
  refine (u.snd.snd.len.integer hs).vec fun F l j ↦ ?_
  have x := (u.snd.snd.pull l).get (i := fun i ↦ i.2) j
  have v := dev_code (E := F) (A := fun i ↦ A i.1) (vs := fun i ↦ (ys i.1).get i.2) (u.fst.pull l) x
  have d := (u.snd.fst.pull l).castQ.congr fun i ↦
    show Value.rat (k i.1) = .rat ((k i.1 : ℤ) : ℚ) by simp
  let t := fun i : Steps (fun i ↦ (ys i).length) ↦ (A i.1).dev ((ys i.1).get i.2)
  have test : ISP F (fun i ↦ .vec (A i.1).J.r fun j ↦ .bit (decide ((k i.1 : ℤ) ∣ t i j))) := by
    refine (v.len.integer (l.silent hs)).vec fun _ g j ↦ ?_
    exact ISP.dividesZ ((g.trans l).silent hs) (d.pull g) ((v.pull g).entry j)
  refine test.share (l.silent hs) fun _ g mask ↦ Run.integer ?_ (g.silent (l.silent hs))
  refine (mask.len.all (R := fun i j ↦ (k i.1 : ℤ) ∣ t i j) ?_).iff fun _ ↦ divides.symm
  exact fun _ r j ↦ (mask.pull r).get (i := fun i ↦ i.2) j

end GroupOptimization.GeneralDeltaIP.Paper.S1.Slice
