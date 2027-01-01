import GeneralDeltaChallenges.Paper1Modulus
import GeneralDeltaIP.Paper1.PriceCode

/-! # Timed construction of (8.2) and extraction of its rational minimizer -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S1.Slice

open Matrix Finset GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

variable {I : Slice} {m M : ℕ} {xs : List I.Point} {qs : List I.Query} {p : I.Quote}

open Polyhedra IP Certificates Gain.PriceLP TrimodularIP.Program TrimodularIP.Margin
variable {Ω : Type} {E : Env Ω} {A : Ω → Slice} {k : Ω → ℕ}
    {ys : ∀ i, List (A i).Point} {vs : ∀ i, (A i).Point} {ps : ∀ i, (A i).Quote}

theorem face_code (a : SP E (fun i ↦ (A i).input)) :
    SP E fun i ↦ .integerVector (A i).face :=
  prependZ (Run.literalInt E (-1)) (zeroProgram a.fst.snd.fst.snd.len)

theorem lp_code (a : SP E (fun i ↦ (A i).input))
    (list : SP E fun i ↦ Gain.WordList.encode (ys i))
    (mask : SP E fun i ↦ (A i).flags (k i) (ys i)) :
    SP E fun i ↦ ((A i).lp (k i) (ys i)).input := by
  have c := face_code a
  have rows : SP E (fun i ↦ .vec (ys i).length fun j ↦ .integerVector
      (Fin.cons (-1) ((A i).row (k i) ((ys i).get j)))) := by
    refine list.len.vec fun F l j ↦ prependZ (Run.literalInt F (-1)) ?_
    have x := (list.pull l).get (i := fun i ↦ i.2) j
    have v := dev_code (E := F) (A := fun i ↦ A i.1) (vs := fun i ↦ (ys i.1).get i.2)
      (a.pull l) x
    have b := (mask.pull l).get (i := fun i ↦ i.2) j
    refine v.len.vector fun _ r j' ↦ ?_
    exact ((b.pull r).iteQ (((v.pull r).entry j').negQ) (.zeroQ _)).congr fun i ↦ by
      simp only [row]; split <;> simp_all only [Pi.neg_apply,Pi.zero_apply,
        Int.cast_neg,Int.cast_zero]
  have rhs : SP E (fun i ↦ .integerVector
      (fun j : Fin (ys i).length ↦ (A i).level (k i) ((ys i).get j))) := by
    refine list.len.vector fun F l j ↦ ?_
    have x := (list.pull l).get (i := fun i ↦ i.2) j
    have b := (mask.pull l).get (i := fun i ↦ i.2) j
    have v := profit_code (E := F) (A := fun i ↦ A i.1) (vs := fun i ↦ (ys i.1).get i.2)
      (a.pull l) x
    exact (b.iteQ v.negQ (.zeroQ _)).congr fun _ ↦ by simp [level]
  refine a.fst.fst.both (Run.both (P := fun _ _ ↦ True) ?_ ((prependZ (Run.literalInt E 0) rhs).both c))
  refine (prepend c rows).congr fun i ↦ ?_
  refine congrArg (Value.vec ((ys i).length+1)) (funext ?_)
  intro j
  cases j using Fin.cases <;> rfl

variable {K : ℕ}

theorem dev_le (h : I.ranged K) {y} (hy : I.X y) (j) :
    |I.dev y j| ≤ ((2 * radius K I.J.n : ℕ) : ℤ) := by
  have h1 := h.1 _ hy j
  have h2 := h.2 j
  rw [dev,Pi.sub_apply]
  apply (abs_sub _ _).trans
  omega

theorem lp_small (h : I.ranged K) (s : ∀ y ∈ xs, I.X y) (m : ℕ) :
    (I.lp m xs).Small (2 * radius K I.J.n + 1) := by
  intro i j
  refine Nat.size_le.mpr (lt_of_le_of_lt ?_ (Nat.lt_two_pow_self))
  cases i using Fin.cases with
  | zero =>
    cases j using Fin.cases <;> simp [lp,face]
  | succ i =>
    cases j using Fin.cases with
    | zero => simp [lp]
    | succ j =>
      have b := dev_le h (s _ (List.get_mem xs i)) j
      rw [← Int.ofNat_le]
      simp only [lp,of_apply,Fin.cons_succ,row,Int.natCast_natAbs]
      split <;> simp only [Pi.neg_apply,Pi.zero_apply,abs_neg,abs_zero] <;> omega

theorem lp_act (ha : Act E (fun i ↦ (A i).input))
    (hk : Act E fun i ↦ .idx (k i))
    (list : Act E fun i ↦ Gain.WordList.encode (ys i))
    (h : ∀ i, (A i).ranged K) (s : ∀ i y, y ∈ ys i → (A i).X y) :
    ∃ p : ∀ i, (A i).Quote, (Act E fun i ↦ (p i).encode) ∧
      ∀ i, (A i).minimal (k i) (ys i) (p i) := by
  let P := fun i ↦ (A i).lp (k i) (ys i)
  have seed : Act E (fun _ ↦ Seed.seed true) := ha.fst.fst
  have flags := flag_code ha hk list
  have arg : Act E (fun i ↦ (P i).input) := mapAct seed (ha.pair (list.pair flags)) fun _ a ↦
    lp_code (A := A) (k := k) (ys := ys) a.fst a.snd.fst a.snd.snd
  have bound : Act E (fun i ↦ .idx (2 * radius K (A i).J.n + 1)) := by
    refine mapAct seed ha.snd.fst fun D u ↦ ?_
    have n := u.len.add (Run.one D)
    exact ((Run.const D 2).mul (((Run.const D K).mul n).mul n)).add (Run.one D)
  have b := arg.snd.snd.fst
  have c := arg.snd.snd.snd
  have dim := ((indexBound b.len).add (indexBound c.len)).add (indexBound bound)
  have input := bound.pair (arg.snd.fst.pair ((rhsAct seed b).pair (rhsAct seed c)))
  obtain ⟨code,d,e,run⟩ := linearProgramming
  obtain ⟨out,ho,reply⟩ := subroutine input dim fun i ↦
    run _ _ _ (P i).A (rhs (P i).b) (rhs (P i).c) (lp_small (h i) (s i) (k i))
  choose x y he hm using fun i ↦ read_lp (I := A i) (m := k i) (xs := ys i) (reply i)
  exact ⟨fun i ↦ price (x i), priceAct (v := x) seed (actCongr ho he).snd.fst,hm⟩

end GroupOptimization.GeneralDeltaIP.Paper.S1.Slice
