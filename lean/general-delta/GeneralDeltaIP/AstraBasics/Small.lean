import GeneralDeltaIP.AstraBasics.Chart
import GeneralDeltaIP.AstraBoxes.Format
import GeneralDeltaIP.Paper2.FlagProgram
import GeneralDeltaIP.Rational.Basic

/-! # Lemma 2.4. Computing both small presentations -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Chart

open Matrix Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

open Cap Module Saturation GroupConstrainedIP.Certificates TrimodularIP.Program Paper.S1
open Paper.S2.ShortFlag

variable {Ω : Type} {E : Env Ω} {n a : Ω → ℕ} {D : ℕ}

private theorem shorten {A : ∀ i, Mat ℤ (a i) (n i)}
    (u : Act E (fun _ ↦ Seed.seed true))
    (hn : Act E (fun i ↦ .idx (n i)))
    (v : Act E (fun i ↦ .integerMatrix (A i)))
    (full : ∀ i, LinearIndependent ℚ (overQ (A i)).row)
    (cap : ∀ i, AtMost (Cap.rowSpace (A i)) D) :
    ∃ T : ∀ i, Mat ℤ (a i) (n i), Act E (fun i ↦ .integerMatrix (T i)) ∧
      ∀ i, Cap.Presents (T i) (Cap.rowSpace (A i)) ∧ ∀ j k, (T i j k).natAbs ≤ D := by
  obtain ⟨q,d,e,run⟩ := program D
  have ha := indexBound v.len
  obtain ⟨z,hz,res⟩ := subroutine (u.pair (hn.pair (v.pair v)))
    ((ha.add ha).add (indexBound hn)) fun i ↦ run (A i) (A i) (full i) (full i)
      le_rfl (rho_le_iff.mpr (cap i)) (rho_le_iff.mpr (cap i))
  unfold Paper.S2.ShortFlag.correct at res
  choose T U W h using res
  refine ⟨T, (actCongr hz fun i ↦ (h i).1).fst, fun i ↦ ⟨?_,
    fun j k ↦ ((h i).2.1 j k).trans (rho_le_iff.mpr (cap i))⟩⟩
  obtain ⟨b,hb⟩ := (h i).2.2.1
  have eq : Intersection.rows b = T i := by ext j k; exact congrFun (hb j) k
  rw [← eq]
  exact Intersection.presents_rows b

structure Task (D : ℕ) where
  m : ℕ
  n : ℕ
  e : Bool
  B : Mat ℤ m n
  valid : AtMost (space e B) D

namespace Task

def size (i : Task D) := i.n + i.m

def data (i : Task D) := input i.e i.B

theorem words : Time (size (D := D)) (fun i ↦ i.data.words) := by
  have b : Time (size (D := D)) size := Small.base
  refine (((b.add (.const 5)).mul (b.add (.const 5))).add (.const 14)).mono fun i ↦ ?_
  simp only [size, data, input, Value.words, Value.integerMatrix, Value.integerVector,
    Value.rats_words, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  nlinarith

def raw (i : Task D) : RawBox :=
  ⟨i.n,i.m,i.e,i.B,TrimodularIP.Short.integers 0,fun _ ↦ none,fun _ ↦ none,0,
    TrimodularIP.Lineality.unit i.n⟩

theorem good (i : Task D) : i.raw.normal.Promised D 1 :=
  RawBox.promise ⟨i.valid, le_rfl⟩

end Task

theorem smallBases : SmallBases := by
  intro D _
  let E := make (Task.size (D := D)) Task.data Task.words
  have arg : Act E Task.data := Act.arg _ rfl
  let U := fun i : Task D ↦ i.raw
  let B := fun i : Task D ↦ i.raw.normal
  have a : Act E (fun i ↦ .integerMatrix (B i).A) :=
    mapAct arg.fst arg fun _ v ↦ RawBox.basisCode (U := U) v.snd.fst v.snd.snd
  have h := fun i : Task D ↦ i.good
  have b : Act E (fun i ↦ .integerMatrix (B i).Aᵀ) := by
    refine mapAct arg.fst a fun F v ↦ ?_
    have M : SP F (fun i ↦ .mat (overQ (B i).A)) := v
    exact M.transposed (M.greedyOrder M.len.empty (fun i ↦ (Box.promise (h i)).1)).len
  have f := mapAct arg.fst a fun _ t ↦ Box.equationsCode (I := B) (D := D) (g := 1) h t
  obtain ⟨A,t,r⟩ := shorten (A := fun i ↦ (B i).Aᵀ) arg.fst arg.snd.fst b
    (fun i ↦ (h i).1) (fun i ↦ (h i).2.1)
  have hc (i) : Cap.AtMost (Cap.rowSpace (Box.H (h i))) D := by
    rw [(Box.present (h i)).2, Cap.atMost_dual_iff]
    exact (h i).2.1
  obtain ⟨Q,s,v⟩ := shorten (A := fun i ↦ Box.H (h i)) arg.fst arg.snd.fst f
    (fun i ↦ (Box.present (h i)).1) hc
  let accept := fun (i : Task D) (z : Value) ↦
    ∃ (k j : ℕ) (A : Mat ℤ k i.n) (Q : Mat ℤ j i.n),
      z = .pair (.integerMatrix A) (.integerMatrix Q) ∧
      Cap.Presents A (space i.e i.B) ∧ LinearMap.ker (overQ Q).mulVecLin = space i.e i.B ∧
      (∀ j t, (A j t).natAbs ≤ D) ∧ (∀ j t, (Q j t).natAbs ≤ D)
  obtain ⟨p,d,e,go⟩ := Act.finish (N := Task.size (D := D)) (src := Task.data) (h := Task.words)
    (accept := accept) (t.pair s) (fun i ↦ by
      refine ⟨_,_,A i,Q i,rfl,⟨(r i).1.1,(r i).1.2.trans i.raw.normal_space⟩,?_,
        (r i).2,(v i).2⟩
      have eq := congrArg Binary.dual ((v i).1.2.trans (Box.present (h i)).2)
      rw [Cap.dual_rowSpace, Binary.dual_dual] at eq
      exact eq.trans i.raw.normal_space)
  exact ⟨p,d,e,fun x B hp ↦ go ⟨_,_,x,B,hp⟩⟩

theorem charts : Charts := ⟨chartLaw, smallBases⟩

end GroupOptimization.GeneralDeltaIP.Astra.Chart
