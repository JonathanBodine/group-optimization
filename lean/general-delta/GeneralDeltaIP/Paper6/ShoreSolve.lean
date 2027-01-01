import GeneralDeltaIP.Paper6.ShoreIterate
import GeneralDeltaIP.Paper6.ShoreFinal
import GeneralDeltaIP.Pricing.WeightsCode

/-! # The uniform strong signed-pair machine -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Shore

open Finset Matrix GeneralDeltaIP.Flow Flow.Cone Flow.Cone.Tariff FiniteLP
open GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

open Moves Certificates TrimodularIP.Program IP RationalTape

namespace Job

theorem words : Time size (fun J ↦ J.src.words) := by
  have t : Time size size := Small.base
  refine (((t.mul t).mul (.const 2)).add ((t.mul (.const 12)).add (.const 30))).mono fun J ↦ ?_
  simp only [src,graphCode,Value.words,Value.integerVector,Value.integerMatrix,
    Value.rats_words,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,size]
  nlinarith

theorem frameWords : Time size (fun J ↦ J.frame.words) := by
  have t : Time size size := Small.base
  have r : Time size (fun J ↦ J.reduce.N) := by
    exact ((t.add (t.add (t.mul t)))).mono fun J ↦ by
      change J.m + (J.m + J.n*J.m) ≤ _
      unfold size
      gcongr <;> omega
  have s : Time size (fun J ↦ J.reduce.V) := (t.add t).mono fun J ↦ by
    change J.n + J.n ≤ _
    unfold size
    omega
  refine ((r.mul ((s.add s).add (.const 1))).add
    ((r.mul (.const 6)).add ((t.add s).add (.const 30)))).mono fun J ↦ ?_
  simp only [frame,graphCode,Value.words,Value.integerVector,Value.integerMatrix,
    Value.rats_words,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,size]
  omega

theorem frameSize : Time size (fun J ↦ J.frame.words + J.frame.width) := by
  have t : Time size size := Small.base
  have r : Time size m := t.mono fun J ↦ Nat.le_add_left ..
  have u : Time size (fun J ↦ width J.m) :=
    ((Small.const 32).mul (((r.add (.const 1)).mul (r.add (.const 1))).mul (r.add (.const 1)))).mono
      fun J ↦ by simp [width,pow_succ]
  refine frameWords.add ((u.add (.const 5)).mono fun J ↦ ?_)
  have g : (graphCode J.reduce.f).width ≤ 4 := by
    simp only [graphCode,Value.integerMatrix,Value.width,max_le_iff,Finset.sup_le_iff]
    refine ⟨by decide,fun i _ ↦ Value.rats_width fun v ↦ ?_⟩
    have h := abs_le.mp (dartBound (J.reduce.f i) v)
    simp only [Matrix.of_apply,Values,ratSize,Rat.num_intCast,Rat.den_intCast,
      show Nat.size 1 = 1 by decide]
    have a : (J.reduce.f i).val v = 0 ∨ (J.reduce.f i).val v = 1 ∨
        (J.reduce.f i).val v = -1 := by omega
    rcases a with e|e|e <;> rw [e] <;> decide
  have w : (Value.integerVector J.reduce.c).width ≤ width J.m + 5 := by
    refine Value.rats_width fun j ↦ ?_
    have p : (J.reduce.c j).natAbs.size ≤ width J.m + 1 := by
      apply Nat.size_le.mpr
      have bound : (J.reduce.c j).natAbs ≤ 2^width J.m := by
        rw [← Int.ofNat_le,Int.natCast_natAbs]
        push_cast
        exact priceLimit J.c J.d j
      rw [pow_succ]
      have pos : 0 < (2:ℕ)^width J.m := by positivity
      omega
    simp only [ratSize,Rat.num_intCast,Rat.den_intCast,show Nat.size 1 = 1 by decide]
    omega
  have one : ratSize 1 ≤ 4 := by decide
  simp only [frame,Value.width,max_le_iff]
  omega

theorem prepare {E : Env Job} (arg : Act E src) : Act E frame := by
  let frac : ∀ J : Job, Fractions J.m := fun J ↦ ⟨J.c,fun _ ↦ 1,fun _ ↦ Nat.one_pos⟩
  have hw : Act E (fun J ↦ .fractions (frac J)) := by
    refine mapAct arg.fst arg.snd.snd.snd fun _ x ↦ x.both (Q := fun _ _ ↦ True) ?_
    exact x.len.vec fun F _ _ ↦ (Run.oneQ F).congr fun _ ↦ by simp [frac]
  obtain ⟨p,d,e,run⟩ := Pricing.weightsRuns
  obtain ⟨_,out,ok⟩ := subroutine hw (indexBound hw.fst.len) fun i ↦ run (frac i)
  have z : Act E (fun J ↦ .integerVector (Pricing.weights J.c)) := (actCongr out ok).fst
  have g := mapAct arg.fst arg.snd fun _ a ↦ graphCodeDouble (f := Job.f) a.fst a.snd.fst
  have w := mapAct arg.fst (arg.snd.snd.fst.pair z) fun _ a ↦ weightsCode a.fst a.snd
  exact arg.fst.pair (z.len.pair (g.pair w))

end Job

theorem minimization : Minimization := by
  let E := make Job.size Job.src Job.words
  have arg : Act E Job.src := Act.arg _ rfl
  obtain ⟨next,h,p,d,e,run⟩ := Job.iterate
  obtain ⟨_,code,eq⟩ := subroutine (Job.prepare arg) Job.frameSize run
  obtain ⟨D,out,cert⟩ := Job.certificate (fun J ↦ (h J).project) arg (actCongr code eq)
  refine Act.finish (N := Job.size) (src := Job.src) (h := Job.words)
    (accept := Job.reply) out fun J ↦ ?_
  refine ⟨flux J.f (J.result (next J)) = J.d,J.result (next J),(D J).encode,?_,
    (h J).project,(h J).trace,fun yes ↦ ⟨D J,rfl,cert J yes⟩⟩
  by_cases e : flux J.f (J.result (next J)) = J.d <;> simp [e]

end GroupOptimization.GeneralDeltaIP.Paper.S6.Shore
