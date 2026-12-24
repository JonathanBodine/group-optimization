import TrimodularChallenges.Main
import GroupOptimization.GroupConstrainedIP.Lemmas.Certificates.Begin

/-!
# Strongly polynomial program composition

The arithmetic model and its composition proofs come from Paper II.
The small lemmas below expose the private program combinators of
`GroupOptimization/GroupConstrainedIP/Dilation.lean` (lines 60–120,
release commit b26a0a2c1f), adapted to make them reusable here. The
initialization proof uses the positive denominator from
`Certificates/Begin.lean`. The imported programs still have to meet
both the time and the width bounds on their actual inputs.
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.Program

open GroupConstrainedIP GroupConstrainedIP.Certificates GroupSFM GroupSFM.Machine IP Polyhedra
open scoped Classical

section
variable {Ω : Type*} {E : Env Ω} {x y : Ω → Value} {s : Ω → ℕ}
  {P : Ω → Value → Prop} {C : Ω → Prop} [DecidablePred C]

def Computes (E : Env Ω) (P : Ω → Value → Prop) :=
  ∃ y, Act E y ∧ ∀ i, P i (y i)

/-- Charge a subroutine at its own dimension and input width. -/
theorem subroutine {q : ICode} {d e : ℕ} (h : Act E x) (hs : Time E.N s)
    (run : ∀ i, Runs q d e (s i) (x i) (P i)) : Computes E P := by
  obtain ⟨_,hx⟩ := h
  choose t z he _ ht hb ok using run
  refine ⟨z,⟨_,hx.comp (q := q) ⟨t,he,?_,?_⟩⟩,ok⟩
  · exact ((hs.add (.const 2)).pow d).mono fun i ↦ by simpa using ht i
  exact (((hs.of_time.add hx.out.2).add (.const 2)).pow e).mono fun i ↦ by simpa using hb i

theorem wordBound (h : Act E x) : Time E.N (fun i ↦ (x i).words) := by
  obtain ⟨_,h⟩ := h
  exact h.out.1

theorem indexBound (h : Act E (fun i ↦ .idx (s i))) : Time E.N s :=
  (wordBound h).mono fun _ ↦ Nat.le_succ _

theorem actCongr (h : Act E x) (he : ∀ i, x i = y i) : Act E y :=
  funext he ▸ h

theorem actOn (h : Act E x) (C : Ω → Prop) :
    Act (E.on C) (fun i ↦ x i.val) := by
  obtain ⟨q,t,h,ht,hb⟩ := h
  exact ⟨q,t ∘ Subtype.val,fun i ↦ h i.val,ht.pull Subtype.val,hb.pull Subtype.val⟩

theorem branchAct (h : Act E (fun i ↦ .bit (decide (C i))))
    (yes : Computes (E.on C) (fun i ↦ P i.val))
    (no : Computes (E.on fun i ↦ ¬ C i) (fun i ↦ P i.val)) :
    Computes E P := by
  obtain ⟨_,test⟩ := h
  obtain ⟨a,ha,va⟩ := yes
  obtain ⟨b,hb,vb⟩ := no
  let z := fun i ↦ if t : C i then a ⟨i,t⟩ else b ⟨i,t⟩
  refine ⟨z,Seed.Integral.split (E := E) (C := C) test ?_ ?_,fun i ↦ ?_⟩
  · exact actCongr ha fun i ↦ by simp [z,i.2]
  · exact actCongr hb fun i ↦ by simp [z,i.2]
  · unfold z
    split
    · exact va ⟨i,‹_›⟩
    · exact vb ⟨i,‹_›⟩

/-- Supply the computed index and register units to an arithmetic program. -/
theorem computeAct (u : Act E (fun _ ↦ Seed.seed true)) (h : Act E x)
    (body : ∀ D : Env Ω, (∀ i, D.oracle i = silent) → SP D x → ISP D y) : Act E y := by
  obtain ⟨_,hx⟩ := h
  let D : Env Ω := ⟨fun _ ↦ silent,E.N,x,E.pre,hx.out.1,hx.out.2⟩
  obtain ⟨_,run⟩ := Seed.Integral.simulated (body D (fun _ ↦ rfl) (Run.arg _))
  obtain ⟨_,hu⟩ := u
  exact ⟨_,(hu.pair hx).comp run⟩

theorem mapAct (u : Act E (fun _ ↦ Seed.seed true)) (h : Act E x)
    (body : ∀ D : Env Ω, SP D x → SP D y) : Act E y :=
  computeAct u h fun D hs hx ↦ (body D hx).integer hs

end

section

variable {Ω : Type*} {E : Env Ω} {n : Ω → ℕ} {w : ∀ u, Fractions (n u)}

/-- On a nonempty cost vector the first denominator supplies a nonzero
register. Generate 1 by division and the unit index from the array length. -/
theorem seedOfFractions (hw : Act E (fun u ↦ .fractions (w u))) (hp : ∀ u, 0 < n u) :
    Act E (fun _ ↦ Seed.seed true) := by
  obtain ⟨_,den⟩ := hw.snd
  have pad := den.pair (den.pair den)
  have first := pad.comp (Seed.Integral.start hp pad.out)
  have dk := first.comp first.out.first
  have unit := dk.comp dk.out.first
  let i := fun u ↦ (⟨0,hp u⟩ : Fin (n u))
  have z : Act E (fun _ ↦ .idx 0) :=
    ⟨_,(unit.pair unit).comp ((unit.pair unit).out.prim .sub .sub (fun _ ↦ rfl) (fun _ ↦ rfl))⟩
  have t : Act E (fun u ↦ .rat ((w u).den (i u))) :=
    (hw.snd.pair z).reg .get .get (fun u ↦ by simp [WithLiterals.Prim.eval,Value.rats,hp u,i])
      (fun u ↦ by simp [Prim.eval,Value.rats,hp u,i])
  have nz (u) : ((w u).den (i u) : ℚ) ≠ 0 := by exact_mod_cast ((w u).pos _).ne'
  have q : Act E (fun _ ↦ .rat 1) :=
    (t.pair t).reg .divQ .divQ (fun u ↦ by simp [WithLiterals.Prim.eval,nz u])
      (fun u ↦ by simp [Prim.eval,nz u])
  exact Act.pair ⟨_,unit⟩ q

end

/-- Word count of the three arrays in Theorem 1.1. -/
theorem inputWords :
    Time (fun I : TrimodularIP.Instance ↦ I.m + I.n) (fun I ↦ I.input.words) := by
  let sz := fun I : TrimodularIP.Instance ↦ I.m + I.n
  have hp : Time sz TrimodularIP.Instance.m := Small.base.mono fun _ ↦ Nat.le_add_right ..
  have hn : Time sz TrimodularIP.Instance.n := Small.base.mono fun _ ↦ Nat.le_add_left ..
  have row := (hn.add hn).add (.const 1)
  have mat := ((hp.mul row).add hp).add (.const 1)
  have rhs := (hp.add hp).add (.const 1)
  have cost := (row.add row).add (.const 1)
  simp only [TrimodularIP.Instance.input,Value.integerMatrix,Value.words,Value.integerVector,
    Value.rats_words,Value.fractions,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
  exact (mat.add ((rhs.add cost).add (.const 1))).add (.const 1)

end GroupOptimization.TrimodularIP.Program
