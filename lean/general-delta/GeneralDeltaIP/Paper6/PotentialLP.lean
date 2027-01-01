import GeneralDeltaChallenges.Paper6Views
import GeneralDeltaIP.Paper6.PotentialStrong

/-! # A strong center LP with unbounded register values -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.FiniteLP

open GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates
open private OptionalRequest OptionalRequest.src OptionalRequest.accept OptionalRequest.solve
  OptionalRequest.mk OptionalRequest.m OptionalRequest.n OptionalRequest.P from GeneralDeltaIP.OptionalLP.Results

theorem optionalByDimension (B : ℕ) : ∃ (q : ICode) (d e : ℕ),
    ∀ {m n : ℕ} (P : Problem (Fin m) (Fin n)), P.Small B → P.noRay →
      Runs q d e (m+n) P.input fun out ↦
        ∃ (p : ℕ) (x : Fin n → ℤ), 0 < p ∧
          ((∃ y, P.holds y) → P.maximizes (fun j ↦ (x j : ℚ) / (p : ℚ))) ∧
          out = .pair (.rat p) (.integerVector x) := by
  let N := fun i : OptionalRequest B ↦ OptionalRequest.m i + OptionalRequest.n i
  have words : Time N (fun i ↦ (OptionalRequest.src i).words) := by
    have t : Time N N := Small.base
    refine ((((t.mul t).mul (.const 2)).add (t.mul (.const 10))).add (.const 20)).mono fun i ↦ ?_
    simp only [OptionalRequest.src,Problem.input,Value.words,Value.integerMatrix,Value.integerVector,
      Value.rats_words,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,N]
    nlinarith
  let E := make N OptionalRequest.src words
  have arg : Act E OptionalRequest.src := Act.arg _ rfl
  obtain ⟨_,out,h⟩ := OptionalRequest.solve arg
  obtain ⟨p,d,e,run⟩ := Act.finish (N := N) (src := OptionalRequest.src) (h := words)
    (accept := OptionalRequest.accept) out h
  exact ⟨p,d,e,fun {m n} P small ray ↦ run (OptionalRequest.mk m n P small ray)⟩

end GroupOptimization.GeneralDeltaIP.FiniteLP

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Potential

open Finset Matrix Stable Stable.Box
open Stable.Clause (Literal)
open GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates TrimodularIP.Program
open scoped Classical

variable {Ω : Type} {E : Env Ω} {n : Ω → ℕ} {w : ∀ i, Fin (n i) → ℤ}
  {C : ∀ i, Stable.Box.System (Fin (n i))}

theorem tiltLarge {k : Ω → ℕ}
    (size : SP E (fun i ↦ .rat (k i)))
    (data : SP E (fun i ↦ .integerVector (w i))) :
    SP E (fun i ↦ .integerVector (tilt (k i) (w i))) := by
  have radix : SP E (fun i ↦ .rat (base (k i))) :=
    ((((Run.const E 4).castQ).mulQ size).addQ (Run.const E 3).castQ).congr fun _ ↦ by simp [base]
  have scale := radix.powQ data.len
  refine data.len.vector fun _ l j ↦ ?_
  have high := (scale.pull l).mulQ ((data.pull l).entry j)
  exact (high.addQ ((radix.pull l).powQ j)).congr fun _ ↦ by simp [Stable.Box.tilt]

open BoxLP WalkLP

theorem rhsCode (h : SP E (fun i ↦ .idx (n i)))
    (info : SP E (fun i ↦ raw (C i))) :
    SP E (fun i ↦ (BoxLP.rows (n i)).weights fun p ↦ BoxLP.rhs (C i) (full (C i)) p.1 p.2) := by
  let L := fun i ↦ states (n i)
  have len := statesCount h
  refine NumberLP.prodTable L L
    (fun i p ↦ .rat (BoxLP.rhs (C i) (full (C i)) p.1 p.2)) len ?_
  refine len.vec fun F l a ↦ (len.pull l).vec fun U r b ↦ ?_
  have p := atKey (E := F) (fun i ↦ L i.1) a
  have q := atKey (E := U) (fun i ↦ L i.1.1) b
  have same := ((nodeParts (h.pull l) p).1.pull r).eqFin (nodeParts (h.pull (r.trans l)) q).1
  have up := (info.snd.fst.pull l).entry a
  have pair := (((info.snd.snd.pull l).get (i := fun i ↦ i.2) a).pull r).entry b
  refine (same.ite ((up.addQ up).pull r) pair).congr fun i ↦ ?_
  have top (j) (k) : min (2*(C j).upper k) (full (C j) k) = 2*(C j).upper k :=
    min_eq_left (mul_le_mul_of_nonneg_left ((C j).box k) (by norm_num))
  by_cases eq : ((L i.1.1).e i.1.2).1 = ((L i.1.1).e i.2).1 <;>
    simp only [L,states,WalkLP.vertices] at eq ⊢ <;>
    simp only [BoxLP.rhs,top] <;> simp [eq,two_mul] <;> rfl

end GroupOptimization.GeneralDeltaIP.Paper.S6.Potential
