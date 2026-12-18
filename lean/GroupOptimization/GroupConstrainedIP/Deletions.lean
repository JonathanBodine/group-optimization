import GroupOptimization.GroupConstrainedIP.Programs.MatrixBounds
import GroupOptimization.GroupConstrainedIP.RegularityWithUnitRows

/-!
# Corollary 1.7. Matrices made TU by row and column deletions
-/

noncomputable section

namespace GroupOptimization

namespace IP.Inequalities

open Polyhedra

variable {p n : ℕ} {G : Type} [AddCommGroup G] (P : Inequalities p n G)

/-- Corollary 1.7 allows up to k rows and up to k columns to be removed. -/
def Deletes (k : ℕ) : Prop :=
  ∃ (R : Finset (Fin p)) (J : Finset (Fin n)),
    R.card ≤ k ∧ J.card ≤ k ∧ TotallyUnimodular (Near.restrict P.A Rᶜ Jᶜ)

end IP.Inequalities

namespace GroupConstrainedIP

open GroupSFM.Machine Polyhedra IP

private theorem deletions_aux_promise {p n k : ℕ} {G : Type} [AddCommGroup G]
    {P : Inequalities p n G} (h : P.Deletes k) : Near.RegularDeletion P.A k k := by
  obtain ⟨R, J, hR, hJ, hTU⟩ := h
  refine ⟨J, R, ?_, ?_, regularRowsOfTU hTU.one_fromRows⟩
  · exact (Matrix.rank_le_card_width _).trans (by simpa using hJ)
  · exact (Matrix.rank_le_card_height _).trans (by simpa using hR)

private def deletions_aux_input (I : Center.Data) : Value :=
  boxInput I.L I.c I.sys.T I.sys.lower I.sys.upper (fun _ ↦ none) (some ∘ I.sys.b)

private theorem deletions_aux_correct (I : Center.Data) :
    BoxOptimum I.L I.c I.sys.T I.sys.lower I.sys.upper (fun _ ↦ none) (some ∘ I.sys.b) =
      (InequalityIP.Trial.problem ⟨I, fun _ ↦ false⟩).Correct := by
  unfold BoxOptimum Inequalities.Correct
  congr 1
  · funext x
    simp [Inequalities.Feasible, InequalityIP.Trial.problem, Within, Pi.le_def, and_assoc]
  · funext z
    simp [Inequalities.Direction, InequalityIP.Trial.problem, Recedes, Pi.le_def, and_assoc]

/-- Form the two row endpoint arrays. The zero placeholder for a missing lower
bound is obtained by subtracting the current right-hand side from itself. -/
private theorem deletions_aux_prepare :
    ∃ p, Seed.Integral.Runs Center.Data.size (fun I B ↦ I.input.width ≤ B)
      Center.Data.input p deletions_aux_input := by
  let E := Certificates.make Center.Data.size Center.Data.input centerInputWords
  have arg : Seed.SP E Center.Data.input := Seed.Run.arg _
  have b := arg.snd.snd.fst
  have lo : Seed.SP E (fun I ↦ .ends (fun _ : Fin I.p ↦ none)) := by
    refine b.len.vec fun D l i ↦ ?_
    have t := (b.pull l).get (i := fun u ↦ u.2) i
    exact ((Seed.Run.no D).both (t.subQ t)).congr fun _ ↦ by simp [Value.endpoint]
  have hi : Seed.SP E (fun I ↦ .ends (some ∘ I.sys.b)) := by
    refine b.len.vec fun D l i ↦ ?_
    exact (Seed.Run.yes D).both ((b.pull l).get (i := fun u ↦ u.2) i)
  have bounds := arg.snd.snd.snd
  have row := arg.fst.both (arg.snd.fst.both (lo.both (hi.both bounds.snd.snd)))
  have box : Seed.SP E deletions_aux_input := row.both (bounds.fst.both bounds.snd.fst)
  have src : Certificates.Act E Center.Data.input := Certificates.Act.arg _ rfl
  obtain ⟨_, table⟩ := src.fst.fst
  obtain ⟨_, same⟩ := src
  have pad := same.pair (table.pair same)
  have init := pad.comp (Seed.Integral.start (fun I ↦ (I.L.e.symm 0).pos) pad.out)
  obtain ⟨_, run⟩ := Seed.Integral.discrete (fun _ ↦ rfl) box
  exact ⟨_, ((init.comp init.out.first).pair same).comp run⟩

/-- Charge for preparing the input and for the solver run on the prepared input. -/
private theorem deletions_aux_comp {Ω : Type*} {N : Ω → ℕ} {x y : Ω → Value} {p : ICode}
    (hp : Seed.Integral.Runs N (fun i B ↦ (x i).width ≤ B) x p y) (d e : ℕ) :
    ∃ d' e' : ℕ, ∀ (i : Ω) {q : ICode} {n : ℕ} {correct : Answer n → Prop},
      Solves q d e (N i) (y i) correct → Solves (.comp p q) d' e' (N i) (x i) correct := by
  have hw := hp.out.2
  obtain ⟨t, ht, htime, hbits⟩ := hp
  obtain ⟨d', hd⟩ := Time.bound ((htime.add ((Small.base.add (.const 2)).pow d)).add (.const 1))
  obtain ⟨e', he⟩ := hbits.max (((Small.base.add hw).add (.const 2)).pow e)
  refine ⟨d', e', ?_⟩
  rintro i q n correct ⟨u, out, hu, _, huTime, huBits, ok⟩
  rw [one_mul] at huTime huBits
  have exec := IExec.comp (ht i) hu
  refine ⟨_, _, exec, (Seed.Integral.noCalls exec).1, ?_, ?_, ok⟩
  · rw [one_mul]
    exact (Nat.add_le_add_right (Nat.add_le_add_left huTime _) _).trans (hd i)
  · rw [one_mul]
    exact (max_le_max le_rfl huBits).trans (he i (x i).width le_rfl)

/-- Corollary 1.7 (Matrices made TU by row and column deletions).
Under the all-minor bound Δ, if deleting up to k rows and up to k columns leaves a TU matrix,
solve (1.2) with variable bounds in deterministic strongly polynomial time without the deletion
sets. -/
theorem deletions (Δ k : ℕ) (hΔ : 1 ≤ Δ) :
    ∃ q : ICode, ∀ (G : Type) [AddCommGroup G] [Fintype G],
      ∃ d e : ℕ, ∀ I : Center.Data, (I.L.G ≃+ G) →
        -- Each row is an inequality in (1.2). No equality flags are input.
        let P := InequalityIP.Trial.problem ⟨I, fun _ ↦ false⟩
        AllMinors P.A Δ → P.Deletes k →
        Solves q d e I.size I.input P.Correct := by
  obtain ⟨q, hq⟩ := regularityWithUnitRows Δ k k hΔ
  obtain ⟨p, hp⟩ := deletions_aux_prepare
  refine ⟨.comp p q, ?_⟩
  intro G _ _
  obtain ⟨d, e, solve⟩ := hq G
  obtain ⟨d', e', compose⟩ := deletions_aux_comp hp d e
  refine ⟨d', e', ?_⟩
  intro I iso P hA hdel
  have hreg := deletions_aux_promise hdel
  have hT : P.A = I.sys.T := rfl
  rw [hT] at hA hreg
  have hs := solve I.L I.c I.sys.T I.sys.lower I.sys.upper (fun _ ↦ none) (some ∘ I.sys.b)
    iso hA hreg
  rw [deletions_aux_correct I] at hs
  exact compose I hs

end GroupConstrainedIP

end GroupOptimization
