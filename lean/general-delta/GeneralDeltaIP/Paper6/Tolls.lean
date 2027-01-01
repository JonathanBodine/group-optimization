import GeneralDeltaChallenges.Paper6Tolls
import GeneralDeltaIP.FlowToll.Raw

/-! # Apply the strong fixed-subgroup routine at the trivial subgroup

Use the rational input without clearing it first. The packing bound
can be enlarged to include the requested number of deletions, and the
rounding theorem certifies robustness of every returned packing. -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Tolls

open Finset GroupSFM GroupSFM.Machine GainGraphs GroupConstrainedIP NetworkOpt IP
open scoped Classical

open Certificates TrimodularIP.Program TrimodularIP.Margin
  roundingCycles_aux_Bounds testForFixedSubgroup_aux_Test

namespace Job

variable {h c κ : ℕ} (i : Job h)

theorem words : Time (@size h) (fun i ↦ i.src.words) := by
  have t : Time (@size h) size := Small.base
  have g := roundingCycles_aux_graph (g := fun i : Job h ↦ i.g) (P := Job.D)
    (t.mono fun i ↦ by unfold size; omega) (t.mono fun i ↦ by unfold size; omega)
    (t.mono fun i ↦ by unfold size; omega)
  exact WordCost.pair (.const _) (WordCost.pair g (WordCost.fractions (.const 1)))

def raw (κ : ℕ) : testForFixedSubgroup_aux_Test.Input :=
  ⟨h+2,κ,i.n,i.e,i.k,i.G,i.add,i.g,i.D,i.a,⊥,⊥,i.nonneg,i.pos⟩

theorem translate (hc : c ≤ κ) (confine : Wall.PackingGainsAfterDeletion.{0,0,0} (h+2) κ)
    {out} (r : (i.raw κ).ok out) : i.reply (Ξ₂ (h+2) κ) (Ξ₁ (h+2) κ) c out := by
  rcases r with ⟨y,he,⟨nn,b⟩,ok⟩ | ⟨U,he,light⟩
  · refine .inl ⟨y,he,⟨nn,b.trans ?_⟩,ok⟩
    change (Ξ₂ (h+2) κ : ℚ) ≤ _
    exact_mod_cast (show Ξ₂ (h+2) κ ≤ 4 * Ξ₂ (h+2) κ by omega)
  refine .inr ⟨U,he,light,?_⟩
  obtain ⟨_,_,_,_,_,run⟩ := roundingCycles
  obtain ⟨_,_,_,_,_,_,S,_,bound,ok⟩ := run (h+2) κ (by omega) confine i.G i.g i.D
    i.a U (i.small.trans (Nat.le_add_right ..)) i.nonneg i.pos light
  exact ⟨S,bound,fun X hx ↦ ok X (hx.trans hc)⟩

theorem encode (κ : ℕ) {E : Env (Job h)} (a : SP E src) :
    SP E (fun i ↦ (i.raw κ).src) := by
  have t := a.snd.fst.snd.snd.snd.fst
  have mask : SP E (fun i ↦ subgroupInput i.g ⊥) := by
    refine t.len.vec fun _ l j ↦ ?_
    have row := (t.pull l).get (i := fun i ↦ i.2) j
    have val := row.get (i := fun i ↦ i.2) j
    refine (val.eqFin j).iff fun i ↦ ?_
    simp [Toll.mask,Equiv.symm_apply_eq]
  exact ((Run.const E (h+2)).both (Run.const E κ)).both
    (a.snd.fst.both (a.snd.snd.both (mask.both mask)))

end Job

theorem vertexTolls : VertexTolls := by
  intro h c _ _
  obtain ⟨κ,hc,confine⟩ := Flow.Tolls.enlarged h c
  refine ⟨Ξ₂ (h+2) κ,Ξ₁ (h+2) κ,by unfold Ξ₂ batchSize; positivity,by unfold Ξ₁; omega,?_⟩
  obtain ⟨y,hy,ok⟩ := testForFixedSubgroup_aux_program
  obtain ⟨q,d,b,_,_,run⟩ := roundingCycles_aux_finish
    (Computable.const 0) hy (accept := testForFixedSubgroup_aux_Test.Input.ok) ok
  let E := make (@Job.size h) Job.src Job.words
  have arg : Act E Job.src := Act.arg _ rfl
  have inp := mapAct arg.fst arg fun _ ↦ Job.encode κ
  have dim : Time E.N (@Job.size h) := Small.base
  obtain ⟨out,code,reply⟩ := subroutine (q := q) (d := d (h+2,κ)) (e := b (h+2,κ))
    (P := fun i : Job h ↦ (i.raw κ).ok) inp dim fun i ↦ run (i.raw κ)
  exact Act.finish (N := Job.size) (src := Job.src) (h := Job.words)
    (accept := fun i : Job h ↦ i.reply (Ξ₂ (h+2) κ) (Ξ₁ (h+2) κ) c) code (fun i ↦ i.translate hc confine (reply i))

end GroupOptimization.GeneralDeltaIP.Paper.S6.Tolls
