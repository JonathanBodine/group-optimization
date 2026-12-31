import GeneralDeltaChallenges.OptionalLP
import GeneralDeltaIP.PriceLP.Encoding
import GroupOptimization.GroupConstrainedIP.Lemmas.Certificates.Replies
import GroupOptimization.GroupConstrainedIP.Lemmas.BoundedTUProblem

/-! # Optimization allowing an empty feasible set

The no-ray hypothesis excludes the unbounded reply. Only the feasible
branch clears primal denominators. On a Farkas reply the program supplies
the zero vector with denominator one, using the length of the objective.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.FiniteLP

open Matrix Polyhedra IP GroupConstrainedIP Certificates GroupSFM GroupSFM.Machine
open TrimodularIP.Program Gain.PriceLP

private structure OptionalRequest (B : ℕ) where
  m : ℕ
  n : ℕ
  P : Problem (Fin m) (Fin n)
  small : P.Small B
  ray : P.noRay

namespace OptionalRequest

variable {B : ℕ}

private def src (i : OptionalRequest B) := i.P.input
private def size (i : OptionalRequest B) := Gain.cost i.src

private def accept (i : OptionalRequest B) (out : Value) :=
  ∃ (p : ℕ) (x : Fin i.n → ℤ), 0 < p ∧
    ((∃ y, i.P.holds y) → i.P.maximizes (fun j ↦ (x j : ℚ) / (p : ℚ))) ∧
    out = .pair (.rat p) (.integerVector x)

private theorem status (i : OptionalRequest B) {out : Value}
    (h : LPReply i.P.A (rhs i.P.b).val (rhs i.P.c).val out) :
    ∃ (tag : Bool) (payload : Value),
      out = .pair (.pair (.bit tag) (.bit tag)) payload ∧
      (tag = true → ∃ (x : Fractions i.n) (rest : Value),
        payload = .pair (.fractions x) rest ∧ i.P.maximizes x.val) ∧
      (tag ≠ true → ¬ ∃ y, i.P.holds y) := by
  rw [rhs_val, rhs_val] at h
  rcases h with ⟨_,he,hf⟩ | ⟨_,z,_,_,hz,hp⟩ | ⟨x,y,he,pr,nn,du,eq,_⟩
  · exact ⟨false, _, he, by simp, fun _ ↦ noPoint hf⟩
  · exact (hp.not_ge (i.ray z.val hz)).elim
  refine ⟨true, _, he, fun _ ↦ ⟨x, .fractions y, rfl, pr, ?_⟩, by simp⟩
  intro w hw
  change overQ i.P.A *ᵥ w ≤ intVec ℚ i.P.b at hw
  have le := dotProduct_le_dotProduct_of_nonneg_right hw nn
  rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, du, ← eq] at le
  exact le

private theorem solve {E : Env (OptionalRequest B)} (arg : Act E src) :
    Computes E accept := by
  have seed : Act E (fun _ ↦ Seed.seed true) := arg.fst
  have bound : Act E (fun _ ↦ .idx B) := mapAct seed seed fun D _ ↦ Run.const D B
  have hb := arg.snd.snd.fst
  have hc := arg.snd.snd.snd
  have dim := ((indexBound hb.len).add (indexBound hc.len)).add (.const B)
  have input := bound.pair (arg.snd.fst.pair ((rhsAct seed hb).pair (rhsAct seed hc)))
  obtain ⟨code,d,e,run⟩ := linearProgramming
  obtain ⟨out,ho,reply⟩ := subroutine input dim fun i ↦
    run i.m i.n B i.P.A (rhs i.P.b) (rhs i.P.c) i.small
  choose tag payload he yes no using fun i ↦ status i (reply i)
  have data := actCongr ho he
  let C := fun i ↦ tag i = true
  have test : Act E (fun i ↦ .bit (decide (C i))) :=
    actCongr data.fst.fst fun i ↦ by simp [C]
  refine branchAct (C := C) test ?_ ?_
  · choose x rest hx best using fun i : {i // C i} ↦ yes i.val i.property
    have point := (actCongr (actOn data.snd C) hx).fst
    have enc := priceAct (v := x) (actOn seed C) point
    refine ⟨_, enc, fun i ↦ ⟨factor (x i), clearVec (x i), positive (x i), fun _ ↦ ?_, ?_⟩⟩
    · have val : (fun j ↦ (clearVec (x i) j : ℚ) / (factor (x i) : ℚ)) =
          (price (x i)).val := by
        funext j
        simp [Gain.Price.val, price]
      rw [val, price_val]
      exact best i
    simp [price, Gain.Price.encode]
  have zero := zeroAct (actOn seed (fun i ↦ ¬ C i)) (actOn hc.len (fun i ↦ ¬ C i))
  refine ⟨_, zero, fun i ↦ ⟨1, 0, Nat.one_pos, fun h ↦ (no i.val i.property h).elim, ?_⟩⟩
  simp [Gain.Price.encode]

end OptionalRequest

open OptionalRequest

theorem optional : Optional := by
  intro B
  have words : Time (size (B := B)) (fun i ↦ i.src.words) :=
    Small.base.mono fun _ ↦ Nat.le_add_right ..
  let E := make size src words
  have arg : Act E src := Act.arg _ rfl
  obtain ⟨out,ho,ok⟩ := solve arg
  obtain ⟨code,d,e,run⟩ :=
    Act.finish (N := size) (src := src) (h := words) (accept := accept) ho ok
  exact ⟨code,d,e,fun {m n} P small ray ↦ run ⟨m,n,P,small,ray⟩⟩

end GroupOptimization.GeneralDeltaIP.FiniteLP
