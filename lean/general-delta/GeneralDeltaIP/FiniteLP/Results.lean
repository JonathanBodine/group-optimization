import GeneralDeltaIP.FiniteLP.Cert
import GroupOptimization.GroupConstrainedIP.Lemmas.BoundedTUProblem

/-! # A timed program for finite rational linear optima

For each fixed entry bound the program supplies unit denominators to
Paper II's LP routine and clears the two optimal arrays separately.
Both dimensions are read from the vectors, including for empty matrices.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.FiniteLP

open Polyhedra GroupConstrainedIP Certificates GroupSFM GroupSFM.Machine
open TrimodularIP.Program Gain.PriceLP

private structure Request (B : ℕ) where
  m : ℕ
  n : ℕ
  P : Problem (Fin m) (Fin n)
  small : P.Small B
  ok : P.Ok

namespace Request

variable {B : ℕ}

private def size (i : Request B) := i.m + i.n
private def src (i : Request B) := i.P.input
private def accept (i : Request B) (out : Value) := ∃ Z, i.P.Cert Z ∧ out = Z.output

private theorem words : Time (size (B := B)) (fun i ↦ i.src.words) := by
  have hm : Time (size (B := B)) m := Small.base.mono fun _ ↦ Nat.le_add_right ..
  have hn : Time (size (B := B)) n := Small.base.mono fun _ ↦ Nat.le_add_left ..
  have seed : Time (size (B := B)) (fun _ ↦ 4) := .const 4
  have row := (hn.add hn).add (.const 1)
  have mat := ((hm.mul row).add hm).add (.const 1)
  have rhs := (hm.add hm).add (.const 1)
  simp only [src, Problem.input, Value.integerMatrix, Value.words, Value.integerVector,
    Value.rats_words, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  exact (seed.add ((mat.add ((rhs.add row).add (.const 1))).add (.const 1))).add (.const 1)

private theorem solve {E : Env (Request B)} (arg : Act E src) : Computes E accept := by
  have seed : Act E (fun _ ↦ Seed.seed true) := arg.fst
  have bound : Act E (fun _ ↦ .idx B) := mapAct seed seed fun D _ ↦ Run.const D B
  have hb := arg.snd.snd.fst
  have hc := arg.snd.snd.snd
  have dim := ((indexBound hb.len).add (indexBound hc.len)).add (.const B)
  have input := bound.pair (arg.snd.fst.pair ((rhsAct seed hb).pair (rhsAct seed hc)))
  obtain ⟨code,d,e,run⟩ := linearProgramming
  obtain ⟨out,ho,reply⟩ := subroutine input dim fun i ↦
    run i.m i.n B i.P.A (rhs i.P.b) (rhs i.P.c) i.small
  choose x y he cert using fun i ↦ decode i.P i.ok (reply i)
  have pair := (actCongr ho he).snd
  have primal := priceAct (v := x) seed pair.fst
  have dual := priceAct (v := y) seed pair.snd
  refine ⟨_, primal.pair dual, fun i ↦ ⟨witness (x i) (y i), cert i, ?_⟩⟩
  simp [witness, Witness.output, price, Gain.Price.encode]

end Request

open Request

theorem program : Program := by
  intro B
  let E := make size src (words (B := B))
  have arg : Act E src := Act.arg _ rfl
  obtain ⟨out,ho,ok⟩ := solve arg
  obtain ⟨code,d,e,run⟩ :=
    Act.finish (N := size) (src := src) (h := words) (accept := accept) ho ok
  exact ⟨code,d,e,fun {m n} P small valid ↦ run ⟨m,n,P,small,valid⟩⟩

end GroupOptimization.GeneralDeltaIP.FiniteLP
