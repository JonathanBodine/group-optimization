import GeneralDeltaIP.PriceLP.Call

/-! # A single timed program for restricted price feasibility

The empty list needs no call to the feasibility algorithm. The column
count in the input lets the program write all the zero numerators.
-/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Gain

open Polyhedra GroupConstrainedIP Certificates GroupSFM GroupSFM.Machine TrimodularIP.Program

namespace PriceLP.Request

theorem words : Time size (fun i => i.src.words) := by
  have hq : Time size q := Small.base.mono fun i => by unfold size; omega
  have hr : Time size r := Small.base.mono fun i => by unfold size; omega
  have hB : Time size B := Small.base.mono fun _ => Nat.le_add_left ..
  have seed : Time size (fun _ => 4) := .const 4
  have row := (hr.add hr).add (.const 1)
  have mat := ((hq.mul row).add hq).add (.const 1)
  have vec := (hq.add hq).add (.const 1)
  have header := ((hB.add (.const 1)).add (hr.add (.const 1))).add (.const 1)
  simp only [src, priceInput, Value.integerMatrix, Value.words, Value.integerVector,
    Value.rats_words, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  exact (seed.add ((header.add ((mat.add vec).add (.const 1))).add (.const 1))).add (.const 1)

theorem program {Ω : Type} {E : Env Ω} {I : Ω → Request}
    (arg : Act E (fun i => (I i).src)) : Computes E (fun i => (I i).accept) := by
  let C := fun i => (I i).q = 0
  refine branchAct (C := C) arg.snd.snd.snd.len.empty ?_ ?_
  · have unit : Act E (fun _ => Seed.seed true) := arg.fst
    have n := actOn arg.snd.fst.snd C
    have z := zeroAct (actOn unit C) n
    refine ⟨_, (n.bool true).pair z, fun i =>
      Or.inr ⟨⟨1, 0, by decide⟩, rfl, fun j => ?_⟩⟩
    exact (Nat.not_lt_zero j.val (i.property ▸ j.isLt)).elim
  · exact call (I := fun i : {i // ¬ C i} => I i.val)
      (actOn arg (fun i => ¬ C i)) (fun i => i.property)

end PriceLP.Request

open PriceLP.Request

theorem priceLP : PriceLP := by
  let E := make size src words
  have arg : Act E src := Act.arg _ rfl
  obtain ⟨out, ho, ok⟩ := program (I := id) arg
  obtain ⟨code, d, e, run⟩ :=
    Act.finish (N := size) (src := src) (h := words) (accept := accept) ho ok
  exact ⟨code, d, e, fun q r B A b h => run ⟨q, r, B, A, b, h⟩⟩

end GroupOptimization.GeneralDeltaIP.Gain
