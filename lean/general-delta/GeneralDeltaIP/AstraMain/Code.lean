import GeneralDeltaIP.AstraMain.Rows
import GeneralDeltaIP.Encoding.Restore
import GeneralDeltaIP.Paper1.Solver

/-! # Theorem 1.1. Computing the box input and decoding both output vectors -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Rows

open Matrix Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

open GroupConstrainedIP.Certificates TrimodularIP.Program TrimodularIP.Short

variable {Δ g : ℕ} {Ω : Type} {E : Env Ω} {I : Ω → GeneralDeltaIP.Instance}
  {F : ∀ i, Pivot.Data (I i)} {L R : ∀ i, Labelling.{0} (I i).n}
  {w : ∀ i, Fractions (I i).n}

theorem bounds {m : Ω → ℕ} {b : ∀ i, Vec ℤ (m i)}
    (u : Act E (fun _ ↦ Seed.seed true)) (hb : Act E (fun i ↦ .integerVector (b i))) :
    Act E (fun i ↦ .pair (.ends (fun _ : Fin (m i) ↦ none)) (.ends (some ∘ b i))) := by
  refine mapAct u hb fun _ h ↦ ?_
  refine Run.both (h.len.vec fun D _ _ ↦ ?_) (h.len.vec fun D l hj ↦ ?_)
  · exact ((Run.no D).both (Run.zeroQ D)).congr fun _ ↦ by simp [Value.endpoint]
  exact (Run.yes D).both ((h.pull l).entry hj)

theorem prepare (h : ∀ i, (F i).Valid Δ)
    (u : Act E (fun _ ↦ Seed.seed true))
    (arg : Act E (fun i ↦ (I i).input))
    (hw : Act E (fun i ↦ .fractions (w i)))
    (fp : Act E (fun i ↦ (F i).input))
    (r : Act E (fun i ↦ (R i).input)) :
    Act E (fun i ↦ (problem (F i) (w i) (R i)).input) := by
  have m := arg.fst.len
  have ends := bounds (b := fun i ↦ (I i).b) u arg.snd.fst
  have z : Act E (fun i ↦ .fractions (integers (0 : Vec ℤ (I i).m))) := by
    refine mapAct u m fun D k ↦ ?_
    exact (k.vector fun V _ _ ↦ (Run.zeroQ V).congr fun _ ↦ by simp [integers]).both
      (k.vector fun V _ _ ↦ (Run.oneQ V).congr fun _ ↦ by simp [integers])
  have y : Act E (fun i ↦ (labels (F i) (R i)).input) := by
    refine computeAct u (r.pair (m.pair fp.snd.fst)) fun D hs t ↦ ?_
    refine (t.fst.fst.integer hs).pair (ISP.pair ?_ (t.fst.snd.snd.integer hs))
    refine (t.snd.fst.integer hs).vec fun V k hj ↦ ?_
    have c : SP V (fun i ↦ .heights ((F i.1).P.col i.2)) := (t.snd.snd.pull k).matrixColumn hj
    exact (t.fst.pull k).evaluateZ c (k.silent hs)
  have c : Act E (fun i ↦ .integerVector ((F i).cost (-clearVec (w i)))) := by
    refine mapAct u (fp.pair (m.pair hw)) fun D t ↦ ?_
    have f := negProgram (clearProgram (v := w) t.snd.snd)
    have b := Pivot.Data.costCode (F := F) h t.fst.fst t.fst.snd.fst t.snd.fst f
    exact (negProgram b.fst).congr fun i ↦ by simp [integers]
  exact u.pair (y.pair (arg.fst.pair (z.pair (ends.fst.pair (ends.snd.pair c)))))

theorem decode {z : ∀ i, Vec ℤ (I i).m}
    (h : ∀ i, (F i).Valid Δ) (u : Act E (fun _ ↦ Seed.seed true))
    (fp : Act E (fun i ↦ (F i).input)) (hz : Act E (fun i ↦ .integerVector (z i))) :
    Act E (fun i ↦ .integerVector ((F i).decode (z i))) :=
  computeAct u (fp.pair hz) fun _ hs t ↦ Pivot.Data.decodeCode h hs t.fst t.snd

theorem split {C : Ω → Prop} [DecidablePred C] {z : Ω → Value}
    (test : Act E (fun i ↦ .bit (decide (C i))))
    (yes : Act (E.on C) (fun i ↦ z i.1))
    (no : Act (E.on fun i ↦ ¬ C i) (fun i ↦ z i.1)) : Act E z := by
  obtain ⟨q,h⟩ := test
  exact Seed.Integral.split (E := E) (C := C) h yes no

theorem unpack {a : ∀ i, Answer (I i).m} (h : ∀ i, (F i).Valid Δ)
    (u : Act E (fun _ ↦ Seed.seed true)) (fp : Act E (fun i ↦ (F i).input))
    (ha : Act E (fun i ↦ .ipAnswer (a i))) :
    Act E (fun i ↦ .ipAnswer (restore (F i) (a i))) := by
  have shape (i) : ∃ (b c : Bool) (x d : Vec ℤ (I i).m),
      a i = if b then (if c then .unbounded x d else .optimal x) else .infeasible := by
    cases a i with
    | infeasible => exact ⟨false, false, 0, 0, rfl⟩
    | optimal x => exact ⟨true, false, x, 0, rfl⟩
    | unbounded x d => exact ⟨true, true, x, d, rfl⟩
  choose b c x d he using shape
  let payload := fun i ↦ if c i then Value.pair (.integerVector (x i)) (.integerVector (d i))
    else Value.integerVector (x i)
  have tagged : Act E (fun i ↦ .pair (.bit (b i))
      (if b i then .pair (.bit (c i)) (payload i) else .bit false)) :=
    actCongr ha fun i ↦ by rw [he]; unfold payload; cases b i <;> cases c i <;> rfl
  let B := fun i ↦ b i = true
  let C := fun i : {i // B i} ↦ c i.1 = true
  have t : Act E (fun i ↦ .bit (decide (B i))) := actCongr tagged.fst fun i ↦ by simp [B]
  refine split t ?_ ?_
  · have data : Act (E.on B) (fun i ↦ .pair (.bit (c i.1)) (payload i.1)) :=
      actCongr (actOn tagged.snd B) fun i ↦ ite_eq_left i.2
    have tt : Act (E.on B) (fun i ↦ .bit (decide (C i))) :=
      actCongr data.fst fun i ↦ by simp [C]
    have v := actOn u B
    have p := actOn fp B
    have y := v.fst.bool true
    refine split tt ?_ ?_
    · have pair : Act ((E.on B).on C) (fun i ↦
          .pair (.integerVector (x i.1.1)) (.integerVector (d i.1.1))) :=
        actCongr (actOn data.snd C) fun i ↦ ite_eq_left i.2
      have point := decode (F := fun i : {i // C i} ↦ F i.1.1) (z := fun i ↦ x i.1.1)
        (fun i ↦ h i.1.1) (actOn v C) (actOn p C) pair.fst
      have ray := decode (F := fun i : {i // C i} ↦ F i.1.1) (z := fun i ↦ d i.1.1)
        (fun i ↦ h i.1.1) (actOn v C) (actOn p C) pair.snd
      have a1 := actOn y C
      exact actCongr (a1.pair (a1.pair (point.pair ray))) fun i ↦ by
        rw [he, ite_eq_left i.1.2, ite_eq_left i.2]; rfl
    let N := fun i ↦ ¬ C i
    have x' : Act ((E.on B).on N) (fun i ↦ .integerVector (x i.1.1)) :=
      actCongr (actOn data.snd N) fun i ↦ ite_eq_right i.2
    have point := decode (F := fun i : {i // N i} ↦ F i.1.1) (z := fun i ↦ x i.1.1)
      (fun i ↦ h i.1.1) (actOn v N) (actOn p N) x'
    exact actCongr ((actOn y N).pair ((actOn (v.fst.bool false) N).pair point)) fun i ↦ by
      rw [he, ite_eq_left i.1.2, ite_eq_right i.2]; rfl
  exact actCongr (actOn ha fun i ↦ ¬ B i) fun i ↦ by rw [he, ite_eq_right i.2]; rfl

end GroupOptimization.GeneralDeltaIP.Astra.Rows
