import GeneralDeltaIP.Paper1.Retain
import GeneralDeltaIP.PanelList.Results
import GeneralDeltaIP.Binary.Duality

/-! # Enumeration of parallel branches without repeated indices -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S1

open Polyhedra IP Matrix GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

open Certificates TrimodularIP.Program TrimodularIP.Margin

namespace Layout

variable {Ω : Type} {n : Ω → ℕ} {E : Env Ω} {src : Ω → Value} {D g C K R L Z B : ℕ}
    {S : ∀ i, Source (n i)} {A : ∀ i, Layout (n i)}
    {s : ∀ i, Vec ℤ (A i).j} (a : ∀ i, Good (S i) (A i) K R L Z B)

open Gain.Panel.Tuples Graphic.Grid

theorem injective (m j : ℕ) : Function.Injective (values m j) := by
  induction j with
  | zero => exact fun i j _ ↦ by apply Fin.ext; have := i.isLt; have := j.isLt; simp at *; omega
  | succ j ih =>
    intro x y e
    have e0 := congrFun e 0
    have h : col x = col y := by
      apply Fin.ext
      simpa only [Gain.Panel.Tuples.values,Fin.cons_zero,sub_left_inj,Int.natCast_inj] using e0
    have ht : row x = row y := by
      apply ih
      exact funext fun k ↦ by simpa only [Gain.Panel.Tuples.values, Fin.cons_succ] using congrFun e k.succ
    exact (pack_rc x).symm.trans ((congrArg₂ pack ht h).trans (pack_rc y))

theorem tuples {j m : Ω → ℕ} (r : ℕ) (hj : ∀ i, j i ≤ r)
    (seed : Binary src (fun _ ↦ Seed.seed true))
    (dim : Binary src (fun i ↦ .idx (j i))) (bd : Binary src (fun i ↦ .idx (m i))) :
    Binary src (fun i ↦ .integerMatrix (Matrix.of (values (m i) (j i)))) := by
  refine Binary.map seed (dim.pair bd) fun F h ↦ ?_
  let key := fun i ↦ (⟨j i,Nat.lt_succ_of_le (hj i)⟩ : Fin (r+1))
  refine Run.finiteBranch (key := key)
    (body := fun a i ↦ .integerMatrix (Matrix.of (values (m i) a.val)))
    (fun a ↦ ?_) (fun a ↦ code h.snd a.val)
  exact (h.fst.eq (Run.const F a.val)).iff fun _ ↦
    ⟨fun e ↦ Fin.ext e,fun e ↦ congrArg Fin.val e⟩

include a in
theorem enumerate (hK : 0 < K) (hg : 0 < g) (hB : 0 < B)
    (v : ∀ i, (S i).Valid D g C)
    (arg : Binary src fun i ↦ (S i).input) (ha : Binary src fun i ↦ (A i).input) :
    Procedure src fun i ↦ (S i).report R L Z (Slice.ceiling R g B) := by
  let m := fun i ↦ bound L C (n i)
  let l := fun i ↦ (m i + m i + 1) ^ (A i).j
  let s : ∀ i, Fin (l i) → Vec ℤ (A i).j := fun i ↦ values (m i) (A i).j
  have seed := arg.fst
  have bd : Binary src (fun i ↦ .idx (m i)) :=
    Binary.map seed arg.snd.snd.snd.fst fun _ data ↦ bound_code L C data.len
  have list := tuples (j := fun i ↦ (A i).j) R (fun i ↦ (a i).valid.few)
    seed (Act.len ha.snd.fst) bd
  have b := Binary.arg (fun i : Steps l ↦ src i.1) (fun i ↦ .idx i.2.val)
  have point : Binary (fun i : Steps l ↦ .pair (src i.1) (.idx i.2.val))
      (fun i ↦ .integerVector (s i.1 i.2)) :=
    Binary.map (b.fst.seq (seed.pull Sigma.fst)) ((b.fst.seq (list.pull Sigma.fst)).pair b.snd)
      fun _ g ↦ g.fst.get (i := fun i ↦ i.2) g.snd
  have run := one (S := fun i : Steps l ↦ S i.1) (A := fun i ↦ A i.1)
    (s := fun i ↦ s i.1 i.2) (fun i ↦ a i.1) hK hg hB (fun i ↦ v i.1)
    (b.fst.seq (arg.pull Sigma.fst)) (b.fst.seq (ha.pull Sigma.fst)) point
  obtain ⟨out,items,hy⟩ := Procedure.tab
    (p := fun i j ↦ (S i).record (A i).T (A i).P (A i).W (Slice.ceiling R g B) (s i j))
    (Act.len list) run
  refine (ha.fst.pair (ha.snd.pair (list.pair items))).result fun i ↦ ?_
  refine ⟨_,_,_,(A i).T,(A i).P,(A i).W,(A i).z,_,s i,out i,rfl,(a i).full,?_,
    (a i).signed,(a i).valid.few,(a i).rank,(a i).valid.entry,(a i).entry,?_,hy i⟩
  · rw [Binary.distance_dual]; exact (a i).near
  intro y h
  obtain ⟨x,hx⟩ := covers _ (price_bound (v i) (W := (A i).P) (a i).valid.entry h.1)
  exact ⟨x,hx, fun w hw ↦ injective _ _ (hw.trans hx.symm)⟩

end Layout

end GroupOptimization.GeneralDeltaIP.Paper.S1
