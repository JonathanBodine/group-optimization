import GeneralDeltaChallenges.AstraLimits
import GeneralDeltaIP.AstraPotentials.Expand
import GroupOptimization.Minimization.Pricing

/-! # Computing and inserting coordinate bounds from the uncapped input -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Potentials

open Matrix Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical
open Finset Paper.S6 Paper.S6.Potential FlowPrivate ResiduePatterns Stable Stable.Box

variable {Ω : Type} {E : Env Ω} {n : Ω → ℕ}

namespace Limits

private theorem getCode {o : Ω → Option ℤ} {v : Ω → ℤ}
    (h : SP E (fun i ↦ field (o i))) (k : SP E (fun i ↦ .rat (v i))) :
    SP E (fun i ↦ .rat ((o i).getD (v i))) := by
  have a : SP E (fun i ↦ .bit (decide ((o i).isSome = true))) :=
    h.fst.congr fun i ↦ by simp
  exact (a.ite h.snd k).congr fun i ↦ by cases o i <;> simp

private theorem sumCode {v : ∀ i, Fin (n i) → ℤ}
    (h : SP E (fun i ↦ .integerVector (v i))) :
    SP E (fun i ↦ .rat ((∑ j, (v i j).natAbs : ℕ) : ℚ)) := by
  have s := h.len.sumQ (x := fun i j ↦ |(v i j : ℚ)|) fun _ l j ↦
    ((h.pull l).entry j).absQ
  exact s.congr fun i ↦ by
    simp only [Nat.cast_sum]
    congr 1
    exact sum_congr rfl fun j _ ↦ by rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]

private theorem fieldsCode {v : ∀ i, Fin (n i) → Option ℤ}
    (h : SP E (fun i ↦ .vec (n i) fun j ↦ field (v i j))) :
    SP E (fun i ↦ .rat ((∑ j, ((v i j).getD 0).natAbs : ℕ) : ℚ)) := by
  refine sumCode (v := fun i j ↦ (v i j).getD 0) ?_
  exact h.len.vec fun _ l j ↦ ((h.pull l).get (i := fun i ↦ i.2) j).snd

variable {A : ∀ i, Limits (n i)} {t : Ω → Entries}

theorem capCode (h : SP E (fun i ↦ (A i).input (t i))) :
    SP E (fun i ↦ .rat ((A i).cap (t i))) := by
  let L := fun i ↦ list (n i)
  have a := fieldsCode (v := fun i j ↦ (A i).single ((L i).e j)) h.fst
  have b := h.snd.fst.len.sumQ (x := fun i j ↦
      ((∑ k, ((A i).double ((L i).e j) ((L i).e k) |>.getD 0).natAbs : ℕ) : ℚ)) fun F l j ↦
    fieldsCode (E:=F) (v := fun i k ↦ (A i.1).double ((L i.1).e i.2) ((L i.1).e k))
      ((h.snd.fst.pull l).get (i := fun i ↦ i.2) j)
  have c := sumCode (v := fun i ↦ (t i).v) h.snd.snd
  have count : SP E (fun i ↦ .rat (n i)) := by
    refine (h.fst.len.castQ.divQ (Run.literalInt E 2) (by intro; norm_num)).congr fun i ↦ ?_
    change Value.rat (((n i * 2 : ℕ) : ℚ) / ((2:ℤ):ℚ)) = _
    simp
  exact ((count.addQ (Run.oneQ E)).mulQ ((((Run.oneQ E).addQ a).addQ b).addQ c)).congr
    fun i ↦ by simp only [cap,height,L,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_sum]

theorem rawCode (h : SP E (fun i ↦ (A i).input (t i))) :
    SP E (fun i ↦ raw ((A i).system (t i))) := by
  let L := fun i ↦ list (n i)
  have k := capCode (A:=A) (t:=t) h
  have z : SP E (fun i ↦ .rat (((A i).cap (t i) : ℕ) : ℤ)) :=
    k.congr fun _ ↦ by simp
  have first : SP E (fun i ↦ (L i).weights ((A i).system (t i)).upper) := by
    refine h.fst.len.vec fun _ l j ↦ ?_
    have o := (h.fst.pull l).get (i := fun i ↦ i.2) j
    have p := getCode (o := fun i ↦ (A i.1).single ((L i.1).e i.2)) o (z.pull l)
    exact (p.minQ (z.pull l)).congr fun _ ↦ by simp [system,L]
  have second : SP E (fun i ↦ (L i).loads ((A i).system (t i)).bound) := by
    refine h.snd.fst.len.vec fun _ l j ↦ ?_
    have row := (h.snd.fst.pull l).get (i := fun i ↦ i.2) j
    refine row.len.vec fun F r k ↦ ?_
    have o := (row.pull r).get (i := fun i ↦ i.2) k
    refine getCode (E:=F) (o := fun i ↦ (A i.1.1).double ((L i.1.1).e i.1.2) ((L i.1.1).e i.2))
      (v := fun i ↦ 2 * ((A i.1.1).cap (t i.1.1) : ℤ)) o ?_
    exact ((z.addQ z).pull (r.trans l)).congr fun _ ↦ by simp [two_mul]
  exact k.both (first.both second)

end Limits

theorem Reads.inputCode {P : Ω → Reads} (h : SP E (fun i ↦ (P i).input)) :
    SP E (fun i ↦ (P i).pairs.input) := by
  refine h.fst.both (Q := fun _ _ ↦ True) ?_
  refine h.snd.len.vec fun F l j ↦ ?_
  have x := (h.snd.pull l).get (i := fun i ↦ i.2) j
  exact (Limits.rawCode (E:=F) (A:=fun i ↦ ((P i.1).J i.2).A)
    (t:=fun i ↦ ((P i.1).J i.2).extra) x.fst).both x.snd

theorem Menus.inputCode {P : Ω → Menus} (h : SP E (fun i ↦ (P i).input)) :
    SP E (fun i ↦ (P i).cluster.input) := by
  refine h.fst.both (Q := fun _ _ ↦ True) ?_
  refine h.snd.len.vec fun F l j ↦ ?_
  have x := (h.snd.pull l).get (i := fun i ↦ i.2) j
  exact (Limits.rawCode (E:=F) (A:=fun i ↦ ((P i.1).J i.2).A)
    (t:=fun i ↦ ((P i.1).J i.2).extra) x.fst).both x.snd

end GroupOptimization.GeneralDeltaIP.Astra.Potentials
