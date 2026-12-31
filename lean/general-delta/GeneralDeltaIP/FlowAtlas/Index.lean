import GeneralDeltaIP.FlowAtlas.Roots
import GeneralDeltaIP.FlowFixed.Branch
import GeneralDeltaIP.WalkCode.Matrix
import GeneralDeltaIP.FlowPrivate.Menu

/-! # Selecting all the unit transfers in the numbered list -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Tables

open Finset GainGraphs GroupSFM GroupSFM.Machine
open scoped Classical

namespace Atlas

open GroupConstrainedIP FlowPrivate Terminals ResiduePatterns Stable
open Terrain.Sorted.Farm

variable {G : Type} [AddCommGroup G] {g r n m : ℕ} {J : Instance G}

open TrimodularIP.Margin Certificates

variable {Ω : Type} {src : Ω → Value} {F : Env Ω}
  {e : Fin g ≃ G} {J : Ω → Instance G} {n m : Ω → ℕ}

open private locate from GeneralDeltaIP.FarmLP.Numbering

theorem pairParts {U V : Ω → Type} (L : ∀ i, Numbering (U i)) (R : ∀ i, Numbering (V i))
    (z : ∀ i, U i × V i) (a : SP F (fun i ↦ .idx (L i).n)) (b : SP F (fun i ↦ .idx (R i).n))
    (h : SP F (fun i ↦ ((L i).prod (R i)).key (z i))) :
    SP F (fun i ↦ (L i).key (z i).1) ∧ SP F (fun i ↦ (R i).key (z i).2) := by
  let x := fun i ↦ (L i).e.symm (z i).1
  let y := fun i ↦ (R i).e.symm (z i).2
  have k : SP F (fun i ↦ .idx (Graphic.Grid.pack (x i) (y i)).val) := h
  exact ⟨(a.gridRow b k).congr fun i ↦ congrArg (fun j ↦ Value.idx (j : Fin (L i).n).val)
      (Graphic.Grid.row_pack (x i) (y i)),
    (b.unpackVertex a k).congr fun i ↦ congrArg (fun j ↦ Value.idx (j : Fin (R i).n).val)
      (Graphic.Grid.col_pack (x i) (y i))⟩

omit [AddCommGroup G] in
theorem widthsCode (h : SP F (fun i ↦ (J i).input e)) :
    SP F (fun i ↦ Pricing.widths (widths (J i))) :=
  h.fst.snd.len.vec fun _ l j ↦ ((h.fst.snd.pull l).get (i := fun i ↦ i.2) j).len

omit [AddCommGroup G] in
theorem parts {u : ∀ i, Fin (all (J i)).n} (h : SP F (fun i ↦ (J i).input e))
    (k : SP F (fun i ↦ .idx (u i).val)) :
    let z := fun i ↦ (all (J i)).e (u i)
    SP F (fun i ↦ .idx (z i).1.1.val) ∧ SP F (fun i ↦ .idx (z i).1.2.val) ∧
    SP F (fun i ↦ .idx (z i).2.1.val) ∧ SP F (fun i ↦ .idx (z i).2.2.val) := by
  let z := fun i ↦ (all (J i)).e (u i)
  have a := widthsCode h
  obtain ⟨p,q⟩ := pairParts (fun i ↦ blocks (widths (J i)))
    (fun _ ↦ (Numbering.fin 3).prod (.fin 3)) z (totalCode a) (Run.const F 9)
    (WalkLP.atKey (fun i ↦ all (J i)) k)
  have b := locate (t := fun i ↦ (blocks (widths (J i))).e.symm (z i).1) a p
  simp only [Equiv.apply_symm_apply] at b
  exact ⟨b.1,b.2.congr (fun i ↦ congrArg (fun j : Index (widths (J i)) ↦ Value.idx j.2.val)
    (Equiv.apply_symm_apply _ _)),pairParts (fun _ ↦ .fin 3) (fun _ ↦ .fin 3) (fun i ↦ (z i).2)
    (Run.const F 3) (Run.const F 3) q⟩

private theorem checkRoot {x y : Ω → Triple} {a b : Ω → Fin 3}
    (u : SP F (fun i ↦ .integerVector (x i))) (v : SP F (fun i ↦ .integerVector (y i)))
    (p : SP F (fun i ↦ .idx (a i).val)) (q : SP F (fun i ↦ .idx (b i).val)) :
    SP F (fun i ↦ .bit (decide (a i ≠ b i ∧ x i - y i = rootKey (a i) (b i)))) := by
  refine (p.eqFin q).neg.conj (Q := fun _ _ ↦ True) ?_
  refine (u.len.all (R := fun i j ↦ x i j - y i j = rootKey (a i) (b i) j) ?_).iff
    fun _ ↦ funext_iff.symm
  intro K l j
  have c := (j.eqFin (p.pull l)).ite (Run.oneQ K) (Run.zeroQ K)
  have d := (j.eqFin (q.pull l)).ite (Run.oneQ K) (Run.zeroQ K)
  have f := Run.subQ ((u.pull l).entry j) ((v.pull l).entry j)
  have one : SP K (fun i ↦ .rat (if i.2 = a i.1 then 1 else 0)) :=
    c.congr fun _ ↦ by simp [apply_ite Value.rat]
  have two : SP K (fun i ↦ .rat (if i.2 = b i.1 then 1 else 0)) :=
    d.congr fun _ ↦ by simp [apply_ite Value.rat]
  exact (f.eqQ (one.subQ two)).iff fun i ↦ by
    by_cases h : i.2 = a i.1 <;> by_cases k : i.2 = b i.1 <;>
      simp [rootKey,h,k] <;> norm_cast

omit [AddCommGroup G] in
theorem maskCode (h : SP F (fun i ↦ (J i).input e)) :
    SP F (fun i ↦ .mask (keep (J i))) := by
  have total : SP F (fun i ↦ .idx (all (J i)).n) :=
    (totalCode (widthsCode h)).mul (Run.const F 9)
  refine total.mask fun _ l k ↦ ?_
  obtain ⟨j,u,p,q⟩ := parts (u := fun i ↦ i.2) (h.pull l) k
  have menu := (h.fst.snd.pull l).get j
  have x := (h.snd.fst.pull l).get j
  have m := menu.get (i := fun i ↦ (J i.1).x ((all (J i.1)).e i.2).1.1) x
  exact (checkRoot (menu.get u).fst m.fst p q).iff fun _ ↦ by rw [keep,mem_filter]; exact (and_iff_right (mem_univ _)).symm

end Atlas
end GroupOptimization.GeneralDeltaIP.Flow.Tables
