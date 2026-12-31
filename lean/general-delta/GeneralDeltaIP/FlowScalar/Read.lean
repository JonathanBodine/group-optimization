import GeneralDeltaIP.FlowScalar.Valid
import GroupOptimization.GroupConstrainedIP.Lemmas.Certificates.Register
import GeneralDeltaIP.BitPrograms.Results
import GroupOptimization.Tape.Tables
import GroupOptimization.Graphic.GridProgram
import GroupOptimization.Minimization.Selection

/-! # Recovering slot widths and grid dimensions from the explicit menu -/

namespace GroupOptimization.GeneralDeltaIP.FlowScalar.Layout

open GroupSFM GroupSFM.Machine FlowPrivate ResiduePatterns GroupConstrainedIP Certificates
open scoped Classical

variable {Ω : Type} {E : Env Ω} {g : Ω → ℕ} {G : Ω → Type}
  {e : ∀ i, Fin (g i) ≃ G i} {T : ∀ i, Menu (G i)} {L : Ω → Layout}

structure Read (E : Env Ω) (L : Ω → Layout) : Prop where
  p : SP E (fun i ↦ .idx (L i).p)
  m : SP E (fun i ↦ .idx (L i).m)
  d : ∀ j, SP E (fun i ↦ .idx ((L i).d j))
  l : ∀ j, SP E (fun i ↦ .rat ((L i).l j))

theorem Read.pull {Ξ : Type} {D : Env Ξ} {π : Ξ → Ω}
    (h : Read E L) (r : Lift D E π) : Read D (fun i ↦ L (π i)) :=
  ⟨h.p.pull r,h.m.pull r,fun j ↦ (h.d j).pull r,fun j ↦ (h.l j).pull r⟩

private theorem scan {n : Ω → ℕ} {v : ∀ i, Fin (n i) → ℤ} {b : Ω → ℤ}
    (data : SP E (fun i ↦ Value.integerVector (v i)))
    (le : ∀ i j, v i j ≤ b i) (hit : ∀ i, ∃ j, v i j = b i) :
    SP E (fun i ↦ .rat (b i)) := by
  let best := fun i j ↦ ∀ k, v i k ≤ v i j
  have ex (i) : ∃ j, best i j := by
    obtain ⟨j,hj⟩ := hit i
    exact ⟨j,fun k ↦ (le i k).trans hj.ge⟩
  have index := data.len.selectIndex (R := best) ex ?_
  · refine (data.get index).congr fun i ↦ ?_
    obtain ⟨j,hj⟩ := hit i
    exact congrArg (fun z : ℤ ↦ Value.rat z)
      ((le _ _).antisymm (hj.ge.trans (pick_spec (ex i) j)))
  intro _ l j
  refine (data.len.pull l).all (R := fun i k ↦ v i.1 k ≤ v i.1 i.2) fun _ r k ↦ ?_
  have arr := data.pull (r.trans l)
  have one := arr.get (i := fun i ↦ i.1.2) (j.pull r)
  have two := arr.get (i := fun i ↦ i.2) k
  exact (two.leQ one).iff fun _ ↦ Int.cast_le

private theorem boundedIdx {k n : Ω → ℕ} (size : SP E (fun i ↦ .idx (n i)))
    (x : SP E (fun i ↦ .rat (k i))) (le : ∀ i, k i ≤ n i) :
    SP E (fun i ↦ .idx (k i)) := by
  have ex (i) : ∃ j : Fin (n i+1), j.val = k i := ⟨⟨_,Nat.lt_succ_of_le (le i)⟩,rfl⟩
  have idx := (size.add (Run.one E)).selectIndex (R := fun i j ↦ j.val = k i) ex
    fun _ r j ↦ (j.castQ.eqQ (x.pull r)).iff fun _ ↦ by norm_cast
  exact idx.congr fun i ↦ congrArg _ (pick_spec (ex i))

theorem readCode (f : ∀ i, (L i).Fits (T i)) (data : SP E (fun i ↦ (T i).input (e i))) :
    Read E L := by
  have vals (j : Fin 3) : SP E (fun i ↦ .integerVector fun a ↦ (T i).q a j) := by
    refine data.len.vector fun D r k ↦ ?_
    exact ((data.pull r).get (i := fun i ↦ i.2) k).fst.entry
      (j := fun _ ↦ j) (Run.const D j.val)
  have lo (j : Fin 3) : SP E (fun i ↦ .rat ((L i).l j)) := by
    have v := negProgram (b := fun i k ↦ (T i).q k j) (vals j)
    have low := scan (b := fun i ↦ -(L i).l j) v
      (fun i k ↦ neg_le_neg (((f i).covers k).2 j).1) (fun i ↦ by
        obtain ⟨a,h⟩ := (f i).lows j
        exact ⟨a,congrArg Neg.neg h⟩)
    exact low.negQ.congr fun _ ↦ by simp
  have dim (j) : SP E (fun i ↦ .idx ((L i).d j)) := by
    have hi := scan (b := fun i ↦ (L i).upper j) (vals j)
      (fun i k ↦ (((f i).covers k).2 j).2) (fun i ↦ (f i).highs j)
    exact boundedIdx data.len ((hi.subQ (lo j)).congr fun _ ↦ by simp [upper])
      (fun i ↦ (f i).small j)
  have sum := ((dim 0).add (dim 1)).add (dim 2)
  have p : SP E (fun i ↦ .idx (L i).p) := by
    refine boundedIdx sum ?_ fun i ↦ (f i).size ▸ Nat.le_add_right _ _
    refine (((lo 0).addQ (lo 1)).addQ (lo 2)).negQ.congr fun i ↦ ?_
    have eq := (f i).balanced
    congr 1
    exact_mod_cast (show -((L i).l 0 + (L i).l 1 + (L i).l 2) = ((L i).p:ℤ) by omega)
  exact ⟨p,(sum.sub p).congr fun i ↦ by rw [← (f i).size,Nat.add_sub_cancel_left],dim,lo⟩

end GroupOptimization.GeneralDeltaIP.FlowScalar.Layout
