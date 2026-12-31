import GeneralDeltaIP.FlowTables.PathCode
import GeneralDeltaIP.FlowTables.Menu

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow

open Finset Matrix GroupSFM GroupSFM.Machine GroupConstrainedIP
open FlowPrivate Terminals ResiduePatterns
open scoped Classical

namespace Wire


open TrimodularIP.Margin Certificates

variable {Ω : Type} {E : Env Ω} {t n m : Ω → ℕ} {P : ∀ i, Path (t i)}
  {G : Ω → Type} [∀ i, AddCommGroup (G i)] {T : ∀ i, Menu (G i)}
  {e : ∀ i, Fin (m i) ≃ G i} {x : ∀ i, Fin (T i).size → Fin (n i) → ℤ}

private theorem sameTriple {x y : Ω → Triple} (a : SP E (fun i ↦ .integerVector (x i)))
    (b : SP E (fun i ↦ .integerVector (y i))) :
    SP E (fun i ↦ .bit (decide (x i = y i))) := by
  refine (a.len.all (R := fun i j ↦ x i j = y i j) ?_).iff fun _ ↦ funext_iff.symm
  exact fun _ h j ↦ (((a.pull h).entry j).eqQ ((b.pull h).entry j)).iff fun _ ↦ by norm_cast

omit [∀ i, AddCommGroup (G i)] in
private theorem sameMark {x y : ∀ i, G i} (a : SP E (fun i ↦ .groupIndex (e i) (x i)))
    (b : SP E (fun i ↦ .groupIndex (e i) (y i))) :
    SP E (fun i ↦ .bit (decide (x i = y i))) := by
  exact (Run.eqFin (i := fun i ↦ (e i).symm (x i)) (j := fun i ↦ (e i).symm (y i))
    a b).iff fun i ↦ (e i).symm.injective.eq_iff

omit [∀ i, AddCommGroup (G i)] in
theorem menuCode (a : SP E (fun i ↦ .integerMatrix (pathMatrix (P i))))
    (d : SP E (fun i ↦ (T i).output (e i) (x i))) :
    SP E (fun i ↦ (menu (P i) (T i)).output (e i) (x i ∘ index (P i) (T i))) := by
  let M := fun i ↦ (T i).size
  have mask : SP E (fun i ↦ .mask (retain (P i) (T i))) := by
    refine d.fst.len.mask fun F l j ↦ ?_
    have u := (d.fst.pull l).get (i := fun i ↦ i.2) j
    have uq := fuseCode (P := fun i : Steps M ↦ P i.1)
      (x := fun i ↦ (T i.1).q i.2) (a.pull l) u.fst
    refine ((d.fst.len.pull l).all (R := fun i k ↦
      fuse (P i.1) ((T i.1).q i.2) = fuse (P i.1) ((T i.1).q k) →
      (T i.1).h i.2 = (T i.1).h k → (T i.1).c i.2 ≤ (T i.1).c k ∧
      ((T i.1).c i.2 = (T i.1).c k → i.2 ≤ k)) ?_).iff fun i ↦ by simp [retain,wins]
    intro _ h k
    let R := Steps (fun i : Steps M ↦ M i.1)
    have v := (d.fst.pull (h.trans l)).get (i := fun i ↦ i.2) k
    have vq := fuseCode (P := fun i : R ↦ P i.1.1)
      (x := fun i ↦ (T i.1.1).q i.2) (a.pull (h.trans l)) v.fst
    have tag := sameMark (e := fun i : R ↦ e i.1.1)
      (u.snd.fst.pull h) v.snd.fst
    have z := u.snd.snd.pull h
    refine ((sameTriple (uq.pull h) vq).imp (tag.imp ((z.leQ v.snd.snd).conj
      ((z.eqQ v.snd.snd).imp ((j.pull h).le k))))).iff fun i ↦ ?_
    simp only [Int.cast_inj,Int.cast_le]
    rfl
  let m := fun i ↦ (retain (P i) (T i)).card
  have ix := mask.orderedIndices (r := m) fun _ ↦ rfl
  refine (ix.len.vec ?_).both (ix.len.vec ?_)
  · intro _ h j
    have u := (ix.pull h).get (i := fun i ↦ i.2) j
    have v := (d.fst.pull h).get (i := fun i ↦ index (P i.1) (T i.1) i.2) u
    exact (fuseCode (P := fun i : Steps m ↦ P i.1)
      (x := fun i ↦ (T i.1).q (index (P i.1) (T i.1) i.2)) (a.pull h) v.fst).both v.snd
  intro _ h j
  have u := (ix.pull h).get (i := fun i ↦ i.2) j
  exact (d.snd.pull h).get (i := fun i ↦ index (P i.1) (T i.1) i.2) u


end Wire
end GroupOptimization.GeneralDeltaIP.Flow
