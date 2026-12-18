import GroupOptimization.Minimization.HeightSolution
import GroupOptimization.Minimization.Labelling

/-!
# Indexing and implications in the product of layers

Compute all packing coordinates by unary arithmetic. To invert the packing,
a finite search suffices. No division or remainder instruction is needed.
-/

namespace GroupOptimization.GroupSFM.Machine.Run

open Height

variable {Ω : Type*} {E : Env Ω} {n k : Ω → ℕ}
variable {i : ∀ u, Fin (k u)} {v : ∀ u, Fin (n u)}
variable {j : ∀ u, Fin (k u * n u)} {Y : ∀ u, Finset (Fin (k u * n u))}
variable {A : ∀ u, List (Fin (n u) × Fin (n u))}

theorem packIndex (hn : SP E (fun u ↦ .idx (n u))) (hi : SP E (fun u ↦ .idx (i u).val))
    (hv : SP E (fun u ↦ .idx (v u).val)) :
    SP E (fun u ↦ .idx (pack (i u) (v u)).val) :=
  (hv.add (hn.mul hi)).congr fun _ ↦ by rw [pack, finProdFinEquiv_apply_val]

theorem sliceMask (hn : SP E (fun u ↦ .idx (n u))) (hi : SP E (fun u ↦ .idx (i u).val))
    (hy : SP E (fun u ↦ .mask (Y u))) :
    SP E (fun u ↦ .mask (slice (Y u) (i u))) := by
  refine hn.mask fun _ l hv ↦ ?_
  exact ((hy.pull l).mem ((hn.pull l).packIndex (hi.pull l) hv)).iff fun _ ↦ mem_slice.symm

private theorem unpack_iff {n k : ℕ} (v : Fin n) (j : Fin (k*n)) :
    (∃ i : Fin k, pack i v = j) ↔ v = (finProdFinEquiv.symm j).2 := by
  constructor
  · rintro ⟨i, rfl⟩
    rw [pack, Equiv.symm_apply_apply]
  · rintro rfl
    exact ⟨(finProdFinEquiv.symm j).1, finProdFinEquiv.apply_symm_apply j⟩

theorem unpackVertex (hn : SP E (fun u ↦ .idx (n u))) (hk : SP E (fun u ↦ .idx (k u)))
    (hj : SP E (fun u ↦ .idx (j u).val)) :
    SP E (fun u ↦ .idx (finProdFinEquiv.symm (j u)).2.val) := by
  let R := fun u (v : Fin (n u)) ↦ ∃ i : Fin (k u), pack i v = j u
  have hex : ∀ u, ∃ v, R u v := fun u ↦ ⟨_, (unpack_iff _ _).mpr rfl⟩
  refine (hn.selectIndex (R := R) hex ?_).congr fun u ↦ ?_
  · intro _ l hv
    refine (hk.pull l).any (R := fun v i ↦ pack i v.2 = j v.1) ?_
    intro _ r hi
    exact ((hn.pull (r.trans l)).packIndex hi (hv.pull r)).eqFin (hj.pull (r.trans l))
  rw [(unpack_iff _ _).mp (pick_spec (hex u))]

theorem makeDomain (hn : SP E (fun u ↦ .idx (n u)))
    (ha : SP E (fun u ↦ .list Value.arc (A u))) :
    SP E (fun u ↦ .presentation (domain (A u))) :=
  (no E).both ((hn.empty.both hn.empty).both ha)

theorem copyDomain (hn : SP E (fun u ↦ .idx (n u))) (hk : SP E (fun u ↦ .idx (k u)))
    (ha : SP E (fun u ↦ .list Value.arc (A u))) :
    SP E (fun u ↦ .presentation (domain (copies (k u) (A u)))) := by
  refine (hk.mul hn).makeDomain ((hk.finRange.product ha).listMap
    (B := fun u ↦ Fin (k u * n u) × Fin (k u * n u))
    (f := fun _ a ↦ (pack a.1 a.2.1, pack a.1 a.2.2)) ?_)
  intro _ l h
  exact ((hn.pull l).packIndex h.fst h.snd.fst).both ((hn.pull l).packIndex h.fst h.snd.snd)

end GroupOptimization.GroupSFM.Machine.Run
