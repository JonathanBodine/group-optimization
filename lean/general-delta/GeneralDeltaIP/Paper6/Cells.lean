import GeneralDeltaIP.Paper6.Reach
import GeneralDeltaChallenges.Paper6Components

/-! # Extracting the connected classes of a basis projection -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Slice

open Matrix Polyhedra IP GroupSFM.Machine Stable
open scoped Classical

variable {n : ℕ} (H : Mat ℚ n n)

def edges := Finset.univ.filter fun e : Fin n × Fin n ↦ H e.1 e.2 ≠ 0 ∨ H e.2 e.1 ≠ 0

def cell (i : Fin n) : Set (Fin n) :=
  {j | CanReach (edges H) i j ∧ ∀ k, CanReach (edges H) i k → i ≤ k}

theorem back {i j : Fin n} (h : CanReach (edges H) i j) : CanReach (edges H) j i := by
  induction h with
  | refl => exact .refl
  | @tail b c _ e ih =>
    refine Relation.ReflTransGen.head ?_ ih
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((Finset.mem_filter.mp e).2).symm⟩

theorem oneCell (j : Fin n) : ∃! i, j ∈ cell H i := by
  let Q := Finset.univ.filter fun i ↦ CanReach (edges H) j i
  have mem (i : Fin n) : i ∈ Q ↔ CanReach (edges H) j i := by simp [Q]
  have ne : Q.Nonempty := ⟨j,(mem j).mpr .refl⟩
  have h := (mem _).mp (Q.min'_mem ne)
  refine ⟨Q.min' ne, ⟨back H h,fun k hk ↦ Q.min'_le k ((mem _).mpr (h.trans hk))⟩,?_⟩
  intro k hk
  exact le_antisymm (hk.2 _ (hk.1.trans h)) (Q.min'_le k ((mem _).mpr (back H hk.1)))

theorem cell_edge (i : Fin n) {j k : Fin n} (e : H j k ≠ 0) :
    j ∈ cell H i ↔ k ∈ cell H i := by
  have a : CanReach (edges H) j k :=
    .single (Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inl e⟩)
  exact ⟨fun h ↦ ⟨h.1.trans a,h.2⟩,fun h ↦ ⟨h.1.trans (back H a),h.2⟩⟩

theorem cell_subset (i : Fin n) {S : Set (Fin n)} (hi : i ∈ S)
    (h : ∀ j k, H j k ≠ 0 → (j ∈ S ↔ k ∈ S)) : cell H i ⊆ S := by
  intro j hj
  have a := hj.1
  clear hj
  induction a with
  | refl => exact hi
  | tail _ e ih =>
    rcases (Finset.mem_filter.mp e).2 with e|e
    · exact (h _ _ e).mp ih
    exact (h _ _ e).mpr ih

variable {Ω : Type*} {E : Env Ω} {m : Ω → ℕ} {T : ∀ i, Mat ℚ (m i) (m i)}
    {a b : ∀ i, Fin (m i)}

theorem edgesCode (x : SP E (fun i ↦ .mat (T i))) :
    SP E (fun i ↦ (Numbering.fin (m i)).edges (edges (T i))) := by
  unfold Numbering.edges Numbering.table
  refine x.len.vec fun _ l u ↦ (x.len.pull l).vec fun F r v ↦ ?_
  have y := x.pull (r.trans l)
  have f := ((y.line (u.pull r)).entry v).eqQ (Run.zeroQ F)
  have g := ((y.line v).entry (u.pull r)).eqQ (Run.zeroQ F)
  refine (f.neg.disj g.neg).congr fun i ↦ ?_
  simp [edges, Numbering.fin]
  rfl

theorem cellCode (x : SP E (fun i ↦ .mat (T i)))
    (u : SP E (fun i ↦ .idx (a i).val)) (v : SP E (fun i ↦ .idx (b i).val)) :
    SP E (fun i ↦ .bit (decide (b i ∈ cell (T i) (a i)))) := by
  have f := canReachCode (L := fun i ↦ Numbering.fin (m i))
    (s := a) (t := b) (edgesCode x) u v
  refine (f.conj (x.len.all (R := fun i j ↦ CanReach (edges (T i)) (a i) j → a i ≤ j) ?_)).iff (fun _ ↦ Iff.rfl)
  intro F l j
  have g := canReachCode (E := F) (L := fun i ↦ Numbering.fin (m i.1))
    (D := fun i ↦ edges (T i.1)) (s := fun i ↦ a i.1) (t := fun i ↦ i.2)
    ((edgesCode x).pull l) (u.pull l) j
  exact (g.imp (j.lt (u.pull l)).neg).iff fun _ ↦ imp_congr_right fun _ ↦ not_lt

end GroupOptimization.GeneralDeltaIP.Paper.S6.Slice
