import GroupOptimization.Minimization.Scans
import GroupOptimization.Minimization.Explicit

/-!
# Computing closure and the interior operator from an implication list
-/

namespace GroupOptimization.GroupSFM.Machine

namespace Value

def arc {n : ℕ} (a : Fin n × Fin n) := pair (.idx a.1.val) (.idx a.2.val)

/-- The bit, required mask, excluded mask and raw list of implication endpoints. -/
def presentation {n : ℕ} (d : Presentation (Fin n)) :=
  pair (.bit d.empty)
    (.pair (.pair (.mask d.required) (.mask d.excluded)) (.list arc d.arcs))

/-- The computed table explicitly stores a mask for each vertex, including a dummy
base row for impossible vertices. -/
def table {n : ℕ} (T : Table (Fin n)) :=
  pair (.mask T.base) (.vec n fun i ↦ .mask (T.row i))

end Value

variable {Ω : Type*} {E : Env Ω} {n : Ω → ℕ}
variable {d : ∀ u, Presentation (Fin (n u))} {X P Q : ∀ u, Finset (Fin (n u))}
variable {T : ∀ u, Table (Fin (n u))}

namespace Run

theorem expand (hd : SP E (fun u ↦ .presentation (d u)))
    (hx : SP E (fun u ↦ .mask (X u))) :
    SP E (fun u ↦ .mask ((d u).expand (X u))) := by
  have ha : SP E (fun u ↦ .list Value.arc (d u).arcs) := hd.snd.snd
  refine hx.len.mask fun D l hi ↦ ?_
  have h := (ha.len.pull l).any
    (R := fun i j ↦ ((d i.1).arcs.get j).1 ∈ X i.1 ∧ ((d i.1).arcs.get j).2 = i.2) ?_
  · refine (((hx.pull l).mem hi).disj h).iff fun i ↦ ?_
    rw [Presentation.mem_expand]
    refine or_congr_right ⟨?_, ?_⟩
    · rintro ⟨j, h1, h2⟩
      exact ⟨_, List.get_mem _ j, h1, h2⟩
    · rintro ⟨a, hm, h1, h2⟩
      obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hm
      exact ⟨j, h1, h2⟩
  · intro F r hj
    have hg := (ha.pull (r.trans l)).listGet (i := fun j ↦ j.2) hj
    exact ((hx.pull (r.trans l)).mem hg.fst).conj (hg.snd.eqFin (hi.pull r))

theorem closure (hd : SP E (fun u ↦ .presentation (d u)))
    (hx : SP E (fun u ↦ .mask (X u))) :
    SP E (fun u ↦ .mask ((d u).closure (X u))) := by
  have store : Storage E n (fun u k ↦ .mask ((d u).grow (X u) k)) (fun _ _ _ ↦ True) :=
    .masks hx.len.idx_time
  refine (hx.len.fold hx store ?_).congr fun u ↦ by simp [Presentation.closure]
  intro D l _ hs
  exact (hd.pull l).expand hs

theorem rowTable (hd : SP E (fun u ↦ .presentation (d u)))
    (hp : SP E (fun u ↦ .mask (P u))) (hq : SP E (fun u ↦ .mask (Q u))) :
    SP E (fun u ↦ .table ((d u).rows (P u) (Q u))) := by
  have hr := hd.snd.fst.fst.union hp
  have he := hd.snd.fst.snd.union hq
  have hb := hd.closure hr
  refine hb.both (hp.len.vec ?_)
  intro D l hi
  have hv := (hd.pull l).closure ((hr.pull l).insert hi)
  refine ((hv.disjoint (he.pull l)).ite hv (hb.pull l)).congr fun i ↦ ?_
  simp only [Presentation.rows]
  split <;> rfl

/-- Emptiness is decided before any value query is issued. -/
theorem inhabited (hd : SP E (fun u ↦ .presentation (d u)))
    (hp : SP E (fun u ↦ .mask (P u))) (hq : SP E (fun u ↦ .mask (Q u))) :
    SP E (fun u ↦ .bit (decide ((d u).empty = false ∧
      Disjoint ((d u).closure ((d u).required ∪ P u)) ((d u).excluded ∪ Q u)))) :=
  hd.fst.falsity.conj ((hd.closure (hd.snd.fst.fst.union hp)).disjoint
    (hd.snd.fst.snd.union hq))

theorem row (ht : SP E (fun u ↦ .table (T u))) {i : ∀ u, Fin (n u)}
    (hi : SP E (fun u ↦ .idx (i u).val)) : SP E (fun u ↦ .mask ((T u).row (i u))) :=
  ht.snd.get (i := i) hi

theorem inside (ht : SP E (fun u ↦ .table (T u))) (hx : SP E (fun u ↦ .mask (X u))) :
    SP E (fun u ↦ .mask ((T u).inside (X u))) := by
  refine ht.fst.len.mask fun D l hi ↦ ?_
  have h := (hx.len.pull l).any
    (R := fun i j ↦ (T i.1).row j ⊆ X i.1 ∪ (T i.1).base ∧ i.2 ∈ (T i.1).row j) ?_
  · exact (((ht.fst.pull l).mem hi).disj h).iff fun i ↦ by
      simp [Table.inside, Finset.mem_biUnion]
  · intro F r hj
    have hr := (ht.pull (r.trans l)).row hj
    exact (hr.subset ((hx.union ht.fst).pull (r.trans l))).conj (hr.mem (hi.pull r))

end Run

end GroupOptimization.GroupSFM.Machine
