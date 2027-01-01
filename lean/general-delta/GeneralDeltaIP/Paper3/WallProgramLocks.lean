import GeneralDeltaIP.Paper3.WallProgramSites

/-! # Locating representative edges for all required links -/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3.Subwall.Program

open Matrix GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

open WallGraph GeneralDeltaIP.Wall Replication Relations Function OddPivot


namespace Wiring

open BinaryCode

variable {m v n : ℕ}

open Tracks

def onWall (R : Grid.Vertex (2*m) → Set (Fin v)) (p : Site m) := R p.val

section
variable {Ω : Type} {E : Env Ω} {m n v : Ω → ℕ}
    {a b : ∀ i, Fin (n i) → Fin (v i)}
    {X K : ∀ i, Set (Fin (n i))} {A B : ∀ i, Set (Fin (v i))}
    {x y : ∀ i, Fin (v i)} {e : ∀ i, Fin (n i)}

variable {R : ∀ i, Grid.Vertex (2*m i) → Set (Fin (v i))}

theorem crossCode (g : SP E fun i ↦ indices (a i)) (h : SP E fun i ↦ indices (b i))
    (r : SP E fun i ↦ .mask (A i).toFinset) (s : SP E fun i ↦ .mask (B i).toFinset)
    (j : SP E fun i ↦ .idx (e i).val) :
    SP E fun i ↦ .bit (decide (crosses (a i) (b i) (A i) (B i) (e i))) := by
  have x := g.get (i := e) j
  have y := h.get (i := e) j
  exact (((r.mem x).conj (s.mem y)).disj ((r.mem y).conj (s.mem x))).iff fun i ↦ by
    simp [crosses]

theorem firstCode (g : SP E fun i ↦ indices (a i)) (h : SP E fun i ↦ indices (b i))
    (r : SP E fun i ↦ .mask (A i).toFinset) (s : SP E fun i ↦ .mask (B i).toFinset)
    (j : SP E fun i ↦ .idx (e i).val) :
    SP E fun i ↦ .bit (decide (first (a i) (b i) (A i) (B i) (e i))) := by
  have least := g.len.all (R := fun i k ↦ crosses (a i) (b i) (A i) (B i) k → e i ≤ k)
    fun _ l k ↦ ((crossCode (e := fun i ↦ i.2) (g.pull l) (h.pull l) (r.pull l) (s.pull l) k).imp
      ((j.pull l).le k)).iff fun _ ↦ Iff.rfl
  exact ((crossCode (e := e) g h r s j).conj least).iff fun _ ↦ Iff.rfl

theorem lockCode (d : SP E fun i ↦ .idx (m i))
    (g : SP E fun i ↦ indices (a i)) (h : SP E fun i ↦ indices (b i))
    (r : SP E fun i ↦ bags (R i)) :
    SP E fun i ↦ .mask (locks (a i) (b i) (lo (m i)) (hi (m i)) (onWall (R i))).toFinset := by
  refine g.len.mask fun _ l j ↦ ?_
  refine (someSite (P := fun i p ↦ ∃ q : Site (m i.1), link (m := m i.1) p q.val ∧
    first (a i.1) (b i.1) (R i.1 p) (R i.1 q.val) i.2) (d.pull l) ?_).iff ?_
  · intro Τ D f p t x y
    have row := readBag (p := p) (r.pull (t.trans l)) x y
    refine someSite (P := fun i q ↦ link (m := m (f i).1) (p i) q ∧
      first (a (f i).1) (b (f i).1) (R (f i).1 (p i)) (R (f i).1 q) (f i).2)
      (d.pull (t.trans l)) ?_
    intro Δ F w q z u v
    have col := readBag (p := q) (r.pull (z.trans (t.trans l))) u v
    exact (linkCode (m := fun i ↦ m (f (w i)).1) (p := fun i ↦ p (w i)) (q := q) (x.pull z) (y.pull z) u v).conj
      (firstCode (e := fun i ↦ (f (w i)).2) (g.pull (z.trans (t.trans l)))
        (h.pull (z.trans (t.trans l))) (row.pull z) col (j.pull (z.trans t)))
  intro i
  rw [Set.mem_toFinset]
  constructor
  · rintro ⟨p,q,pq,test⟩
    obtain ⟨e,rfl,rfl⟩ := (wallSteps _ p q).mpr pq
    exact ⟨e,test⟩
  rintro ⟨e,he⟩
  exact ⟨lo _ e,hi _ e,(wallSteps _ _ _).mp ⟨e,rfl,rfl⟩,he⟩

theorem fullCode (d : SP E fun i ↦ .idx (m i))
    (g : SP E fun i ↦ indices (a i)) (h : SP E fun i ↦ indices (b i))
    (r : SP E fun i ↦ bags (R i)) :
    SP E fun i ↦ .mask (full (a i) (b i) (lo (m i)) (hi (m i)) (onWall (R i))).toFinset := by
  have k := lockCode d g h r
  refine g.len.mask fun _ l j ↦ ?_
  have x := (g.pull l).get (i := fun i ↦ i.2) j
  have y := (h.pull l).get (i := fun i ↦ i.2) j
  refine ((someSite (P := fun i p ↦ a i.1 i.2 ∈ R i.1 p ∧ b i.1 i.2 ∈ R i.1 p)
    (d.pull l) ?_).disj ((k.pull l).mem j)).iff fun i ↦ by rw [Set.mem_toFinset,Set.mem_toFinset]; rfl
  intro Τ D f p t u v
  have row := readBag (p := p) (r.pull (t.trans l)) u v
  exact ((row.mem (x.pull t)).conj (row.mem (y.pull t))).iff fun i ↦ by simp

end

end Wiring

end GroupOptimization.GeneralDeltaIP.Paper.S3.Subwall.Program
