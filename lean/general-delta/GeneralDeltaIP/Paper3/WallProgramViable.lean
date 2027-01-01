import GeneralDeltaIP.Paper3.WallProgramLocks

/-! # Deciding the branch viability predicate -/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3.Subwall.Program

open Matrix GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

open WallGraph GeneralDeltaIP.Wall Replication Relations Function OddPivot


namespace Wiring

open BinaryCode

variable {m v n : ℕ}

def valid (a b : Fin n → Fin v) (X K : Set (Fin n)) (A : Set (Fin v)) :=
  ∃ c ∈ A, ∀ x, (x ∈ A ∧ ∃ e ∈ K, a e = x ∨ b e = x) → Connects a b X A c x

section
variable {Ω : Type} {E : Env Ω} {m n v : Ω → ℕ}
    {a b : ∀ i, Fin (n i) → Fin (v i)}
    {X K : ∀ i, Set (Fin (n i))} {A B : ∀ i, Set (Fin (v i))}
    {x y : ∀ i, Fin (v i)} {e : ∀ i, Fin (n i)}

variable {R : ∀ i, Grid.Vertex (2*m i) → Set (Fin (v i))}

theorem validCode (g : SP E fun i ↦ indices (a i)) (h : SP E fun i ↦ indices (b i))
    (s : SP E fun i ↦ .mask (X i).toFinset) (k : SP E fun i ↦ .mask (K i).toFinset)
    (r : SP E fun i ↦ .mask (A i).toFinset) :
    SP E fun i ↦ .bit (decide (valid (a i) (b i) (X i) (K i) (A i))) := by
  refine (r.len.any (R := fun i c ↦ c ∈ A i ∧ ∀ x, (x ∈ A i ∧
    ∃ e ∈ K i, a i e = x ∨ b i e = x) → Connects (a i) (b i) (X i) (A i) c x)
    ?_).iff fun _ ↦ Iff.rfl
  intro _ l c
  refine (((r.pull l).mem c).conj ((r.len.pull l).all (R := fun (i : Steps v) x ↦ (x ∈ A i.1 ∧
    ∃ e ∈ K i.1, a i.1 e = x ∨ b i.1 e = x) →
      Connects (a i.1) (b i.1) (X i.1) (A i.1) i.2 x) ?_)).iff fun _ ↦ by simp
  intro _ t x
  have reach := reachCode (x := fun i : Steps (fun i : Steps v ↦ v i.1) ↦ i.1.2) (y := fun i ↦ i.2)
    (g.pull (t.trans l)) (h.pull (t.trans l)) (s.pull (t.trans l))
    (r.pull (t.trans l)) (c.pull t) x
  refine ((((r.pull (t.trans l)).mem x).conj ((g.len.pull (t.trans l)).any
    (R := fun (i : Steps (fun i : Steps v ↦ v i.1)) e ↦ e ∈ K i.1.1 ∧ (a i.1.1 e = i.2 ∨ b i.1.1 e = i.2)) ?_)).imp reach).iff
    fun _ ↦ by simp
  intro _ u e
  have head := (g.pull (u.trans (t.trans l))).get (i := fun i ↦ i.2) e
  have tail := (h.pull (u.trans (t.trans l))).get (i := fun i ↦ i.2) e
  exact (((k.pull (u.trans (t.trans l))).mem e).conj
    ((head.eqFin (x.pull u)).disj (tail.eqFin (x.pull u)))).iff fun _ ↦ by simp

theorem viableCode (d : SP E fun i ↦ .idx (m i))
    (g : SP E fun i ↦ indices (a i)) (h : SP E fun i ↦ indices (b i))
    (s : SP E fun i ↦ .mask (X i).toFinset) (k : SP E fun i ↦ .mask (K i).toFinset)
    (r : SP E fun i ↦ bags (R i)) :
    SP E fun i ↦ .bit (decide (viable (a i) (b i) (onWall (R i)) (K i) (X i))) := by
  have sub := g.len.all (R := fun i e ↦ e ∈ K i → e ∈ X i) fun _ l j ↦
    (((k.pull l).mem j).imp ((s.pull l).mem j)).iff fun _ ↦ by simp
  refine (sub.conj (someSite (P := fun i p ↦ ¬ valid (a i) (b i) (X i) (K i) (R i p))
    d ?_).neg).iff ?_
  · intro Τ D f p t u v
    exact (validCode (g.pull t) (h.pull t) (s.pull t) (k.pull t)
      (readBag (p := p) (r.pull t) u v)).neg
  intro i
  simp only [not_exists,not_not]
  exact and_congr (by simp [Set.subset_def]) Iff.rfl

end

end Wiring

end GroupOptimization.GeneralDeltaIP.Paper.S3.Subwall.Program
