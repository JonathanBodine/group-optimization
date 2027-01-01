import GeneralDeltaIP.Paper3.WallProgramMinimal

/-! # Component queries by a binary incidence matrix -/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3.Subwall.Program

open Matrix GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

open WallGraph GeneralDeltaIP.Wall Replication Relations Function OddPivot


namespace Wiring

open BinaryCode

variable {m v n : ℕ}


def jump (x y : Fin v) : Bits (Fin v) := Pi.single x 1 - Pi.single y 1

def edges (a b : Fin n → Fin v) (X : Set (Fin n)) (A : Set (Fin v)) :
    Matrix (Fin n) (Fin v) (ZMod 2) :=
  Matrix.of fun e ↦ if e ∈ X ∧ a e ∈ A ∧ b e ∈ A then jump (a e) (b e) else 0

theorem constant_iff (a b : Fin n → Fin v) (X : Set (Fin n)) (A : Set (Fin v)) (w : Bits (Fin v)) :
    w ∈ Binary.dual (space (edges a b X A)) ↔
    ∀ x ∈ A, ∀ y ∈ A, Adj a b X x y → w x = w y := by
  rw [mem_dual_space,funext_iff]
  have ev (e : Fin n) (h : e ∈ X ∧ a e ∈ A ∧ b e ∈ A) :
      (edges a b X A *ᵥ w) e = 0 ↔ w (a e) = w (b e) := by
    change edges a b X A e ⬝ᵥ w = 0 ↔ _
    have eq : edges a b X A e = jump (a e) (b e) := ite_eq_left h
    rw [eq,jump,sub_dotProduct]
    simp [sub_eq_zero]
  constructor
  · rintro ok x hx y hy ⟨e,he,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
    · exact (ev e ⟨he,hx,hy⟩).mp (ok e)
    exact ((ev e ⟨he,hy,hx⟩).mp (ok e)).symm
  intro ok e
  by_cases h : e ∈ X ∧ a e ∈ A ∧ b e ∈ A
  · exact (ev e h).mpr (ok _ h.2.1 _ h.2.2 ⟨e,h.1,.inl ⟨rfl,rfl⟩⟩)
  simp [mulVec,edges,h]

theorem reach_iff (a b : Fin n → Fin v) (X : Set (Fin n)) (A : Set (Fin v)) (x y : Fin v) :
    jump x y ∈ space (edges a b X A) ↔ Connects a b X A x y := by
  rw [← Binary.dual_dual (space (edges a b X A)), Binary.mem_dual]
  simp only [constant_iff,jump,dotProduct_sub,dotProduct_single,mul_one,sub_eq_zero,Connects]

section
variable {Ω : Type} {E : Env Ω} {m n v : Ω → ℕ}
    {a b : ∀ i, Fin (n i) → Fin (v i)}
    {X K : ∀ i, Set (Fin (n i))} {A B : ∀ i, Set (Fin (v i))}
    {x y : ∀ i, Fin (v i)} {e : ∀ i, Fin (n i)}

theorem jumpCode (size : SP E fun i ↦ .idx (v i))
    (p : SP E fun i ↦ .idx (x i).val) (q : SP E fun i ↦ .idx (y i).val) :
    SP E fun i ↦ vector (jump (x i) (y i)) := by
  refine size.vec fun _ l j ↦ ?_
  have P := j.eqFin (p.pull l)
  have Q := j.eqFin (q.pull l)
  refine ((P.conj Q.neg).disj (P.neg.conj Q)).iff fun i ↦ ?_
  simp only [jump,Pi.sub_apply,Pi.single_apply]
  split_ifs <;> simp_all

theorem reachCode (g : SP E fun i ↦ indices (a i)) (h : SP E fun i ↦ indices (b i))
    (s : SP E fun i ↦ .mask (X i).toFinset) (r : SP E fun i ↦ .mask (A i).toFinset)
    (p : SP E fun i ↦ .idx (x i).val) (q : SP E fun i ↦ .idx (y i).val) :
    SP E fun i ↦ .bit (decide (Connects (a i) (b i) (X i) (A i) (x i) (y i))) := by
  have mat : SP E (fun i ↦ matrix (edges (a i) (b i) (X i) (A i))) := by
    refine g.len.vec fun _ l j ↦ ?_
    have P := (g.pull l).get (i := fun i ↦ i.2) j
    have Q := (h.pull l).get (i := fun i ↦ i.2) j
    have gate := ((s.pull l).mem j).conj (((r.pull l).mem P).conj ((r.pull l).mem Q))
    have v := jumpCode (x := fun i : Steps n ↦ a i.1 i.2) (y := fun i ↦ b i.1 i.2)
      (r.len.pull l) P Q
    refine (r.len.pull l).vec fun _ t k ↦ ?_
    refine ((gate.pull t).conj ((v.pull t).get (i := fun i ↦ i.2) k)).iff fun i ↦ ?_
    simp only [Set.mem_toFinset,edges,Matrix.of_apply]
    split <;> simp_all
  exact (outsideTest mat (jumpCode (x := x) (y := y) r.len p q)).neg.iff fun i ↦ by
    simp [reach_iff]

end

end Wiring

end GroupOptimization.GeneralDeltaIP.Paper.S3.Subwall.Program
