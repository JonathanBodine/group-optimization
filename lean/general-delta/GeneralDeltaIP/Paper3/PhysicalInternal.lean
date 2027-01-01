import GeneralDeltaIP.Paper3.PhysicalAffine
import GeneralDeltaIP.Paper3.WallProgramSplit

/-! # Fitted edges span each branch set -/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3.Subwall.Program

open Matrix GroupSFM GroupSFM.Machine GroupConstrainedIP
open WallGraph Grid Interior Replication Relations Function Diamond
open scoped Classical

namespace Internal

variable {d v n : ℕ} {a b : Fin d → Fin v} {R : Vertex n → Set (Fin v)}

def incidenceOn (a b : Fin d → Fin v) (S : Set (Fin d)) :
    Matrix (Fin v) (Fin d) (ZMod 2) :=
  Matrix.of fun x e ↦ if e ∈ S then
    (if x = a e then 1 else 0) + (if x = b e then 1 else 0) else 0

theorem value (S : Set (Fin d)) (p : Bits (Fin v)) (e : Fin d) :
    (p ᵥ* incidenceOn a b S) e = if e ∈ S then p (a e) + p (b e) else 0 := by
  change (∑ x, p x * incidenceOn a b S x e) = _
  by_cases he : e ∈ S <;>
    simp [he,incidenceOn,mul_add,Finset.sum_add_distrib,mul_ite]

def pin (a b : Fin d → Fin v) (R : Vertex n → Set (Fin v)) (z : Bits (Fin d)) :=
  potential (incidenceOn a b (withinBags a b R)) z

theorem ties (G : Model a b Set.univ left right R) (z : Bits (Fin d)) :
    ∀ i, Tied a b (fits a b z (pin a b R z)) (R i) := by
  let S := withinBags a b R
  let A := incidenceOn a b S
  intro i q agree
  let g (x) := if x ∈ R i then q x else 0
  have zero : g ᵥ* A = 0 := by
    apply vanish
    intro e he
    dsimp [A]
    rw [value]
    split
    · rename_i mem
      have eq := pivot A z he
      unfold A at eq
      rw [value,ite_eq_left mem] at eq
      obtain ⟨j,ha,hb⟩ := mem
      by_cases same : j = i
      · subst j
        have ok : e ∈ fits a b z (pin a b R z) := eq
        have hit := agree _ ha _ hb ⟨e,ok,Or.inl ⟨rfl,rfl⟩⟩
        simp [g,ha,hb,hit,CharTwo.add_self_eq_zero]
      have x : a e ∉ R i := fun h ↦ same (G.apart _ _ _ ha h)
      have y : b e ∉ R i := fun h ↦ same (G.apart _ _ _ hb h)
      simp [g,x,y]
    rfl
  have same (e : Fin d) (ha : a e ∈ R i) (hb : b e ∈ R i) : q (a e) = q (b e) := by
    have h := congrFun zero e
    unfold A at h
    rw [value,ite_eq_left (show e ∈ S from ⟨i,ha,hb⟩)] at h
    simp [g,ha,hb] at h
    exact (by decide : ∀ x y : ZMod 2, x + y = 0 → x = y) _ _ h
  apply G.tied i q
  rintro _ ha _ hb ⟨e,_,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
  · exact same e ha hb
  exact (same e hb ha).symm

end Internal


open OddPivot

variable {Ω : Type} {E : Env Ω} {v d n : Ω → ℕ}
    {a b : ∀ i, Fin (d i) → Fin (v i)}
    {R : ∀ i, Vertex (n i) → Set (Fin (v i))} {z : ∀ i, Bits (Fin (d i))}
    {p : ∀ i, Bits (Fin (v i))}

theorem memberCode {x : ∀ i, Fin (v i)} {j h : ∀ i, Fin (n i + 1)}
    (r : SP E fun i ↦ bags (R i)) (u : SP E fun i ↦ .idx (x i).val)
    (s : SP E fun i ↦ .idx (j i).val) (t : SP E fun i ↦ .idx (h i).val) :
    SP E fun i ↦ .bit (decide (x i ∈ R i (j i,h i))) :=
  (((r.get (i := j) s).get (i := h) t).mem u).iff fun _ ↦ by simp

theorem withinCode {x y : ∀ i, Fin (v i)}
    (r : SP E fun i ↦ bags (R i)) (u : SP E fun i ↦ .idx (x i).val)
    (w : SP E fun i ↦ .idx (y i).val) :
    SP E fun i ↦ .bit (decide (∃ c, x i ∈ R i c ∧ y i ∈ R i c)) := by
  have hit := r.len.any (R := fun i j ↦ ∃ h, x i ∈ R i (j,h) ∧ y i ∈ R i (j,h))
    fun _ l j ↦ (r.len.pull l).any
      (R := fun i h ↦ x i.1 ∈ R i.1 (i.2,h) ∧ y i.1 ∈ R i.1 (i.2,h)) fun _ m h ↦
        (memberCode (r.pull (m.trans l)) (u.pull (m.trans l)) (j.pull m) h).conj
          (memberCode (r.pull (m.trans l)) (w.pull (m.trans l)) (j.pull m) h)
  exact hit.iff fun _ ↦ by simp only [Prod.exists]

theorem pinCode (size : SP E fun i ↦ .idx (v i))
    (A : SP E fun i ↦ indices (a i)) (B : SP E fun i ↦ indices (b i))
    (r : SP E fun i ↦ bags (R i)) (W : SP E fun i ↦ BinaryCode.vector (z i)) :
    SP E fun i ↦ BinaryCode.vector (Internal.pin (a i) (b i) (R i) (z i)) := by
  refine Internal.potentialCode ?_ W
  refine size.vec fun _ l j ↦ (A.len.pull l).vec fun _ t e ↦ ?_
  have x := (A.pull (t.trans l)).get (i := fun i ↦ i.2) e
  have y := (B.pull (t.trans l)).get (i := fun i ↦ i.2) e
  have yes := withinCode (r.pull (t.trans l)) x y
  have h := (j.pull t).eqFin x
  have g := (j.pull t).eqFin y
  refine (yes.conj ((h.conj g.neg).disj (h.neg.conj g))).iff fun i ↦ ?_
  simp only [Internal.incidenceOn,of_apply,withinBags,Set.mem_ofPred]
  split_ifs <;> simp_all [CharTwo.add_self_eq_zero]

end GroupOptimization.GeneralDeltaIP.Paper.S3.Subwall.Program
