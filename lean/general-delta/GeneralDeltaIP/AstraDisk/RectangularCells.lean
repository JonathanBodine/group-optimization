import GeneralDeltaIP.AstraDisk.CellBands
import GeneralDeltaIP.Paper3.SparseTiles

/-! # Connectivity inside a grid rectangle and each half of a split cell -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Function Grid
open scoped Classical

namespace Clusters

variable {n m c v e k : ℕ} {X Y : Set (Vertex n)} {A B : Set (Vertex m)}
    {f h : ℕ → ℕ} {g : Vertex n → GroupPair c} {p q : Vertex n}
    {i j : Vertex m} {a b : Fin e → Fin v}
    {M : Marking c v e} {d : Directions e} {cut : Fin e → ℕ}

open Interior (left right)

abbrev tied (X : Set (Vertex n)) := BoxGrid.Tied left right X
abbrev bridge (X Y : Set (Vertex n)) := BoxGrid.Bridge left right X Y

def enclosed (p q r : Vertex n) := ∀ axis,
  min (coord axis p) (coord axis q) ≤ coord axis r ∧
  coord axis r ≤ max (coord axis p) (coord axis q)

def rectangular (X : Set (Vertex n)) := ∀ p ∈ X, ∀ q ∈ X, ∀ r, enclosed p q r → r ∈ X

lemma interval (i j : Fin (n+1)) (w : Fin (n+1) → ZMod 2)
    (h : ∀ a : Fin n, min i.val j.val ≤ a.val → a.val+1 ≤ max i.val j.val →
      w a.castSucc = w a.succ) : w i = w j := by
  let f := fun x ↦ min x (min i.val j.val) + (x - max i.val j.val)
  have mono : Monotone f := by intro x y l; unfold f; omega
  refine Paper.S3.Sparse.along (k := min i.val j.val) mono w ?_ i j (by unfold f; omega)
    (by unfold f; omega)
  intro a m z
  simp only [f,Fin.val_castSucc,Fin.val_succ] at m z
  exact h a (by omega) (by omega)

lemma rectangular.tied (h : rectangular X) : Clusters.tied X := by
  intro w step p m q k
  have all := h p m q k
  apply Eq.trans (b := w (q.1,p.2))
  · apply interval p.1 q.1 (fun i ↦ w (i,p.2))
    intro a l u
    apply step (.inl (a,p.2)) <;> apply all <;> rintro (_|_) <;>
      simp only [left,right,Sum.elim_inl,coord,Bool.false_eq_true,↓reduceIte,
        Fin.val_castSucc,Fin.val_succ] <;> omega
  apply interval p.2 q.2 (fun j ↦ w (q.1,j))
  intro a l u
  apply step (.inr (q.1,a)) <;> apply all <;> rintro (_|_) <;>
    simp only [left,right,Sum.elim_inr,coord,Bool.false_eq_true,↓reduceIte,
      Fin.val_castSucc,Fin.val_succ] <;> omega

lemma rectangular.half (h : rectangular X) (dir : Bool × Bool) (k : ℕ) :
    rectangular {p ∈ X | coord dir.1 p ≤ k ↔ dir.2 = true} := by
  rintro p ⟨m,a⟩ q ⟨n,b⟩ r s
  refine ⟨h _ m _ n _ s,?_⟩
  have := s dir.1
  by_cases d : dir.2 = true <;> simp [d] at a b ⊢ <;> omega

def RectMap (L : Vertex n → Vertex m) :=
  ∀ p q axis, coord axis p ≤ coord axis q → coord axis (L p) ≤ coord axis (L q)

lemma coord_ext (h : ∀ axis, coord axis p = coord axis q) : p = q :=
  Prod.ext (Fin.ext (h false)) (Fin.ext (h true))

lemma RectMap.fiber {L : Vertex n → Vertex m} (h : RectMap L) (i : Vertex m) :
    rectangular (L ⁻¹' {i}) := by
  intro p m q n r s
  change L p = i at m
  change L q = i at n
  apply coord_ext
  intro axis
  have sub := s axis
  have hp := h p r axis
  have hq := h q r axis
  have vp := h r p axis
  have vq := h r q axis
  rw [m] at hp vp
  rw [n] at hq vq
  omega

end Clusters

end GroupOptimization.GeneralDeltaIP.Astra.Disk
