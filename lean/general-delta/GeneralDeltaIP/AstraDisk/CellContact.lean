import GeneralDeltaIP.AstraDisk.LiftCells

/-! # Entering a split cell from a prescribed side -/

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

variable {L : Vertex n → Vertex m} {o : Bool × Bool}

def turn (o : Bool × Bool) := (o.1,!o.2)
def low (o : Bool × Bool) (k : ℕ) (p : Vertex n) := coord o.1 p ≤ k ↔ o.2 = true

lemma low.turn : low (Clusters.turn o) k p ↔ ¬ low o k p := by
  cases o with
  | mk i j => cases j <;> simp [Clusters.turn,low]

def half (L : Vertex n → Vertex m) (i : Vertex m) (o : Bool × Bool) (k : ℕ) :=
  {p ∈ L ⁻¹' {i} | low o k p}

def faces (A : Set (Vertex m)) (i : Vertex m) (o : Bool × Bool) :=
  ∃ j ∈ A, bridge {j} {i} ∧
    (if o.2 then coord o.1 j < coord o.1 i else coord o.1 i < coord o.1 j)

lemma gridClose (u : Edge n) (axis : Bool) :
    coord axis (right u) ≤ coord axis (left u)+1 ∧
    coord axis (left u) ≤ coord axis (right u)+1 := by
  cases u <;> cases axis <;>
    simp [left,right,coord,Fin.val_succ,Fin.val_castSucc] <;> omega

lemma contactEdge (l : Lift L) (dir : if o.2 then coord o.1 j < coord o.1 i else
    coord o.1 i < coord o.1 j) (non : (half L i o k).Nonempty)
    (u : L p = j) (v : L q = i)
    (close : coord o.1 q ≤ coord o.1 p+1 ∧ coord o.1 p ≤ coord o.1 q+1) :
    q ∈ half L i o k := by
  obtain ⟨r,eq,h⟩ := non
  refine ⟨v,?_⟩
  change L r = i at eq
  have a := l.mono r p o.1
  have b := l.mono p r o.1
  rw [eq,u] at a b
  unfold low at h ⊢
  split at dir <;> rename_i e <;> simp [e] at h ⊢ <;> omega

lemma faces.contact (f : faces A i o) (l : Lift L) (non : (half L i o k).Nonempty) :
    bridge (L ⁻¹' A) (half L i o k) := by
  obtain ⟨j,m,t,h⟩ := f
  obtain ⟨u,s|s⟩ := l.bridge t
  · have e : L (left u) = j := s.1
    exact ⟨u,.inl ⟨show L (left u) ∈ A from e.symm ▸ m,
      contactEdge l h non e s.2 (gridClose u _)⟩⟩
  have e : L (right u) = j := s.2
  exact ⟨u,.inr ⟨contactEdge l h non e s.1 (gridClose u _).symm,
    show L (right u) ∈ A from e.symm ▸ m⟩⟩

end Clusters

end GroupOptimization.GeneralDeltaIP.Astra.Disk
