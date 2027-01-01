import GeneralDeltaIP.AstraDisk.LatticeTags

/-! # A connected compactum gives a connected set of square pixels -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Function Filter Topology Metric Grid
open scoped Classical

namespace Clusters

variable {n c v e : ℕ} {M : Marking c v e} {a b : Fin e → Fin v}
    {S : Fin v → Set XY} {o : Directions e} {r h : ℝ} {x y z : XY}
    {p q : Vertex n} {A B : Set XY} {i : Bool × Bool}

def view (r h : ℝ) (p : Vertex n) : XY :=
  (p.1.val * h - r,p.2.val * h - r)

def pixels (n : ℕ) (r h : ℝ) (A : Set XY) : Set (Vertex n) :=
  {p | (A ∩ closedBall (view r h p) (h/2)).Nonempty}

def covers (n : ℕ) (r h : ℝ) (A : Set XY) :=
  ∀ x ∈ A, ∃ p : Vertex n, x ∈ closedBall (view r h p) (h/2)

lemma inSquare :
    x ∈ closedBall y r ↔ |x.1-y.1| ≤ r ∧ |x.2-y.2| ≤ r := by
  simp only [mem_closedBall,Prod.dist_eq,max_le_iff,Real.dist_eq]

lemma midcoord {u v w : ℕ} {x : ℝ} (pos : 0 ≤ h)
    (m : min u v ≤ w ∧ w ≤ max u v)
    (l : |x - (u * h - r)| ≤ h / 2) (k : |x - (v * h - r)| ≤ h / 2) :
    |x - (w * h - r)| ≤ h / 2 := by
  rw [abs_le] at l k ⊢
  have f : Monotone (fun i : ℕ ↦ (i:ℝ) * h) :=
    fun _ _ e ↦ mul_le_mul_of_nonneg_right (by exact_mod_cast e) pos
  rcases le_total u v with a|a
  · rw [min_eq_left a,max_eq_right a] at m
    constructor <;> linarith [f m.1,f m.2]
  rw [min_eq_right a,max_eq_left a] at m
  constructor <;> linarith [f m.1,f m.2]

lemma coverRect (hh : 0 ≤ h) (x : XY) :
    rectangular {p : Vertex n | x ∈ closedBall (view r h p) (h/2)} := by
  intro p v q w s t
  have a := inSquare.mp v
  have b := inSquare.mp w
  exact inSquare.mpr ⟨midcoord hh (t false) a.1 b.1,midcoord hh (t true) a.2 b.2⟩

lemma pixels.tied (hh : 0 ≤ h) (ha : IsPreconnected A) (hc : covers n r h A) :
    Clusters.tied (pixels n r h A) := by
  rintro f step p ⟨x,hx,v⟩ q ⟨y,hy,w⟩
  by_contra ne
  let X := {z | f z = f p}
  let F := fun z : Vertex n ↦ closedBall (view r h z) (h/2)
  let L := ⋃ z ∈ X, F z
  let R := ⋃ z ∈ Xᶜ, F z
  have cl (T : Set (Vertex n)) : IsClosed (⋃ z ∈ T, F z) :=
    (toFinite T).isClosed_biUnion fun _ _ ↦ isClosed_closedBall
  have cover : A ⊆ L ∪ R := by
    intro z hz
    obtain ⟨u,j⟩ := hc z hz
    by_cases m : u ∈ X
    · exact .inl (mem_iUnion₂.mpr ⟨_,m,j⟩)
    exact .inr (mem_iUnion₂.mpr ⟨_,m,j⟩)
  obtain ⟨z,hz,l,k⟩ := isPreconnected_closed_iff.mp ha L R (cl _) (cl _) cover
    ⟨x,hx,mem_iUnion₂.mpr ⟨p,rfl,v⟩⟩ ⟨y,hy,mem_iUnion₂.mpr ⟨q,Ne.symm ne,w⟩⟩
  obtain ⟨i,hi,u⟩ := mem_iUnion₂.mp l
  obtain ⟨j,hj,t⟩ := mem_iUnion₂.mp k
  have eq : f i = f j := (coverRect (n:=n) (r:=r) hh z).tied f
    (fun e a b ↦ step e ⟨z,hz,a⟩ ⟨z,hz,b⟩) i u j t
  exact hj (eq.symm.trans hi)

end Clusters

end GroupOptimization.GeneralDeltaIP.Astra.Disk
