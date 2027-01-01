import GeneralDeltaIP.AstraDisk.RectangularCells
import GeneralDeltaIP.TrackLift.Results

/-! # The rectangular quotient preserves connected sets and adjacencies -/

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

structure Lift (L : Vertex n → Vertex m) : Prop where
  mono : RectMap L
  graph : Tracks.Collapse left right left right L

variable {L : Vertex n → Vertex m}

lemma Lift.tied (s : Lift L) (t : tied A) : Clusters.tied (L ⁻¹' A) :=
  (Tracks.liftParts _ _ _ _ _ s.graph).1 A t

lemma Lift.bridge (s : Lift L) (b : bridge A B) : Clusters.bridge (L ⁻¹' A) (L ⁻¹' B) :=
  (Tracks.liftParts _ _ _ _ _ s.graph).2 A B b

lemma Lift.form (x : AxisMap n m f) (y : AxisMap n m h) :
    ∃ L : Vertex n → Vertex m, Lift L ∧ ∀ p, (L p).1.val = f p.1.val ∧ (L p).2.val = h p.2.val := by
  let L := fun p : Vertex n ↦ ((⟨f p.1.val,Nat.lt_succ_of_le (x.bound (by omega))⟩ : Fin (m+1)),
    (⟨h p.2.val,Nat.lt_succ_of_le (y.bound (by omega))⟩ : Fin (m+1)))
  have mono : RectMap L := by
    rintro p q (_|_) le
    · exact x.mono le
    exact y.mono le
  refine ⟨L,⟨mono,?_,fun i ↦ (mono.fiber i).tied,?_⟩,fun _ ↦ ⟨rfl,rfl⟩⟩
  · intro i
    obtain ⟨a,u,k⟩ := x.full (show i.1.val ≤ m by omega)
    obtain ⟨b,v,l⟩ := y.full (show i.2.val ≤ m by omega)
    exact ⟨(⟨a,by omega⟩,⟨b,by omega⟩),Prod.ext (Fin.ext k) (Fin.ext l)⟩
  rintro (⟨i,j⟩|⟨i,j⟩)
  · obtain ⟨a,u,k,l⟩ := x.across i.isLt
    obtain ⟨b,v,w⟩ := y.full (show j.val ≤ m by omega)
    exact ⟨.inl (⟨a,u⟩,⟨b,by omega⟩),.inl
      ⟨Prod.ext (Fin.ext k) (Fin.ext w),Prod.ext (Fin.ext l) (Fin.ext w)⟩⟩
  obtain ⟨b,v,k,l⟩ := y.across j.isLt
  obtain ⟨a,u,w⟩ := x.full (show i.val ≤ m by omega)
  exact ⟨.inr (⟨a,by omega⟩,⟨b,v⟩),.inl
    ⟨Prod.ext (Fin.ext w) (Fin.ext k),Prod.ext (Fin.ext w) (Fin.ext l)⟩⟩

def center (s : Fin c → Fin (m+1)) (u : GroupPair c) : Vertex m := (s u.1,s u.2)

lemma Lift.grouped (s : Fin c → Fin (m+1)) (mono : Monotone s)
    (h : Grouped k X g) (depth : ∀ p ∈ X, Paper.S3.Sparse.deep k p) (le : m ≤ k) (size : k ≤ n) :
    ∃ L : Vertex n → Vertex m, Lift L ∧ ∀ p ∈ X, L p = center s (g p) := by
  obtain ⟨f,x,u⟩ := h.axisMap depth le size false s mono
  obtain ⟨z,y,v⟩ := h.axisMap depth le size true s mono
  obtain ⟨L,l,q⟩ := Lift.form x y
  refine ⟨L,l,fun p m ↦ ?_⟩
  exact Prod.ext (Fin.ext ((q p).1.trans (u p m))) (Fin.ext ((q p).2.trans (v p m)))

end Clusters

end GroupOptimization.GeneralDeltaIP.Astra.Disk
