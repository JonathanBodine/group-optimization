import GeneralDeltaIP.AstraDisk.Beads
import GeneralDeltaChallenges.AstraDiskRooms

/-! # A simple cycle in the two-page drawing is a polygonal Jordan curve -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Function Relations
open scoped Classical

namespace Book

variable {E V F : Type} {a b : E → V} {c d : E → F}
    {i j : Port E} {A : List (Port E)} {z : Plane} {x : F}
    {L : List (Record E F)}
    {m : ℕ} {p : Fin (m+1) → V} {r : Fin (m+1) → E}

open _root_.GroupOptimization.GeneralDeltaIP.Astra.Disk.Rings

def trace (A : List (Port E)) (a b : E → V) (S : Set E) :=
  ⋃ e ∈ S, strand (bend A a b) e

lemma trace_poly (A : List (Port E)) (a b : E → V) {S : Set E} (s : S.Finite) :
    PolySet (trace A a b S) := PolySet.biUnion s fun e _ ↦
      (bend_arm A a b (e,false)).1.union (bend_arm A a b (e,true)).1

lemma Fold.arm (h : Fold a b A) {e} (ne : a e ≠ b e) :
    Arm (Book.upper A a b (a e)) (Book.upper A a b (b e)) (strand (bend A a b) e) := by
  unfold Arm strand
  rw [image_union]
  refine (bend_arm A a b (e,false)).2.concatenate (bend_arm A a b (e,true)).2.reverse ?_ ?_
  · rintro _ ⟨z,m,rfl⟩ k
    have meet := h.meet (i := (e,false)) (j := (e,true)) (by simp) m
      (OnePoint.coe_injective.mem_set_image.mp k)
    exact congrArg OnePoint.some (meet.resolve_left (fun r ↦ ne r.1)).2
  rw [← image_union]
  exact (PolySet.union (bend_arm A a b (e,false)).1 (bend_arm A a b (e,true)).1).omit

lemma loop_live (c : Carve.Loop a b univ p r) (i) : p i ∈ active a b := by
  rcases c.join i with ⟨l,_⟩|⟨_,l⟩
  · exact .inl ⟨_,l⟩
  exact .inr ⟨_,l⟩

lemma loop_owner (c : Carve.Loop a b univ p r) (i k) :
    owner a b (r i,k) = p i ∨ owner a b (r i,k) = p (finRotate _ i) := by
  rcases c.join i with ⟨l,g⟩|⟨l,g⟩ <;> cases k <;> simp [owner,l,g]

def bead (A : List (Port E)) (a b : E → V) (r : Fin (m+1) → E) (i) :=
  OnePoint.some '' strand (bend A a b) (r i)

lemma Fold.loop (h : Fold a b A) (c : Carve.Loop a b univ p r) (hm : 0 < m) :
    Necklace (rimPoint (Book.upper A a b ∘ p)) (bead A a b r)
      (OnePoint.some '' trace A a b (range r)) := by
  have inj : Injective (Book.upper A a b ∘ p) :=
    fun i j k ↦ c.points (h.upper (loop_live c i) (loop_live c j) k)
  refine ⟨OnePoint.coe_injective.comp inj,?_,?_,?_,?_,(trace_poly A a b (finite_range _)).omit⟩
  · intro i
    have eq : i ≠ finRotate _ i := by
      cases i using Fin.lastCases with
      | last => simpa using (show m ≠ 0 from hm.ne')
      | cast k =>
        rw [show finRotate _ k.castSucc = k.succ by simp]
        exact Fin.castSucc_lt_succ.ne
    have ne := c.points.ne eq
    rcases c.join i with ⟨l,g⟩|⟨l,g⟩
    · rw [← l,← g] at ne
      simpa only [rimPoint,comp_apply,bead,l,g] using h.arm ne
    rw [← l,← g] at ne
    simpa only [rimPoint,comp_apply,bead,l,g] using (h.arm ne.symm).reverse
  · intro i j l
    have m : Book.upper A a b (p j) ∈ strand (bend A a b) (r i) :=
      OnePoint.coe_injective.mem_set_image.mp l
    have hit (d) (k : Book.upper A a b (p j) ∈ bend A a b (r i,d)) :
        j = i ∨ j = finRotate _ i := by
      have v := h.up (loop_live c j) k
      exact (loop_owner c i d).imp (fun e ↦ c.points (v.symm.trans e))
        (fun e ↦ c.points (v.symm.trans e))
    exact m.elim (hit false) (hit true)
  · rintro i j ne _ ⟨⟨z,m,rfl⟩,l⟩
    have k : z ∈ strand (bend A a b) (r j) := OnePoint.coe_injective.mem_set_image.mp l
    have hit (u v) (m : z ∈ bend A a b (r i,u)) (n : z ∈ bend A a b (r j,v)) :
        (z : Sphere) ∈ range (rimPoint (Book.upper A a b ∘ p)) := by
      have diff := c.labels.ne ne
      have t := h.meet (fun eq ↦ diff (congrArg Prod.fst eq)) m n
      have eq := (t.resolve_right (fun p ↦ diff p.1)).2
      rcases loop_owner c i u with l|l
      · exact ⟨i,congrArg OnePoint.some ((congrArg (Book.upper A a b) l.symm).trans eq.symm)⟩
      exact ⟨_,congrArg OnePoint.some ((congrArg (Book.upper A a b) l.symm).trans eq.symm)⟩
    rcases m with m|m <;> rcases k with k|k <;> exact hit _ _ m k
  simp [trace,bead,image_iUnion]

end Book

end GroupOptimization.GeneralDeltaIP.Astra.Disk
