import GeneralDeltaIP.AstraDisk.Strands
import GeneralDeltaIP.AstraDisk.RestrictDisk

/-! # Realizing a chosen page by the side away from the rim -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Function Relations WallGraph
open scoped Classical

namespace Book
open _root_.GroupOptimization.GeneralDeltaIP.Astra.Disk.Rings

variable {E V F : Type} {m n : ℕ} {a b : E → V} {p : Fin (m+1) → V}
    {c d : E → F} {q : Fin (m+1) → F}
    {L : List (Record (E ⊕ Fin (m+1)) (F ⊕ Unit))} {x : F ⊕ Unit}
    {U W D : Set Sphere}
    {H : Set E} {v : Fin (n+1) → V} {r : Fin (n+1) → E} {A : Set V} {t : Bits F}

def inner (t : Bits F) : F ⊕ Unit → Prop := Sum.elim (fun u ↦ t u = 1) (fun _ ↦ False)

def raised (r : Fin (n+1) → E) : Fin (n+1) → E ⊕ Fin (m+1) := Sum.inl ∘ r

lemma raiseLoop (p : Fin (m+1) → V) (g : Carve.Loop a b univ v r) :
    Carve.Loop (first a p) (last b p) univ v (raised r) :=
  ⟨g.points,Sum.inl_injective.comp g.labels,subset_univ _,g.join⟩

lemma raised_mem {e : E} : Sum.inl e ∈ range (raised (m := m) r) ↔ e ∈ range r := by
  simp [raised,mem_range]

lemma raised_out (i : Fin (m+1)) : Sum.inr i ∉ range (raised r) := by simp [raised,mem_range]

lemma raised_cut (g : Carve.Color c d univ q r t) :
    partitionBy (sideA c q) (sideB d) (inner t) (range (raised r)) := by
  intro i
  cases i with
  | inl e =>
    rw [raised_mem,←g.cross e trivial,not_ne_iff]
    exact (by decide : ∀ x y : ZMod 2, x = y ↔ (x = 1 ↔ y = 1)) (t (c e)) (t (d e))
  | inr i =>
    have z : t (q i) = 0 := congrFun g.base i
    exact iff_of_true (raised_out i) (iff_of_false (by change t (q i) ≠ 1; simp [z]) id)

def shaded (a b : E → V) (c d : E → F) (p : Fin (m+1) → V) (q : Fin (m+1) → F)
    (r : Fin (n+1) → E) (t : Bits F) (L : List (Record (E ⊕ Fin (m+1)) (F ⊕ Unit)))
    (D W : Set Sphere) :=
  Coded (names L) (first a p) (last b p) (sideA c q) (sideB d)
    (inner t) (range (raised r)) D W

set_option maxHeartbeats 500000 in
lemma shaded.corners (g : Carve.Page a b univ p c d q v r t A)
    (h : shaded a b c d p q r t L D W) (i) :
    (upper (names L) (first a p) (last b p) (p i) : Sphere) ∈ W := by
  have neg : ¬inner t (sideA c q (.inr i)) := by
    change t (q i) ≠ 1
    rw [show t (q i) = 0 from congrFun g.col.base i]
    exact zero_ne_one
  have j : owner (first a p) (last b p) (.inr i,false) ∉ range v :=
    disjoint_left.mp g.sep (mem_range_self i)
  have hit := (Coded.flip h).fromNode (i := (.inr i,false)) (raiseLoop p g.row) j neg
  simpa only [owner,first,Sum.elim_inr,Bool.false_eq_true,ite_false] using hit

lemma shaded.rim (g : Carve.Page a b univ p c d q v r t A)
    (h : shaded a b c d p q r t L D W)
    (sheet : Sheet (first a p) (last b p) p Sum.inr (upper (names L) (first a p) (last b p))
      (lower (names L)) (bend (names L) (first a p) (last b p)) U) : closure U ⊆ W := by
  have sub : frontier U ⊆ W := by
    rw [sheet.boundary]
    exact (Coded.drawing h).enclose (raiseLoop p g.row) (Coded.sides h).symm.region
      sheet.rim g.sep (by rintro _ ⟨i,rfl⟩; exact shaded.corners g h i)
  refine (Coded.sides h).symm.region.include sheet.order.side.1.closure ?_ ?_
  · rw [sheet.order.circle.closure sheet.order.side]
    apply union_subset _ (sub.trans (Coded.sides h).symm.region.2.1)
    rintro z m ⟨y,l,rfl⟩
    obtain ⟨e,_,k⟩ := mem_iUnion₂.mp l
    exact disjoint_left.mp (sheet.free e) ⟨_,k,rfl⟩ m
  exact ⟨_,sub (sheet.order.onRim 0),frontier_subset_closure (sheet.order.onRim 0)⟩

end Book

end GroupOptimization.GeneralDeltaIP.Astra.Disk
