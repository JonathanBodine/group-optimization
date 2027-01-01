import GeneralDeltaIP.AstraDisk.PlotPage
import GeneralDeltaIP.AstraDisk.Film
import GeneralDeltaIP.AstraDisk.Strands

/-! # Inset membership and containment of the original labels in a drawn page -/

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

lemma fromNode {i : Port (E ⊕ Fin (m+1))} (g : Carve.Page a b univ p c d q v r t A)
    (m : owner (first a p) (last b p) i ∈ A) : inner t (sideA c q i.1) := by
  have off := disjoint_left.mp g.reg.dis m
  rcases i with ⟨e|e,k⟩
  · exact ((g.reg.inc _ off e trivial
      (by cases k; exact .inl rfl; exact .inr rfl)).1.mp m)
  have mem : owner (first a p) (last b p) (.inr e,k) ∈ range p := by
    cases k
    · exact mem_range_self e
    exact mem_range_self (finRotate _ e)
  exact (disjoint_left.mp g.base mem m).elim

lemma shaded.film (g : Carve.Page a b univ p c d q v r t A)
    (l : 0 < n) (h : shaded a b c d p q r t L D W)
    (sheet : Sheet (first a p) (last b p) p Sum.inr (upper (names L) (first a p) (last b p))
      (lower (names L)) (bend (names L) (first a p) (last b p)) U) :
    Film (names L) (first a p) (last b p) p U (range v) A D := by
  have row := raiseLoop p g.row
  refine ⟨n,v,raised r,W,l,row,rfl,g.sep,Coded.circle h,Coded.sides h,h.rim g sheet,?_⟩
  intro z u k
  obtain ⟨i,rfl⟩ := owner_exists k
  have off := disjoint_left.mp g.reg.dis u
  exact Coded.fromNode (i := i) h row off (fromNode g (i := i) u)

lemma shaded.labels (g : Carve.Page a b univ p c d q v r t A)
    (h : shaded a b c d p q r t L D W) :
    {i | OnePoint.some '' strand (bend (names L) (first a p) (last b p)) i ⊆ closure D} =
    Sum.inl '' Tiers.inside c d univ t r := by
  ext i
  simp only [mem_ofPred_eq,Coded.shade h]
  cases i with
  | inl e =>
    rw [raised_mem,Sum.inl_injective.mem_set_image]
    change e ∈ range r ∨ t (c e) = 1 ↔ (e ∈ univ ∧ t (c e) = 1 ∧ t (d e) = 1) ∨ e ∈ range r
    by_cases m : e ∈ range r
    · exact iff_of_true (.inl m) (.inr m)
    have eq := not_ne_iff.mp (mt (g.col.cross e trivial).mp m)
    simp [m,eq]
  | inr i =>
    have z : t (q i) = 0 := congrFun g.col.base i
    simp [raised,sideA,inner,z]

end Book

end GroupOptimization.GeneralDeltaIP.Astra.Disk
