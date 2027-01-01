import GeneralDeltaIP.AstraDisk.PageFilm

/-! # Every page of the certificate is realized with the same interior labels -/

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

lemma cyclic_long {k : ℕ} {R : Set V} {w : Fin (k+1) → V} (eq : range w = R)
    (length : 2 ≤ R.ncard) : 0 < k := by
  rw [←eq] at length
  by_contra no
  obtain rfl : k = 0 := by omega
  have m : range w = {w 0} := by
    apply Subset.antisymm _ (singleton_subset_iff.mpr (mem_range_self _))
    rintro _ ⟨i,rfl⟩
    exact congrArg _ (show i = 0 by omega)
  simp [m] at length

lemma drawPage (g : Carve.Page a b univ p c d q v r t A)
    (h : platter a b c d p q L x) (f : Fold (first a p) (last b p) (names L))
    (sheet : Sheet (first a p) (last b p) p Sum.inr (upper (names L) (first a p) (last b p))
      (lower (names L)) (bend (names L) (first a p) (last b p)) U)
    (l : 0 < n) :
    ∃ D, Film (names L) (first a p) (last b p) p U (range v) A D ∧
      {i | OnePoint.some '' strand (bend (names L) (first a p) (last b p)) i ⊆ closure D} =
      Sum.inl '' Tiers.inside c d univ t r := by
  obtain ⟨D,W,k⟩ := code f (f.loop (raiseLoop p g.row) l).jordan (raised_cut g.col) h
  exact ⟨_,shaded.film g l k sheet,shaded.labels g k⟩

end Book

end GroupOptimization.GeneralDeltaIP.Astra.Disk
