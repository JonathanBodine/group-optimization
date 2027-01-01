import GeneralDeltaIP.AstraDisk.PageReal
import GeneralDeltaIP.AstraDisk.RimLabels

/-! # The nested disks in one common drawing, including the distinguished input -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Function Relations WallGraph
open scoped Classical

namespace Book
open _root_.GroupOptimization.GeneralDeltaIP.Astra.Disk.Rings

variable {E V F : Type} {m n : ℕ} {a b : E → V} {p : Fin (m+1) → V}
    {c d : E → F} {q : Fin (m+1) → F}
    {H : Set E} {L : List (Record (H ⊕ Fin (m+1)) (F ⊕ Unit))} {x : F ⊕ Unit}
    {U W D : Set Sphere}
    {v : Fin (n+1) → V} {r : Fin (n+1) → E} {A : Set V} {t : Bits F}

variable {l : ℕ} {R X : ℕ → Set V} {e : Fin (m+1) → E}

lemma drawStack (e : Fin (m+1) → E) (k : Tiers.Stack a b H p c d q R X l)
    (sizes : ∀ i, 0 < i → i ≤ l+1 → 2 ≤ (R i).ncard)
    (eq : range v = R (l+1)) (page : Carve.Page a b H p c d q v r t (X (l+1)))
    (h : platter (a ∘ Subtype.val : H → V) (b ∘ Subtype.val)
      (c ∘ Subtype.val) (d ∘ Subtype.val) p q L x)
    (f : Fold (first (a ∘ (Subtype.val : H → E)) p) (last (b ∘ (Subtype.val : H → E)) p) (names L))
    (sheet : Sheet (first (a ∘ (Subtype.val : H → E)) p) (last (b ∘ (Subtype.val : H → E)) p) p Sum.inr (upper (names L) (first (a ∘ (Subtype.val : H → E)) p) (last (b ∘ (Subtype.val : H → E)) p))
      (lower (names L)) (bend (names L) (first (a ∘ (Subtype.val : H → E)) p) (last (b ∘ (Subtype.val : H → E)) p)) U) :
    ∃ D : ℕ → Set Sphere,
      (∀ i, 0 < i → i ≤ l+1 → CircleInside (first (a ∘ (Subtype.val : H → E)) p) (last (b ∘ (Subtype.val : H → E)) p) p (bend (names L) (first (a ∘ (Subtype.val : H → E)) p) (last (b ∘ (Subtype.val : H → E)) p)) U (D i)) ∧
      (∀ i, 0 < i → i ≤ l → closure (D (i+1)) ⊆ D i) ∧
      Tiers.inside c d H t r =
        labels H e '' {i | OnePoint.some '' strand (bend (names L) (first (a ∘ (Subtype.val : H → E)) p) (last (b ∘ (Subtype.val : H → E)) p)) i ⊆ closure (D (l+1))} := by
  let well (i : ℕ) (D : Set Sphere) :=
    Film (names L) (first (a ∘ (Subtype.val : H → E)) p) (last (b ∘ (Subtype.val : H → E)) p) p U (R i) (X i) D ∧
    (i = l+1 → Tiers.inside c d H t r =
      labels H e '' {i | OnePoint.some '' strand (bend (names L) (first (a ∘ (Subtype.val : H → E)) p) (last (b ∘ (Subtype.val : H → E)) p)) i ⊆ closure D})
  have pick (i) (lo : 0 < i) (hi : i ≤ l+1) : ∃ D, well i D := by
    by_cases last : i = l+1
    · subst i
      obtain ⟨D,j,m⟩ := drawPage (restrictPage page) h f sheet (cyclic_long eq (sizes _ lo hi))
      rw [eq] at j
      refine ⟨D,j,fun _ ↦ ?_⟩
      rw [m,label_inside e page]
    obtain ⟨n,w,g,u,s,t'⟩ := k.pages i lo hi
    obtain ⟨D,j,_⟩ := drawPage (restrictPage t') h f sheet (cyclic_long s (sizes _ lo hi))
    rw [s] at j
    exact ⟨D,j,fun u ↦ (last u).elim⟩
  choose! D z using pick
  refine ⟨D,fun i u v ↦ (z _ u v).1.circle,?_,(z (l+1) (by omega) le_rfl).2 rfl⟩
  intro i u v
  exact Film.next f sheet.order.side.1.1 (z i u (by omega)).1 (z (i+1) (by omega) (by omega)).1
    (k.chain.apart i u (by omega)) (subset_union_left.trans
      (k.chain.before i (i+1) u (by omega) (by omega)))

end Book

end GroupOptimization.GeneralDeltaIP.Astra.Disk
