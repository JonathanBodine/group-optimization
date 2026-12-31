import GeneralDeltaChallenges.GridWindow

/-! # Alternating intervals and gaps -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Grid

open Finset Matrix Module Binary Function Relations Mark Block
open scoped Classical

variable {E : Type} {P Q : Set (Set E)} {R W : Set E} {f g : E → ℕ}
    {t l : ℕ} {z : E → RowType t} {Z : Set (RowType t)} {σ : Set E → ℕ}

theorem Window.subset {L : Set (Set E)} (h : Window P Q R W f z Z σ) (sub : L ⊆ Q) :
    Window P L R W f z Z σ := by
  refine ⟨sub.trans h.sub,h.rows,h.types,h.early,?_,h.inj.mono sub,
    fun C c D d ↦ h.order C (sub c) D (sub d),?_⟩
  · intro r hr miss
    exact (h.before r hr miss).imp (fun le e m ↦ le e (Set.sUnion_mono sub m))
      (fun le e m ↦ le e (Set.sUnion_mono sub m))
  intro C c a ha
  obtain ⟨r,hr,eq,atRow⟩ := h.gap C (sub c) a ha
  exact ⟨r,hr,eq,fun D d ↦ atRow D (sub d)⟩

namespace Selection

variable {u : ℕ → ℕ} {C : Fin l → Set E}

def run (R : Set E) (u : ℕ → ℕ) (l : ℕ) (f : E → ℕ) :=
  R ∩ region f (u 1) (u (2*l+1))

def AtSlots (C : Fin l → Set E) (f : E → ℕ) (u : ℕ → ℕ) :=
  ∀ i : Fin l, C i ⊆ region f (u (2*i.val+2)) (u (2*i.val+3))

theorem AtSlots.ordered (h : AtSlots C f u) (mono : StrictMono u)
    {i j : Fin l} (lt : i < j) {x y : E} (hx : x ∈ C i) (hy : y ∈ C j) :
    f x < f y :=
  (h i hx).2.trans_le ((mono.monotone (by omega : 2*i.val+3 ≤ 2*j.val+2)).trans (h j hy).1)

theorem AtSlots.inj (h : AtSlots C f u) (mono : StrictMono u) (ne : ∀ i, (C i).Nonempty) :
    Injective C := by
  intro i j eq
  obtain ⟨x,hx⟩ := ne i
  have hy : x ∈ C j := eq ▸ hx
  rcases lt_trichotomy i j with l|e|r
  · exact (lt_irrefl _ (h.ordered mono l hx hy)).elim
  · exact e
  exact (lt_irrefl _ (h.ordered mono r hy hx)).elim

theorem AtSlots.bound (h : AtSlots C f u) (mono : StrictMono u)
    {x : E} (hx : x ∈ ⋃₀ Set.range C) : x ∈ region f (u 1) (u (2*l+1)) := by
  obtain ⟨_,⟨i,rfl⟩,hi⟩ := hx
  exact ⟨(mono.monotone (by omega : 1 ≤ 2*i.val+2)).trans (h i hi).1,
    (h i hi).2.trans_le (mono.monotone (by omega))⟩

theorem AtSlots.gap (h : AtSlots C f u) (mono : StrictMono u)
    (colors : ∀ i < 2*l+1, palette R f z (u i) (u (i+1)) = Z)
    (i : Fin l) {a : RowType t} (ha : a ∈ Z) :
    ∃ r ∈ run R u l f, z r = a ∧ ∀ j : Fin l, ∀ x ∈ C j, (f r < f x ↔ i ≤ j) := by
  rw [← colors (2*i.val+1) (by omega)] at ha
  obtain ⟨r,⟨rR,lo,hi⟩,code⟩ := ha
  have mem : r ∈ run R u l f := ⟨rR,(mono.monotone (by omega : 1 ≤ 2*i.val+1)).trans lo,
    hi.trans_le (mono.monotone (by omega))⟩
  refine ⟨r,mem,code,fun j x hx ↦ ⟨fun lt ↦ ?_,fun le ↦ ?_⟩⟩
  · by_contra! wrong
    have a := (h j hx).2
    have b : u (2*j.val+3) ≤ u (2*i.val+1) := mono.monotone (by omega)
    exact lt_irrefl _ (lt.trans (a.trans_le (b.trans lo)))
  · exact hi.trans_le ((mono.monotone (by omega : 2*i.val+1+1 ≤ 2*j.val+2)).trans (h j hx).1)

end Selection

end GroupOptimization.GeneralDeltaIP.Grid
