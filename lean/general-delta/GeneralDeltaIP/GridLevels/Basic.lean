import GeneralDeltaChallenges.GridLevels
import GeneralDeltaIP.GridBundle.Basic

/-! # Reading off the basis rows in the preceding gaps -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Grid

open Finset Matrix Module Binary Function Relations Mark Block
open scoped Classical

variable {E : Type} [Fintype E] {U : Space E} {X Y : Set E} {P Q : Set (Set E)} {t l : ℕ}
    {f : E → ℕ} {w : E → Bits E} {z : E → RowType t} {H : E → Set (RowType t)}
    {W : Set E} {Z : Set (RowType t)} {σ : Set E → ℕ} {F : Set (Set (RowType t))}

def Schedule (Q : Set (Set E)) (σ : Set E → ℕ) (q : Fin l → Set E) :=
  (∀ i, q i ∈ Q) ∧ StrictMono (σ ∘ q)

theorem Window.schedule {R : Set E} (win : Window P Q R W f z Z σ)
    (size : Q.ncard = l) : ∃ q : Fin l → Set E, Schedule Q σ q := by
  let S := (σ '' Q).toFinset
  have card : S.card = l := by
    rw [show S = (σ '' Q).toFinset from rfl,Set.toFinset_card,
      ← Nat.card_eq_fintype_card,Nat.card_coe_set_eq,win.inj.ncard_image,size]
  let seq := S.orderEmbOfFin card
  have get (i : Fin l) : seq i ∈ σ '' Q := Set.mem_toFinset.mp (S.orderEmbOfFin_mem card i)
  choose q sub val using get
  refine ⟨q,sub,?_⟩
  intro i j lt
  simp only [Function.comp_apply,val]
  exact seq.strictMono lt

def GapRows (Q : Set (Set E)) (W : Set E) (f : E → ℕ) (z : E → RowType t)
    (F : Set (Set (RowType t))) (q : Fin l → Set E) (r : RowType t × Fin l → E) : Prop :=
  (∀ i, q i ∈ Q) ∧
    ∀ a ∈ ⋃₀ F, ∀ i, r (a,i) ∈ W ∧ z (r (a,i)) = a ∧
      ∀ j, ∀ e ∈ q j, (f (r (a,i)) < f e ↔ i ≤ j)

theorem Repeated.support (h : Repeated U X Y P Q t f w z H W Z σ F)
    (ne : Q.Nonempty) : ⋃₀ F ⊆ Z := by
  obtain ⟨C,c⟩ := ne
  rw [← h.same C c]
  rintro a ⟨_,⟨e,_,rfl⟩,hit⟩
  exact hit.2

theorem Repeated.gap_rows (h : Repeated U X Y P Q t f w z H W Z σ F)
    {q : Fin l → Set E} (s : Schedule Q σ q) (hl : 1 ≤ l) :
    ∃ r, GapRows Q W f z F q r := by
  have ne : Q.Nonempty := ⟨_,s.1 ⟨0,hl⟩⟩
  obtain ⟨e,_⟩ := h.table.bundle.nonempty _ (h.win.sub (s.1 ⟨0,hl⟩))
  let _ : Nonempty E := ⟨e⟩
  have get (a : RowType t) (ha : a ∈ ⋃₀ F) (i : Fin l) := h.win.gap _ (s.1 i) a (h.support ne ha)
  choose! r mem code cmp using get
  refine ⟨fun p ↦ r p.1 p.2,s.1,?_⟩
  intro a ha i
  refine ⟨mem a ha i,code a ha i,?_⟩
  intro j x hx
  exact (cmp a ha i _ (s.1 j) x hx).trans s.2.le_iff_le

omit [Fintype E] in
theorem GapRows.injective {q : Fin l → Set E} {r : RowType t × Fin l → E}
    (h : GapRows Q W f z F q r) (p : Pieces Q) : Set.InjOn r (levelSet F l) := by
  rintro ⟨a,i⟩ hi ⟨b,j⟩ hj eq
  obtain ⟨_,ca,cmp⟩ := h.2 _ hi.1 i
  obtain ⟨_,cb,cmp'⟩ := h.2 _ hj.1 j
  have read (k : Fin l) : i ≤ k ↔ j ≤ k := by
    obtain ⟨x,hx⟩ := p.nonempty _ (h.1 k)
    rw [← cmp k x hx,← cmp' k x hx,eq]
  exact Prod.ext (ca.symm.trans ((congrArg z eq).trans cb))
    (le_antisymm ((read j).mpr le_rfl) ((read i).mp le_rfl))

end GroupOptimization.GeneralDeltaIP.Grid
