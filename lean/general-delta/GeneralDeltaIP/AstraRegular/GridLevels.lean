import GeneralDeltaIP.AstraRegular.GridFewTypes

/-! # Prefix tables with repeated nonzero weights -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Regular.FiniteGrid

open Binary Function Module
open Grid (Edge Vertex)
open scoped Classical

open Finset Matrix
open Grid (FullyLinked)

variable {𝕜 : Type} [Field 𝕜] [Fintype 𝕜]

section

variable {T E : Type} {l : ℕ}

def levelSet (F : Set (Set T)) (l : ℕ) := (⋃₀ F) ×ˢ (Set.univ : Set (Fin l))

/-- A basis indexed by the used row types and the successive gaps.
Each hyperedge has a reading on the prefix at each level. -/
structure Levels (U : Space 𝕜 E) (Y : Set E) (F : Set (Set T)) (r : T × Fin l → E)
    (c : Set T → Fin l → E) (w : E → Bits 𝕜 E) : Prop where
  inj : Set.InjOn r (levelSet F l)
  basis : IsBasis U (r '' levelSet F l)
  axes : Axes U (r '' levelSet F l) w
  off : Disjoint (r '' levelSet F l) Y
  tag : ∀ a ∈ ⋃₀ F, ∀ b ∈ ⋃₀ F, ∀ i j,
    (∀ e ∈ Y, w (r (a,i)) e = w (r (b,j)) e) → a = b
  ext : ∀ D ∈ F, ∀ j, c D j ∉ r '' levelSet F l
  bit : ∀ a ∈ ⋃₀ F, ∀ D ∈ F, ∃ v : 𝕜, (v ≠ 0 ↔ a ∈ D) ∧
    ∀ i j, w (r (a,i)) (c D j) = if i ≤ j then v else 0

def MakeLevels (𝕜 : Type) [Field 𝕜] [Fintype 𝕜] : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space 𝕜 E) (X Y : Set E) (P Q : Set (Set E)) (t : ℕ)
    (f : E → ℕ) (w : E → Bits 𝕜 E) (z : E → RowType 𝕜 t) (H : E → RowType 𝕜 t → 𝕜)
    (W : Set E) (Z : Set (RowType 𝕜 t)) (σ : Set E → ℕ) (F : Set (Set (RowType 𝕜 t))) (l : ℕ),
    Repeated U X Y P Q t f w z H W Z σ F → Q.ncard = l → 1 ≤ l →
    ∃ (A : Set E) (r : RowType 𝕜 t × Fin l → E) (c : Set (RowType 𝕜 t) → Fin l → E),
      Levels (center U A) Y F r c w

def EdgeSize (𝕜 : Type) [Field 𝕜] : Prop :=
  ∀ n a : ℕ, Sparse 𝕜 n a →
  ∀ {E T : Type} [Fintype E] [Fintype T] {l : ℕ} (U : Space 𝕜 E)
    (Y : Set E) (F : Set (Set T)) (r : T × Fin l → E) (c : Set T → Fin l → E)
    (w : E → Bits 𝕜 E), OmitBoth n U → Levels U Y F r c w → Y.ncard ≤ l → 1 ≤ l →
    ∀ D ∈ F, D.ncard ≤ 2*a

def adjacentTypes {T : Type} (F : Set (Set T)) (v : T) :=
  {u : T | u ≠ v ∧ ∃ D ∈ F, v ∈ D ∧ u ∈ D}

def Degree (𝕜 : Type) [Field 𝕜] : Prop :=
  ∀ n a : ℕ, 1 ≤ a → Sparse 𝕜 n a →
  ∀ {E T : Type} [Fintype E] [Fintype T] {l : ℕ} (U : Space 𝕜 E)
    (Y : Set E) (F : Set (Set T)) (r : T × Fin l → E) (c : Set T → Fin l → E)
    (w : E → Bits 𝕜 E), OmitBoth n U → Levels U Y F r c w → Y.ncard ≤ l → 2*a+1 ≤ l →
    ∀ v, (adjacentTypes F v).ncard ≤ (2*a)^2

end

section

variable {E : Type} [Fintype E] {U : Space 𝕜 E} {X Y : Set E} {P Q : Set (Set E)} {t l : ℕ}
    {f : E → ℕ} {w : E → Bits 𝕜 E} {z : E → RowType 𝕜 t} {H : E → RowType 𝕜 t → 𝕜}
    {W : Set E} {Z : Set (RowType 𝕜 t)} {σ : Set E → ℕ} {F : Set (Set (RowType 𝕜 t))}

def Schedule (Q : Set (Set E)) (σ : Set E → ℕ) (q : Fin l → Set E) :=
  (∀ i, q i ∈ Q) ∧ StrictMono (σ ∘ q)

omit [Field 𝕜] in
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

def GapRows (Q : Set (Set E)) (W : Set E) (f : E → ℕ) (z : E → RowType 𝕜 t)
    (F : Set (Set (RowType 𝕜 t))) (q : Fin l → Set E) (r : RowType 𝕜 t × Fin l → E) : Prop :=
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
  have get (a : RowType 𝕜 t) (ha : a ∈ ⋃₀ F) (i : Fin l) := h.win.gap _ (s.1 i) a (h.support ne ha)
  choose! r mem code cmp using get
  refine ⟨fun p ↦ r p.1 p.2,s.1,?_⟩
  intro a ha i
  refine ⟨mem a ha i,code a ha i,?_⟩
  intro j x hx
  exact (cmp a ha i _ (s.1 j) x hx).trans s.2.le_iff_le

omit [Fintype E] in
omit [Field 𝕜] in
theorem GapRows.injective {q : Fin l → Set E} {r : RowType 𝕜 t × Fin l → E}
    (h : GapRows Q W f z F q r) (p : Pieces Q) : Set.InjOn r (levelSet F l) := by
  rintro ⟨a,i⟩ hi ⟨b,j⟩ hj eq
  obtain ⟨_,ca,cmp⟩ := h.2 _ hi.1 i
  obtain ⟨_,cb,cmp'⟩ := h.2 _ hj.1 j
  have read (k : Fin l) : i ≤ k ↔ j ≤ k := by
    obtain ⟨x,hx⟩ := p.nonempty _ (h.1 k)
    rw [← cmp k x hx,← cmp' k x hx,eq]
  exact Prod.ext (ca.symm.trans ((congrArg z eq).trans cb))
    (le_antisymm ((read j).mpr le_rfl) ((read i).mp le_rfl))

end

section

variable {E : Type} [Fintype E] {U : Space 𝕜 E} {X Y : Set E} {P Q : Set (Set E)} {t l : ℕ}
    {f : E → ℕ} {w : E → Bits 𝕜 E} {z : E → RowType 𝕜 t} {H : E → RowType 𝕜 t → 𝕜}
    {W : Set E} {Z : Set (RowType 𝕜 t)} {σ : Set E → ℕ} {F : Set (Set (RowType 𝕜 t))}

theorem Repeated.chosen (h : Repeated U X Y P Q t f w z H W Z σ F)
    {q : Fin l → Set E} (s : Schedule Q σ q) (hl : 1 ≤ l) :
    ∃ c : Set (RowType 𝕜 t) → Fin l → E, ∀ D ∈ F, ∀ i,
      c D i ∈ q i ∧ nonzero H (c D i) ∩ Z = D ∧ ∀ j, H (c D i) = H (c D j) := by
  obtain ⟨e,_⟩ := h.table.bundle.nonempty _ (h.win.sub (s.1 ⟨0,hl⟩))
  let _ : Nonempty E := ⟨e⟩
  let i0 : Fin l := ⟨0,hl⟩
  have get (D : Set (RowType 𝕜 t)) (hd : D ∈ F) :
      ∃ e ∈ q i0, nonzero H e ∩ Z = D := (h.same _ (s.1 i0)).symm.subset hd
  choose! e mem val using get
  have hit (D) (hd : D ∈ F) (i : Fin l) : ∃ x ∈ q i, H x = H (e D) :=
    (h.mirror _ (s.1 i0) _ (s.1 i)).subset ⟨_,mem D hd,rfl⟩
  choose! c sub eq using hit
  refine ⟨c,fun D hd i ↦ ⟨sub D hd i,?_,fun j ↦ (eq D hd i).trans (eq D hd j).symm⟩⟩
  simp only [nonzero,eq D hd i]
  exact val D hd

theorem makeLevels : MakeLevels 𝕜 := by
  intro E _ U X Y P Q t f w z H W Z σ F l h size hl
  obtain ⟨q,s⟩ := h.win.schedule size
  obtain ⟨r,gap⟩ := h.gap_rows s hl
  obtain ⟨c,get⟩ := h.chosen s hl
  let R := ordinary X Y P
  let B := X ∪ R
  let K := r '' levelSet F l
  have row : K ⊆ R := by
    rintro _ ⟨⟨a,i⟩,ai,rfl⟩
    exact h.win.rows (gap.2 _ ai.1 i).1
  have sub : K ⊆ B := row.trans Set.subset_union_right
  obtain ⟨base,axes⟩ := h.table.axes.retained h.table.first
    (show B \ K ⊆ B from Set.sdiff_subset)
  have eq : B \ (B \ K) = K := by
    ext e
    have hsub : e ∈ K → e ∈ B := fun he ↦ sub he
    simp only [Set.mem_sdiff]
    tauto
  rw [eq] at base axes
  have inside (D) (hd : D ∈ F) (j) : c D j ∈ ⋃₀ P :=
    ⟨q j,h.win.sub (s.1 j),(get D hd j).1⟩
  refine ⟨B \ K,r,c,gap.injective (h.table.bundle.toPieces.subset h.win.sub),base,
    axes,Set.disjoint_left.mpr fun _ hk hy ↦ row hk (.inl (.inr hy)),?_,?_,?_⟩
  · intro a ha b hb i j same
    have left := gap.2 a ha i
    have right := gap.2 b hb j
    exact left.2.1.symm.trans (((h.table.tag _ (h.win.rows left.1) _
      (h.win.rows right.1)).mpr same).trans right.2.1)
  · exact fun D hd j mem ↦ row mem (.inr (inside D hd j))
  · intro a ha D hd
    let i0 : Fin l := ⟨0,hl⟩
    have az := h.support ⟨_,s.1 i0⟩ ha
    refine ⟨H (c D i0) a,?_,?_⟩
    · exact (and_iff_left az).symm.trans (Set.ext_iff.mp (get D hd i0).2.1 a)
    intro i j
    obtain ⟨mem,code,cmp⟩ := gap.2 a ha i
    simp only [h.table.bit _ (h.win.rows mem) _ (inside D hd j),code,
      cmp j _ (get D hd j).1,(get D hd j).2.2 i0]

end

end GroupOptimization.GeneralDeltaIP.Astra.Regular.FiniteGrid
