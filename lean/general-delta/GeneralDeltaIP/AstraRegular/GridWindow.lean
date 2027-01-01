import GeneralDeltaIP.AstraRegular.GridRows

/-! # Intervals of circuits carrying a common palette -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Regular.FiniteGrid

open Binary Function Module
open Grid (Edge Vertex)
open scoped Classical

open Finset Matrix
open Grid (FullyLinked)

variable {𝕜 : Type} [Field 𝕜] [Fintype 𝕜]

section

variable {E : Type}

def region (f : E → ℕ) (a b : ℕ) := {e | a ≤ f e ∧ f e < b}

def Slots (P : Set (Set E)) (f : E → ℕ) (g : ℕ → ℕ) (l : ℕ) :=
  StrictMono g ∧ ∀ i < l, ∃ C ∈ P, C ⊆ region f (g i) (g (i+1))

def palette {t : ℕ} (R : Set E) (f : E → ℕ) (z : E → RowType 𝕜 t) (a b : ℕ) :=
  z '' (R ∩ region f a b)

def BroadSlots : Prop :=
  ∀ t l : ℕ, ∃ k : ℕ, ∀ {E : Type} [Fintype E] (P : Set (Set E)) (f : E → ℕ),
    Pieces P → Set.InjOn f (⋃₀ P) →
    (∀ i, (straddling P {e | f e < i}).ncard ≤ t+1) →
    k ≤ P.ncard → ∃ g, Slots P f g l

def SamePalette (𝕜 : Type) [Fintype 𝕜] : Prop :=
  ∀ t l : ℕ, ∃ k : ℕ, ∀ {E : Type} (P : Set (Set E)) (R : Set E)
    (f : E → ℕ) (z : E → RowType 𝕜 t) (g : ℕ → ℕ),
    Slots P f g k → ∃ g' Z, Slots P f g' l ∧
      ∀ i < l, palette R f z (g' i) (g' (i+1)) = Z

end

section

variable {E : Type} {t : ℕ}

/-- W are the rows in the chosen interval. The extra strand before W
witnesses zero sums on these rows. -/
structure Window (P Q : Set (Set E)) (R W : Set E) (f : E → ℕ)
    (z : E → RowType 𝕜 t) (Z : Set (RowType 𝕜 t)) (σ : Set E → ℕ) : Prop where
  sub : Q ⊆ P
  rows : W ⊆ R
  types : z '' W = Z
  early : ∃ C ∈ P, ∀ r ∈ W, ∀ e ∈ C, f e < f r
  before : ∀ r ∈ R, r ∉ W →
    (∀ e ∈ ⋃₀ Q, f r < f e) ∨ (∀ e ∈ ⋃₀ Q, f e < f r)
  inj : Set.InjOn σ Q
  order : ∀ C ∈ Q, ∀ D ∈ Q, σ C < σ D → ∀ e ∈ C, ∀ i ∈ D, f e < f i
  gap : ∀ C ∈ Q, ∀ a ∈ Z, ∃ r ∈ W, z r = a ∧
    ∀ D ∈ Q, ∀ e ∈ D, (f r < f e ↔ σ C ≤ σ D)

def ChooseWindow (𝕜 : Type) [Field 𝕜] [Fintype 𝕜] : Prop :=
  ∀ t l : ℕ, 1 ≤ l → ∃ k : ℕ,
    ∀ {E : Type} [Fintype E] (U : Space 𝕜 E) (X Y : Set E) (P : Set (Set E)) (f : E → ℕ)
      (z : E → RowType 𝕜 t), BasisOrder U X Y P t f → k ≤ P.ncard →
      ∃ Q W Z σ, Q.ncard = l ∧ Window P Q (ordinary X Y P) W f z Z σ

end

section

variable {E : Type} [Fintype E] {U : Space 𝕜 E} {X Y : Set E} {P : Set (Set E)}
    {t : ℕ} {f : E → ℕ}

omit [Fintype 𝕜] in
theorem BasisOrder.slots (h : BasisOrder U X Y P t f) (i : ℕ) :
    (straddling P {e | f e < i}).ncard ≤ t+1 := by
  have bound := crossCount U P (prefixSet X Y f i) h.bundle
  rw [(h.tight i).2.2] at bound
  refine (Set.ncard_le_ncard ?_).trans bound
  rintro C ⟨c,⟨e,ec,early⟩,⟨a,ac,late⟩⟩
  have away := h.off.mono_right (Set.subset_sUnion_of_mem c)
  refine ⟨c,⟨e,ec,.inr ⟨Set.disjoint_right.mp away ec,early⟩⟩,a,ac,?_⟩
  rintro (ax|⟨_,al⟩)
  · exact Set.disjoint_left.mp away (.inl ax) ac
  exact late al

namespace Intervals

def remaining (P : Set (Set E)) (f : E → ℕ) (s : ℕ) :=
  {C ∈ P | ∀ e ∈ C, s ≤ f e}

/-- The first strand to finish is the only one that can lie wholly
before the new boundary. All other discarded strands cross it. -/
theorem first (p : Pieces P) (inj : Set.InjOn f (⋃₀ P))
    (small : ∀ i, (straddling P {e | f e < i}).ncard ≤ t+1)
    (s : ℕ) (ne : (remaining P f s).Nonempty) :
    ∃ j > s, (∃ C ∈ P, C ⊆ region f s j) ∧
      (remaining P f s).ncard ≤ (remaining P f j).ncard + (t+2) := by
  have endpoint (C : Set E) : ∃ x : E, C ∈ P → x ∈ C ∧ ∀ y ∈ C, f y ≤ f x := by
    by_cases c : C ∈ P
    · obtain ⟨x,xc,maximal⟩ := Set.exists_max_image C f C.toFinite (p.nonempty C c)
      exact ⟨x,fun _ ↦ ⟨xc,maximal⟩⟩
    obtain ⟨D,d⟩ := ne
    obtain ⟨x,_⟩ := p.nonempty D d.1
    exact ⟨x,fun mem ↦ (c mem).elim⟩
  choose last ok using endpoint
  obtain ⟨C,⟨c,lo⟩,least⟩ := Set.exists_min_image (remaining P f s)
    (fun D ↦ f (last D)) (Set.toFinite _) ne
  obtain ⟨lc,high⟩ := ok C c
  let j := f (last C) + 1
  refine ⟨j,Nat.lt_succ_of_le (lo _ lc),⟨C,c,fun e he ↦
    ⟨lo e he,Nat.lt_succ_of_le (high _ he)⟩⟩,?_⟩
  have cover : remaining P f s ⊆ remaining P f j ∪ insert C (straddling P {e | f e < j}) := by
    intro D d
    by_cases keep : ∀ e ∈ D, j ≤ f e
    · exact .inl ⟨d.1,keep⟩
    push Not at keep
    obtain ⟨e,ed,early⟩ := keep
    by_cases eq : D = C
    · exact .inr (.inl eq)
    have ld := (ok D d.1).1
    have diff : f (last C) ≠ f (last D) := by
      intro same
      have same' := inj (Set.subset_sUnion_of_mem c lc) (Set.subset_sUnion_of_mem d.1 ld) same
      exact Set.disjoint_left.mp (p.apart D d.1 C c eq) ld (same' ▸ lc)
    have late : j ≤ f (last D) := lt_of_le_of_ne (least D d) diff
    exact .inr (.inr ⟨d.1,⟨e,ed,early⟩,last D,ld,not_lt.mpr late⟩)
  refine (Set.ncard_le_ncard cover).trans ((Set.ncard_union_le _ _).trans
    (Nat.add_le_add_left ((Set.ncard_insert_le _ _).trans ?_) _))
  exact Nat.add_le_add_right (small j) _

theorem choose_slots (p : Pieces P) (inj : Set.InjOn f (⋃₀ P))
    (small : ∀ i, (straddling P {e | f e < i}).ncard ≤ t+1)
    (l s : ℕ) (many : l * (t+2) ≤ (remaining P f s).ncard) :
    ∃ g : ℕ → ℕ, g 0 = s ∧ Slots P f g l := by
  induction l generalizing s with
  | zero =>
    exact ⟨fun i ↦ s+i,rfl,fun _ _ lt ↦ Nat.add_lt_add_left lt _,fun _ lt ↦ by omega⟩
  | succ l ih =>
    rw [Nat.succ_mul] at many
    obtain ⟨j,gt,block,count⟩ := first p inj small s
      ((Set.ncard_pos (Set.toFinite _)).mp (by omega))
    obtain ⟨g,base,mono,rest⟩ := ih j (by omega)
    let next : ℕ → ℕ
      | 0 => s
      | i+1 => g i
    refine ⟨next,rfl,?_,?_⟩
    · intro a b lt
      cases b with
      | zero => omega
      | succ b =>
        cases a with
        | zero => exact (gt.trans_le (base.ge.trans (mono.monotone (Nat.zero_le b))))
        | succ a => exact mono (Nat.lt_of_succ_lt_succ lt)
    intro i hi
    cases i with
    | zero =>
      change ∃ C ∈ P, C ⊆ region f s (g 0)
      rwa [base]
    | succ i => exact rest i (Nat.lt_of_succ_lt_succ hi)

end Intervals

theorem broadSlots : BroadSlots := by
  intro t l
  refine ⟨l*(t+2),?_⟩
  intro E _ P f p inj small many
  have sub : P ⊆ Intervals.remaining P f 0 := fun _ c ↦ ⟨c,fun _ _ ↦ Nat.zero_le _⟩
  obtain ⟨g,_,slots⟩ := Intervals.choose_slots p inj small l 0
    (many.trans (Set.ncard_le_ncard sub))
  exact ⟨g,slots⟩

end

section

namespace Palettes

variable {E : Type} {P : Set (Set E)} {k l : ℕ}

theorem group {f : E → ℕ} {g : ℕ → ℕ} (s : Slots P f g (l*k)) (pos : 0 < k) :
    Slots P f (fun i ↦ g (i*k)) l := by
  have inc : StrictMono (fun i : ℕ ↦ i*k) := fun _ _ h ↦ Nat.mul_lt_mul_of_pos_right h pos
  refine ⟨s.1.comp inc,?_⟩
  intro i hi
  obtain ⟨C,c,sub⟩ := s.2 _ (inc hi)
  refine ⟨C,c,fun e he ↦ ⟨(sub he).1,?_⟩⟩
  exact (sub he).2.trans_le (s.1.monotone (inc (Nat.lt_succ_self i)))

theorem block {f : E → ℕ} {g : ℕ → ℕ} (s : Slots P f g (l*k)) {i : ℕ} (hi : i < l) :
    Slots P f (fun j ↦ g (i*k+j)) k := by
  refine ⟨fun _ _ h ↦ s.1 (Nat.add_lt_add_left h _),?_⟩
  intro j hj
  have last := Nat.mul_le_mul_right k hi
  rw [Nat.succ_mul] at last
  exact s.2 (i*k+j) ((Nat.add_lt_add_left hj _).trans_le last)

omit [Field 𝕜] in
theorem choose (t l c : ℕ) (pos : 0 < l) :
    ∃ k : ℕ, 0 < k ∧ ∀ {E : Type} (P : Set (Set E)) (R : Set E)
      (f : E → ℕ) (z : E → RowType 𝕜 t) (g : ℕ → ℕ),
      Slots P f g k → (palette R f z (g 0) (g k)).ncard ≤ c →
      ∃ g' Z, Slots P f g' l ∧ ∀ i < l, palette R f z (g' i) (g' (i+1)) = Z := by
  induction c with
  | zero =>
    refine ⟨l,pos,?_⟩
    intro E P R f z g s few
    refine ⟨g,∅,s,?_⟩
    intro i hi
    apply Set.eq_empty_of_subset_empty
    rintro _ ⟨e,⟨mem,lo,up⟩,rfl⟩
    exact (not_lt.mpr few) ((Set.ncard_pos (Set.toFinite _)).mpr
      ⟨z e,e,⟨mem,(s.1.monotone (Nat.zero_le i)).trans lo,
        up.trans_le (s.1.monotone hi)⟩,rfl⟩)
  | succ c ih =>
    obtain ⟨k,hk,prev⟩ := ih
    refine ⟨l*k,Nat.mul_pos pos hk,?_⟩
    intro E P R f z g s few
    let Z := palette R f z (g 0) (g (l*k))
    by_cases all : ∀ i < l, palette R f z (g (i*k)) (g ((i+1)*k)) = Z
    · exact ⟨_,Z,group s hk,all⟩
    obtain ⟨i,hi,miss⟩ := not_forall₂.mp all
    have strict : palette R f z (g (i*k)) (g ((i+1)*k)) ⊂ Z := by
      refine Set.ssubset_iff_subset_ne.mpr ⟨?_,miss⟩
      rintro _ ⟨e,⟨mem,lo,up⟩,rfl⟩
      exact ⟨e,⟨mem,(s.1.monotone (Nat.zero_le _)).trans lo,
        up.trans_le (s.1.monotone (Nat.mul_le_mul_right k hi))⟩,rfl⟩
    apply prev P R f z _ (block s hi)
    rw [Nat.add_zero,← Nat.succ_mul]
    exact Nat.le_of_lt_succ ((Set.ncard_lt_ncard strict).trans_le few)

end Palettes

omit [Field 𝕜] in
theorem samePalette : SamePalette 𝕜 := by
  intro t l
  rcases l.eq_zero_or_pos with rfl | pos
  · exact ⟨0,fun _ _ _ _ g s ↦ ⟨g,∅,s,fun _ hi ↦ (Nat.not_lt_zero _ hi).elim⟩⟩
  obtain ⟨k,_,pick⟩ := Palettes.choose (𝕜 := 𝕜) t l (Fintype.card 𝕜 ^ t) pos
  refine ⟨k,fun P R f z g s ↦ pick P R f z g s ?_⟩
  exact (Set.ncard_le_ncard (Set.subset_univ _)).trans (by simp [RowType])

end

section

variable {E : Type} {P Q : Set (Set E)} {R W : Set E} {f g : E → ℕ}
    {t l : ℕ} {z : E → RowType 𝕜 t} {Z : Set (RowType 𝕜 t)} {σ : Set E → ℕ}

omit [Field 𝕜] in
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

omit [Field 𝕜] in
theorem AtSlots.gap (h : AtSlots C f u) (mono : StrictMono u)
    (colors : ∀ i < 2*l+1, palette R f z (u i) (u (i+1)) = Z)
    (i : Fin l) {a : RowType 𝕜 t} (ha : a ∈ Z) :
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

end

section

namespace Selection


variable {E : Type} {P : Set (Set E)} {R : Set E} {u : ℕ → ℕ}
    {t l : ℕ} {z : E → RowType 𝕜 t} {Z : Set (RowType 𝕜 t)}

omit [Field 𝕜] in
theorem run_palette (f : E → ℕ) (mono : StrictMono u) (hl : 1 ≤ l)
    (colors : ∀ i < 2*l+1, palette R f z (u i) (u (i+1)) = Z) :
    z '' run R u l f = Z := by
  apply Set.Subset.antisymm
  · rintro a ⟨r,⟨rr,lo,hi⟩,rfl⟩
    have first : u 0 ≤ f r := (mono.monotone (by decide : 0 ≤ 1)).trans lo
    have someCut : ∃ i, f r < u i := ⟨_,hi⟩
    let j := Nat.find someCut
    have up : f r < u j := Nat.find_spec someCut
    have last : j ≤ 2*l+1 := Nat.find_min' someCut hi
    have pos : j ≠ 0 := fun eq ↦ first.not_gt (eq ▸ up)
    have low : u (j-1) ≤ f r := le_of_not_gt (Nat.find_min someCut (show j-1 < j by omega))
    rw [← colors (j-1) (by omega)]
    exact ⟨r,⟨rr,low,by rwa [Nat.sub_add_cancel (by omega : 1 ≤ j)]⟩,rfl⟩
  intro a mem
  rw [← colors 1 (by omega)] at mem
  obtain ⟨r,⟨rr,lo,hi⟩,eq⟩ := mem
  exact ⟨r,⟨rr,lo,hi.trans_le (mono.monotone (by omega))⟩,eq⟩

omit [Field 𝕜] in
theorem build_window (f : E → ℕ) (hl : 1 ≤ l) (parts : Pieces P)
    (slots : Slots P f u (2*l+1))
    (colors : ∀ i < 2*l+1, palette R f z (u i) (u (i+1)) = Z) :
    ∃ Q W σ, Q.ncard = l ∧ Window P Q R W f z Z σ := by
  have mono := slots.1
  choose C part take using fun i : Fin l ↦ slots.2 (2*i.val+2) (by omega)
  have ok : AtSlots C f u := take
  have inj := ok.inj mono (fun i ↦ parts.nonempty _ (part i))
  let _ : Nonempty (Fin l) := ⟨⟨0,hl⟩⟩
  let σ := fun D ↦ (invFun C D).val
  have val (i : Fin l) : σ (C i) = i.val := congrArg Fin.val (leftInverse_invFun inj i)
  refine ⟨Set.range C,run R u l f,σ,by rw [Set.ncard_range_of_injective inj]; simp,
    Set.range_subset_iff.mpr part,Set.inter_subset_left,run_palette f mono hl colors,?_,?_,?_,?_,?_⟩
  · obtain ⟨D,d,prior⟩ := slots.2 0 (by omega)
    exact ⟨D,d,fun _ hr _ he ↦ (prior he).2.trans_le hr.2.1⟩
  · intro r rr out
    by_cases h : f r < u 1
    · exact Or.inl fun _ he ↦ h.trans_le (ok.bound mono he).1
    have late : u (2*l+1) ≤ f r := le_of_not_gt fun small ↦
      out ⟨rr,le_of_not_gt h,small⟩
    exact Or.inr fun _ he ↦ (ok.bound mono he).2.trans_le late
  · rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ eq
    rw [val,val] at eq
    exact congrArg C (Fin.ext eq)
  · rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ lt _ he _ hj
    rw [val,val] at lt
    exact ok.ordered mono (show i < j from lt) he hj
  rintro _ ⟨i,rfl⟩ a ha
  obtain ⟨r,rw',eq,good⟩ := ok.gap mono colors i ha
  refine ⟨r,rw',eq,?_⟩
  rintro _ ⟨j,rfl⟩ x hx
  rw [val,val]
  exact good j x hx

end Selection

end

section

theorem chooseWindow : ChooseWindow 𝕜 := by
  intro t l hl
  obtain ⟨m,uniform⟩ := samePalette (𝕜 := 𝕜) t (2*l+1)
  obtain ⟨k,spaced⟩ := broadSlots t m
  refine ⟨k,?_⟩
  intro E _ U X Y P f z h many
  have onP : ⋃₀ P ⊆ (X ∪ Y)ᶜ := fun _ hx ↦ Set.disjoint_left.mp h.off.symm hx
  obtain ⟨g,slots⟩ := spaced P f h.bundle.toPieces (h.inj.mono onP) h.slots many
  obtain ⟨u,Z,consec,colors⟩ := uniform P (ordinary X Y P) f z g slots
  obtain ⟨Q,W,σ,size,win⟩ := Selection.build_window f hl h.bundle.toPieces consec colors
  exact ⟨Q,W,Z,σ,size,win⟩

end

end GroupOptimization.GeneralDeltaIP.Astra.Regular.FiniteGrid
