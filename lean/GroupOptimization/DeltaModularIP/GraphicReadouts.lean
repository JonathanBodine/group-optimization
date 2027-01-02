import Challenges.DeltaModularIP.Shared.ReadoutBounds
import Challenges.DeltaModularIP.Shared.ReadoutSections
import GroupOptimization.DeltaModularIP.Defs
import GroupOptimization.DeltaModularIP.Shared.PairRepair.RepairProduct

/-!
# Appendix B.4. Graphic readouts

A position is either a physical element of E or an output in O. Pins preserve the
ambient coordinates. Where a projection is used as a summand on the original labels,
we extend by zero. All weights count nonzero coordinates over the binary field.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Function Module
open scoped Classical

variable {I E O R D : Type}

open GraphicReadouts
open Shared

private theorem GraphicReadouts.Reduced.grouped {n r : ℕ} [Fintype O] {S Γ : Relation E O}
    {g : O → Fin r} {C : BinarySpace (Fin r)} (h : Reduced S Γ n g C) :
    Relations.Grouped S Γ n r g C ∧ Relations.active Γ = Set.univ := by
  have onto : Surjective g := by
    intro i
    obtain ⟨o, _, ho⟩ := h.parceled.cover i
    exact ⟨o, ho⟩
  have all := Relations.Regroup.all_active Γ C onto h.parceled.full
    (fun z hz ↦ (h.parceled.image z).mpr ⟨Set.subset_univ _, hz⟩)
  refine ⟨⟨h.parceled.sectioned, Fintype.card_fin r, ?_, h.parceled.rank, h.parceled.full,
    h.parceled.minimumWeight, h.parceled.injective, ?_⟩, all⟩
  · rw [all]
    exact h.parceled.cover
  · rw [all]
    exact h.parceled.image

/-! ## Elementary properties -/

/-- Property (F1), elementary decomposition. Elementary vectors of a section of X are elementary
in X. Every vector in X is a sum of elementary vectors with pairwise disjoint supports. A relation
is pair-generating if each of its elementary vectors has output weight at most two. -/
theorem elementaryDecomposition :
    (∀ {I : Type} [Fintype I] (X : BinarySpace I),
      (∀ Y x, Elementary (pin X Y) x → Elementary X x) ∧
      ∀ x ∈ X, ∃ A : Finset (I → ZMod 2), (∀ y ∈ A, Elementary X y) ∧
        (A : Set (I → ZMod 2)).PairwiseDisjoint support ∧ ∑ y ∈ A, y = x) ∧
    (∀ {E O : Type} [Fintype E] [Fintype O] (S : Relation E O),
      (∀ w, Elementary S w → weight (outputs E O w) ≤ 2) → PairGenerating S) := by
  constructor
  · intro I _ X
    refine ⟨fun _ _ h ↦ Relations.Generation.unpin h, ?_⟩
    intro x hx
    induction x using WellFounded.induction (measure (@weight I)).wf with
    | h x ih =>
      by_cases zero : x = 0
      · exact ⟨∅, by simp, by simp, by simp [zero]⟩
      let D := {y | y ∈ X ∧ y ≠ 0 ∧ support y ⊆ support x}
      obtain ⟨y, ⟨hy, ny, sub⟩, small⟩ :=
        Set.exists_min_image D weight D.toFinite ⟨x, hx, zero, Set.Subset.rfl⟩
      have el : Elementary X y := by
        refine ⟨hy, ny, fun z hz nz le ↦ ?_⟩
        exact (Set.eq_of_subset_of_ncard_le le (small z ⟨hz,nz,le.trans sub⟩)).ge
      have off (i) (hi : i ∈ support y) : (x-y) i = 0 :=
        sub_eq_zero.mpr ((Relations.nz_one (sub hi)).trans (Relations.nz_one hi).symm)
      have less : support (x-y) ⊂ support x := by
        constructor
        · intro i hi z
          have yz : y i = 0 := by_contra fun h ↦ sub h z
          exact hi (sub_eq_zero.mpr (z.trans yz.symm))
        intro rev
        obtain ⟨i,hi⟩ := Function.ne_iff.mp ny
        exact rev (sub hi) (off i hi)
      obtain ⟨A, elem, apart, sum⟩ :=
        ih (x-y) (Set.ncard_lt_ncard less) (X.sub_mem hx hy)
      have hit (z) (hz : z ∈ A) : support z ⊆ support (x-y) := by
        intro i hi
        rw [mem_support, ← sum, Finset.sum_apply, Finset.sum_eq_single_of_mem z hz]
        · exact hi
        intro v hv ne
        exact by_contra fun hn ↦ Set.disjoint_left.mp (apart hz hv ne.symm) hi hn
      have dis (z) (hz : z ∈ A) : Disjoint (support y) (support z) :=
        Set.disjoint_left.mpr fun i hi h ↦ hit z hz h (off i hi)
      have no : y ∉ A := by
        intro h
        obtain ⟨i,hi⟩ := Function.ne_iff.mp ny
        exact Set.disjoint_left.mp (dis y h) hi hi
      refine ⟨insert y A, ?_, ?_, by rw [Finset.sum_insert no, sum, add_sub_cancel]⟩
      · simpa only [Finset.forall_mem_insert] using And.intro el elem
      rw [Finset.coe_insert]
      rintro a (rfl | ha) b (rfl | hb) ne
      · exact (ne rfl).elim
      · exact dis b hb
      · exact (dis a ha).symm
      exact apart ha hb ne
  · intro E O _ _ S h
    exact (Relations.pairCriterion S).mpr h

/-- Property (F2), the line of an elementary vector. The vectors of X supported
in supp y are exactly zero and y. -/
theorem elementaryLine [Fintype I] (X : BinarySpace I) (y : I → ZMod 2) (hy : Elementary X y) :
    ∀ x ∈ X, support x ⊆ support y → x = 0 ∨ x = y := by
  intro x hx hsub
  exact or_iff_not_imp_left.mpr fun hn ↦
    Relations.bits_equal (Set.Subset.antisymm hsub (hy.2.2 x hx hn hsub))

/-- Property (F3), unit preimages. Every unit preimage is elementary. Conversely
each elementary y is a unit preimage at any prescribed b in its support for a
suitable coordinate basis. -/
theorem unitPreimages [Fintype I] (X : BinarySpace I) :
    (∀ B, CoordinateBasis X B → ∀ b ∈ B, ∀ x, UnitPreimage X B b x → Elementary X x) ∧
    ∀ y, Elementary X y → ∀ b ∈ support y, ∃ B, CoordinateBasis X B ∧ b ∈ B ∧
      UnitPreimage X B b y := by
  simp only [CoordinateBasis, ← IsCoordinateBasis.pointwise_iff]
  refine ⟨fun B hb b h x hx ↦ PairRepair.unitElementary X B hb b h x hx.1 hx.2, ?_⟩
  intro y hy b hb
  have sees : PairRepair.sees X (insert b (support y)ᶜ) := by
    intro x hx hz
    have sub : support x ⊆ support y :=
      fun j hj ↦ by_contra fun h ↦ hj (hz j (.inr h))
    exact (elementaryLine X y hy x hx sub).resolve_right
      (fun e ↦ hb (e ▸ hz b (Set.mem_insert _ _)))
  obtain ⟨B, sub, base, _⟩ := PairRepair.chartOn X _ sees
  have away (j) (hj : j ∈ B) (ne : j ≠ b) : y j = 0 :=
    not_ne_iff.mp ((sub hj).resolve_left ne)
  have mem : b ∈ B := by
    by_contra out
    exact hy.2.1 (base.1 y hy.1 fun j hj ↦ away j hj (fun eq ↦ out (eq ▸ hj)))
  refine ⟨B, base, mem, hy.1, fun j hj ↦ ?_⟩
  split
  · subst j
    exact Relations.nz_one hb
  · exact away j hj ‹_›

/-- Property (F4). If b' ∉ B and `x_b(b') = 1`, the basis B − b + b' has unit preimages `x_b` at b'
and `x_c + x_c(b') • x_b` at each retained c. Such exchanges connect any two coordinate bases. -/
theorem exchangingBasisPositions [Fintype I] (X : BinarySpace I) :
    (∀ B, CoordinateBasis X B → ∀ b ∈ B, ∀ x, UnitPreimage X B b x →
      ∀ b' ∉ B, x b' = 1 →
        let B' := insert b' (B \ {b})
        CoordinateBasis X B' ∧ UnitPreimage X B' b' x ∧
        ∀ c ∈ B \ {b}, ∀ y, UnitPreimage X B c y → UnitPreimage X B' c (y + y b' • x)) ∧
    ∀ B B'', CoordinateBasis X B → CoordinateBasis X B'' →
      Relation.ReflTransGen (BasisExchange X) B B'' := by
  simp only [CoordinateBasis, ← IsCoordinateBasis.pointwise_iff]
  constructor
  · intro B hB b hb x hx j hj one
    have off (i) (hi : i ∈ B \ {b}) : x i = 0 := (hx.2 i hi.1).trans (ite_eq_right hi.2)
    refine ⟨(PairRepair.swapFrame X B hB b hb x hx j hj (one.trans_ne one_ne_zero)).1,
      ⟨hx.1, ?_⟩, ?_⟩
    · rintro i (rfl | hi)
      · simpa using one
      exact (off i hi).trans (ite_eq_right (show i ≠ j from fun eq ↦ hj (eq ▸ hi.1))).symm
    intro c hc y hy
    refine ⟨X.add_mem hy.1 (X.smul_mem _ hx.1), ?_⟩
    rintro i (rfl | hi)
    · have ne : i ≠ c := fun e ↦ hj (e.symm ▸ hc.1)
      simp [one, ne, CharTwo.add_self_eq_zero]
    simp [off i hi, hy.2 i hi.1]
  intro B D hB hD
  induction B using WellFounded.induction (measure (fun A : Set I ↦ (A \ D).ncard)).wf with
  | h B ih =>
    by_cases sub : B ⊆ D
    · have card (A) (h : IsCoordinateBasis.Pointwise X A) : A.ncard = finrank (ZMod 2) X :=
        ((PairRepair.rankRules X A).2.1.mp h.2).symm.trans ((PairRepair.rankRules X A).1.mp h.1)
      rw [Set.eq_of_subset_of_ncard_le sub ((card D hD).trans (card B hB).symm).le]
    obtain ⟨b, hb, out⟩ := Set.not_subset.mp sub
    obtain ⟨x, hx⟩ := (PairRepair.onUnits X B).mp hB.2 b hb
    obtain ⟨j, hj, nz⟩ : ∃ j ∈ D, x j ≠ 0 := by
      by_contra! miss
      have hit := hx.2 b hb
      simp [hD.1 x hx.1 miss] at hit
    have fresh : j ∉ B := fun h ↦ nz ((hx.2 j h).trans (ite_eq_right (show j ≠ b from fun e ↦ out (e ▸ hj))))
    let A := insert j (B \ {b})
    have less : A \ D ⊂ B \ D := by
      constructor
      · rintro i ⟨rfl | h, hi⟩
        · exact (hi hj).elim
        exact ⟨h.1, hi⟩
      intro rev
      exact (rev ⟨hb, out⟩).1.elim (fun e ↦ out (e.symm ▸ hj)) (fun h ↦ h.2 rfl)
    exact Relation.ReflTransGen.head
      ⟨(IsCoordinateBasis.pointwise_iff _ _).mp hB, b, hb, j, fresh, x, hx, Relations.nz_one nz, rfl⟩
      (ih A (Set.ncard_lt_ncard less) (PairRepair.swapFrame X B hB b hb x hx j fresh nz).1)

/-- Property (F5), extending a coordinate basis. Extend B₀ by positions in I₁,
preserving every unit preimage at a position of B₀. -/
theorem extendingCoordinateBasis [Fintype I] (X : BinarySpace I) (I₁ B₀ : Set I)
    (hB : CoordinateBasis (pin X I₁) B₀) :
    ∃ B, B₀ ⊆ B ∧ B ⊆ B₀ ∪ I₁ ∧ CoordinateBasis X B ∧
      ∀ b ∈ B₀, ∀ x, UnitPreimage (pin X I₁) B₀ b x → UnitPreimage X B b x := by
  simp only [CoordinateBasis, ← IsCoordinateBasis.pointwise_iff] at hB ⊢
  have free : PairRepair.onto X B₀ := by
    intro y
    obtain ⟨x, hx, eq⟩ := hB.2 y
    exact ⟨x, hx.1, eq⟩
  have sees : PairRepair.sees X (B₀ ∪ I₁) := by
    intro x hx hz
    exact hB.1 x (PairRepair.mem_cut.mpr ⟨hx, fun i hi ↦ hz i (.inr hi)⟩)
      (fun i hi ↦ hz i (.inl hi))
  obtain ⟨D, sub, dis, base⟩ := PairRepair.thinList X B₀ I₁ free sees
  refine ⟨B₀ ∪ D, Set.subset_union_left, Set.union_subset_union_right _ sub, base, ?_⟩
  intro b hb x hx
  refine ⟨hx.1.1, ?_⟩
  rintro j (hj | hj)
  · exact hx.2 j hj
  have ne : j ≠ b := fun eq ↦ Set.disjoint_left.mp dis (eq.symm ▸ hb) hj
  exact ((PairRepair.mem_cut.mp hx.1).2 j (sub hj)).trans (ite_eq_right ne).symm

/-! ## Minimum cuts, parceled sections and enlargement -/

section Exposure

variable {V B L L₁ L₂ : Type} [AddCommGroup V] [Module (ZMod 2) V]

private theorem minimumCutExposure_aux_mono (f : B → Dual (ZMod 2) V)
    (τ : L → Dual (ZMod 2) V) {A C : Set B} (h : A ⊆ C) :
    formSpan f A τ ≤ formSpan f C τ :=
  Submodule.span_mono (Set.union_subset_union_left _ (Set.image_mono h))

variable [FiniteDimensional (ZMod 2) V]

private theorem minimumCutExposure_aux_submod (f : B → Dual (ZMod 2) V)
    (τ : L → Dual (ZMod 2) V) (A C : Set B) :
    finrank (ZMod 2) (formSpan f (A ∪ C) τ) + finrank (ZMod 2) (formSpan f (A ∩ C) τ) ≤
    finrank (ZMod 2) (formSpan f A τ) + finrank (ZMod 2) (formSpan f C τ) := by
  rw [← Submodule.finrank_sup_add_finrank_inf_eq (formSpan f A τ) (formSpan f C τ)]
  apply Nat.add_le_add
  · apply Submodule.finrank_mono
    unfold formSpan
    rw [Set.image_union, Set.union_assoc, Submodule.span_union]
    exact sup_le_sup (Submodule.span_mono Set.subset_union_left) le_rfl
  exact Submodule.finrank_mono (le_inf (minimumCutExposure_aux_mono f τ Set.inter_subset_left)
    (minimumCutExposure_aux_mono f τ Set.inter_subset_right))

private theorem minimumCutExposure_aux_grow (f : B → Dual (ZMod 2) V)
    (τ : L → Dual (ZMod 2) V) (top : formSpan f Set.univ τ = ⊤) (H : Set B)
    (stop : ∀ e, finrank (ZMod 2) (formSpan f (insert e H) τ) ≤
      finrank (ZMod 2) (formSpan f H τ)) : formSpan f H τ = ⊤ := by
  apply top_unique
  rw [← top]
  apply Submodule.span_le.mpr
  rintro _ (⟨e,_,rfl⟩|h)
  · have eq := Submodule.eq_of_le_of_finrank_le
      (minimumCutExposure_aux_mono f τ (Set.subset_insert e H)) (stop e)
    rw [eq]
    exact Submodule.subset_span (.inl ⟨e,.inl rfl,rfl⟩)
  exact Submodule.subset_span (.inr h)

variable [Fintype B]

/-- Retain the lower bound for all covers of the remaining positions. Both
uncrossings cover the old set, while a new pin costs at most one position. -/
private theorem minimumCutExposure_aux_select (f : B → Dual (ZMod 2) V)
    (τ₁ : L₁ → Dual (ZMod 2) V) (τ₂ : L₂ → Dual (ZMod 2) V)
    (h₁ : formSpan f Set.univ τ₁ = ⊤) (h₂ : formSpan f Set.univ τ₂ = ⊤)
    (n m : ℕ) (hn : finrank (ZMod 2) V = n)
    (hmin : ∀ D, n + m ≤
      finrank (ZMod 2) (formSpan f D τ₁) + finrank (ZMod 2) (formSpan f Dᶜ τ₂)) :
    ∃ H : Set B, H.ncard + m ≤ n ∧ formSpan f H τ₁ = ⊤ ∧ formSpan f H τ₂ = ⊤ := by
  let r := fun A ↦ finrank (ZMod 2) (formSpan f A τ₁)
  let s := fun A ↦ finrank (ZMod 2) (formSpan f A τ₂)
  have rm : Monotone r := fun _ _ h ↦ Submodule.finrank_mono (minimumCutExposure_aux_mono f τ₁ h)
  have sm : Monotone s := fun _ _ h ↦ Submodule.finrank_mono (minimumCutExposure_aux_mono f τ₂ h)
  let ok := fun M H : Set B ↦ ∀ A C, H ⊆ A → H ⊆ C → M ⊆ A ∪ C →
    n + m + H.ncard ≤ r A + s C
  have init : ok Set.univ ∅ := by
    intro A C _ _ cover
    have sub : Aᶜ ⊆ C := fun i hi ↦ (cover (Set.mem_univ i)).resolve_left hi
    rw [Set.ncard_empty,add_zero]
    exact (hmin A).trans (Nat.add_le_add_left (sm sub) _)
  have finish (M : Set B) : ∀ H, ok M H → ∃ J : Set B, n+m+J.ncard ≤ r J+s J := by
    induction M, Set.toFinite M using Set.Finite.induction_on with
    | empty => exact fun H h ↦ ⟨H,h H H Set.Subset.rfl Set.Subset.rfl (Set.empty_subset _)⟩
    | @insert e M _ _ ih =>
      intro H h
      suffices ok M H ∨ ok M (insert e H) from this.elim (ih H) (ih _)
      by_contra fail
      unfold ok at fail
      push Not at fail
      obtain ⟨⟨A,C,ha,hc,ac,del⟩,⟨D,F,hd,hf,df,con⟩⟩ := fail
      have left := h (A ∩ D) (C ∪ F)
        (Set.subset_inter ha ((Set.subset_insert _ _).trans hd)) (hc.trans Set.subset_union_left)
        (by
          rintro i (rfl|hi)
          · exact .inr (.inr (hf (.inl rfl)))
          exact (ac hi).elim (fun a ↦ (df hi).elim (fun d ↦ .inl ⟨a,d⟩) (fun f ↦ .inr (.inr f)))
            (fun c ↦ .inr (.inl c)))
      have right := h (A ∪ D) (C ∩ F) (ha.trans Set.subset_union_left)
        (Set.subset_inter hc ((Set.subset_insert _ _).trans hf))
        (by
          rintro i (rfl|hi)
          · exact .inl (.inr (hd (.inl rfl)))
          exact (ac hi).elim (fun a ↦ .inl (.inl a)) (fun c ↦ (df hi).elim
            (fun d ↦ .inl (.inr d)) (fun f ↦ .inr ⟨c,f⟩)))
      have rsub : r (A ∪ D) + r (A ∩ D) ≤ r A + r D := minimumCutExposure_aux_submod f τ₁ A D
      have ssub : s (C ∪ F) + s (C ∩ F) ≤ s C + s F := minimumCutExposure_aux_submod f τ₂ C F
      have := Set.ncard_insert_le e H
      omega
  obtain ⟨H,good,best⟩ := Set.exists_max_image {J : Set B | n+m+J.ncard ≤ r J+s J}
    Set.ncard (Set.toFinite _) (finish _ _ init)
  change n+m+H.ncard ≤ r H+s H at good
  have stop (e) : r (insert e H) ≤ r H ∧ s (insert e H) ≤ s H := by
    by_cases he : e ∈ H
    · simp [Set.insert_eq_of_mem he]
    have := rm (Set.subset_insert e H)
    have := sm (Set.subset_insert e H)
    by_contra! fail
    have card := Set.ncard_insert_of_notMem he
    have bad := best (insert e H) (show n+m+(insert e H).ncard ≤
      r (insert e H)+s (insert e H) by omega)
    omega
  have u := minimumCutExposure_aux_grow f τ₁ h₁ H (fun e ↦ (stop e).1)
  have v := minimumCutExposure_aux_grow f τ₂ h₂ H (fun e ↦ (stop e).2)
  refine ⟨H,?_,u,v⟩
  unfold r s at good
  rw [u,v,finrank_top,Subspace.dual_finrank_eq,hn] at good
  omega

omit [FiniteDimensional (ZMod 2) V] [Fintype B] in
private theorem minimumCutExposure_aux_kernel (f : B → Dual (ZMod 2) V)
    (τ : L → Dual (ZMod 2) V) (D : Set B) :
    (formSpan f D τ).dualCoannihilator =
      LinearMap.ker (evaluate f D) ⊓ LinearMap.ker (LinearMap.pi τ) := by
  ext x
  rw [Submodule.mem_dualCoannihilator]
  constructor
  · intro h
    exact ⟨LinearMap.mem_ker.mpr (funext fun i ↦ h _ (Submodule.subset_span
      (.inl ⟨i.val,i.property,rfl⟩))),LinearMap.mem_ker.mpr (funext fun i ↦
      h _ (Submodule.subset_span (.inr ⟨i,rfl⟩)))⟩
  rintro ⟨a,b⟩
  have le : formSpan f D τ ≤ LinearMap.ker (Dual.eval (ZMod 2) V x) := by
    apply Submodule.span_le.mpr
    rintro _ (⟨i,hi,rfl⟩ | ⟨j,rfl⟩)
    · exact LinearMap.mem_ker.mpr (congrFun (LinearMap.mem_ker.mp a) ⟨i,hi⟩)
    exact LinearMap.mem_ker.mpr (congrFun (LinearMap.mem_ker.mp b) j)
  exact fun _ h ↦ LinearMap.mem_ker.mp (le h)

omit [FiniteDimensional (ZMod 2) V] [Fintype B] in
private theorem minimumCutExposure_aux_zero (f : B → Dual (ZMod 2) V)
    (τ : L → Dual (ZMod 2) V) (D : Set B) (ht : formSpan f D τ = ⊤) (x : V)
    (hz : ∀ i ∈ D, f i x = 0) (hz' : LinearMap.pi τ x = 0) : x = 0 := by
  have mem : x ∈ (formSpan f D τ).dualCoannihilator := by
    rw [minimumCutExposure_aux_kernel]
    exact ⟨LinearMap.mem_ker.mpr (funext fun i ↦ hz i i.property),hz'⟩
  rw [ht, Submodule.dualCoannihilator_top] at mem
  exact mem

private theorem minimumCutExposure_aux_complement (f : B → Dual (ZMod 2) V)
    (τ₁ : L₁ → Dual (ZMod 2) V) (τ₂ : L₂ → Dual (ZMod 2) V)
    (B₁ B₂ : Set B) (hpart : IsCompl B₁ B₂) (n m : ℕ) (hn : finrank (ZMod 2) V = n)
    (hm : finrank (ZMod 2) (formSpan f B₁ τ₁) + finrank (ZMod 2) (formSpan f B₂ τ₂) = n + m)
    (H : Set B) (small : H.ncard + m ≤ n)
    (left : formSpan f H τ₁ = ⊤) (right : formSpan f H τ₂ = ⊤) :
    let T₁ := LinearMap.pi τ₁
    let T₂ := LinearMap.pi τ₂
    let Y₁ := LinearMap.ker (evaluate f B₂) ⊓ LinearMap.ker T₂
    let Y₂ := LinearMap.ker (evaluate f B₁) ⊓ LinearMap.ker T₁
    let J₁ := H ∩ B₁
    let J₂ := H ∩ B₂
    let F₀ := LinearMap.ker (evaluate f (J₁ ∪ J₂))
    Bijective ((evaluate f J₁).domRestrict Y₁) ∧ Bijective ((evaluate f J₂).domRestrict Y₂) ∧
    finrank (ZMod 2) F₀ = m ∧ Injective (T₁.domRestrict F₀) ∧ Injective (T₂.domRestrict F₀) ∧
    Disjoint Y₁ Y₂ ∧ IsCompl (Y₁ ⊔ Y₂) F₀ := by
  intro T₁ T₂ Y₁ Y₂ J₁ J₂ F₀
  have part (i : B) : i ∈ B₁ ∨ i ∈ B₂ :=
    (show i ∈ B₁ ∪ B₂ by rw [show B₁ ∪ B₂ = Set.univ from hpart.sup_eq_top]; trivial)
  have union : J₁ ∪ J₂ = H := by
    unfold J₁ J₂
    rw [← Set.inter_union_distrib_left,show B₁ ∪ B₂ = Set.univ from hpart.sup_eq_top,Set.inter_univ]
  have card : J₁.ncard + J₂.ncard = H.ncard := by
    rw [← Set.ncard_union_eq (hpart.disjoint.mono Set.inter_subset_right Set.inter_subset_right),union]
  have dim₁ := Subspace.finrank_add_finrank_dualCoannihilator_eq (formSpan f B₂ τ₂)
  have dim₂ := Subspace.finrank_add_finrank_dualCoannihilator_eq (formSpan f B₁ τ₁)
  rw [minimumCutExposure_aux_kernel,hn] at dim₁ dim₂
  have dims : finrank (ZMod 2) Y₁ + finrank (ZMod 2) Y₂ + m = n := by
    unfold Y₁ Y₂ T₁ T₂; omega
  have z₁ (x) (hx : x ∈ Y₁) (hz : ∀ i ∈ J₁, f i x = 0) : x = 0 := by
    apply minimumCutExposure_aux_zero f τ₂ H right x _ hx.2
    exact fun i hi ↦ (part i).elim (fun h ↦ hz i ⟨hi,h⟩)
      (fun h ↦ congrFun (LinearMap.mem_ker.mp hx.1) ⟨i,h⟩)
  have z₂ (x) (hx : x ∈ Y₂) (hz : ∀ i ∈ J₂, f i x = 0) : x = 0 := by
    apply minimumCutExposure_aux_zero f τ₁ H left x _ hx.2
    exact fun i hi ↦ (part i).elim (fun h ↦ congrFun (LinearMap.mem_ker.mp hx.1) ⟨i,h⟩)
      (fun h ↦ hz i ⟨hi,h⟩)
  have a : Injective ((evaluate f J₁).domRestrict Y₁) :=
    LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr fun x hx ↦
      Subtype.ext (z₁ x x.property fun i hi ↦ congrFun hx ⟨i,hi⟩))
  have b : Injective ((evaluate f J₂).domRestrict Y₂) :=
    LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr fun x hx ↦
      Subtype.ext (z₂ x x.property fun i hi ↦ congrFun hx ⟨i,hi⟩))
  have ar := LinearMap.finrank_le_finrank_of_injective a
  have br := LinearMap.finrank_le_finrank_of_injective b
  have piDim (A : Set B) : finrank (ZMod 2) (A → ZMod 2) = A.ncard := by
    rw [finrank_pi,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
  rw [piDim] at ar br
  have dis : Disjoint Y₁ Y₂ := Submodule.disjoint_def.mpr fun x hx hy ↦
    z₁ x hx fun i hi ↦ congrFun (LinearMap.mem_ker.mp hy.1) ⟨i,hi.2⟩
  have other : Disjoint (Y₁ ⊔ Y₂) F₀ := by
    apply Submodule.disjoint_def.mpr
    intro z hz zero
    obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp hz
    have vanish (i) (hi : i ∈ J₁ ∪ J₂) : f i (x+y) = 0 :=
      congrFun (LinearMap.mem_ker.mp zero) ⟨i,hi⟩
    have zx := z₁ x hx (by
      intro i hi
      have zy : f i y = 0 := congrFun (LinearMap.mem_ker.mp hy.1) ⟨i,hi.2⟩
      simpa [zy] using vanish i (.inl hi))
    have zy := z₂ y hy (by
      intro i hi
      simpa [zx] using vanish i (.inr hi))
    rw [zx,zy,zero_add]
  have sum := Submodule.finrank_sup_add_finrank_inf_eq Y₁ Y₂
  rw [dis.eq_bot,finrank_bot,add_zero] at sum
  have upper := Submodule.finrank_add_finrank_le_of_disjoint other
  have rank := LinearMap.finrank_range_add_finrank_ker (evaluate f (J₁ ∪ J₂))
  have count := (LinearMap.range (evaluate f (J₁ ∪ J₂))).finrank_le
  rw [piDim] at count
  have cardH := count.trans_eq (congrArg Set.ncard union)
  change _ + finrank (ZMod 2) F₀ = _ at rank
  have dim : finrank (ZMod 2) F₀ = m := by omega
  have van (x : F₀) (i) (hi : i ∈ H) : f i x = 0 :=
    congrFun (LinearMap.mem_ker.mp x.property) ⟨i,union.symm ▸ hi⟩
  exact ⟨⟨a,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [piDim]; omega)).mp a⟩,
    ⟨b,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [piDim]; omega)).mp b⟩,dim,
    LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr fun x hx ↦
      Subtype.ext (minimumCutExposure_aux_zero f τ₁ H left x (van x) hx)),
    LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr fun x hx ↦
      Subtype.ext (minimumCutExposure_aux_zero f τ₂ H right x (van x) hx)),
    dis,(Submodule.isCompl_iff_disjoint _ _ (by omega)).mpr other⟩

variable [Fintype L₁] [Fintype L₂]

omit [FiniteDimensional (ZMod 2) V] in
/-- A nonzero coordinate on the first list must occur on a generator.
The second list separates the kernel, so that generator uses one entry on each side. -/
private theorem minimumCutExposure_aux_unit (τ₁ : L₁ → Dual (ZMod 2) V)
    (τ₂ : L₂ → Dual (ZMod 2) V) (U : Submodule (ZMod 2) V)
    (gen : PairSpanned (U.map (LinearMap.pi (Sum.elim τ₁ τ₂))))
    (inj : Injective ((LinearMap.pi τ₂).domRestrict U)) (a : L₁)
    (hit : ∃ x ∈ U, τ₁ a x ≠ 0) :
    ∃ x ∈ U, LinearMap.pi τ₁ x = Pi.single a 1 ∧ ∃ b, LinearMap.pi τ₂ x = Pi.single b 1 := by
  let T := LinearMap.pi (Sum.elim τ₁ τ₂)
  obtain ⟨x,hx,nz,small⟩ : ∃ x ∈ U, τ₁ a x ≠ 0 ∧ weight (T x) ≤ 2 := by
    by_contra! bad
    have le : U.map T ≤ LinearMap.ker
        (LinearMap.proj (.inl a) : ((L₁ ⊕ L₂) → ZMod 2) →ₗ[ZMod 2] ZMod 2) := by
      refine gen.trans (Submodule.span_le.mpr ?_)
      rintro _ ⟨⟨x,hx,rfl⟩,small⟩
      exact LinearMap.mem_ker.mpr (show τ₁ a x = 0 from by_contra fun n ↦
        (bad x hx n).not_ge small)
    obtain ⟨x,hx,ha⟩ := hit
    exact ha (LinearMap.mem_ker.mp (le ⟨x,hx,rfl⟩))
  obtain ⟨b,nb⟩ : ∃ b, τ₂ b x ≠ 0 := by
    by_contra! zero
    have eq : (⟨x,hx⟩ : U) = 0 :=
      inj ((show (LinearMap.pi τ₂).domRestrict U ⟨x,hx⟩ = 0 from funext zero).trans
        (map_zero _).symm)
    exact nz ((congrArg (τ₁ a) (congrArg Subtype.val eq)).trans (map_zero _))
  have sub : {Sum.inl a,Sum.inr b} ⊆ support (T x) := by
    rintro _ (rfl|rfl)
    · exact nz
    exact nb
  have eq := Set.eq_of_subset_of_ncard_le sub (small.trans
    (Set.ncard_eq_two.mpr ⟨_,_,Sum.inl_ne_inr,rfl⟩).ge)
  refine ⟨x,hx,?_,b,?_⟩
  · funext i
    by_cases e : i = a
    · subst i
      rw [Pi.single_eq_same]
      exact Relations.nz_one nz
    rw [Pi.single_eq_of_ne e]
    exact by_contra fun h ↦ by
      have mem := eq.ge (show Sum.inl i ∈ support (T x) from h)
      simp [e] at mem
  funext j
  by_cases e : j = b
  · subst j
    rw [Pi.single_eq_same]
    exact Relations.nz_one nb
  rw [Pi.single_eq_of_ne e]
  exact by_contra fun h ↦ by
    have mem := eq.ge (show Sum.inr j ∈ support (T x) from h)
    simp [e] at mem

end Exposure

/-- Lemma B.2 (Minimum-cut exposure). For the fixed minimizing partition,
coordinate bases on opposite kernels leave an m-dimensional common complement
on which each list is injective. With pair generation on all kernels, every
such injective kernel has a basis of disjoint physical supports reading distinct
units on each list. The cut rank sum is written as n + m to avoid subtraction. -/
theorem minimumCutExposure {V₀ B L₁ L₂ : Type} [AddCommGroup V₀] [Module (ZMod 2) V₀]
    [FiniteDimensional (ZMod 2) V₀] [Fintype B] [Fintype L₁] [Fintype L₂]
    (f : B → Dual (ZMod 2) V₀) (τ₁ : L₁ → Dual (ZMod 2) V₀) (τ₂ : L₂ → Dual (ZMod 2) V₀)
    (h₁ : formSpan f Set.univ τ₁ = ⊤) (h₂ : formSpan f Set.univ τ₂ = ⊤)
    (B₁ B₂ : Set B) (hpart : IsCompl B₁ B₂) (n m : ℕ) (hn : finrank (ZMod 2) V₀ = n)
    (hm : finrank (ZMod 2) (formSpan f B₁ τ₁) + finrank (ZMod 2) (formSpan f B₂ τ₂) = n + m)
    (hmin : ∀ D, n + m ≤
      finrank (ZMod 2) (formSpan f D τ₁) + finrank (ZMod 2) (formSpan f Dᶜ τ₂)) :
    let T₁ := LinearMap.pi τ₁
    let T₂ := LinearMap.pi τ₂
    let Y₁ := LinearMap.ker (evaluate f B₂) ⊓ LinearMap.ker T₂
    let Y₂ := LinearMap.ker (evaluate f B₁) ⊓ LinearMap.ker T₁
    (∃ J₁ ⊆ B₁, ∃ J₂ ⊆ B₂,
      let F₀ := LinearMap.ker (evaluate f (J₁ ∪ J₂))
      Bijective ((evaluate f J₁).domRestrict Y₁) ∧ Bijective ((evaluate f J₂).domRestrict Y₂) ∧
      finrank (ZMod 2) F₀ = m ∧ Injective (T₁.domRestrict F₀) ∧ Injective (T₂.domRestrict F₀) ∧
      Disjoint Y₁ Y₂ ∧ IsCompl (Y₁ ⊔ Y₂) F₀) ∧
    ((∀ Y, PairSpanned ((LinearMap.ker (evaluate f Y)).map (LinearMap.pi (Sum.elim τ₁ τ₂)))) →
      ∀ J₀, let F' := LinearMap.ker (evaluate f J₀)
      Injective (T₁.domRestrict F') → Injective (T₂.domRestrict F') →
      let d := finrank (ZMod 2) F'
      ∃ (x : Basis (Fin d) (ZMod 2) F') (a : Fin d ↪ L₁) (b : Fin d ↪ L₂),
        (∀ i, T₁ (x i) = Pi.single (a i) 1 ∧ T₂ (x i) = Pi.single (b i) 1) ∧
        Pairwise (fun i j ↦ Disjoint (support (LinearMap.pi f (x i)))
          (support (LinearMap.pi f (x j))))) := by
  intro T₁ T₂ Y₁ Y₂
  constructor
  · obtain ⟨H,small,left,right⟩ :=
      minimumCutExposure_aux_select f τ₁ τ₂ h₁ h₂ n m hn hmin
    exact ⟨H ∩ B₁,Set.inter_subset_right,H ∩ B₂,Set.inter_subset_right,
      minimumCutExposure_aux_complement f τ₁ τ₂ B₁ B₂ hpart n m hn hm H small left right⟩
  intro gen J U inj₁ inj₂ d
  -- Lift the units at the active positions of the first list.
  let A := {a : L₁ | ∃ x ∈ U, τ₁ a x ≠ 0}
  have pick (a : A) : ∃ x : U, T₁ x = Pi.single a.val 1 ∧ ∃ b, T₂ x = Pi.single b 1 := by
    obtain ⟨x,hx,h⟩ := minimumCutExposure_aux_unit τ₁ τ₂ U (gen J) inj₂ a.val a.property
    exact ⟨⟨x,hx⟩,h⟩
  choose x unit b other using pick
  let P := T₁.domRestrict U
  have entry (i j : A) : P (x i) j.val = if j = i then 1 else 0 := by
    change T₁ (x i) j.val = _
    rw [unit,Pi.single_apply,Subtype.val_inj]
    by_cases h : j = i <;> simp [h]
  have ind : LinearIndependent (ZMod 2) x := by
    apply Fintype.linearIndependent_iff.mpr
    intro c eq i
    have h := congrArg P eq
    rw [map_sum,map_zero] at h
    have hi := congrFun h i.val
    simpa [Finset.sum_apply,map_smul,entry] using hi
  have span : ⊤ ≤ Submodule.span (ZMod 2) (Set.range x) := by
    intro z _
    have eq : ∑ i : A, P z i.val • x i = z := by
      apply inj₁
      change P _ = P z
      simp only [map_sum,map_smul]
      funext a
      by_cases ha : a ∈ A
      · let j : A := ⟨a,ha⟩
        change (∑ i : A, P z i.val • P (x i)) j.val = P z j.val
        simp [Finset.sum_apply,entry]
      have off (w : U) : P w a = 0 := by_contra fun h ↦ ha ⟨w,w.property,h⟩
      simp only [Finset.sum_apply,Pi.smul_apply,off,smul_zero,Finset.sum_const_zero]
    exact eq ▸ Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _
      (Submodule.subset_span ⟨i,rfl⟩)
  let basis := Basis.mk ind span
  let e : A ≃ Fin d := Fintype.equivFinOfCardEq (finrank_eq_card_basis basis).symm
  have binj : Injective b := by
    intro i j eq
    apply ind.injective
    apply inj₂
    change T₂ (x i) = T₂ (x j)
    rw [other,other,eq]
  refine ⟨basis.reindex e,⟨fun i ↦ (e.symm i).val,Subtype.val_injective.comp e.symm.injective⟩,
    ⟨b ∘ e.symm,binj.comp e.symm.injective⟩,?_,?_⟩
  · intro i
    rw [Basis.reindex_apply,show basis (e.symm i) = x (e.symm i) from Basis.mk_apply ..]
    exact ⟨unit (e.symm i),other (e.symm i)⟩
  intro i j ne
  rw [Basis.reindex_apply,Basis.reindex_apply,
    show basis (e.symm i) = x (e.symm i) from Basis.mk_apply ..,
    show basis (e.symm j) = x (e.symm j) from Basis.mk_apply ..]
  let a := e.symm i
  let c := e.symm j
  have diff : a ≠ c := fun h ↦ ne (e.symm.injective h)
  change Disjoint (support (LinearMap.pi f (x a))) (support (LinearMap.pi f (x c)))
  apply Set.disjoint_left.mpr
  intro k ha hc
  -- A shared position would leave the sum after pinning, but exclude its unit lift.
  let D := LinearMap.ker (evaluate f (insert k J))
  have sub : D ≤ U := by
    intro z hz
    exact LinearMap.mem_ker.mpr (funext fun l ↦
      congrFun (LinearMap.mem_ker.mp hz) ⟨l.val,.inr l.property⟩)
  have inj : Injective (T₂.domRestrict D) := by
    intro z w h
    have eq : (⟨z.val,sub z.property⟩ : U) = ⟨w.val,sub w.property⟩ := inj₂ h
    exact Subtype.ext (congrArg (fun v : U ↦ v.val) eq)
  have mem : (x a).val + (x c).val ∈ D := by
    apply LinearMap.mem_ker.mpr
    funext l
    change f l.val ((x a).val + (x c).val) = 0
    rw [map_add]
    rcases l with ⟨l,rfl|h⟩
    · exact (show f l (x a) + f l (x c) = 0 by
        rw [Relations.nz_one (show f l (x a) ≠ 0 from ha),
          Relations.nz_one (show f l (x c) ≠ 0 from hc),CharTwo.add_self_eq_zero])
    have zero (z : U) : f l z = 0 := congrFun (LinearMap.mem_ker.mp z.property) ⟨l,h⟩
    exact (congrArg₂ (· + ·) (zero (x a)) (zero (x c))).trans (zero_add _)
  have hit : τ₁ a.val ((x a).val + (x c).val) ≠ 0 := by
    rw [map_add]
    change P (x a) a.val + P (x c) a.val ≠ 0
    simp [entry,diff]
  obtain ⟨z,hz,first,_⟩ := minimumCutExposure_aux_unit τ₁ τ₂ D (gen (insert k J)) inj
    a.val ⟨_,mem,hit⟩
  have eq : x a = ⟨z,sub hz⟩ := inj₁ ((unit a).trans first.symm)
  exact ha ((congrArg (f k) (congrArg Subtype.val eq)).trans
    (congrFun (LinearMap.mem_ker.mp hz) ⟨k,.inl rfl⟩))

private theorem parceledSections_aux_piece {U : BinarySpace I} {Ps : Set (Set I)}
    (split : Splitting U Ps) {P : Set I} (hp : P ∈ Ps) {x} (hx : x ∈ U) :
    P.indicator x ∈ pin U Pᶜ := by
  let π := Relations.Splitting.restrict P
  have le : U ≤ (pin U Pᶜ).comap π := by
    refine split.2.2.2.le.trans (iSup_le fun Q ↦ iSup_le fun hq ↦ ?_)
    intro z hz
    change P.indicator z ∈ pin U Pᶜ
    by_cases e : P = Q
    · subst Q
      have sub : support z ⊆ P :=
        fun i hi ↦ by_contra fun miss ↦ hi ((PairRepair.mem_cut.mp hz).2 i miss)
      rwa [Relations.Splitting.keep sub]
    have zero : P.indicator z = 0 := by
      funext i
      by_cases hi : i ∈ P
      · rw [Set.indicator_of_mem hi]
        exact (PairRepair.mem_cut.mp hz).2 i
          (Set.disjoint_left.mp (show Disjoint P Q from split.2.1 hp hq e) hi)
      exact Set.indicator_of_notMem hi _
    rw [zero]
    exact Submodule.zero_mem _
  exact le hx

private theorem parceledSections_aux_finest [Fintype I] (U : BinarySpace I) :
    ∃ Ps, FinestSplitting U Ps ∧ ∀ P ∈ Ps, ∀ i ∈ P, P = Relations.region U {i} := by
  let part (i : I) := Relations.region U {i}
  let Ps := part '' spaceSupport U
  have self (i) (hi : i ∈ spaceSupport U) : i ∈ part i := by
    obtain ⟨x,hx,hit⟩ := hi
    exact Relations.Splitting.covered hx ⟨hit,rfl⟩
  have path {i j : I} : j ∈ part i ↔ ∃ x, Elementary U x ∧ i ∈ support x ∧ j ∈ support x := by
    constructor
    · intro h
      obtain ⟨x,hx⟩ := Set.mem_iUnion.mp h
      obtain ⟨⟨he,_,hi,rfl⟩,hj⟩ := Set.mem_iUnion.mp hx
      exact ⟨x,he,hi,hj⟩
    rintro ⟨x,he,hi,hj⟩
    exact Relations.Splitting.inside (x := x) ⟨he,i,hi,rfl⟩ hj
  have incl {i j : I} (hit : j ∈ part i) : part j ⊆ part i := by
    obtain ⟨x,hx,hi,hj⟩ := path.mp hit
    intro k hk
    obtain ⟨y,hy,yj,yk⟩ := path.mp hk
    have le : Submodule.span (ZMod 2) (Relations.carrying U {i}) ≤ Pair.onSet U (part i) :=
      Submodule.span_le.mpr fun _ h ↦ Pair.mem_onSet.mpr ⟨h.1.1,Relations.Splitting.inside h⟩
    exact (Pair.mem_onSet.mp (le (Relations.Splitting.crossing (x := x)
      ⟨hx,i,hi,rfl⟩ hy ⟨j,hj,yj⟩))).2 yk
  have same {i j} (hit : j ∈ part i) : part j = part i := by
    obtain ⟨x,hx,hi,hj⟩ := path.mp hit
    exact Set.Subset.antisymm (incl hit) (incl (path.mpr ⟨x,hx,hj,hi⟩))
  refine ⟨Ps, ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩, ?_⟩
  rotate_left 5
  · rintro _ ⟨j,_,rfl⟩ i hi
    exact (same hi).symm
  · rintro _ ⟨i,hi,rfl⟩
    exact ⟨i,self i hi⟩
  · rintro _ ⟨i,_,rfl⟩ _ ⟨j,_,rfl⟩ ne
    exact Set.disjoint_left.mpr fun k h h' ↦ ne ((same h).symm.trans (same h'))
  · ext k
    constructor
    · rintro ⟨_,⟨i,_,rfl⟩,hk⟩
      obtain ⟨x,hx,_,hit⟩ := path.mp hk
      exact ⟨x,hx.1,hit⟩
    intro h
    exact ⟨_,⟨k,h,rfl⟩,self k h⟩
  · refine le_antisymm ((Relations.span_elementary U).trans (Submodule.span_le.mpr ?_))
      (iSup_le fun _ ↦ iSup_le fun _ ↦ inf_le_left)
    intro x hx
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hx.2.1
    refine Submodule.mem_iSup_of_mem (part i) (Submodule.mem_iSup_of_mem
      (show part i ∈ Ps from ⟨i,⟨x,hx.1,hi⟩,rfl⟩) (PairRepair.mem_cut.mpr ⟨hx.1,?_⟩))
    exact fun k hk ↦ by_contra fun hit ↦ hk (path.mpr ⟨x,hx,hi,hit⟩)
  rintro Q split _ ⟨i,hi,rfl⟩
  obtain ⟨P,hp,ip⟩ := (show i ∈ ⋃₀ Q by rw [split.2.2.1]; exact hi)
  refine ⟨P,hp,fun j hj ↦ ?_⟩
  obtain ⟨x,hx,xi,xj⟩ := path.mp hj
  have mem := parceledSections_aux_piece split hp hx.1
  have nz : P.indicator x ≠ 0 := fun eq ↦ xi
    ((Set.indicator_of_mem ip x).symm.trans (congrFun eq i))
  have sub : support (P.indicator x) ⊆ support x := fun k hk h ↦
    hk (by by_cases a : k ∈ P <;> simp [a,h])
  exact by_contra fun out ↦ hx.2.2 _ mem.1 nz sub xj (Set.indicator_of_notMem out _)

private theorem parceledSections_aux_factor [Fintype O] {r : ℕ}
    {Γ : Relation E O} {g : O → Fin r} {x : E}
    (pure : Relations.Pure Γ g x) :
    ∃ χ : Dual (ZMod 2) (Fin r → ZMod 2),
      ∀ w ∈ Γ, w (.inl x) = χ (ψ g (outputs E O w)) := by
  let T := (Relations.codeMap E g).domRestrict Γ
  obtain ⟨l,hl⟩ := T.rangeRestrict.exists_rightInverse_of_surjective T.range_rangeRestrict
  obtain ⟨χ,hχ⟩ := (((LinearMap.proj (.inl x)).comp Γ.subtype).comp l).exists_extend
  refine ⟨χ,fun w hw ↦ ?_⟩
  let y := T.rangeRestrict ⟨w,hw⟩
  have eq : T (l y) = Relations.codeMap E g w :=
    congrArg Subtype.val (LinearMap.congr_fun hl y)
  have van := pure _ (Γ.sub_mem hw (l y).property) (by
    rw [map_sub]; exact sub_eq_zero.mpr eq.symm)
  exact (sub_eq_zero.mp van).trans (LinearMap.congr_fun hχ y).symm

private theorem parceledSections_aux_parity [Fintype O] {D F : Set O}
    (sub : F ⊆ D) (z : O → ZMod 2) :
    parity F z = Relations.parity (Subtype.val ⁻¹' F : Set D) (z ∘ Subtype.val) := by
  symm
  apply Finset.sum_bij (fun i _ ↦ i.val)
  · intro i h; simpa using h
  · exact fun _ _ _ _ h ↦ Subtype.ext h
  · exact fun i h ↦ ⟨⟨i,sub (Set.mem_toFinset.mp h)⟩,
      by simpa using h, rfl⟩
  exact fun _ _ ↦ rfl

private theorem parceledSections_aux_active [Fintype O] {S Γ : Relation E O} {n r : ℕ}
    {D : Set O} {g : O → Fin r} {C : BinarySpace (Fin r)}
    (h : Parceled S Γ n D g C) : Relations.active Γ = D := by
  have onto : Surjective (g ∘ (Subtype.val : D → O)) := by
    intro i
    obtain ⟨o,ho,eq⟩ := h.cover i
    exact ⟨⟨o,ho⟩,eq⟩
  have all := Relations.Regroup.all_active (Relations.Prune.prune Γ D) C onto h.full (by
    intro z hz
    rw [← Relations.Prune.collapse_pad] at hz
    have sub : support (Relations.Prune.pad D z) ⊆ D := by
      rw [Relations.Prune.pad_support]
      rintro _ ⟨i,_,rfl⟩
      exact i.property
    obtain ⟨x,hx,eq⟩ := (h.image _).mpr ⟨sub,hz⟩
    exact ⟨_,⟨x,hx,rfl⟩,funext fun i ↦ (congrFun eq i.val).trans
      (Relations.Prune.pad_mem z i)⟩)
  rw [Relations.Prune.reach] at all
  refine Set.Subset.antisymm ?_ (fun i hi ↦ ?_)
  · rintro i ⟨x,hx,hit⟩
    exact ((h.image _).mp ⟨x,hx,rfl⟩).1 hit
  exact (show (⟨i,hi⟩ : D) ∈ Subtype.val ⁻¹' Relations.active Γ by rw [all]; trivial)

private theorem parceledSections_aux_split [Fintype E] [Fintype O] (S : Relation E O)
    (J : Set (E ⊕ O)) (U : Relation E O) (hu : U = projectOn S Jᶜ)
    (lift : ∀ x, Elementary U x → weight (outputs E O x) = 0 ∨
      weight (outputs E O x) = 2 ∧ x ∈ S) :
    ∃ Ps, FinestSplitting U Ps ∧
      let parts := outputParts Ps
      let S₀ := pin S (⋃₀ parts)
      (∀ P ∈ parts, pin U Pᶜ ≤ S) ∧
      S = S₀ ⊔ (⨆ P ∈ parts, pin U Pᶜ) ∧ active S₀ ⊆ Sum.inr ⁻¹' J := by
  subst U
  let U := projectOn S Jᶜ
  obtain ⟨Ps,finest,region⟩ := parceledSections_aux_finest U
  refine ⟨Ps,finest,?_⟩
  intro parts S₀
  let H := ⋃₀ parts
  let V := ⨆ P ∈ parts, pin U Pᶜ
  have sub (P) (hp : P ∈ Ps) : P ⊆ Jᶜ := by
    intro i hi
    have hit : i ∈ spaceSupport U := finest.1.2.2.1 ▸ (show i ∈ ⋃₀ Ps from ⟨P,hp,hi⟩)
    obtain ⟨x,hx,nz⟩ := hit
    obtain ⟨y,_,rfl⟩ := Wing.mem_keep_iff.mp hx
    exact by_contra fun h ↦ nz (Set.indicator_of_notMem h _)
  have le (P) (hp : P ∈ parts) : pin U Pᶜ ≤ S := by
    obtain ⟨o,ho⟩ := hp.2
    have inc : Submodule.span (ZMod 2) (Relations.carrying U {Sum.inr o}) ≤ S := by
      apply Submodule.span_le.mpr
      rintro x ⟨el,_,hit,rfl⟩
      have pos : 0 < weight (outputs E O x) :=
        (Set.ncard_pos (Set.toFinite _)).mpr ⟨o,hit⟩
      exact ((lift x el).resolve_left pos.ne').2
    intro x hx
    have supp : support x ⊆ Relations.region U {Sum.inr o} := by
      rw [← region P hp.1 _ ho]
      exact fun i hi ↦ by_contra fun h ↦ hi ((PairRepair.mem_cut.mp hx).2 i h)
    have mem : (Relations.region U {Sum.inr o}).indicator x ∈ S :=
      inc (Relations.Splitting.project U _ hx.1)
    rwa [Relations.Splitting.keep supp] at mem
  have vs : V ≤ S := iSup_le fun P ↦ iSup_le (le P)
  refine ⟨le,le_antisymm ?_ (sup_le inf_le_left vs),?_⟩
  · have mapped : U ≤ V.comap (Relations.Splitting.restrict H) := by
      refine finest.1.2.2.2.le.trans (iSup_le fun P ↦ iSup_le fun hp ↦ ?_)
      intro x hx
      change H.indicator x ∈ V
      have supp : support x ⊆ P :=
        fun i hi ↦ by_contra fun h ↦ hi ((PairRepair.mem_cut.mp hx).2 i h)
      by_cases hit : P ∈ parts
      · rw [Relations.Splitting.keep (supp.trans (Set.subset_sUnion_of_mem hit))]
        exact Submodule.mem_iSup_of_mem P (Submodule.mem_iSup_of_mem hit hx)
      have zero : H.indicator x = 0 := by
        funext i
        by_cases hi : i ∈ H
        · rw [Set.indicator_of_mem hi]
          obtain ⟨Q,hq,iq⟩ := hi
          have ne : P ≠ Q := fun e ↦ hit (e.symm ▸ hq)
          exact by_contra fun h ↦ Set.disjoint_left.mp
            (show Disjoint P Q from finest.1.2.1 hp hq.1 ne) (supp h) iq
        exact Set.indicator_of_notMem hi _
      rw [zero]
      exact V.zero_mem
    intro x hx
    let v := H.indicator (Jᶜ.indicator x)
    have hv : v ∈ V := mapped (Wing.mem_keep_iff.mpr ⟨x,hx,rfl⟩)
    refine Submodule.mem_sup.mpr ⟨x-v,PairRepair.mem_cut.mpr ⟨S.sub_mem hx (vs hv),?_⟩,
      v,hv,sub_add_cancel ..⟩
    intro i hi
    obtain ⟨P,hp,ip⟩ := hi
    exact sub_eq_zero.mpr ((Set.indicator_of_mem (sub P hp.1 ip) x).symm.trans
      (Set.indicator_of_mem (show i ∈ H from ⟨P,hp,ip⟩) _).symm)
  rintro o ⟨x,hx,nz⟩
  by_contra out
  have live : Sum.inr o ∈ spaceSupport U :=
    ⟨_,Wing.mem_keep_iff.mpr ⟨x,hx.1,rfl⟩, fun e ↦ nz
      ((Set.indicator_of_mem (show Sum.inr o ∈ Jᶜ from out) x).symm.trans e)⟩
  rw [← finest.1.2.2.1] at live
  obtain ⟨P,hp,ho⟩ := live
  exact nz ((PairRepair.mem_cut.mp hx).2 _ ⟨P,⟨hp,o,ho⟩,ho⟩)

/-- Lemma B.3 (Parceled sections). For a largest O₀, the active outputs are O₀,
physical readings are parity forms or nested or disjoint subsets within a parcel,
and elementary vectors off J have zero or two outputs. Two-output vectors lift by
zeros. The output parts of the finest splitting split off from S. In the last
equality all summands have disjoint supports, so the sum is direct. -/
theorem parceledSections [Fintype E] [Fintype O] (S Γ : Relation E O)
    (n r : ℕ) (O₀ : Set O) (g : O → Fin r) (C : BinarySpace (Fin r))
    (heven : EvenRelation S) (hmax : CleanMaximum S n r) (hn : 0 < n)
    (hΓ : Parceled S Γ n O₀ g C)
    (hlargest : ∀ Γ' O₀' (g' : O → Fin r) C', Parceled S Γ' n O₀' g' C' → O₀'.ncard ≤ O₀.ncard) :
    let J := spaceSupport Γ
    let Sbar := projectOn S Jᶜ
    let Oᵢ := fun i ↦ O₀ ∩ parcel g i
    O₀ = Sum.inr ⁻¹' J ∧
    ((∀ x : E, (∃ χ : Dual (ZMod 2) (Fin r → ZMod 2),
        ∀ w ∈ Γ, w (.inl x) = χ (ψ g (outputs E O w))) ∨
      ∃ i, ∃ F : Set O, F.Nonempty ∧ F ⊂ Oᵢ i ∧ Reads Γ x F) ∧
      ∀ x x' i (F F' : Set O), F.Nonempty → F ⊂ Oᵢ i → Reads Γ x F →
        F'.Nonempty → F' ⊂ Oᵢ i → Reads Γ x' F' → F ⊆ F' ∨ F' ⊆ F ∨ Disjoint F F') ∧
    (∀ u, Elementary Sbar u →
      weight (outputs E O u) = 0 ∨ (weight (outputs E O u) = 2 ∧ u ∈ S)) ∧
    ∃ Ps, FinestSplitting Sbar Ps ∧
      let parts := outputParts Ps
      let S₀ := pin S (⋃₀ parts)
      (∀ P ∈ parts, pin Sbar Pᶜ ≤ S) ∧
      S = S₀ ⊔ (⨆ P ∈ parts, pin Sbar Pᶜ) ∧ active S₀ ⊆ O₀ := by
  intro J U P
  have act := parceledSections_aux_active hΓ
  have grp : Relations.Grouped S Γ n r g C := by
    refine ⟨hΓ.sectioned,Fintype.card_fin r,?_,hΓ.rank,hΓ.full,hΓ.minimumWeight,
      hΓ.injective,?_⟩
    · rw [act]; exact hΓ.cover
    rw [act]; exact hΓ.image
  have image : O₀ = Sum.inr ⁻¹' J := act.symm
  refine ⟨image,?_,?_⟩
  · let L := Relations.Prune.prune Γ O₀
    let f := g ∘ (Subtype.val : O₀ → O)
    have gr : Relations.Grouped L L n r f C :=
      Relations.Prune.grouped act.subset act (grp.between le_rfl grp.le)
    have mx := Relations.Prune.maximum act.subset
      (Relations.Maximum.between hmax grp le_rfl grp.sectioned)
    have ev := Relations.Prune.even act.subset (fun x hx ↦ heven x (grp.le hx))
    have all := Relations.Prune.full act
    have inside (i) (F : Set O) (sub : F ⊂ P i) : F ⊆ O₀ := sub.1.trans Set.inter_subset_left
    constructor
    · intro d
      rcases Relations.readLaws L L n r f C d ev mx gr all with pure | ⟨i,F,proper,rd⟩
      · left
        apply parceledSections_aux_factor
        intro w hw hz
        apply pure _ ⟨w,hw,rfl⟩
        change Relations.collapse f (Relations.marks E O₀ (Relations.Prune.cut E O₀ w)) = 0
        unfold f
        rw [← Relations.Prune.collapse_pad, Relations.Prune.recover act.subset hw]
        exact hz
      right
      let G := Subtype.val '' F
      have pre : (Subtype.val : O₀ → O) ⁻¹' G = F :=
        Set.preimage_image_eq _ Subtype.val_injective
      have strict : G ⊂ P i := by
        constructor
        · rintro _ ⟨a,ha,rfl⟩
          exact ⟨a.property,proper.2.1 ha⟩
        intro rev
        apply proper.2.2
        rw [← pre]
        exact fun a ha ↦ rev ⟨a.property,ha⟩
      refine ⟨i,G,proper.1.image _,strict,fun w hw ↦ ?_⟩
      rw [parceledSections_aux_parity (inside i G strict),pre]
      exact rd _ ⟨w,hw,rfl⟩
    have literal (x i F) (ne : Set.Nonempty F) (sub : F ⊂ P i) (rd : Reads Γ x F) :
        Relations.Literal L f x i (Subtype.val ⁻¹' F) := by
      obtain ⟨a,ha⟩ := ne
      refine ⟨⟨⟨⟨a,inside i F sub ha⟩,ha⟩,fun j hj ↦ (sub.1 hj).2,?_⟩,?_⟩
      · exact fun rev ↦ sub.2 (fun b hb ↦ @rev ⟨b,hb.1⟩ hb.2)
      rintro _ ⟨w,hw,rfl⟩
      exact (rd w hw).trans (parceledSections_aux_parity (inside i F sub) _)
    intro x y i F G nf sf rf ng sg rg
    rcases Relations.nested L L n r f C x y i _ _ ev mx gr all
        (literal x i F nf sf rf) (literal y i G ng sg rg) with sub | sub | dis
    · exact .inl fun a ha ↦ @sub ⟨a,inside i F sf ha⟩ ha
    · exact .inr (.inl fun a ha ↦ @sub ⟨a,inside i G sg ha⟩ ha)
    exact .inr (.inr (Set.disjoint_left.mpr fun a ha hb ↦
      Set.disjoint_left.mp dis (show (⟨a,inside i F sf ha⟩ : O₀) ∈ Subtype.val ⁻¹' F from ha) hb))
  have lift (x) (el : Elementary U x) : weight (outputs E O x) = 0 ∨
      weight (outputs E O x) = 2 ∧ x ∈ S := by
    by_cases zero : weight (outputs E O x) = 0
    · exact .inl zero
    right
    obtain ⟨b,hit⟩ := (Set.ncard_pos (Set.toFinite _)).mp (Nat.pos_of_ne_zero zero)
    obtain ⟨y,hy,rfl⟩ := Wing.mem_keep_iff.mp el.1
    have new : b ∉ Relations.active Γ := fun h ↦ hit (Set.indicator_of_notMem
      (show Sum.inr b ∉ Jᶜ from fun e ↦ e h) _)
    have step := Relations.exterior_step grp.sectioned hy el
    obtain ⟨u,hu,wt⟩ := Relations.shortLift S Γ n r g C y heven hmax grp step
    have ext := step.shift grp.le hu
    have hnz : Relations.marks E O (y+u) b ≠ 0 := by
      have z : u (.inr b) = 0 := by_contra fun h ↦ new ⟨u,hu,h⟩
      change y (.inr b) + u (.inr b) ≠ 0
      rw [z,add_zero]
      exact fun h ↦ hit ((Set.indicator_of_mem (show Sum.inr b ∈ Jᶜ from new) y).trans h)
    obtain ⟨a,ne,eq⟩ := Relations.light_pair (z := Relations.marks E O (y+u)) (heven _ ext.1) wt hnz
    have off : a ∉ Relations.active Γ := by
      intro old
      obtain ⟨g',gr,larger⟩ := Relations.append S Γ n r g C _ a b grp ext old new eq
      have le := hlargest _ _ g' C ⟨gr.sectioned,gr.cover,gr.rank,gr.full,gr.weight,gr.inj,gr.range⟩
      rw [larger, Set.ncard_insert_of_notMem new, act] at le
      omega
    have van := Relations.twoNew S Γ n r g C _ a b hmax grp ext off new ne eq
    have back : Jᶜ.indicator y = y+u := by
      funext j
      by_cases h : j ∈ J
      · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr h),van j h]
      have uj : u j = 0 := by_contra fun n ↦ h ⟨u,hu,n⟩
      rw [Set.indicator_of_mem (Set.mem_compl h),Pi.add_apply,uj,add_zero]
    change Relations.wt (Relations.marks E O (Jᶜ.indicator y)) = 2 ∧ Jᶜ.indicator y ∈ S
    rw [back,eq]
    exact ⟨Set.ncard_eq_two.mpr ⟨a,b,ne,Relations.support_pair ne⟩,ext.1⟩
  refine ⟨lift,?_⟩
  rw [image]
  exact parceledSections_aux_split S J U rfl lift

/-- Lemma B.4 (Enlargement). With n and r the successive clean-section maxima,
an even relation has a pair-generating enlargement on the same positions of
excess dimension at most 3r. -/
theorem enlargement [Fintype E] [Fintype O] (S : Relation E O) (n r : ℕ)
    (heven : EvenRelation S) (hmax : CleanMaximum S n r) :
    ∃ Splus, S ≤ Splus ∧ finrank (ZMod 2) Splus ≤ finrank (ZMod 2) S + 3 * r ∧
      PairGenerating Splus := by
  exact Relations.enlarge S n r heven hmax

/-- Claim B.D (Moving a type), under the reduced hypotheses of Lemma B.4.
A type detected by elementary u moves to some parcel j, with the stated coset,
exterior readings, changes of types and restriction on new parity positions.
Here w is any lift of u and X is written on the original positions. -/
theorem movingAType [Fintype E] [Fintype O] (S Γ : Relation E O) (n r : ℕ)
    (g : O → Fin r) (C : BinarySpace (Fin r)) (h : Reduced S Γ n g C)
    (u w : E ⊕ O → ZMod 2) (hu : Elementary (projectOn S (spaceSupport Γ)ᶜ) u)
    (hw : w ∈ S) (hlift : (spaceSupport Γ)ᶜ.indicator w = u)
    (d : E) (i : Fin r) (F : Set O) (hd : HasType Γ g d i F) (hhit : η d F w = 1) :
    let X := (spaceSupport Γ)ᶜ
    let pins := insert (Sum.inl d) (X \ support u)
    let Γ' := pin S pins
    ∃ j, let g' := move g F j
      parityCoset S Γ g u =
        {c | ∃ c₀ ∈ C, c = Pi.single i 1 + Pi.single j 1 + c₀} ∧
      Parceled S Γ' n Set.univ g' C ∧
      (∀ v ∈ Γ', ∀ x ∈ pins, v x = 0) ∧
      (∀ v ∈ Γ', ∀ x ∈ X ∩ support u, v x = parity F (outputs E O v)) ∧
      (∀ x k G, HasType Γ g x k G → G ≠ parcel g i \ F →
        TypeOrZero Γ' g' x (if η x G w = 0 then G else symmDiff G F)) ∧
      ∀ x ∈ parityPositions Γ' g', x ∈ parityPositions Γ g ∨ HasType Γ g x i (parcel g i \ F) := by
  intro X pins Γ'
  obtain ⟨grp, all⟩ := h.grouped
  let π := Relations.Splitting.restrict X
  have lift : π w = u := hlift
  have more : Relations.OneMore S Γ w :=
    Relations.exterior_step grp.sectioned hw (by subst u; exact hu)
  have van {v} (hv : v ∈ Γ) : π v = 0 := (Relations.in_section grp.sectioned (grp.le hv)).mp hv
  have shape {v} (hv : v ∈ Relations.bump Γ w) :
      v ∈ S ∧ (π v = 0 ∨ π v = u) := by
    refine ⟨more.2.2.le hv, ?_⟩
    rcases Relations.mem_bump.mp hv with old | ⟨z,hz,rfl⟩
    · exact .inl (van old)
    exact .inr (by rw [map_add,van hz,add_zero,lift])
  have eq : Γ' = Relations.pivot Γ w d := by
    ext v
    constructor
    · intro hv
      obtain ⟨mem,zero⟩ := PairRepair.mem_cut.mp hv
      refine PairRepair.mem_cut.mpr ⟨more.2.2.of_support mem ?_, ?_⟩
      · intro p hp
        by_cases old : p ∈ spaceSupport Γ
        · obtain ⟨z,hz,nz⟩ := old
          exact ⟨z,Relations.mem_bump.mpr (.inl hz),nz⟩
        have hit : p ∈ support u := by_contra fun out ↦ hp (zero _ (.inr ⟨old,out⟩))
        exact ⟨w,Relations.bump_mem _ _,fun z ↦ hit
          ((congrFun hlift p).symm.trans ((Set.indicator_of_mem old w).trans z))⟩
      rintro _ rfl
      exact zero _ (.inl rfl)
    intro hv
    obtain ⟨mem,zero⟩ := PairRepair.mem_cut.mp hv
    obtain ⟨ins,hπ⟩ := shape mem
    refine PairRepair.mem_cut.mpr ⟨ins, ?_⟩
    rintro p (rfl | ⟨hp,no⟩)
    · exact zero _ rfl
    have e : π v p = v p := Set.indicator_of_mem hp _
    exact e.symm.trans (hπ.elim (fun h ↦ congrFun h p)
      (fun h ↦ (congrFun h p).trans (not_ne_iff.mp no)))
  obtain ⟨v,hv,new,a,ha,b,hb,pair⟩ :=
    Relations.partner S Γ n r g C w d i F h.even h.maximum grp all more hd hhit
  obtain ⟨next,full⟩ := Relations.regroup S Γ n r g C w d i F grp all more hd hhit
    v hv new a ha b hb pair
  have code : Relations.codeMap E g v = Relations.pair i (g b) := by
    change Relations.collapse g (Relations.marks E O v) = _
    rw [pair, Relations.collapse_pair, show g a = i from hd.1.2.1 ha]
  have vin := (shape hv.1).1
  have vu := (shape hv.1).2.resolve_left (fun e ↦ new ((Relations.in_section grp.sectioned vin).mpr e))
  have ep : Relations.pair i (g b) = Pi.single i 1 + Pi.single (g b) 1 := by
    ext k
    by_cases ki : k = i <;> by_cases kb : k = g b <;> simp [Relations.pair,Pi.single_apply,ki,kb]
  refine ⟨g b, ?_, ?_⟩
  · ext c
    simp only [Set.mem_ofPred_eq, ← ep]
    constructor
    · rintro ⟨z,hz,hzu,rfl⟩
      have old : z - v ∈ Γ := (Relations.in_section grp.sectioned (S.sub_mem hz vin)).mpr
        (show π (z - v) = 0 by rw [map_sub,vu,show π z = u from hzu,sub_self])
      refine ⟨_,grp.code old,?_⟩
      change Relations.codeMap E g z = Relations.pair i (g b) + Relations.codeMap E g (z-v)
      rw [map_sub,code,add_sub_cancel]
    rintro ⟨c,hc,rfl⟩
    choose f act inv using grp.cover
    have rep : Relations.Reps Γ g f := ⟨act,inv⟩
    obtain ⟨z,hz,hc'⟩ : c ∈ (Relations.restricted Γ (Set.range f)).map (Relations.codeMap E g) := by
      rw [Relations.Representatives.onto grp rep]; exact hc
    have hz := (Relations.mem_restricted.mp hz).1
    refine ⟨v+z,S.add_mem vin (grp.le hz),show π (v+z) = u by rw [map_add,vu,van hz,add_zero],?_⟩
    change Relations.codeMap E g (v+z) = Relations.pair i (g b) + c
    rw [map_add,code]
    exact congrArg _ hc'
  have upd (x G) (ht : Relations.Typed Γ g x G) (ne : G ≠ parcel g i \ F) :=
    Relations.update S Γ n r g C w d i F h.even h.maximum grp all more hd hhit
      (g b) next full x G ht ne
  refine ⟨?_, fun z hz ↦ (PairRepair.mem_cut.mp hz).2, ?_, ?_, ?_⟩
  · rw [eq,← full]
    exact ⟨next.sectioned,next.cover,next.rank,next.full,next.weight,next.inj,next.range⟩
  · rw [eq]
    intro z hz p hp
    have hit : w p = 1 := Relations.nz_one
      (show w p ≠ 0 from fun hz ↦ hp.2 ((congrFun lift p).symm.trans
        ((Set.indicator_of_mem hp.1 w).trans hz)))
    have zero (t) (ht : t ∈ Γ) : t p = 0 := by_contra fun hn ↦ hp.1 ⟨t,ht,hn⟩
    have e : Relations.residual d F z = parity F (outputs E O z) := by
      rw [Relations.residual_apply,(PairRepair.mem_cut.mp hz).2 _ rfl,zero_add]
      rfl
    rw [← e]
    rcases Relations.mem_bump.mp hz.1 with old | ⟨t,ht,rfl⟩
    · rw [zero z old, Relations.reads_iff.mp hd.2 z old]
    rw [Pi.add_apply,zero t ht,hit,map_add,Relations.reads_iff.mp hd.2 t ht,add_zero,add_zero]
    exact hhit.symm
  · rw [eq]
    exact fun x k G hx ne ↦ upd x G ⟨hx.2,.inr ⟨k,hx.1⟩⟩ ne
  rw [eq]
  intro x hx
  have force (G) (ht : Relations.Typed Γ g x G) : G = parcel g i \ F :=
    by_contra fun ne ↦ Relations.Typed.not_pure next full (upd x G ht ne) hx
  rcases Relations.readLaws S Γ n r g C x h.even h.maximum grp all with pure | ⟨k,G,hg⟩
  · left
    refine ⟨pure,fun old ↦ ?_⟩
    obtain ⟨a,ha,out⟩ := Set.not_subset.mp hd.1.2.2
    exact (Set.nonempty_iff_ne_empty.mp (show (parcel g i \ F).Nonempty from ⟨a,ha,out⟩))
      (force ∅ (Relations.Stabilizing.blank old)).symm
  right
  have e := force G ⟨hg.2,.inr ⟨k,hg.1⟩⟩
  obtain ⟨a,ha'⟩ := hg.1.1
  have ki : k = i := (show g a = k from hg.1.2.1 ha').symm.trans
    (show a ∈ parcel g i \ F from e ▸ ha').1
  subst k G
  exact hg

/-- Claim B.E (No three detected types), under the reduced hypotheses of Lemma B.4.
An elementary exterior vector cannot detect complementary types and a type in
another parcel. The vector w is a lift used to evaluate all three η's. -/
theorem noThreeDetectedTypes [Fintype E] [Fintype O] (S Γ : Relation E O) (n r : ℕ)
    (g : O → Fin r) (C : BinarySpace (Fin r)) (h : Reduced S Γ n g C)
    (u w : E ⊕ O → ZMod 2) (hu : Elementary (projectOn S (spaceSupport Γ)ᶜ) u)
    (hw : w ∈ S) (hlift : (spaceSupport Γ)ᶜ.indicator w = u)
    (d e x : E) (i k : Fin r) (F F' : Set O) (hne : k ≠ i)
    (hd : HasType Γ g d i F) (he : HasType Γ g e i (parcel g i \ F))
    (hx : HasType Γ g x k F') :
    ¬ (η d F w = 1 ∧ η e (parcel g i \ F) w = 1 ∧ η x F' w = 1) := by
  rintro ⟨hd₁, he₁, hx₁⟩
  subst u
  obtain ⟨grp, all⟩ := h.grouped
  have more := Relations.exterior_step grp.sectioned hw hu
  have hz := Relations.noTriple S Γ n r g C w d i F h.even h.maximum grp all more hd hd₁
    e x k F' hne.symm he hx he₁
  exact one_ne_zero (hx₁.symm.trans hz)

/-- Claim B.F (A cheap cut), under the reduced hypotheses of Lemma B.4.
Minimize the number of parity positions Q. A and its complement are the two
shores I₁ ∪ O and I₂ ∪ Q, so their remaining physical positions partition E ∖ Q.
The sum of projection dimensions less dim S is at most 2r. -/
theorem cheapCut [Fintype E] [Fintype O] (S Γ : Relation E O) (n r : ℕ)
    (g : O → Fin r) (C : BinarySpace (Fin r)) (h : Reduced S Γ n g C)
    (hleast : ∀ Γ' (g' : O → Fin r) C', Parceled S Γ' n Set.univ g' C' →
      (parityPositions Γ g).ncard ≤ (parityPositions Γ' g').ncard) :
    ∃ A : Set (E ⊕ O), Set.range Sum.inr ⊆ A ∧ Disjoint A (Sum.inl '' parityPositions Γ g) ∧
      finrank (ZMod 2) (proj S A) + finrank (ZMod 2) (proj S Aᶜ) - finrank (ZMod 2) S ≤ 2 * r := by
  obtain ⟨grp, all⟩ := h.grouped
  apply Relations.pureCut S Γ n r g C h.even h.maximum grp all h.physical
  intro Γ' g' h' all'
  apply hleast Γ' g' C
  rw [← all']
  exact ⟨h'.sectioned, h'.cover, h'.rank, h'.full, h'.weight, h'.inj, h'.range⟩

/-- Equation (B.1). For arbitrary outputs y, the physical readings p in the opening
are u on the exterior and y(Fₓ) + ηₓ(u) at each typed position. The vector u is
extended by zero off the exterior, and w is a lift used to evaluate ηₓ(u). -/
theorem memOpening [Fintype E] [Fintype O] (S Γ : Relation E O) (n r : ℕ)
    (g : O → Fin r) (C : BinarySpace (Fin r)) (h : Reduced S Γ n g C)
    (F : E → Set O) (hF : Readings Γ g F)
    (p : ↥((parityPositions Γ g)ᶜ) → ZMod 2) (y : O → ZMod 2) :
    let X := (spaceSupport Γ)ᶜ
    Sum.elim p y ∈ opening S (parityPositions Γ g) F ↔
      ∃ u ∈ projectOn S X, ∃ w ∈ S, X.indicator w = u ∧
        ∀ x, p x = if x.val ∈ exterior Γ then u (.inl x.val)
          else parity (F x.val) y + η x.val (F x.val) w := by
  intro X
  obtain ⟨grp,all⟩ := h.grouped
  have formula (w : E ⊕ O → ZMod 2) (z : O → ZMod 2) (out : outputs E O w + z = y)
      (x : ↥((parityPositions Γ g)ᶜ)) :
      w (.inl x.val) + parity (F x.val) z =
        if x.val ∈ exterior Γ then X.indicator w (.inl x.val)
        else parity (F x.val) y + η x.val (F x.val) w := by
    split
    · rename_i he
      have empty : F x.val = ∅ := Relations.unique S Γ n r g C x.val _ _ grp all
        (hF x.val x.property) (Relations.Stabilizing.blank he)
      have hx : Sum.inl x.val ∈ X := by
        rintro ⟨v,hv,nz⟩
        exact nz (he v hv)
      rw [Set.indicator_of_mem hx,empty,show parity ∅ z = 0 from Relations.parity_empty z,add_zero]
    rw [← out,map_add,η,add_comm (parity _ (outputs E O w)) (parity _ z),
      add_assoc,add_left_comm (parity _ (outputs E O w)),CharTwo.add_self_eq_zero,
      add_zero,add_comm]
  constructor
  · rintro ⟨v,hv,eq⟩
    obtain ⟨w,hw,_,⟨z,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hv
    have out : outputs E O w + z = y := funext fun o ↦ congrFun eq (.inr o)
    refine ⟨_,Wing.mem_keep_iff.mpr ⟨w,hw,rfl⟩,w,hw,rfl,fun x ↦ ?_⟩
    exact (congrFun eq (.inl x)).symm.trans (formula w z out x)
  rintro ⟨_,_,w,hw,rfl,readings⟩
  let z := y - outputs E O w
  have out : outputs E O w + z = y := add_sub_cancel ..
  refine ⟨_,Submodule.mem_sup.mpr ⟨w,hw,φ F z,⟨z,rfl⟩,rfl⟩,?_⟩
  funext j
  rcases j with x | o
  · exact (formula w z out x).trans (readings x).symm
  exact congrFun out o

/-- Claim B.G (Openings), under the reduced hypotheses of Lemma B.4.
The opening of every parceled section is pair-generating. -/
theorem openings [Fintype E] [Fintype O] (S Γ : Relation E O) (n r : ℕ)
    (g : O → Fin r) (C : BinarySpace (Fin r)) (h : Reduced S Γ n g C)
    (F : E → Set O) (hF : Readings Γ g F) :
    PairGenerating (opening S (parityPositions Γ g) F) := by
  obtain ⟨grp, all⟩ := h.grouped
  obtain ⟨P, readings, gen, _⟩ := Relations.opening S Γ n r g C h.even h.maximum grp all
  let Q := parityPositions Γ g
  have same (x : ↥(Qᶜ)) : F x = P x :=
    Relations.unique S Γ n r g C x _ _ grp all (hF _ x.property) (readings _ x.property)
  intro Y
  let D := Subtype.val '' Y
  have off : Disjoint D Q := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨x, _, rfl⟩
    exact x.property
  have eq : attainable (opening S Q F) Y = Relations.attainable (Relations.opened S P) D := by
    ext z
    constructor
    · rintro ⟨v, hv, rfl⟩
      obtain ⟨⟨_, hu, rfl⟩, hz⟩ := Relations.mem_pinned.mp hv
      obtain ⟨w, hw, _, ⟨y, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hu
      refine ⟨w + Relations.pattern P y, Relations.mem_pinned.mpr
        ⟨Submodule.mem_sup.mpr ⟨w, hw, _, ⟨y, rfl⟩, rfl⟩, ?_⟩, rfl⟩
      rintro _ ⟨x, hx, rfl⟩
      change w (.inl x.val) + parity (P x) y = 0
      rw [← same]
      exact hz x hx
    rintro ⟨v, hv, rfl⟩
    obtain ⟨hu, hz⟩ := Relations.mem_pinned.mp hv
    obtain ⟨w, hw, _, ⟨y, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hu
    refine ⟨_, Relations.mem_pinned.mpr
      ⟨⟨w + φ F y, Submodule.mem_sup.mpr ⟨w, hw, _, ⟨y, rfl⟩, rfl⟩, rfl⟩, ?_⟩, rfl⟩
    intro x hx
    change w (.inl x.val) + parity (F x) y = 0
    rw [same]
    exact hz _ ⟨x, hx, rfl⟩
  rw [eq]
  exact gen D off

/-! ## Repairing relations -/

/-- Lemma B.5 (Witness bound). If every attainable space is within k of one
generated in weight at most two, every witness has dimension at most 3k. -/
theorem witnessBound [Fintype E] [Fintype O] (S : Relation E O) (k : ℕ)
    (hpins : PinnedDistances S k) : t S ≤ 3 * k := by
  apply csSup_le'
  rintro _ ⟨X, ⟨hs, B, dis, bases⟩, rfl⟩
  exact PairRepair.boundPinned S k hpins X hs
    ⟨B, dis, fun i ↦ ⟨(bases i).1, ((IsCoordinateBasis.pointwise_iff _ _).mpr (bases i).2).1⟩⟩

/-- Lemma B.6 (Arrays give pinned distances). If k(T,P) ≤ k then the readout
of the display satisfies the pinned distance hypothesis of Lemma B.5. -/
theorem arraysGivePinnedDistances [Fintype E] [Fintype O] (T : BinarySpace E)
    (P : T →ₗ[ZMod 2] (O → ZMod 2)) (k : ℕ) (h : ArrayBound T P k) :
    PinnedDistances (readout T P) k := by
  simp only [ArrayBound, CorrectionBound, CoordinateBasis, ← IsCoordinateBasis.pointwise_iff] at h
  apply PairRepair.tablePinned (readout T P) k _ h
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ eq
  have exy : x = y := Subtype.ext eq
  rw [exy]

private theorem exchangingPins_aux_products [Fintype I] (Y : BinarySpace I) :
    ∃ V : BinarySpace I, Y ≤ V ∧
      finrank (ZMod 2) V ≤ finrank (ZMod 2) Y * (finrank (ZMod 2) Y + 1) / 2 ∧
      ∀ x ∈ Y, ∀ y ∈ Y, x * y ∈ V := by
  let k := finrank (ZMod 2) Y
  let b := Module.finBasis (ZMod 2) Y
  let p : Sym2 (Fin k) → I → ZMod 2 := Sym2.lift
    ⟨fun i j ↦ (b i).val * (b j).val,fun _ _ ↦ mul_comm ..⟩
  let V := Submodule.span (ZMod 2) (Set.range p)
  have mul (x) (hx : x ∈ Y) (y) (hy : y ∈ Y) : x*y ∈ V := by
    have repr (z : Y) : z.val = ∑ i : Fin k, b.repr z i • (b i).val := by
      simpa only [map_sum,map_smul,Submodule.subtype_apply] using
        (congrArg Y.subtype (b.sum_repr z)).symm
    rw [show x = _ from repr ⟨x,hx⟩,show y = _ from repr ⟨y,hy⟩,Finset.sum_mul]
    apply V.sum_mem
    intro i _
    rw [Finset.mul_sum]
    apply V.sum_mem
    intro j _
    rw [smul_mul_assoc,mul_smul_comm]
    exact V.smul_mem _ (V.smul_mem _ (Submodule.subset_span ⟨s(i,j),rfl⟩))
  refine ⟨V,?_,?_,mul⟩
  · intro x hx
    have eq : x*x = x := funext fun i ↦ (by decide : ∀ a : ZMod 2, a*a = a) (x i)
    exact eq ▸ mul x hx x hx
  apply (finrank_range_le_card (R := ZMod 2) p).trans
  rw [Sym2.card,Fintype.card_fin,Nat.choose_two_right,Nat.add_sub_cancel,mul_comm]

private theorem exchangingPins_aux_witness [Fintype E] [Fintype O] {S X : Relation E O}
    (hs : IsSection S X) (three : PairRepair.Three X (PairRepair.output E O)) :
    Witness S X := by
  obtain ⟨B,lists,charts,_⟩ := PairRepair.threeCharts X _ three
  exact ⟨hs,B,lists.1,fun i ↦ ⟨(lists.2 i).1,(IsCoordinateBasis.pointwise_iff _ _).mp (charts i)⟩⟩

private theorem exchangingPins_aux_span [Fintype I] (Y : BinarySpace I) (D : Set I)
    (free : PairRepair.onto Y D) :
    LinearIndependent (ZMod 2) (fun d : D ↦ (LinearMap.proj d.val).comp Y.subtype) ∧
    ∃ v : D → (I → ZMod 2), (∀ d, UnitPreimage Y D d.val (v d)) ∧
      let V := Submodule.span (ZMod 2) (Set.range v)
      Y = pin Y D ⊔ V ∧ Disjoint (pin Y D) V := by
  choose v mem unit using fun d : D ↦ (PairRepair.onUnits Y D).mp free d.val d.property
  constructor
  · apply Fintype.linearIndependent_iff.mpr
    intro c eq d
    have h := LinearMap.congr_fun eq (⟨v d,mem d⟩ : Y)
    rw [LinearMap.sum_apply,Finset.sum_eq_single d] at h
    · simpa [unit d d.val d.property] using h
    · intro i _ ne
      simp [unit d i.val i.property,show i.val ≠ d.val from fun e ↦ ne (Subtype.ext e)]
    simp
  refine ⟨v,fun d ↦ ⟨mem d,unit d⟩,?_⟩
  intro V
  have sub : V ≤ Y := Submodule.span_le.mpr (Set.range_subset_iff.mpr mem)
  have onto : PairRepair.onto V D := (PairRepair.onUnits V D).mpr fun i hi ↦
    ⟨_,Submodule.subset_span ⟨⟨i,hi⟩,rfl⟩,unit ⟨i,hi⟩⟩
  have sum : Y = pin Y D ⊔ V := by
    refine le_antisymm ?_ (sup_le inf_le_left sub)
    intro x hx
    obtain ⟨y,hy,eq⟩ := onto x
    exact Submodule.mem_sup.mpr ⟨x-y,PairRepair.mem_cut.mpr
      ⟨Y.sub_mem hx (sub hy),fun i hi ↦ sub_eq_zero.mpr (eq i hi).symm⟩,y,hy,sub_add_cancel ..⟩
  refine ⟨sum,?_⟩
  have dim := (PairRepair.rankRules Y D).2.2
  rw [(PairRepair.rankRules Y D).2.1.mp free] at dim
  have small : finrank (ZMod 2) V ≤ D.ncard := by
    rw [← Nat.card_coe_set_eq,Nat.card_eq_fintype_card]
    exact finrank_range_le_card v
  have h := Submodule.finrank_sup_add_finrank_inf_eq (pin Y D) V
  rw [← sum] at h
  rw [disjoint_iff,← Submodule.finrank_eq_zero]
  change D.ncard + finrank (ZMod 2) (pin Y D) = finrank (ZMod 2) Y at dim
  omega

/-- Lemma B.7 (Exchanging pins). For a witness minimizing the number of pins in J,
the released pins are independent and give a direct complement. On K each irregular
release reads the majority of its three matches, and all such readings and the
projection of Y lie in one space of dimension at most k(k+1)/2. -/
theorem exchangingPins [Fintype E] [Fintype O] (S : Relation E O) (J K : Set (E ⊕ O))
    (hpart : IsCompl J K) (k : ℕ) (I : Set (E ⊕ O)) (B : Fin 3 → Set (E ⊕ O))
    (hdim : finrank (ZMod 2) (pin S I) = k) (hbases : OutputBases (pin S I) B)
    (hmin : ∀ I', finrank (ZMod 2) (pin S I') = k → Witness S (pin S I') →
      (I ∩ J).ncard ≤ (I' ∩ J).ncard) :
    let Y := pin S I
    let Iⱼ := I ∩ J
    let Yplus := pin S (I \ Iⱼ)
    let restrictK := read (ZMod 2) (Subtype.val : K → E ⊕ O)
    LinearIndependent (ZMod 2) (fun d : Iⱼ ↦ (LinearMap.proj d.val).comp Yplus.subtype) ∧
    (∃ v : Iⱼ → (E ⊕ O → ZMod 2), (∀ d, UnitPreimage Yplus Iⱼ d.val (v d)) ∧
      let V := Submodule.span (ZMod 2) (Set.range v)
      Yplus = Y ⊔ V ∧ Disjoint Y V) ∧
    (∀ d ∈ Iⱼ, ∀ v, UnitPreimage Yplus Iⱼ d v → Irregular Y B v →
      ∀ y : Fin 3 → (E ⊕ O → ZMod 2), (∀ i, y i ∈ Y ∧ ∀ e ∈ B i, y i e = v e) →
        restrictK v = restrictK (y 0 * y 1 + y 1 * y 2 + y 2 * y 0)) ∧
    ∃ W : BinarySpace K, proj Y K ≤ W ∧ finrank (ZMod 2) W ≤ k * (k + 1) / 2 ∧
      ∀ d ∈ Iⱼ, ∀ v, UnitPreimage Yplus Iⱼ d v → Irregular Y B v → restrictK v ∈ W := by
  intro Y D W π
  let H := I \ D
  have union : H ∪ D = I := Set.sdiff_union_of_subset Set.inter_subset_left
  have eq : Block.center W D = Y := by
    change Block.center (Block.center S H) D = Block.center S I
    rw [← PairRepair.cut_union,union]
  have dis : Disjoint D K := hpart.disjoint.mono_left Set.inter_subset_right
  have charts : ∀ i, PairRepair.chart Y (B i) :=
    fun i ↦ (IsCoordinateBasis.pointwise_iff _ _).mpr (hbases.2 i).2
  have lists : PairRepair.lists Y (PairRepair.output E O) B :=
    ⟨hbases.1,fun i ↦ ⟨(hbases.2 i).1,(charts i).1⟩⟩
  have few : PairRepair.FewPins S (PairRepair.output E O) K k H D := by
    constructor
    · refine ⟨?_,dis,?_,?_⟩
      · intro i hi
        have h : i ∈ J ∪ K := hpart.sup_eq_top.symm ▸ (show i ∈ (⊤ : Set _) from trivial)
        exact h.resolve_left fun hj ↦ hi.2 ⟨hi.1,hj⟩
      · change PairRepair.Three (Block.center W D) _
        rw [eq]
        exact ⟨B,lists⟩
      change finrank (ZMod 2) (Block.center W D) = _
      rw [eq]; exact hdim
    intro H' D' valid
    have both : Block.center (Block.center S H') D' = pin S (H' ∪ D') :=
      (PairRepair.cut_union ..).symm
    have wit := exchangingPins_aux_witness (S := S) ⟨H' ∪ D',both⟩ valid.2.2.1
    refine (hmin _ (both ▸ valid.2.2.2) (both ▸ wit)).trans (Set.ncard_le_ncard ?_)
    rintro i ⟨hi | hi,hj⟩
    · exact (Set.disjoint_left.mp hpart.disjoint hj (valid.1 hi)).elim
    exact hi
  obtain ⟨ind,v,units,sum⟩ := exchangingPins_aux_span W D (PairRepair.freePins S _ K k H D few)
  change W = Block.center W D ⊔ _ ∧ Disjoint (Block.center W D) _ at sum
  rw [eq] at sum
  have maj (d) (hd : d ∈ D) (z) (hz : UnitPreimage W D d z) (bad : Irregular Y B z)
      (y : Fin 3 → (E ⊕ O → ZMod 2)) (hy : ∀ i, y i ∈ Y ∧ ∀ e ∈ B i, y i e = z e) :
      π z = π (y 0 * y 1 + y 1 * y 2 + y 2 * y 0) := by
    have exc : PairRepair.Exceptional Y (PairRepair.output E O) B z := by
      rintro ⟨x,hx,same⟩
      exact bad ⟨x,hx,funext fun j ↦ (same j.val j.property).symm⟩
    have votes := PairRepair.votes S _ K k H D few
    have sameY : Block.center (Block.center S H) D = Y := eq
    dsimp only at votes
    rw [sameY] at votes
    funext e
    obtain ⟨i,j,ne,hi,hj⟩ := votes B lists charts d hd z hz exc e.val e.property
    have same (i) (h : PairRepair.agrees Y (insert e.val (B i)) z) : z e.val = y i e.val := by
      obtain ⟨x,hx,agree⟩ := h
      exact (agree _ (.inl rfl)).trans (congrFun ((charts i).1.agree hx (hy i).1
        (fun p hp ↦ (agree p (.inr hp)).symm.trans ((hy i).2 p hp).symm)) _)
    have a := same i hi
    have b := same j hj
    change z e.val = y 0 e.val * y 1 e.val + y 1 e.val * y 2 e.val + y 2 e.val * y 0 e.val
    have bit : ∀ a b c t : ZMod 2, (t = a ∧ t = b ∨ t = b ∧ t = c ∨ t = c ∧ t = a) →
        t = a*b + b*c + c*a := by decide
    apply bit
    fin_cases i <;> fin_cases j
    · exact (ne rfl).elim
    · exact .inl ⟨a,b⟩
    · exact .inr (.inr ⟨b,a⟩)
    · exact .inl ⟨b,a⟩
    · exact (ne rfl).elim
    · exact .inr (.inl ⟨a,b⟩)
    · exact .inr (.inr ⟨a,b⟩)
    · exact .inr (.inl ⟨b,a⟩)
    · exact (ne rfl).elim
  refine ⟨ind,⟨v,units,sum⟩,maj,?_⟩
  obtain ⟨V,le,rank,mul⟩ := exchangingPins_aux_products Y
  change finrank (ZMod 2) Y = k at hdim
  rw [hdim] at rank
  refine ⟨V.map π,Submodule.map_mono le,(Submodule.finrank_map_le _ _).trans rank,?_⟩
  intro d hd z hz bad
  choose y mem matchB using fun i ↦ (charts i).2 z
  exact ⟨_,V.add_mem (V.add_mem (mul _ (mem 0) _ (mem 1)) (mul _ (mem 1) _ (mem 2)))
    (mul _ (mem 2) _ (mem 0)), (maj d hd z hz bad y (fun i ↦ ⟨mem i,matchB i⟩)).symm⟩

private theorem longVectors_aux_limit [Fintype E] [Fintype O] (S : Relation E O) (n : ℕ) :
    t S ≤ n ↔ PairRepair.Limit S (PairRepair.output E O) n := by
  constructor
  · intro h X sec three
    have bound : BddAbove {m | ∃ X, Witness S X ∧ finrank (ZMod 2) X = m} := by
      refine ⟨finrank (ZMod 2) S, ?_⟩
      rintro _ ⟨V,hV,rfl⟩
      exact Submodule.finrank_mono (PairRepair.section_le hV.1)
    exact (le_csSup bound ⟨X,exchangingPins_aux_witness sec three,rfl⟩).trans h
  intro lim
  apply csSup_le'
  rintro _ ⟨X,⟨sec,B,dis,bases⟩,rfl⟩
  exact lim X sec ⟨B,dis,fun i ↦ ⟨(bases i).1,((IsCoordinateBasis.pointwise_iff _ _).mpr (bases i).2).1⟩⟩

private theorem longVectors_aux_pins [Fintype E] [Fintype O] {V : Relation E O}
    {K H D : Set (E ⊕ O)} {k : ℕ} {B : Fin 3 → Set (E ⊕ O)}
    (few : PairRepair.FewPins V (PairRepair.output E O) K k H D)
    (lists : PairRepair.lists (pin (pin V H) D) (PairRepair.output E O) B)
    (charts : ∀ i, PairRepair.chart (pin (pin V H) D) (B i)) :
    let W := pin V H
    let Y := pin W D
    ∃ Z : BinarySpace K, proj Y K ≤ Z ∧ finrank (ZMod 2) Z ≤ k * (k+1) / 2 ∧
      ∀ d ∈ D, ∀ x, PairRepair.release W D d x →
        PairRepair.Exceptional Y (PairRepair.output E O) B x →
        read (ZMod 2) (Subtype.val : K → E ⊕ O) x ∈ Z := by
  intro W Y
  have eq : pin V (H ∪ D) = Y := PairRepair.cut_union ..
  have d : (H ∪ D) ∩ Kᶜ = D := by
    ext i
    have hi : i ∈ H → i ∈ K := fun h ↦ few.valid.1 h
    have no : i ∈ D → i ∉ K := fun h ↦ Set.disjoint_left.mp few.valid.2.1 h
    simp only [Set.mem_inter_iff,Set.mem_union,Set.mem_compl_iff]
    tauto
  have e : (H ∪ D) \ D = H := by
    have off : Disjoint H D := (few.valid.2.1.mono_right few.valid.1).symm
    ext i
    have no : i ∈ H → i ∉ D := fun h ↦ Set.disjoint_left.mp off h
    simp only [Set.mem_sdiff,Set.mem_union]; tauto
  have bases : OutputBases Y B := ⟨lists.1,fun i ↦ ⟨(lists.2 i).1,(IsCoordinateBasis.pointwise_iff _ _).mp (charts i)⟩⟩
  have min (I') (dim : finrank (ZMod 2) (pin V I') = k) (wit : Witness V (pin V I')) :
      ((H ∪ D) ∩ Kᶜ).ncard ≤ (I' ∩ Kᶜ).ncard := by
    rw [d]
    apply few.best (I' ∩ K)
    refine ⟨Set.inter_subset_right, disjoint_compl_left.mono_left Set.inter_subset_right,?_⟩
    rw [← PairRepair.cut_union,Set.inter_union_compl]
    obtain ⟨B',apart,hb⟩ := wit.2
    exact ⟨⟨B',apart,fun i ↦ ⟨(hb i).1,((IsCoordinateBasis.pointwise_iff _ _).mpr (hb i).2).1⟩⟩,dim⟩
  have pins := (exchangingPins V Kᶜ K isCompl_compl.symm k (H ∪ D) B
    (by rw [eq]; exact few.valid.2.2.2) (by rw [eq]; exact bases) min).2.2.2
  rw [d,e,eq] at pins
  obtain ⟨Z,sub,rank,irreg⟩ := pins
  refine ⟨Z,sub,rank,?_⟩
  intro i hi x hx exc
  apply irreg i hi x hx
  rintro ⟨y,hy,he⟩
  exact exc ⟨y,hy,fun j hj ↦ (congrFun he ⟨j,hj⟩).symm⟩

private theorem longVectors_aux_count {A I : Type} [Fintype A] [Fintype I]
    (Z : BinarySpace I) (v : A → I → ZMod 2) (mem : ∀ i, v i ∈ Z)
    (ind : ∀ c : A → ZMod 2, ∑ i, c i • v i = 0 → ∀ j, c j = 0) :
    Fintype.card A ≤ finrank (ZMod 2) Z := by
  have h : LinearIndependent (ZMod 2) v := Fintype.linearIndependent_iff.mpr ind
  rw [← finrank_span_eq_card h]
  exact Submodule.finrank_mono (Submodule.span_le.mpr (Set.range_subset_iff.mpr mem))

section LongWords

open PairRepair
open Shared.Binary

private theorem longVectors_aux_active [Fintype I] (U : BinarySpace I) (M : Set I)
    (m r : ℕ) (rank : finrank (ZMod 2) (project U M) ≤ r)
    (short : ∀ i ∈ Relations.live U ∩ M, ∃ x ∈ U, x i ≠ 0 ∧ size M x ≤ m) :
    (Relations.live U ∩ M).ncard ≤ m*r := by
  let π := read (ZMod 2) (Subtype.val : M → I)
  let L := {z | ∃ x ∈ U, size M x ≤ m ∧ π x = z}
  obtain ⟨A,sub,eq,ind⟩ := exists_linearIndependent (ZMod 2) L
  have card : Fintype.card A ≤ r := by
    rw [← finrank_span_eq_card ind]
    refine le_trans (Submodule.finrank_mono (Submodule.span_le.mpr ?_)) rank
    rintro _ ⟨z,rfl⟩
    obtain ⟨x,hx,_,e⟩ := sub z.property
    exact ⟨x,hx,e⟩
  choose y mem small same using fun z : A ↦ (show ∃ x ∈ U, size M x ≤ m ∧ π x = z.val
    from sub z.property)
  have cover : Relations.live U ∩ M ⊆ ⋃ z : A, support (y z) ∩ M := by
    intro i hi
    obtain ⟨x,hx,nz,s⟩ := short i hi
    by_contra miss
    have van : Submodule.span (ZMod 2) A ≤
        LinearMap.ker (LinearMap.proj (⟨i,hi.2⟩ : M) : (M → ZMod 2) →ₗ[ZMod 2] ZMod 2) := by
      apply Submodule.span_le.mpr
      intro z hz
      change z ⟨i,hi.2⟩ = 0
      refine (congrFun (same ⟨z,hz⟩).symm ⟨i,hi.2⟩).trans ?_
      exact by_contra fun ne ↦ miss (Set.mem_iUnion.mpr ⟨⟨z,hz⟩,ne,hi.2⟩)
    rw [eq] at van
    exact nz (LinearMap.mem_ker.mp (van (Submodule.subset_span ⟨x,hx,s,rfl⟩)))
  refine (Set.ncard_le_ncard cover).trans ((Set.ncard_iUnion_le_of_fintype _).trans ?_)
  exact (Finset.sum_le_sum (fun z _ ↦ small z)).trans (by
    simpa [mul_comm] using Nat.mul_le_mul_left m card)

private theorem longVectors_aux_exceptional [Fintype E] [Fintype O] {V : Relation E O}
    {K H D : Set (E ⊕ O)} {k : ℕ} {B : Fin 3 → Set (E ⊕ O)}
    (few : FewPins V (output E O) K k H D) (det : sees V K)
    (valid : lists (Block.center (Block.center V H) D) (output E O) B)
    (charts : ∀ i, chart (Block.center (Block.center V H) D) (B i)) :
    (excSet (Block.center V H) D (output E O) B).ncard + k ≤ k*(k+1)/2 := by
  let W := Block.center V H
  let Y := Block.center W D
  let F := excSet W D (output E O) B
  obtain ⟨Z,le,rank,rule⟩ := longVectors_aux_pins few valid charts
  let π := read (ZMod 2) (Subtype.val : K → E ⊕ O)
  let R := W ⊓ Z.comap π
  have dims : finrank (ZMod 2) R ≤ k*(k+1)/2 := by
    have s : sees R K := det.restrict (inf_le_left.trans inf_le_left)
    rw [← (rankRules R K).1.mp s]
    apply le_trans _ rank
    apply Submodule.finrank_mono
    rintro _ ⟨x,hx,rfl⟩
    exact hx.2
  have free : onto R F := by
    apply (onUnits R F).mpr
    rintro i ⟨hi,x,hx,bad⟩
    exact ⟨x,⟨hx.1,rule i hi x hx bad⟩,fun j hj ↦ hx.2 j hj.1⟩
  have sub : Y ≤ Block.center R F := by
    intro x hx
    exact mem_cut.mpr ⟨⟨hx.1,le ⟨x,hx,rfl⟩⟩,fun j hj ↦ (mem_cut.mp hx).2 j hj.1⟩
  have dim : finrank (ZMod 2) Y = k := few.valid.2.2.2
  have b := (rankRules R F).2.2
  rw [(rankRules R F).2.1.mp free] at b
  exact (Nat.add_le_add_left (dim.symm.trans_le (Submodule.finrank_mono sub)) F.ncard).trans
    (b.trans_le dims)

private theorem longVectors_aux_rank [Fintype I] {W : BinarySpace I} {D M : Set I}
    {B : Fin 3 → Set I} {k : ℕ} (free : onto W D)
    (dim : finrank (ZMod 2) (Block.center W D) = k)
    (small : (⋃ i, B i).ncard ≤ 3*k)
    (exc : (excSet W D M B).ncard + k ≤ k*(k+1)/2) :
    finrank (ZMod 2) (project W M) ≤ 4*k + k*(k+1)/2 := by
  let Y := Block.center W D
  let A := ⋃ i, B i
  let P := A ∪ excSet W D M B
  let V := Block.center W P
  have count : P.ncard ≤ 3*k + k*(k+1)/2 :=
    (Set.ncard_union_le _ _).trans (Nat.add_le_add small (by omega))
  have sub : project V (M \ A) ≤ project Y (M \ A) := by
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨mem,zero⟩ := mem_cut.mp hx
    obtain ⟨y,hy,agree⟩ := clearPins W D M B free x mem (fun i hi ↦ zero i (.inr hi))
    exact ⟨y,hy,funext fun i ↦ (agree i.val i.property).symm⟩
  have ker : Block.center V (M \ A) ≤ Block.center W M := by
    intro x hx
    obtain ⟨hv,zero⟩ := mem_cut.mp hx
    obtain ⟨mem,pin⟩ := mem_cut.mp hv
    refine mem_cut.mpr ⟨mem,fun i hi ↦ ?_⟩
    by_cases hit : i ∈ A
    · exact pin i (.inl hit)
    exact zero i ⟨hi,hit⟩
  have images := Submodule.finrank_mono sub
  have kernels := Submodule.finrank_mono ker
  have yRank := (rankRules Y (M \ A)).2.2
  have cost : finrank (ZMod 2) W ≤ finrank (ZMod 2) V + P.ncard := sectionRank W P
  rw [← (rankRules W M).2.2, ← (rankRules V (M \ A)).2.2] at cost
  rw [dim] at yRank
  omega

/-- At the first threshold the witness is a line. There are no irregular
pins, so its support accounts for every active output. Evenness rules out five. -/
private theorem longVectors_aux_first [Fintype E] [Fintype O] {W : Relation E O}
    {D : Set (E ⊕ O)} {B : Fin 3 → Set (E ⊕ O)}
    (even : EvenRelation W) (free : onto W D)
    (dim : finrank (ZMod 2) (Block.center W D) = 1)
    (charts : ∀ i, chart (Block.center W D) (B i))
    (small : (⋃ i, B i).ncard ≤ 3)
    (exc : (excSet W D (output E O) B).ncard + 1 ≤ 1)
    (short : ∀ i ∈ Relations.live W ∩ output E O, ∃ x ∈ W, x i ≠ 0 ∧ size (output E O) x ≤ 2) :
    (Relations.live W ∩ output E O).ncard ≤ 4 := by
  let A := ⋃ i, B i
  let M := output E O
  let Y := Block.center W D
  have clear (x) (hx : x ∈ W) : agrees Y (M \ A) x := by
    refine clearPins W D M B free x hx ?_
    change (excSet W D M B).ncard + 1 ≤ 1 at exc
    have empty : excSet W D M B = ∅ := (Set.ncard_eq_zero (Set.toFinite _)).mp (by omega)
    rw [empty]
    exact fun i hi ↦ hi.elim
  have rank : finrank (ZMod 2) (project W (M \ A)) ≤ 1 := by
    have le : project W (M \ A) ≤ project Y (M \ A) := by
      rintro _ ⟨x,hx,rfl⟩
      obtain ⟨y,hy,agree⟩ := clear x hx
      exact ⟨y,hy,funext fun i ↦ (agree i.val i.property).symm⟩
    exact (Submodule.finrank_mono le).trans ((Submodule.finrank_map_le _ _).trans_eq dim)
  have few := longVectors_aux_active W (M \ A) 2 1 rank (by
    rintro i ⟨hi,ho,_⟩
    obtain ⟨x,hx,nz,lo⟩ := short i ⟨hi,ho⟩
    exact ⟨x,hx,nz,(Set.ncard_le_ncard (Set.inter_subset_inter_right _ Set.sdiff_subset)).trans lo⟩)
  have bound : (Relations.live W ∩ M).ncard ≤ 5 := by
    have le : Relations.live W ∩ M ⊆ (Relations.live W ∩ (M \ A)) ∪ A := by
      intro i hi
      by_cases h : i ∈ A
      · exact .inr h
      exact .inl ⟨hi.1,hi.2,h⟩
    exact (Set.ncard_le_ncard le).trans ((Set.ncard_union_le _ _).trans (Nat.add_le_add few small))
  obtain ⟨y,hy,nz⟩ : ∃ y ∈ Y, y ≠ 0 := by
    by_contra! h
    have bot : Y = ⊥ := eq_bot_iff.mpr fun x hx ↦ h x hx
    change finrank (ZMod 2) Y = 1 at dim
    exact Nat.zero_ne_one ((Submodule.finrank_eq_zero.mpr bot).symm.trans dim)
  have span : Submodule.span (ZMod 2) {y} = Y :=
    Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem ..).mpr hy)
      (by rw [finrank_span_singleton nz]; exact dim.le)
  have same : Relations.live W ∩ M = support y ∩ M := by
    refine Set.Subset.antisymm ?_ (Set.inter_subset_inter_left _ (Relations.live_support hy.1))
    rintro i ⟨⟨x,hx,hit⟩,ho⟩
    refine ⟨?_,ho⟩
    obtain ⟨z,hz,hi⟩ : ∃ z ∈ Y, z i ≠ 0 := by
      by_cases h : i ∈ A
      · obtain ⟨j,hj⟩ := Set.mem_iUnion.mp h
        obtain ⟨z,hz,eq⟩ := (charts j).2 x
        exact ⟨z,hz,(eq i hj).trans_ne hit⟩
      obtain ⟨z,hz,eq⟩ := clear x hx
      exact ⟨z,hz,(eq i ⟨ho,h⟩).symm.trans_ne hit⟩
    rw [← span] at hz
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hz
    intro h
    exact hi (by simp [h])
  by_contra! big
  have five : size (output E O) y = 5 := by
    change 4 < (Relations.live W ∩ M).ncard at big
    rw [same] at bound big
    exact le_antisymm bound big
  have par : ∑ i, Relations.marks E O y i = 0 := even y hy.1
  rw [Pair.sum_eq_support_card,Nat.card_coe_set_eq,← Relations.wt,← size_output,five] at par
  exact (by decide : (5 : ZMod 2) ≠ 0) par

/-- When the lower threshold is two, a light lift can itself supply the
three extra outputs needed to enlarge a witness. -/
private theorem longVectors_aux_short [Fintype I] {S : BinarySpace I} {K M : Set I} {a : ℕ}
    (dim : finrank (ZMod 2) (Block.center S K) = a)
    (wide : Large (Block.center S K) M (4*a+2)) (lim : Limit S M a) :
    ShortReps S M K 2 := by
  intro x atom
  by_contra! long
  let Y := Block.center S K
  let V := Block.center S (K \ support x)
  have sub : Y ≤ V := cut_sub le_rfl Set.sdiff_subset
  have fiber (y) (hy : y ∈ V) (nz : y ∉ Y) : ∀ i ∈ K, x i = y i := by
    have inc : support y ∩ K ⊆ support x ∩ K := by
      rintro j ⟨hit,hj⟩
      exact ⟨by_contra fun miss ↦ hit ((mem_cut.mp hy).2 j ⟨hj,miss⟩),hj⟩
    exact fun i hi ↦ (atom.2.2 y hy.1 (fun zero ↦ nz (mem_cut.mpr ⟨hy.1,zero⟩)) inc i hi).symm
  have eq (y) (hy : y ∈ V) (out : y ∉ Y) :
      Y ⊔ Submodule.span (ZMod 2) {y} = V := by
    refine le_antisymm (sup_le sub ((Submodule.span_singleton_le_iff_mem ..).mpr hy)) ?_
    intro z hz
    by_cases old : z ∈ Y
    · exact Submodule.mem_sup_left old
    exact Submodule.mem_sup.mpr ⟨z-y,mem_cut.mpr ⟨S.sub_mem hz.1 hy.1,fun i hi ↦
      sub_eq_zero.mpr ((fiber z hz old i hi).symm.trans (fiber y hy out i hi))⟩,
      y,Submodule.mem_span_singleton_self _,sub_add_cancel ..⟩
  have mem : x ∈ V := mem_cut.mpr ⟨atom.1,fun j hj ↦ by_contra fun h ↦ hj.2 h⟩
  have out : x ∉ Y := fun h ↦ atom.2.1 (mem_cut.mp h).2
  have rank : finrank (ZMod 2) V = a+1 := by
    rw [← eq x mem out,Submodule.finrank_sup_span_singleton out,dim]
  apply (Nat.not_succ_le_self a)
  change a+1 ≤ a
  rw [← rank]
  apply lim V ⟨K \ support x,rfl⟩
  by_cases heavy : Large V M (2*a+2)
  · have three := wideThree V M ∅ (heavy.lower (by rw [Set.ncard_empty,rank]; omega))
    simpa using three
  unfold Large at heavy
  push Not at heavy
  obtain ⟨y,hy,ny,light⟩ := heavy
  have fresh : y ∉ Y := fun h ↦ (wide y h ny).not_ge (by omega)
  let L := Submodule.span (ZMod 2) {y}
  have right : Three L M := by
    have big : Large L M 2 := by
      intro z hz ne
      obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hz
      have one := Relations.nz_one (show c ≠ 0 from fun h ↦ ne (by rw [h,zero_smul]))
      rw [one,one_smul]
      exact long y hy.1 (fiber y hy fresh)
    have three := wideThree L M ∅ (big.lower (by
      rw [Set.ncard_empty,show finrank (ZMod 2) L = 1 from finrank_span_singleton ny]))
    simpa using three
  have left : Three Y (M \ Relations.live L) := by
    apply (wideThree Y M (support y ∩ M) (wide.lower (by
      rw [dim]; unfold size at light; omega))).more
    rintro i ⟨hi,h⟩
    refine ⟨hi,?_⟩
    rintro ⟨z,hz,hit⟩
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hz
    exact h ⟨fun e ↦ hit (by simp [e]),hi⟩
  have both := combineLists Y L M ∅ left (by rw [cut_empty]; exact right)
  rw [cut_empty,eq y hy fresh] at both
  exact both

private theorem longVectors_aux_gap [Fintype I] {S : BinarySpace I} {M : Set I} {n : ℕ}
    (hn : 1 ≤ n) (lim : Limit S M n) (large : rankAt S M (longThreshold n) 1) :
    ∃ m t a, 0 < a ∧ a ≤ n ∧ 3*m ≤ t ∧ rankAt S M t a ∧
      ((m = 2 ∧ a = n ∧ 4*n+2 ≤ t) ∨
       (2*a+2 ≤ m ∧ m*(4*n+n*(n+1)/2)+2*a ≤ t ∧ RankLimit S M m a)) := by
  let b := 4*n + n*(n+1)/2 + 4
  let f := fun i : ℕ ↦ (4*n+2)*b^i
  have step (i) : f (i+1) = f i * b := by simp [f,pow_succ,mul_assoc]
  have mono : Monotone f := by
    apply monotone_nat_of_le_succ
    intro i
    rw [step]
    exact Nat.le_mul_of_pos_right _ (by unfold b; omega)
  have low (i) : 4*n+2 ≤ f i := by simpa [f] using mono (Nat.zero_le i)
  choose r best using fun i ↦ maximumExists S M (f i)
  have lower (i) (h : i ≤ n-1) : 1 ≤ r i := (best i).2 1 (large.lower (mono h))
  by_cases eq : r 0 = n
  · refine ⟨2,f 0,n,hn,le_rfl,by have := low 0; omega,eq ▸ (best 0).1,.inl ⟨rfl,rfl,low 0⟩⟩
  have first := (best 0).1.bound lim
  by_contra deny
  have strict (i) (lt : i < n-1) : r (i+1) < r i := by
    have down := (best i).2 _ ((best (i+1)).1.lower (mono (Nat.le_succ _)))
    apply lt_of_le_of_ne down
    intro equal
    have up := (best i).1.bound lim
    have l := low i
    have e : f (i+1) = f i * (4*n+n*(n+1)/2) + f i * 4 := by rw [step]; exact Nat.mul_add ..
    exact deny ⟨f i,f (i+1),r i,lower i lt.le,up,by omega,equal ▸ (best (i+1)).1,
      .inr ⟨by omega,by omega,best i⟩⟩
  have descend (i) (h : i ≤ n-1) : r i + i < n := by
    induction i with
    | zero => omega
    | succ i ih =>
      have := strict i h
      have := ih (by omega)
      omega
  have := descend (n-1) le_rfl
  have := lower (n-1) le_rfl
  omega

end LongWords
open PairRepair in
/-- Lemma B.8 (Long vectors). In an even relation with n = t(S) positive,
an elementary vector above F(n) gives a subspace of positive codimension a
with t(S₁) ≤ n − a. Both differences are written additively. -/
theorem longVectors [Fintype E] [Fintype O] (S : Relation E O) (n : ℕ)
    (heven : EvenRelation S) (ht : t S = n) (hn : 1 ≤ n)
    (hlong : ∃ w, Elementary S w ∧ longThreshold n < weight (outputs E O w)) :
    ∃ a : ℕ, 1 ≤ a ∧ ∃ S₁ : Relation E O, S₁ ≤ S ∧
      finrank (ZMod 2) S₁ + a = finrank (ZMod 2) S ∧ t S₁ + a ≤ n := by
  let M := output E O
  have lim := (longVectors_aux_limit S n).mp ht.le
  obtain ⟨x,elem,lng⟩ := hlong
  have low : 2 ≤ longThreshold n := by
    unfold longThreshold
    exact le_trans (show 2 ≤ 4*n+2 by omega) (Nat.le_mul_of_pos_right _ (by positivity))
  have line := PairRepair.elementaryLine S M _ low x elem (by rw [size_output]; exact lng)
  obtain ⟨m,t',a,pos,up,triple,⟨_,⟨K,rfl⟩,_,wide,dim⟩,gap⟩ :=
    longVectors_aux_gap hn lim line
  have short : ShortReps S M K m := by
    rcases gap with ⟨rfl,rfl,h⟩ | ⟨bound,_,best⟩
    · exact longVectors_aux_short dim (wide.lower h) lim
    exact shortOnFlat S M K m a bound best dim (wide.lower (by omega))
  obtain ⟨V,lift,small⟩ := PairRepair.shortLift S M K m short (wide.lower triple)
  refine ⟨a,pos,V,lift.1,?_,?_⟩
  · have eq := (liftSplit S V K ∅ lift (Set.empty_subset K)).2
    rw [cut_empty,cut_empty,dim,add_comm] at eq
    exact eq.symm
  suffices t V ≤ n-a by omega
  apply (longVectors_aux_limit V _).mpr
  intro Z sect three
  by_contra! large
  let k := n-a+1
  have le : k ≤ n := by unfold k; omega
  have witness := exactRank V M k ⟨Z,sect,three,large⟩
  obtain ⟨H,D,few⟩ := reducePins V M K k witness
  let W := Block.center V H
  let Y := Block.center W D
  obtain ⟨B,valid,charts,cost⟩ := threeCharts Y M few.valid.2.2.1
  have rank : finrank (ZMod 2) Y = k := few.valid.2.2.2
  rw [rank] at cost
  have exc := longVectors_aux_exceptional few lift.2.1 valid charts
  have free := freePins V M K k H D few
  have shortW := smallOnPins V M K H m lift.2.1 few.valid.1 small
  have bound : (Relations.live W ∩ M).ncard + 2*a ≤ t' := by
    rcases gap with ⟨rfl,an,h⟩ | ⟨_,h,_⟩
    · have one : k = 1 := by unfold k; omega
      rw [one] at exc cost rank
      have even : EvenRelation W := fun w hw ↦ heven _ (lift.1 hw.1)
      have active := longVectors_aux_first even free rank charts cost exc shortW
      change (Relations.live W ∩ M).ncard ≤ 4 at active
      omega
    have rk := longVectors_aux_rank free rank cost exc
    have prod : k*(k+1) ≤ n*(n+1) := Nat.mul_le_mul le (Nat.succ_le_succ le)
    have active := longVectors_aux_active W M m (4*n+n*(n+1)/2) (rk.trans (by omega)) shortW
    omega
  have tooBig := (recoverWitness S V M K H D k lift few (wide.lower
    (by rw [dim]; exact bound))).bound lim
  rw [dim] at tooBig
  unfold k at tooBig
  omega

section LargeSections

open PairRepair hiding blockCount

private theorem largeCleanSections_aux_count [Fintype E] [Fintype O] {A : Type}
    [Fintype A] {V : Relation E O} {P : A → Set (E ⊕ O)}
    (blocks : OpenBlocks V (output E O) P) {k : ℕ} {H D : Set (E ⊕ O)}
    (few : FewPins V (output E O) (PairRepair.exterior P) k H D)
    (B : Fin 3 → Set (E ⊕ O))
    (valid : lists (Block.center (Block.center V H) D) (output E O) B)
    (charts : ∀ i, chart (Block.center (Block.center V H) D) (B i))
    (small : (⋃ i, B i).ncard ≤ 3*k) :
    {j | ¬usable (P j) D (⋃ i, B i)}.ncard ≤ 4*k + k*(k+1)/2 := by
  let W := Block.center V H
  let Y := Block.center W D
  let M := output E O
  let T := ⋃ i, B i
  let F := excSet W D M B
  let L := {j | ¬ Disjoint (P j) T}
  let N := {j | Disjoint (P j) T ∧ Disjoint (P j) F}
  let Q := {j | ¬ Disjoint (P j) F ∧ ¬ singlePin (P j) D}
  have cover : {j | ¬usable (P j) D T} ⊆ (L ∪ N) ∪ Q := by
    intro j hj
    by_cases hit : Disjoint (P j) T
    · by_cases clear : Disjoint (P j) F
      · exact .inl (.inr ⟨hit, clear⟩)
      exact .inr ⟨clear, fun single ↦ hj ⟨hit, single⟩⟩
    exact .inl (.inl hit)
  have left : L.ncard ≤ 3*k := by
    have pick (j : L) : ∃ i : T, i.val ∈ P j.val := by
      obtain ⟨i,hi,ha⟩ := Set.not_disjoint_iff.mp j.property
      exact ⟨⟨i,ha⟩,hi⟩
    choose f mem using pick
    have inj : Injective f := by
      intro i j eq
      apply Subtype.ext
      by_contra ne
      exact Set.disjoint_left.mp (blocks.apart ne) (mem i) (eq.symm ▸ mem j)
    refine le_trans ?_ small
    simpa only [Nat.card_coe_set_eq] using Nat.card_le_card_of_injective f inj
  -- Each ordinary block has a private output in the projection of the witness.
  have middle : N.ncard ≤ k := by
    have pick (j : N) : ∃ y ∈ Y, ∀ i ∈ M \ T, flag (P j.val) i = y i := by
      have mem : flag (P j.val) ∈ W := by
        refine mem_cut.mpr ⟨blocks.singles _,fun i hi ↦ ?_⟩
        exact Set.indicator_of_notMem (fun h ↦ few.valid.1 hi (Set.mem_iUnion.mpr ⟨_,h⟩)) _
      apply clearPins W D M B (freePins V M _ k H D few) _ mem
      intro i hi
      exact Set.indicator_of_notMem (fun h ↦ Set.disjoint_left.mp j.property.2 h hi) _
    choose y mem agree using pick
    rw [← Nat.card_coe_set_eq,Nat.card_eq_fintype_card]
    refine (longVectors_aux_count Y y mem ?_).trans_eq few.valid.2.2.2
    intro c eq j
    obtain ⟨i,hi,ho⟩ := (Set.ncard_pos (P j.val ∩ M).toFinite).mp
      (by rw [blocks.pair]; decide)
    have hit : i ∈ M \ T := ⟨ho,Set.disjoint_left.mp j.property.1 hi⟩
    have h := congrFun eq i
    rw [Finset.sum_apply,Finset.sum_eq_single j] at h
    · simpa [← agree j i hit,flag,hi] using h
    · intro l _ ne
      have off := Set.disjoint_left.mp (blocks.apart (show j.val ≠ l.val from
        fun e ↦ ne (Subtype.ext e.symm))) hi
      simp [← agree l i hit,flag,off]
    simp
  -- A second pin distinguishes the chosen release from a constant on its block.
  have right : Q.ncard ≤ k*(k+1)/2 := by
    let K := PairRepair.exterior P
    let π := read (ZMod 2) (Subtype.val : K → E ⊕ O)
    obtain ⟨Z,_,rank,rule⟩ := longVectors_aux_pins few valid charts
    have pick (j : Q) : ∃ d ∈ P j.val, d ∈ D ∧ ∃ x, release W D d x ∧ Exceptional Y M B x := by
      obtain ⟨d,hp,hd,h⟩ := Set.not_disjoint_iff.mp j.property.1
      exact ⟨d,hp,hd,h⟩
    choose d inside pinD v rel exc using pick
    rw [← Nat.card_coe_set_eq,Nat.card_eq_fintype_card]
    refine (longVectors_aux_count Z (fun j ↦ π (v j))
      (fun j ↦ rule _ (pinD j) _ (rel j) (exc j)) ?_).trans rank
    intro c eq j
    let z := ∑ l, c l • v l
    have hz : z ∈ Block.center V K := by
      refine mem_cut.mpr ⟨V.sum_mem (fun l _ ↦ V.smul_mem _ (rel l).1.1),?_⟩
      have vanish : π z = 0 := by simpa only [z,map_sum,map_smul] using eq
      exact fun i hi ↦ congrFun vanish ⟨i,hi⟩
    have val (i) (hi : i ∈ D) (hp : i ∈ P j.val) :
        z i = if i = d j then c j else 0 := by
      unfold z
      rw [Finset.sum_apply,Finset.sum_eq_single j]
      · rw [Pi.smul_apply,(rel j).2 i hi]; split <;> simp
      · intro l _ ne
        have diff : i ≠ d l := fun e ↦ Set.disjoint_left.mp
          (blocks.apart (show j.val ≠ l.val from fun h ↦ ne (Subtype.ext h.symm))) hp (e ▸ inside l)
        simp [(rel l).2 i hi,diff]
      simp
    by_contra nz
    apply j.property.2
    refine ⟨d j,pinD j,inside j,fun i hi hp ↦ ?_⟩
    by_contra ne
    have h := blocks.rigid _ hz j.val (d j) (inside j) i hp
    rw [val _ (pinD j) (inside j),val i hi hp,ite_eq_left rfl,ite_eq_right ne] at h
    exact nz h
  have bound := (Set.ncard_le_ncard cover).trans ((Set.ncard_union_le _ _).trans
    (Nat.add_le_add ((Set.ncard_union_le _ _).trans (Nat.add_le_add left middle)) right))
  exact bound.trans (by omega)

/-- Lemma B.9 (Large clean sections). In an even relation with n = t(S) positive,
a clean section of dimension above s_n gives an even enlargement by one dimension
with witness bound n − 1. -/
theorem largeCleanSections [Fintype E] [Fintype O] (S : Relation E O) (n : ℕ)
    (heven : EvenRelation S) (ht : t S = n) (hn : 1 ≤ n)
    (hlarge : ∃ X, IsSection S X ∧ Clean X ∧ cleanThreshold n < finrank (ZMod 2) X) :
    ∃ S₂ : Relation E O, S ≤ S₂ ∧ EvenRelation S₂ ∧
      finrank (ZMod 2) S₂ = finrank (ZMod 2) S + 1 ∧ t S₂ ≤ n - 1 := by
  have lim := (longVectors_aux_limit S n).mp ht.le
  obtain ⟨X,sec,clean,high⟩ := hlarge
  let M := output E O
  have large := (markIdentities X).mp clean
  have sep : sees X M := by
    intro x hx hz
    by_contra nz
    have h := large _ hx nz
    have empty : support x ∩ output E O = ∅ := Set.eq_empty_of_forall_notMem
      (fun i hi ↦ hi.1 (hz i hi.2))
    simp [size,empty] at h
  obtain ⟨A,sub,ch,card⟩ := chartOn X M sep
  choose! f mem unit using (onUnits X A).mp ch.2
  have idn : IdentityRows X A f := ⟨ch,fun i hi ↦ ⟨mem i hi,unit i hi⟩⟩
  let b := 4*(n+1) + 2^(n+1)*blockCount n
  rw [← card] at high
  obtain ⟨R,p,g,double,big⟩ :=
    markCopies X M A f n b idn sub (lim.section sec) large (by unfold b; omega) high
  obtain ⟨T,ts,many,phys⟩ :=
    physicalClass M R f n (blockCount n) (boundPhysTwin _ _ _ _ _ _ _ _ idn
      (lim.section sec) double) (by unfold b at big; omega)
  have three : 3 ≤ T.ncard := by unfold blockCount at many; omega
  obtain ⟨P,blocks⟩ := identifyBlocks S X M A R T f p g sec idn double ts three phys large
  rw [← Nat.card_coe_set_eq,Nat.card_eq_fintype_card] at many
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card T by omega)
  let V := S ⊔ Submodule.span (ZMod 2) {flag (P i)}
  have le : S ≤ V := le_sup_left
  obtain ⟨opened,rank⟩ := addFlag S M P blocks i
  refine ⟨V,le,evenFlag S _ heven (blocks.pair i),rank,?_⟩
  obtain ⟨k,atK,best⟩ := maximumExists V M 0
  have upper : k ≤ n+1 := atK.bound (increase S V M n 1 le rank.le lim)
  obtain ⟨H,D,few⟩ := reducePins V M (PairRepair.exterior P) k atK
  obtain ⟨B,valid,charts,cost⟩ := threeCharts _ M few.valid.2.2.1
  rw [few.valid.2.2.2] at cost
  let good := {j | usable (P j) D (⋃ i, B i)}
  have bad : goodᶜ.ncard ≤ 4*k + k*(k+1)/2 :=
    largeCleanSections_aux_count opened few B valid charts cost
  have total := Set.ncard_add_ncard_compl good
  rw [Nat.card_eq_fintype_card] at total
  have prod : k * (k+1) ≤ (n+1)*(n+2) := Nat.mul_le_mul upper (Nat.succ_le_succ upper)
  have pair : ¬good.Subsingleton := by
    intro one
    have := Set.ncard_le_one_iff_subsingleton.mpr one
    unfold blockCount at many
    omega
  obtain ⟨a,ha,b',hb,ne⟩ := Set.not_subsingleton_iff.mp pair
  obtain ⟨Z,sZ,tZ,hZ⟩ := dropTwo S V M P blocks opened le rank k H D few B valid a b' ne ha hb
  have gain := hZ.trans (lim Z sZ tZ)
  apply (longVectors_aux_limit V _).mpr
  intro L secL info
  exact (best _ ⟨L,secL,info,(threeLarge _ _ info).lower (by decide),rfl⟩).trans (by omega)

end LargeSections

/-- Claim B.H (Predictions). For any largest set of rows of a binary matrix with
two disjoint invertible column sets, one prediction for each other row has at
most one error outside their union. -/
theorem predictions [Fintype R] [Fintype D] (A : Matrix R D (ZMod 2))
    (I : Set R) (C₁ C₂ : Set D)
    (hdis : Disjoint C₁ C₂) (h₁ : InvertibleOn A I C₁) (h₂ : InvertibleOn A I C₂)
    (hmax : ∀ I' C₁' C₂', Disjoint C₁' C₂' → InvertibleOn A I' C₁' →
      InvertibleOn A I' C₂' → I'.ncard ≤ I.ncard)
    (ρ : R) (hρ : ρ ∉ I) (π₁ π₂ : D → ZMod 2)
    (hp₁ : Prediction A I C₁ ρ π₁) (hp₂ : Prediction A I C₂ ρ π₂) :
    (support (A.row ρ - π₁) \ (C₁ ∪ C₂)).ncard ≤ 1 ∨
    (support (A.row ρ - π₂) \ (C₁ ∪ C₂)).ncard ≤ 1 := by
  simp only [InvertibleOn, CoordinateBasis, ← IsCoordinateBasis.pointwise_iff] at h₁ h₂ hmax
  by_contra! many
  obtain ⟨a, ha, ha'⟩ := (Set.ncard_pos (Set.toFinite _)).mp (Nat.zero_lt_of_lt many.1)
  obtain ⟨b, ⟨hb, hb'⟩, ne⟩ := Set.exists_ne_of_one_lt_ncard many.2 a
  have apart : Disjoint (insert a C₁) (insert b C₂) := by
    apply Set.disjoint_left.mpr
    rintro c (ca | ca) (cb | cb)
    · exact ne (cb.symm.trans ca)
    · exact ha' (.inr (ca ▸ cb))
    · exact hb' (.inl (cb ▸ ca))
    · exact Set.disjoint_left.mp hdis ca cb
  have bigger := hmax (insert ρ I) _ _ apart
    (PairRepair.twinExtend A.row I C₁ h₁ ρ hρ π₁ hp₁.1 hp₁.2 a (sub_ne_zero.mp ha))
    (PairRepair.twinExtend A.row I C₂ h₂ ρ hρ π₂ hp₂.1 hp₂.2 b (sub_ne_zero.mp hb))
  rw [Set.ncard_insert_of_notMem hρ] at bigger
  exact (Nat.lt_irrefl _) bigger

end GroupOptimization.DeltaModularIP
