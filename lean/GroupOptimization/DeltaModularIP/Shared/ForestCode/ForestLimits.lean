import GroupOptimization.DeltaModularIP.Shared.ForestCode.ForestCutCode
import GroupOptimization.DeltaModularIP.Shared.ForestLift.ForestPattern

/-! # Recovering the required terminals directly from each column -/

namespace GroupOptimization.DeltaModularIP.Shared.ForestCode

open Finset ForestLift
open scoped Classical

theorem limits_iff :
    open Matrix Module Binary Function Cap Saturation in
    open StarRepair StarCode in
    ∀ {V : Type} [Fintype V] (T : ForestLift.Tree V) (u : V)
      (S : Set V), S ⊆ T.P u → ∀ K, T.blocks K S ↔ ∀ t, limits T S t → t ∈ K := by
  intro V _ T u S sub K
  have unique {x y} (hx : x ∈ S) (hy : y ∈ S) (le : T.ht x ≤ T.ht y)
      (ge : T.ht y ≤ T.ht x) : x = y := by
    by_contra ne
    exact (T.depth (T.chain (sub hx) (sub hy) le) ne).not_ge ge
  constructor
  · rintro (emp | ⟨⟨x,hx,kx,high⟩,⟨y,hy,ky,low⟩⟩) t ht
    · simp [limits,emp] at ht
    rcases ht with ⟨h,top⟩ | ⟨v,hv,rfl,bot⟩
    · rwa [unique h hx (high _ h) (top _ hx)]
    rwa [unique hv hy (bot _ hy) (low _ hv)]
  intro all
  rcases S.eq_empty_or_nonempty with emp | live
  · exact Or.inl emp
  obtain ⟨x,hx,high⟩ := Set.exists_max_image S T.ht S.toFinite live
  obtain ⟨y,hy,low⟩ := Set.exists_min_image S T.ht S.toFinite live
  exact Or.inr ⟨⟨x,hx,all x (Or.inl ⟨hx,high⟩),high⟩,
    ⟨y,hy,all _ (Or.inr ⟨y,hy,rfl,low⟩),low⟩⟩

theorem slice_iff :
    open Matrix Module Binary Function Cap Saturation in
    open StarRepair StarCode in
    ∀ {V : Type} [Fintype V] (T : ForestLift.Tree V) (K : Finset V)
      (r : View → V → ℚ) (R : View → Prop) (u v : V) (b c : View → ℚ),
      cleanColumn T K r R u v b c ↔ ∀ t, slice T r R u v b c t → t ∈ K := by
  intro V _ T K r R u v b c
  have both (S U : Set V) (hs : S ⊆ T.P u) (hu : U ⊆ T.P v) :
      T.blocks K S ∧ T.blocks K U ↔
        ∀ t, limits T S t ∨ limits T U t → t ∈ K := by
    rw [limits_iff T u S hs K,limits_iff T v U hu K]
    exact ⟨fun h t p ↦ p.elim (h.1 t) (h.2 t),
      fun h ↦ ⟨fun t ht ↦ h t (Or.inl ht),fun t ht ↦ h t (Or.inr ht)⟩⟩
  by_cases h : ForestLift.opposite R b c
  · simp only [cleanColumn,slice,ite_eq_left h]
    exact both _ _ (fun _ ht ↦ ht.1.1) (fun _ ht ↦ ht.1.1)
  simp only [cleanColumn,slice,ite_eq_right h]
  exact both _ _ Set.inter_subset_left Set.inter_subset_left

theorem canonical :
    open Matrix Module Binary Function Cap Saturation in
    open StarRepair StarCode in
    ∀ {V I : Type} [Fintype V] [Fintype I] {d : ℕ} (T : ForestLift.Tree V)
      (C : ForestLift.Charts T I), C.Close d →
      (marks T C).card ≤ 4 * codeCount d ∧
      ∀ e, cleanColumn T (marks T C) C.A (C.R e) (C.u e) (C.v e) (C.a e) (C.b e) := by
  intro V I _ _ d T C close
  obtain ⟨K,small,ok⟩ := screen T C close
  constructor
  · refine (card_le_card (show marks T C ⊆ K from ?_)).trans small
    intro t ht
    simp only [marks,mem_filter,mem_univ,true_and] at ht
    obtain ⟨e,he⟩ := ht
    exact (slice_iff T K _ _ _ _ _ _).mp (ok e) t he
  intro e
  apply (slice_iff T _ _ _ _ _ _ _).mpr
  intro t ht
  simp only [marks,mem_filter,mem_univ,true_and]
  exact ⟨e,ht⟩

end GroupOptimization.DeltaModularIP.Shared.ForestCode

/-! # Terminal bounds for the table restricted to the retained labels -/

namespace GroupOptimization.DeltaModularIP.Shared.ForestCode

open Finset ForestLift StarCode
open scoped Classical

theorem terminals_ok :
    open Matrix Module Binary Function Cap Saturation in
    open StarRepair in
    ∀ {N m d : ℕ} {D : Table N m} {P : Set (Fin N)} (T : ForestLift.Tree (Fin m))
      (w : FitsTable D P), Valid T → (∃ o, T.P o = ∅) → (w.chart T).Close d →
      let K := D.terminals T P
      K.card ≤ 4 * codeCount d + 1 ∧ (∃ o ∈ K, T.P o = ∅) ∧
      ∀ e ∈ P, cleanColumn T K D.r (D.R e) (D.u e) (D.v e) (D.x e) (D.y e) := by
  intro N m d D P T w valid root close
  obtain ⟨small,clean⟩ := canonical T (w.chart T) close
  have eq : D.cuts T P = marks T (w.chart T) := by
    ext t
    simp only [Table.cuts,marks,mem_filter,mem_univ,true_and]
    constructor
    · rintro ⟨e,he,h⟩
      exact ⟨⟨e,he⟩,h⟩
    rintro ⟨e,h⟩
    exact ⟨e.val,e.property,h⟩
  have existsRoot : (roots T).Nonempty := by
    obtain ⟨o,ho⟩ := root
    have off : o ∉ T.P o := by simp [ho]
    exact ⟨o,mem_filter.mpr ⟨mem_univ _,off⟩⟩
  let v := (roots T).min' existsRoot
  have hv : v ∈ roots T := min'_mem _ _
  have emp : T.P v = ∅ := valid.1 v (mem_filter.mp hv).2
  simp only [Table.terminals,eq,step,dite_eq_left existsRoot]
  refine ⟨(card_union_le _ _).trans (Nat.add_le_add small ?_),⟨v,?_,emp⟩,?_⟩
  · simp
  · exact mem_union.mpr (Or.inr (mem_insert_self _ _))
  intro e he
  exact clean_mono (clean ⟨e,he⟩) subset_union_left

end GroupOptimization.DeltaModularIP.Shared.ForestCode

/-! # Four sign choices suffice on each active edge -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.ForestCode

open Finset Matrix Module Binary Function Cap Saturation
open ForestLift StarRepair StarCode
open scoped Classical

theorem trial_sign (p : ℚ → ℚ → Prop) :
    polarity (trySigns p).1 ∧ polarity (trySigns p).2 := by
  unfold trySigns
  split_ifs <;> simp [polarity]

theorem trial_ok (p : ℚ → ℚ → Prop) (h : ∃ x y, polarity x ∧ polarity y ∧ p x y) :
    p (trySigns p).1 (trySigns p).2 := by
  unfold trySigns
  split_ifs with a b c
  · exact a
  · exact b
  · exact c
  obtain ⟨x,y,hx,hy,ok⟩ := h
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
  · exact (a ok).elim
  · exact (b ok).elim
  · exact (c ok).elim
  exact ok

theorem repaired :
    open GroupSFM GroupSFM.Machine Gain.Reading in
    ∀ {N m : ℕ} {D : Table N m} {P : Set (Fin N)} (T : ForestLift.Tree (Fin m))
      (_w : FitsTable D P) (K : Finset (Fin m)) (f : Fin m → Fin m),
      T.Regions K f →
      (∀ e ∈ P, cleanColumn T K D.r (D.R e) (D.u e) (D.v e) (D.x e) (D.y e)) →
      let Q := repair D T K f
      Q.Signed ∧ ∀ e ∈ P, passes D T K Q.r e (Q.x e) (Q.y e) := by
  intro N m D P T w K f parts clean
  let s := chooseRow D.r f
  have both (e) := trial_sign (passes D T K s e)
  refine ⟨⟨(voteWorks D.r f w.signed).1,fun e ↦ (both e).1,fun e ↦ (both e).2⟩,?_⟩
  intro e he
  exact trial_ok (passes D T K s e) (align T K _ f _ _ _ _ _ parts w.signed
    (w.seen e he) (w.left e) (w.right e) (clean e he))

end GroupOptimization.DeltaModularIP.Shared.ForestCode

end

/-! # Correctness of merging the three charts on the retained labels -/

namespace GroupOptimization.DeltaModularIP.Shared.ForestCode

open ForestLift Binary
open scoped Classical

theorem merge :
    open Finset Matrix Module Function Cap Saturation in
    open StarRepair StarCode in
    open GroupSFM GroupSFM.Machine Gain.Reading in
    ∀ {N m d : ℕ} {D : Table N m} {P : Set (Fin N)} (T : ForestLift.Tree (Fin m))
      (w : FitsTable D P), Valid T → (∃ o, T.P o = ∅) → (∀ e ∈ P, D.u e ≠ D.v e) →
      ∀ (L : Submodule ℚ (P → ℚ)) (F : Set P), Common (w.chart T) L F d →
      let M := (D.merge T P).matrix T D.u D.v
      Fixed T (D.u ∘ (Subtype.val : P → Fin N)) (D.v ∘ Subtype.val) (M ∘ Subtype.val) ∧
      distance L (rows (M ∘ (Subtype.val : P → Fin N))) ≤ d + joinBound d := by
  intro N m d D P T w valid root ne L F common
  let C := w.chart T
  let K := D.terminals T P
  let Q := D.merge T P
  obtain ⟨B,cost,near⟩ := reference C L F common
  obtain ⟨bound,base,clean⟩ := terminals_ok T w valid root (control T C B cost)
  obtain ⟨sign,err⟩ := repaired T w K _ (representative_ok T K base) clean
  let x := Q.x ∘ (Subtype.val : P → Fin N)
  let y := Q.y ∘ (Subtype.val : P → Fin N)
  have rank := joint_bound C B cost K bound Q.r x y (fun e ↦ err e.val e.property)
  change Fixed T C.u C.v (incidence T C.u C.v x y) ∧
    distance L (rows (incidence T C.u C.v x y)) ≤ d + joinBound d
  constructor
  · apply (columns T C.u C.v (fun e ↦ ne e.val e.property) _).mpr
    exact ⟨x,y,fun e ↦ sign.2.1 e.val,fun e ↦ sign.2.2 e.val,rfl⟩
  rw [← normalize T C.u C.v Q.r x y valid sign.1]
  exact (distance_triangle L (rows B) _).trans
    (Nat.add_le_add near ((span_comparison (C.fresh Q.r x y) B).trans rank))

end GroupOptimization.DeltaModularIP.Shared.ForestCode
