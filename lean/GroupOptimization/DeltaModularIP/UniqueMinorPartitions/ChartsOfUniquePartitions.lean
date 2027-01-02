import GroupOptimization.DeltaModularIP.UniqueMinorPartitions.Definitions

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Function Matrix Module
open scoped Classical
open UniqueMinor

section

open Shared Shared.PairRepair Shared.Block

variable {E I : Type} [Fintype E] {M M' : Matroid E} {C D S S₀ : Set E}

private theorem chartsOfUniquePartitions_aux_cast (M : Matroid E) (X : Set E) :
    ((M.eRk X).toNat : ℕ∞) = M.eRk X := by
  obtain ⟨B,h⟩ := M.exists_isBasis' X
  rw [← h.encard_eq_eRk]
  exact (Set.toFinite B).cast_ncard_eq

private theorem chartsOfUniquePartitions_aux_indep {A : Matrix I E (ZMod 2)}
    (rep : Represents M A) (X : Set E) :
    M.Indep X ↔ finrank (ZMod 2) (Binary.project (Submodule.span _ (Set.range A.row)) X) =
      X.ncard := by
  change M.Indep X ↔ finrank (ZMod 2) (proj (Submodule.span _ (Set.range A.row)) X) = _
  rw [← rep, Matroid.indep_iff_eRk_eq_encard_of_finite (Set.toFinite X)]
  refine ⟨fun h ↦ congrArg ENat.toNat h, fun h ↦ ?_⟩
  rw [← chartsOfUniquePartitions_aux_cast M X, h, (Set.toFinite X).cast_ncard_eq]

/-- Contracting a set is the same as pinning its coordinates, even if the
contracted set is dependent. -/
private theorem chartsOfUniquePartitions_aux_contract {A : Matrix I E (ZMod 2)}
    (rep : Represents M A) (P X : Set E) (dis : Disjoint P X) :
    (M.contract P).Indep X ↔ onto (center (Submodule.span _ (Set.range A.row)) P) X := by
  let U := Submodule.span (ZMod 2) (Set.range A.row)
  obtain ⟨B,b⟩ := M.exists_isBasis' P
  rw [b.contract_indep_iff, and_iff_left dis, chartsOfUniquePartitions_aux_indep rep,
    Set.ncard_union_eq (dis.mono_left b.subset).symm, (rankRules _ _).2.1]
  have d := (rankRules U P).2.2
  have e := (rankRules (center U P) X).2.2
  have f := (rankRules U (P ∪ X)).2.2
  rw [cut_union] at f
  have bp : finrank (ZMod 2) (Binary.project U P) = B.ncard :=
    (rep P).symm.trans (congrArg ENat.toNat b.eRk_eq_encard)
  have bx : finrank (ZMod 2) (Binary.project U (X ∪ B)) =
      finrank (ZMod 2) (Binary.project U (P ∪ X)) := by
    rw [Set.union_comm X]
    exact (rep _).symm.trans ((congrArg ENat.toNat (b.eRk_eq_eRk_union X)).trans (rep _))
  change finrank (ZMod 2) (Binary.project U (X ∪ B)) = _ ↔
    finrank (ZMod 2) (Binary.project (center U P) X) = _
  rw [bx]
  rw [bp] at d
  rw [← e, ← add_assoc, ← f] at d
  have h := Nat.add_right_cancel d
  rw [← h, Nat.add_comm X.ncard, Nat.add_left_cancel_iff]

private theorem chartsOfUniquePartitions_aux_unique {A : Matrix I E (ZMod 2)}
    (rep : Represents M A) (ground : M.E = Set.univ) (unique : UniquePartition M M' S C D)
    (cs : C ⊆ Sᶜ) (ds : D ⊆ Sᶜ) (minor : (M.contract C).delete D = M') :
    Strip.uniqueOn (Submodule.span _ (Set.range A.row)) S Sᶜ C := by
  refine ⟨cs, ?_⟩
  intro P ps eq
  let Q := Sᶜ \ P
  have union : P ∪ Q = Sᶜ := Set.union_sdiff_cancel ps
  have groundEq (A B : Set E) (h : A ∪ B = Sᶜ) : ((Set.univ : Set E) \ A) \ B = S := by
    calc
      _ = (A ∪ B)ᶜ := by ext; simp
      _ = S := by rw [h,compl_compl]
  have swap : (M.contract P).delete Q = M' := by
    rw [← minor]
    have groundP : ((M.contract P).delete Q).E = S := by
      rw [Matroid.delete_ground, Matroid.contract_ground, ground]
      exact groundEq _ _ union
    apply Matroid.ext_indep
    · rw [groundP, Matroid.delete_ground, Matroid.contract_ground, ground]
      have cd := ((unique C D).mpr ⟨rfl,rfl⟩).2.1
      exact (groundEq _ _ cd).symm
    intro X hx
    rw [groundP] at hx
    have disQ : Disjoint X Q := Set.disjoint_left.mpr fun _ h h' ↦ h'.1 (hx h)
    have disD : Disjoint X D := Set.disjoint_left.mpr fun _ h h' ↦ ds h' (hx h)
    rw [Matroid.delete_indep_iff, Matroid.delete_indep_iff, and_iff_left disQ, and_iff_left disD,
      chartsOfUniquePartitions_aux_contract rep P X (Set.disjoint_left.mpr fun _ p x ↦ ps p (hx x)),
      chartsOfUniquePartitions_aux_contract rep C X (Set.disjoint_left.mpr fun _ c x ↦ cs c (hx x))]
    have transfer (L N : BinarySpace E) (same : Binary.project L S = Binary.project N S)
        (free : onto L X) : onto N X := by
      intro y
      obtain ⟨x,mem,agree⟩ := free y
      have read : Binary.restrictCoords (ZMod 2) S x ∈ Binary.project N S := by
        rw [← same]
        exact ⟨x,mem,rfl⟩
      obtain ⟨z,hz,h⟩ := read
      exact ⟨z,hz,fun i hi ↦ (congrFun h ⟨i,hx hi⟩).trans (agree i hi)⟩
    exact ⟨transfer _ _ eq, transfer _ _ eq.symm⟩
  exact ((unique P Q).mp ⟨Set.disjoint_sdiff_right,union,swap⟩).1

private theorem chartsOfUniquePartitions_aux_basis {A : Matrix I E (ZMod 2)}
    (rep : Represents M A) (one : Strip.uniqueOn (Submodule.span _ (Set.range A.row)) S Sᶜ C)
    (minor : (M.contract C).delete D = M') (ground' : M'.E = S) (base : M'.IsBase S₀) :
    M.Indep C ∧ M.IsBase (C ∪ S₀) ∧ chart (Submodule.span _ (Set.range A.row)) (C ∪ S₀) := by
  let U := Submodule.span (ZMod 2) (Set.range A.row)
  have ic : M.Indep C := (chartsOfUniquePartitions_aux_indep rep C).mpr
    ((rankRules U C).2.1.mp (Border.freeRows U S C one))
  have bs := base.isBasis_ground
  rw [ground', ← minor, Matroid.delete_isBasis_iff] at bs
  have b := ic.union_isBasis_union_of_contract_isBasis bs.1
  rw [Set.union_comm S₀, Set.union_comm S] at b
  have full := (rankRules U (C ∪ S)).1.mp (Border.seesTerminals U S C one)
  have rank : finrank (ZMod 2) (Binary.project U (C ∪ S₀)) = finrank (ZMod 2) U :=
    (rep _).symm.trans ((congrArg ENat.toNat b.eRk_eq_eRk).trans ((rep _).trans full))
  have all : finrank (ZMod 2) (Binary.project U Set.univ) = finrank (ZMod 2) U :=
    (rankRules U _).1.mp (fun x _ hx ↦ funext fun i ↦ hx i trivial)
  refine ⟨ic, b.indep.isBase_of_eRk_ge (Set.toFinite _) ?_,
    (rankRules U _).1.mpr rank, (rankRules U _).2.1.mpr
      ((chartsOfUniquePartitions_aux_indep rep _).mp b.indep)⟩
  rw [← M.eRk_univ_eq, ← chartsOfUniquePartitions_aux_cast M Set.univ,
    ← chartsOfUniquePartitions_aux_cast M (C ∪ S₀)]
  exact le_of_eq (congrArg Nat.cast (((rep _).trans all).trans ((rep _).trans rank).symm))

omit [Fintype E] in
private theorem chartsOfUniquePartitions_aux_index (dis : Disjoint C S₀) :
    let e := Sum.elim (Subtype.val : C → E) (Subtype.val : S₀ → E)
    Injective e ∧ Set.range e = C ∪ S₀ := by
  refine ⟨Sum.elim_injective.mpr ⟨Subtype.val_injective, Subtype.val_injective,
    fun i j eq ↦ Set.disjoint_left.mp dis i.property (eq.symm ▸ j.property)⟩, ?_⟩
  ext i
  constructor
  · rintro ⟨(a|b),rfl⟩
    · exact Or.inl a.property
    · exact Or.inr b.property
  · rintro (h|h)
    · exact ⟨.inl ⟨i,h⟩,rfl⟩
    · exact ⟨.inr ⟨i,h⟩,rfl⟩

private theorem chartsOfUniquePartitions_aux_exists {A : Matrix I E (ZMod 2)}
    (rep : Represents M A) (dis : Disjoint C S₀)
    (basis : chart (Submodule.span _ (Set.range A.row)) (C ∪ S₀)) :
    ∃ U, BasisChart M C S₀ U := by
  let U := Submodule.span (ZMod 2) (Set.range A.row)
  let e := Sum.elim (Subtype.val : C → E) (Subtype.val : S₀ → E)
  obtain ⟨inj,ran⟩ := chartsOfUniquePartitions_aux_index dis
  have mem (a) : e a ∈ C ∪ S₀ := ran ▸ Set.mem_range_self a
  choose! v hv unit using (onUnits U _).mp basis.2
  let W := Matrix.of (v ∘ e)
  let L := Submodule.span (ZMod 2) (Set.range W.row)
  have sub : L ≤ U := Submodule.span_le.mpr (by
    rintro _ ⟨a,rfl⟩
    exact hv _ (mem a))
  have free : onto L (C ∪ S₀) := by
    apply (onUnits _ _).mpr
    intro i hi
    obtain ⟨a,rfl⟩ : i ∈ Set.range e := ran.symm ▸ hi
    exact ⟨W.row a, Submodule.subset_span (Set.mem_range_self _), unit _ (mem a)⟩
  have eq : L = U := by
    refine le_antisymm sub ?_
    intro x hx
    obtain ⟨y,hy,agree⟩ := free x
    exact basis.1.agree (sub hy) hx agree ▸ hy
  refine ⟨W, fun X ↦ (rep X).trans ?_, ?_⟩
  · change finrank (ZMod 2) (proj U X) = finrank (ZMod 2) (proj L X)
    rw [eq]
  ext i j
  change v (e i) (e j) = _
  rw [unit _ (mem i) _ (mem j), Matrix.one_apply, inj.eq_iff, show (j = i) ↔ i = j from eq_comm]
  split <;> rfl

omit [Fintype E] in
private theorem chartsOfUniquePartitions_aux_frame
    {A : Matrix (↥C ⊕ ↥S₀) E (ZMod 2)} (rep : BasisChart M C S₀ A)
    (cs : Disjoint C S) (sub : S₀ ⊆ S)
    (basis : chart (Submodule.span _ (Set.range A.row)) (C ∪ S₀)) :
    ∃ v, Border.Frame (Submodule.span _ (Set.range A.row)) S C S₀ v ∧
      (∀ i : C, v i.val = A.row (.inl i)) ∧ ∀ i : S₀, v i.val = A.row (.inr i) := by
  let e := Sum.elim (Subtype.val : C → E) (Subtype.val : S₀ → E)
  obtain ⟨inj,ran⟩ := chartsOfUniquePartitions_aux_index (cs.mono_right sub)
  let v := extend e A.row 0
  have row (i) : v (e i) = A.row i := inj.extend_apply _ _ _
  refine ⟨v, ⟨cs,sub,basis,?_⟩, fun i ↦ row (.inl i), fun i ↦ row (.inr i)⟩
  intro i hi
  obtain ⟨a,rfl⟩ : i ∈ Set.range e := ran.symm ▸ hi
  rw [row]
  refine ⟨Submodule.subset_span (Set.mem_range_self _), ?_⟩
  intro j hj
  obtain ⟨b,rfl⟩ : j ∈ Set.range e := ran.symm ▸ hj
  have h := congrArg (fun F ↦ F a b) rep.2
  rw [inj.eq_iff, show (b = a) ↔ a = b from eq_comm]
  rw [Matrix.one_apply] at h
  by_cases ab : a = b
  · rw [ite_eq_left ab] at h ⊢
    exact h
  · rw [ite_eq_right ab] at h ⊢
    exact h

/-- Lemma D.28 (Charts of unique partitions). Under the hypotheses of Corollary 9.2,
C is independent, every basis S₀ of the minor extends by C, and the resulting basis
chart is bordered. A width w₀ on [Id | A] gives a prefix bound w₀ + 2h on M. -/
theorem chartsOfUniquePartitions {E : Type} [Fintype E] (h : ℕ) (_hh : 1 ≤ h)
    (M M' : Matroid E) (S C D : Set E) (ground : M.E = Set.univ) (ground' : M'.E = S)
    (binary : ∃ (r : ℕ) (U : Matrix (Fin r) E (ZMod 2)), Represents M U)
    (small : S.ncard ≤ h) (unique : UniquePartition M M' S C D) :
    M.Indep C ∧ ∀ S₀ : Set E, M'.IsBase S₀ →
      M.IsBase (C ∪ S₀) ∧ (∃ U, BasisChart M C S₀ U) ∧
      ∀ U, BasisChart M C S₀ U →
        let B := chartBlocks C D S S₀ U
        BorderedChart h B ∧
        ∀ w₀ : ℕ, pathWidth (identityRowSpace B.A) ≤ w₀ → PrefixOrder M (w₀ + 2 * h) := by
  obtain ⟨cd,union,minor⟩ := (unique C D).mpr ⟨rfl,rfl⟩
  have cs : C ⊆ Sᶜ := Set.subset_union_left.trans_eq union
  have ds : D ⊆ Sᶜ := Set.subset_union_right.trans_eq union
  have comp : D = (C ∪ S)ᶜ := by tauto_set
  subst D
  obtain ⟨_,A,rep⟩ := binary
  have one := chartsOfUniquePartitions_aux_unique rep ground unique cs ds minor
  refine ⟨(chartsOfUniquePartitions_aux_indep rep C).mpr
    ((rankRules _ _).2.1.mp (Border.freeRows _ _ _ one)), ?_⟩
  intro S₀ base
  have sub : S₀ ⊆ S := base.subset_ground.trans_eq ground'
  have dis : Disjoint C S := Set.disjoint_left.mpr fun _ h ↦ cs h
  have b := chartsOfUniquePartitions_aux_basis rep one minor ground' base
  refine ⟨b.2.1, chartsOfUniquePartitions_aux_exists rep (dis.mono_right sub) b.2.2, ?_⟩
  intro W hw
  let U := Submodule.span (ZMod 2) (Set.range W.row)
  have oneW := chartsOfUniquePartitions_aux_unique hw.1 ground unique cs ds minor
  obtain ⟨v, frame, left, right⟩ := chartsOfUniquePartitions_aux_frame hw dis sub
    (chartsOfUniquePartitions_aux_basis hw.1 oneW minor ground' base).2.2
  let B := chartBlocks C (C ∪ S)ᶜ S S₀ W
  have entry : (Border.present S C S₀ v).entry = (asChart B).entry :=
    funext fun i ↦ funext fun j ↦ congrFun (left i) j.val
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · simpa only [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq] using
      (Set.ncard_le_ncard (Set.sdiff_subset : S \ S₀ ⊆ S)).trans small
  · simpa only [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq] using
      (Set.ncard_le_ncard sub).trans small
  · intro I J _ _ i j ii ij bad
    apply Border.presentValid U S C S₀ v oneW frame i j ii ij
    obtain ⟨ne,card,det,silent⟩ := bad
    refine ⟨ne,card,?_,?_⟩
    · intro x hx
      apply det
      change Border.evaluate (fun a b ↦ (Border.present S C S₀ v).entry (i a) (j b)) x = 0 at hx
      rw [entry] at hx
      exact hx
    intro t
    obtain ⟨x,hx,zero⟩ := silent t
    refine ⟨x, ?_, ?_⟩
    · change Border.evaluate (fun a b ↦ (Border.present S C S₀ v).entry (i a) (j b)) x =
        fun b ↦ v t.val (j b).val
      rw [entry, right t]
      exact hx
    funext s
    change (∑ a, x a * v (i a).val s.val) = 0
    simp_rw [left]
    by_cases hs : s.val ∈ S₀
    · have hz (a) : W.row (.inl (i a)) s.val = 0 := by
        exact (congrArg (fun F ↦ F (.inl (i a)) (.inr ⟨s.val,hs⟩)) hw.2).trans
          (Matrix.one_apply_ne (by simp))
      exact Finset.sum_eq_zero fun a _ ↦ by rw [hz, mul_zero]
    exact congrFun zero ⟨s.val,s.property,hs⟩
  intro w₀ width
  have w : pathWidth (identityRowSpace B.A) ≤ w₀ := by
    convert width using 1
    congr 1
    exact Subsingleton.elim _ _
  rw [widthChart B] at w
  have le := Border.chartWidth U S C S₀ v frame
  unfold Border.normalized at le w
  rw [entry] at le
  have bound := le.trans (Nat.add_le_add w (Nat.mul_le_mul_left 2 small))
  obtain ⟨e,he⟩ := Binary.linearAtMost_linearWidth U
  have full : (M.eRank).toNat = finrank (ZMod 2) U := by
    rw [← M.eRk_univ_eq, hw.1]
    exact (rankRules U _).1.mp (fun x _ hx ↦ funext fun i ↦ hx i trivial)
  refine ⟨e, fun k ↦ ?_⟩
  dsimp only
  rw [full, hw.1, hw.1]
  exact (he k).trans bound

end
end GroupOptimization.DeltaModularIP
end
