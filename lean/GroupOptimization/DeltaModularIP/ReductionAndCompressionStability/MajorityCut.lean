import GroupOptimization.DeltaModularIP.ReductionAndCompressionStability.DeviceNormalForm
import GroupOptimization.DeltaModularIP.ReductionAndCompressionStability.Extraction
import GroupOptimization.DeltaModularIP.ReductionAndCompressionStability.MajorityCutHelpers

noncomputable section

namespace GroupOptimization.DeltaModularIP.Reduction

open Module Function
open GroupOptimization.DeltaModularIP renaming pin → cleared
open scoped Classical

variable {E C F T : Type}

/-! ## Statements -/

open Shared

private theorem majorityCut_aux_single {I L : Set F} {S A : Set E} {j : F}
    (vote : j ∈ L ↔ j ∈ I) (side : ∀ e ∈ A, e ∈ S ↔ j ∈ I) :
    FollowsMajority I S L A {j} := by
  by_cases h : j ∈ I
  · refine .inl ⟨fun e he ↦ (side e he).mpr h, Set.singleton_subset_iff.mpr (vote.mpr h), ?_⟩
    rw [Set.sdiff_eq_empty.mpr (Set.singleton_subset_iff.mpr h), Set.ncard_empty]
    exact Nat.zero_le _
  refine .inr ⟨fun e he he' ↦ h ((side e he).mp he'),
    Set.singleton_subset_iff.mpr (fun hj ↦ h (vote.mp hj)), ?_⟩
  rw [Set.disjoint_iff_inter_eq_empty.mp (Set.disjoint_singleton_left.mpr h), Set.ncard_empty]
  exact Nat.zero_le _

private theorem majorityCut_aux_choose [Fintype E] (D : Compression E F) (I : Set F) :
    ∃ S L, MajorityAssignment D I S L := by
  let label := fun i (j : (D.device i).marks) ↦ D.coord (.inr ⟨i, j⟩)
  have localize (i) : ∃ (P : Set (deviceSet D i)) (R : Set (D.device i).marks),
      ∀ S L, (∀ e : deviceSet D i, e.val ∈ S ↔ e ∈ P) →
        (∀ j, label i j ∈ L ↔ j ∈ R) →
        ((D.device i).marks.ncard ≠ 2 ∧
          FollowsMajority I S L (deviceSet D i) (Set.range (label i))) ∨
        ∃ (a b : (D.device i).marks) (A : Set (deviceSet D i)), a ≠ b ∧
          (D.device i).marks = {a.val, b.val} ∧ ProductOfFactors (D.device i) a.val b.val A ∧
          FollowsMajority I S L (Subtype.val '' A) {label i a} ∧
          FollowsMajority I S L (Subtype.val '' Aᶜ) {label i b} := by
    by_cases two : (D.device i).marks.ncard = 2
    · obtain ⟨a, b, ne, eq⟩ := Set.ncard_eq_two.mp two
      let l : (D.device i).marks := ⟨a, by simp [eq]⟩
      let r : (D.device i).marks := ⟨b, by simp [eq]⟩
      obtain ⟨N⟩ := deviceNormalForm (D.device i)
      obtain ⟨A, _, _, prod⟩ := (extraction _ N).2 a b ne eq
      refine ⟨{e | if e ∈ A then label i l ∈ I else label i r ∈ I}, label i ⁻¹' I,
        fun S L side vote ↦ .inr ⟨l, r, A, fun h ↦ ne (congrArg Subtype.val h), eq, prod,
          majorityCut_aux_single (vote l) ?_, majorityCut_aux_single (vote r) ?_⟩⟩
      · rintro _ ⟨e, he, rfl⟩
        exact (side e).trans (iff_of_eq (ite_eq_left he))
      rintro _ ⟨e, he, rfl⟩
      exact (side e).trans (iff_of_eq (ite_eq_right he))
    let J := Set.range (label i)
    rcases le_total (J \ I).ncard (J ∩ I).ncard with h | h
    · refine ⟨Set.univ, Set.univ, fun S L side vote ↦ .inl ⟨two, .inl
        ⟨fun e he ↦ (side ⟨e, he⟩).mpr trivial, ?_, h⟩⟩⟩
      rintro _ ⟨j, rfl⟩
      exact (vote j).mpr trivial
    refine ⟨∅, ∅, fun S L side vote ↦ .inl ⟨two, .inr
      ⟨fun e he he' ↦ (side ⟨e, he⟩).mp he', ?_, h⟩⟩⟩
    rintro _ ⟨j, rfl⟩ h'
    exact (vote j).mp h'
  choose P R localize using localize
  let S := {e | if h : D.tag e = none then D.coord (.inl ⟨e, h⟩) ∈ I else
    ∃ i, e ∈ Subtype.val '' P i}
  let L := {j | Sum.elim (fun e ↦ D.coord (.inl e) ∈ I) (fun x ↦ x.2 ∈ R x.1) (D.coord.symm j)}
  exact ⟨S, L, fun e ↦ majorityCut_aux_single (by simp [L]) (by
    rintro _ rfl
    simp [S, e.property]), fun i ↦ localize i S L (by
      intro e
      have tag : D.tag e.val = some i := e.property
      simp only [S, Set.mem_ofPred_eq, show D.tag e.val ≠ none by simp [tag], ↓reduceDIte]
      constructor
      · rintro ⟨j, x, hx, eq⟩
        have same : j = i := Option.some.inj ((show D.tag x.val = some j from x.property).symm.trans
          ((congrArg D.tag eq).trans tag))
        subst j
        exact (show x = e from Subtype.ext eq) ▸ hx
      exact fun h ↦ ⟨i, e, h, rfl⟩) (fun j ↦ by simp [L, label])⟩

private theorem majorityCut_aux_flip {I L J : Set F} {S A : Set E}
    (h : FollowsMajority I S L A J) : FollowsMajority Iᶜ Sᶜ Lᶜ A J := by
  have eq : J \ Iᶜ = J ∩ I := by ext; simp
  rw [FollowsMajority, eq, compl_compl, compl_compl]
  exact h.symm

private theorem majorityCut_aux_compl {D : Compression E F} {I L : Set F} {S : Set E}
    (h : MajorityAssignment D I S L) : MajorityAssignment D Iᶜ Sᶜ Lᶜ := by
  refine ⟨fun e ↦ majorityCut_aux_flip (h.untouched e), fun i ↦ ?_⟩
  rcases h.devices i with ⟨ne, one⟩ | ⟨a, b, A, ne, eq, prod, left, right⟩
  · exact .inl ⟨ne, majorityCut_aux_flip one⟩
  exact .inr ⟨a, b, A, ne, eq, prod, majorityCut_aux_flip left, majorityCut_aux_flip right⟩

/-- Physical words paired with their compatible compressed witnesses. -/
private def majorityCut_aux_pairs (D : Compression E F) (Vbar : BinarySpace F) :
    Submodule (ZMod 2) ((E → ZMod 2) × (F → ZMod 2)) where
  carrier := {w | w.2 ∈ Vbar ∧ (∀ e, w.2 (D.coord (.inl e)) = w.1 e.val) ∧
    ∀ i, ∃ z, (z, fun e ↦ w.1 e.val) ∈ (D.device i).rel ∧
      ∀ j : (D.device i).marks, w.2 (D.coord (.inr ⟨i, j⟩)) = j.val z}
  zero_mem' := ⟨Vbar.zero_mem, fun _ ↦ rfl, fun i ↦ ⟨0, (D.device i).rel.zero_mem,
    fun j ↦ (map_zero j.val).symm⟩⟩
  add_mem' := by
    rintro x y ⟨hx, fx, gx⟩ ⟨hy, fy, gy⟩
    refine ⟨Vbar.add_mem hx hy, fun e ↦ congrArg₂ (· + ·) (fx e) (fy e), fun i ↦ ?_⟩
    obtain ⟨z, hz, eq⟩ := gx i
    obtain ⟨u, hu, eq'⟩ := gy i
    exact ⟨z + u, (D.device i).rel.add_mem hz hu, fun j ↦
      (congrArg₂ (· + ·) (eq j) (eq' j)).trans (map_add _ _ _).symm⟩
  smul_mem' := by
    rintro c x ⟨hx, fx, gx⟩
    refine ⟨Vbar.smul_mem c hx, fun e ↦ congrArg (c • ·) (fx e), fun i ↦ ?_⟩
    obtain ⟨z, hz, eq⟩ := gx i
    exact ⟨c • z, (D.device i).rel.smul_mem c hz, fun j ↦
      (congrArg (c • ·) (eq j)).trans (map_smul _ _ _).symm⟩

private theorem majorityCut_aux_split [Fintype F] {V : BinarySpace E} {Vbar : BinarySpace F}
    {D : Compression E F} (compression : D.Realizes V Vbar) {I L : Set F} {S : Set E}
    (h : MajorityAssignment D I S L) {x : E → ZMod 2} {y : F → ZMod 2}
    (pair : (x, y) ∈ majorityCut_aux_pairs D Vbar)
    (hy : y ∈ Shared.Device.Cuts.sides Vbar I) :
    x ∈ Shared.Device.Cuts.sides V S := by
  obtain ⟨w, hw, v, hv, sum⟩ := Submodule.mem_sup.mp hy
  have sw := majorityCut_aux_support compression h hw
  have sv := majorityCut_aux_support compression (majorityCut_aux_compl h) hv
  have left (j) (hj : j ∈ L) : w j = y j := by
    have zero : v j = 0 := by_contra fun nz ↦ sv nz hj
    rw [← sum, Pi.add_apply, zero, add_zero]
  have right (j) (hj : j ∉ L) : w j = 0 := by_contra fun nz ↦ hj (sw nz)
  obtain ⟨mem, fixed, localize⟩ := pair
  have hx := (compression.2 x).mpr ⟨y, mem, fixed, localize⟩
  have keep : S.indicator x ∈ V := by
    refine (compression.2 _).mpr ⟨w, (Pair.mem_onSet.mp hw).1, fun e ↦ ?_, fun i ↦ ?_⟩
    · obtain ⟨vote, side⟩ := majorityCut_aux_vote (h.untouched e)
      by_cases he : e.val ∈ S
      · rw [Set.indicator_of_mem he]
        exact (left _ (vote.mpr ((side _ rfl).mp he))).trans (fixed e)
      rw [Set.indicator_of_notMem he]
      exact right _ (fun k ↦ he ((side _ rfl).mpr (vote.mp k)))
    obtain ⟨u, hu, eq⟩ := localize i
    rcases h.devices i with ⟨_, ⟨sub, sub', _⟩ | ⟨sub, sub', _⟩⟩ |
        ⟨a, b, A, _, _, prod, l, r⟩
    · refine ⟨u, ?_, fun j ↦ (left _ (sub' ⟨j, rfl⟩)).trans (eq j)⟩
      have val : (fun e : {e // D.tag e = some i} ↦ S.indicator x e.val) = fun e ↦ x e.val :=
        funext fun e ↦ Set.indicator_of_mem (sub e.property) _
      rw [val]
      exact hu
    · refine ⟨0, ?_, fun j ↦ (right _ (sub' ⟨j, rfl⟩)).trans (map_zero _).symm⟩
      have val : (fun e : {e // D.tag e = some i} ↦ S.indicator x e.val) = 0 :=
        funext fun e ↦ Set.indicator_of_notMem (sub e.property) _
      rw [val]
      exact (D.device i).rel.zero_mem
    obtain ⟨z, hz⟩ := compression.1 w (Pair.mem_onSet.mp hw).1 i
    have join (j : (D.device i).marks) (B : Set (deviceSet D i))
        (vote : FollowsMajority I S L (Subtype.val '' B) {D.coord (.inr ⟨i, j⟩)}) :
        ∃ z' x', (z', x') ∈ (D.device i).rel ∧ j.val z' = j.val z ∧
          Set.EqOn x' (fun e ↦ S.indicator x e.val) B := by
      rcases vote with ⟨sub, sub', _⟩ | ⟨sub, sub', _⟩
      · exact ⟨u, _, hu, (eq j).symm.trans ((left _ (sub' rfl)).symm.trans (hz j)),
          fun e he ↦ (Set.indicator_of_mem (sub ⟨e, he, rfl⟩) _).symm⟩
      exact ⟨0, 0, (D.device i).rel.zero_mem,
        (map_zero _).trans ((right _ (sub' rfl)).symm.trans (hz j)),
        fun e he ↦ (Set.indicator_of_notMem (sub ⟨e, he, rfl⟩) _).symm⟩
    exact ⟨z, (prod z _).mpr ⟨join a A l, join b Aᶜ r⟩, hz⟩
  refine Submodule.mem_sup.mpr ⟨_, Pair.mem_onSet.mpr ⟨keep, Set.support_indicator_subset⟩,
    x - S.indicator x, Pair.mem_onSet.mpr ⟨V.sub_mem hx keep, ?_⟩, add_sub_cancel _ _⟩
  intro e he h'
  exact he (by simp [Set.indicator_of_mem h'])

/-- B.7, majority assignment (a). Every compressed cut admits an assignment.
For every such assignment the physical cut has at most the compressed order. -/
theorem majorityCut [Fintype E] [Fintype F] (V : BinarySpace E) (Vbar : BinarySpace F)
    (D : Compression E F) (compression : D.Realizes V Vbar) (I : Set F) :
    (∃ S L, MajorityAssignment D I S L) ∧
    ∀ S L, MajorityAssignment D I S L → conn V S ≤ conn Vbar I := by
  refine ⟨majorityCut_aux_choose D I, fun S L h ↦ ?_⟩
  let W := majorityCut_aux_pairs D Vbar
  let p := LinearMap.fst (ZMod 2) (E → ZMod 2) (F → ZMod 2)
  let q := LinearMap.snd (ZMod 2) (E → ZMod 2) (F → ZMod 2)
  have proj : W.map p = V := by
    ext x
    rw [compression.2]
    constructor
    · rintro ⟨⟨x, y⟩, mem, rfl⟩
      exact ⟨y, mem⟩
    rintro ⟨y, mem⟩
    exact ⟨(x, y), mem, rfl⟩
  have sub : W.map q ≤ Vbar := by
    rintro _ ⟨w, hw, rfl⟩
    exact hw.1
  let A := Shared.Device.Cuts.sides V S
  let B := Shared.Device.Cuts.sides Vbar I
  have rank {T : Type} [Fintype T] (X : BinarySpace T) (Z : Set T) :
      finrank (ZMod 2) (X.map (Shared.Device.Cuts.sides X Z).mkQ) = conn X Z := by
    have le : Shared.Device.Cuts.sides X Z ≤ X := sup_le
      (fun _ hx ↦ (Pair.mem_onSet.mp hx).1) (fun _ hx ↦ (Pair.mem_onSet.mp hx).1)
    have r := Binary.finrank_map_add_finrank_inf_ker X
      (Shared.Device.Cuts.sides X Z).mkQ
    rw [Submodule.ker_mkQ, inf_eq_right.mpr le] at r
    rw [conn_eq]
    exact Nat.add_right_cancel (r.trans (Shared.Device.Cuts.rank X Z).symm)
  have le : W ⊓ LinearMap.ker (B.mkQ.comp q) ≤ W ⊓ LinearMap.ker (A.mkQ.comp p) := by
    rintro ⟨x, y⟩ ⟨mem, zero⟩
    exact ⟨mem, LinearMap.mem_ker.mpr ((Submodule.Quotient.mk_eq_zero A).mpr
      (majorityCut_aux_split compression h mem
        ((Submodule.Quotient.mk_eq_zero B).mp (LinearMap.mem_ker.mp zero))))⟩
  have r₁ := Binary.finrank_map_add_finrank_inf_ker W (A.mkQ.comp p)
  have r₂ := Binary.finrank_map_add_finrank_inf_ker W (B.mkQ.comp q)
  have cmp := Submodule.finrank_mono le
  have bound := Submodule.finrank_mono (Submodule.map_mono (f := B.mkQ) sub)
  rw [Submodule.map_comp, proj] at r₁
  rw [Submodule.map_comp] at r₂
  rw [← rank V S, ← rank Vbar I]
  change finrank (ZMod 2) (V.map A.mkQ) ≤ finrank (ZMod 2) (Vbar.map B.mkQ)
  omega

end GroupOptimization.DeltaModularIP.Reduction
end
