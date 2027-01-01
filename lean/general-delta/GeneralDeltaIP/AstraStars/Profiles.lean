import GeneralDeltaIP.ForestCombine.Results

/-! # Linear size of the forest profile family

Mark the two endpoints of each basis column in each chart difference.
The sets of marked descendants are laminar. Adding one mark can split
at most one nonempty class of rows, and can create a singleton class.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Stars

open Module ForestLift ForestCode Function
open scoped Classical

variable {V E : Type} {T : ForestLift.Tree V} {C : ForestLift.Charts T E}
    {S : Set V} {x y z u v t s : V} {d : ℕ}


def traceAt (T : ForestLift.Tree V) (S : Set V) (t : V) := {w ∈ S | t ∈ T.P w}

def traces (T : ForestLift.Tree V) (S : Set V) :=
  {A : Set V | A.Nonempty ∧ ∃ t, traceAt T S t = A}

theorem chain_eq (hx : t ∈ T.P x) (hy : s ∈ T.P x)
    (eq : T.ht t = T.ht s) : t = s :=
  by_contra fun ne ↦ (T.depth (T.chain hx hy eq.le) ne).ne eq

theorem split_equal (a : t ∈ T.P x) (b : s ∈ T.P x)
    (out : u ∉ T.P x)
    (eq : traceAt T S t = traceAt T S u)
    (ne : (traceAt T S s).Nonempty) (le : T.ht t ≤ T.ht s) :
    traceAt T S t = traceAt T S s := by
  obtain ⟨w,hw⟩ := ne
  have sw := hw.2
  have tw := T.nested sw (T.chain a b le)
  have uw : u ∈ T.P w := (show w ∈ traceAt T S u from eq ▸ ⟨hw.1,tw⟩).2
  have us : s ∈ T.P u := T.chain sw uw
    (le_of_not_ge (fun h ↦ out (T.nested b (T.chain uw sw h))))
  apply Set.Subset.antisymm
  · rw [eq]
    exact fun _ h ↦ ⟨h.1,T.nested h.2 us⟩
  exact fun _ h ↦ ⟨h.1,T.nested h.2 (T.chain a b le)⟩

theorem traces_small [Fintype V] (T : ForestLift.Tree V) (S : Set V) :
    (traces T S).ncard ≤ 2 * S.ncard := by
  have fin := S.toFinite
  induction S, fin using Set.Finite.induction_on with
  | empty =>
    have h : traces T ∅ = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      rintro _ ⟨h,t,rfl⟩
      simp [traceAt] at h
    simp [h]
  | @insert x S out f ih =>
    let A := {d ∈ traces T S | ∃ t ∈ T.P x, traceAt T S t = d}
    let B := {d ∈ traces T S | ∃ t ∉ T.P x, traceAt T S t = d}
    have join : A ∪ B ⊆ traces T S := fun _ h ↦ h.elim And.left And.left
    have small : (A ∩ B).ncard ≤ 1 := by
      apply (Set.ncard_le_one (Set.toFinite _)).mpr
      rintro d ⟨⟨⟨nd,_⟩,t,ht,rfl⟩,_,u,hu,eq⟩ e ⟨⟨⟨ne,_⟩,s,hs,rfl⟩,_,v,hv,eq'⟩
      rcases le_total (T.ht t) (T.ht s) with le|le
      · exact split_equal ht hs hu eq.symm ne le
      exact (split_equal hs ht hv eq'.symm nd le).symm
    have sub : traces T (insert x S) ⊆ insert {x} ((insert x '' A) ∪ B) := by
      rintro _ ⟨nd,t,rfl⟩
      by_cases h : t ∈ T.P x
      · have eq : traceAt T (insert x S) t = insert x (traceAt T S t) := by
          ext y
          by_cases hy : y = x <;> simp [traceAt,hy,h]
        rw [eq]
        by_cases ne : (traceAt T S t).Nonempty
        · exact .inr (.inl ⟨_,⟨⟨ne,t,rfl⟩,t,h,rfl⟩,rfl⟩)
        left
        simp [Set.not_nonempty_iff_eq_empty.mp ne]
      have eq : traceAt T (insert x S) t = traceAt T S t := by
        ext y
        by_cases hy : y = x <;> simp [traceAt,hy,h,out]
      rw [eq] at nd ⊢
      exact .inr (.inr ⟨⟨nd,t,rfl⟩,t,h,rfl⟩)
    have x1 := (Set.ncard_le_ncard sub).trans (Set.ncard_insert_le ..)
    have x2 := Set.ncard_union_le (insert x '' A) B
    have x3 : (insert x '' A).ncard ≤ A.ncard := Set.ncard_image_le
    have x4 := Set.ncard_union_add_ncard_inter A B
    have x5 := (Set.ncard_le_ncard join).trans ih
    rw [Set.ncard_insert_of_notMem out]
    omega

structure Samples (C : ForestLift.Charts T E) (S : Set V) : Prop where
  equal : ∀ t s, traceAt T S t = traceAt T S s → (∀ i, C.A i t = C.A i s) →
    ∀ i j e, C.gap i j e t = C.gap i j e s
  blank : ∀ t, traceAt T S t = ∅ → ∀ i j e, C.gap i j e t = 0

theorem choose_samples [Fintype V] [Fintype E] (close : C.Close d) :
    ∃ S : Set V, S.ncard ≤ 18 * d ∧ Samples C S := by
  let I := View × View
  let F (i : I) := C.gap i.1 i.2
  choose B _ _ spans ind using fun i : I ↦ exists_linearIndepOn_extension
    (linearIndepOn_empty ℚ (F i)) (Set.empty_subset Set.univ)
  have bound (i : I) : (B i).toFinset.card ≤ d := by
    have hi : LinearIndependent ℚ (F i ∘ (Subtype.val : B i → E)) := ind i
    rw [Set.toFinset_card,← finrank_span_eq_card hi,Set.range_comp,Subtype.range_coe]
    exact (Submodule.finrank_mono (Submodule.span_mono (Set.image_subset_range _ _))).trans
      (close i.1 i.2)
  let b := Finset.univ.biUnion (fun i ↦ (B i).toFinset)
  let S := (b.image C.u ∪ b.image C.v : Finset V)
  have cost : b.card ≤ 9*d := by
    apply Finset.card_biUnion_le_card_mul _ _ _ (fun i _ ↦ bound i) |>.trans
    simp [I,View]
  have sub (i : I) (e) (h : e ∈ B i) : C.u e ∈ S ∧ C.v e ∈ S := by
    have he : e ∈ b := Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Set.mem_toFinset.mpr h⟩
    exact ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ he),
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ he)⟩
  have span (i : I) (e) : F i e ∈ Submodule.span ℚ (F i '' B i) :=
    spans i (Set.mem_image_of_mem (F i) (Set.mem_univ e))
  refine ⟨S,?_,?_,?_⟩
  · rw [Set.ncard_coe_finset]
    exact (Finset.card_union_le ..).trans ((Nat.add_le_add Finset.card_image_le
      Finset.card_image_le).trans (by omega))
  · intro t s eq sig i j e
    have same (v) (hv : v ∈ S) : t ∈ T.P v ↔ s ∈ T.P v :=
      ⟨fun h ↦ (show v ∈ traceAt T S s from eq ▸ ⟨hv,h⟩).2,
       fun h ↦ (show v ∈ traceAt T S t from eq.symm ▸ ⟨hv,h⟩).2⟩
    let m := (LinearMap.proj t : (V → ℚ) →ₗ[ℚ] ℚ) - (LinearMap.proj s : (V → ℚ) →ₗ[ℚ] ℚ)
    have h : Submodule.span ℚ (F (i,j) '' B (i,j)) ≤ LinearMap.ker m := by
      apply Submodule.span_le.mpr
      rintro _ ⟨a,ha,rfl⟩
      obtain ⟨l,r⟩ := sub _ _ ha
      apply LinearMap.mem_ker.mpr
      change C.gap i j a t - C.gap i j a s = 0
      simp only [Charts.gap,delta]
      split <;> simp [column,term,mark,sig,same _ l,same _ r]
    exact sub_eq_zero.mp (show C.gap i j e t - C.gap i j e s = 0 from
      LinearMap.mem_ker.mp (h (span (i,j) e)))
  intro t eq i j e
  have off (v) (hv : v ∈ S) : t ∉ T.P v := fun h ↦
    (show v ∈ (∅ : Set V) from eq ▸ (show v ∈ traceAt T S t from ⟨hv,h⟩))
  have h : Submodule.span ℚ (F (i,j) '' B (i,j)) ≤
      LinearMap.ker (LinearMap.proj t : (V → ℚ) →ₗ[ℚ] ℚ) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a,ha,rfl⟩
    obtain ⟨l,r⟩ := sub _ _ ha
    apply LinearMap.mem_ker.mpr
    change C.gap i j a t = 0
    simp only [Charts.gap,delta]
    split <;> simp [column,term,mark,off _ l,off _ r]
  exact LinearMap.mem_ker.mp (h (span (i,j) e))

end GroupOptimization.GeneralDeltaIP.Astra.Stars
