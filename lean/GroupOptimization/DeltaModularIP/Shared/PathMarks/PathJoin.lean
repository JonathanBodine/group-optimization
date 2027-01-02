import GroupOptimization.DeltaModularIP.Shared.PathCube.PathAttach

/-! # Combining local positions of marked endpoints -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PathMarks

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP PathCube
open scoped Classical

variable {ι M α : Type} [Fintype M] {J : Finset ι} {x : ι → M → α} {o : M}
    {r : ℕ} {B : ι → Finset (Fin r)} {X : ι → Finset (Bits r)}

def covers (p q : M → α) := ∃ a b, ∀ m, p m = a ∨ q m = b

def compatible (J : Finset ι) (x : ι → M → α) :=
  ∀ i ∈ J, ∀ j ∈ J, i ≠ j → covers (x i) (x j)

def off (o : M) (f : M → α) : Finset M := {m | f m ≠ f o}

def leaf (J : Finset ι) (x : ι → M → α) (o : M) (i : ι) :=
  ∀ j ∈ J, j ≠ i → ∀ u ∈ off o (x i), ∀ v ∈ off o (x i), x j u = x j v

end GroupOptimization.DeltaModularIP.Shared.PathMarks

end

/-! # A leaf among compatible marked positions -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PathMarks

open Finset
open scoped Classical

variable {M α : Type} [Fintype M]

private def flat (o : M) (f : M → α) :=
  ∀ u ∈ off o f, ∀ v ∈ off o f, f u = f v

private def score (o : M) (f : M → α) : ℕ :=
  2 * (off o f).card + if flat o f then 1 else 0

private theorem mem_off {o u : M} {f : M → α} : u ∈ off o f ↔ f u ≠ f o := by
  simp [off]

private theorem constant_on {o : M} {f g : M → α}
    (cost : score o f ≤ score o g) (h : covers f g) :
    ∀ u ∈ off o f, ∀ v ∈ off o f, g u = g v := by
  obtain ⟨a,b,cover⟩ := h
  intro u hu v hv
  by_cases root : f o = a
  · have forced (w) (hw : w ∈ off o f) : g w = b :=
      (cover w).resolve_left fun eq ↦ mem_off.mp hw (eq.trans root.symm)
    exact (forced u hu).trans (forced v hv).symm
  have gb := (cover o).resolve_left root
  have fixed (w) (hw : w ∈ off o g) : f w = a :=
    (cover w).resolve_right fun eq ↦ mem_off.mp hw (eq.trans gb.symm)
  have sub : off o g ⊆ off o f := fun w hw ↦
    mem_off.mpr fun eq ↦ root (eq.symm.trans (fixed w hw))
  unfold score at cost
  have eq := eq_of_subset_of_card_le sub (by split_ifs at cost <;> omega)
  have ff : flat o f := by
    unfold flat
    rw [← eq]
    exact fun w hw z hz ↦ (fixed w hw).trans (fixed z hz).symm
  have fg : flat o g := by
    by_contra no
    rw [ite_eq_left ff, ite_eq_right no, eq] at cost
    omega
  rw [← eq] at hu hv
  exact fg u hu v hv

theorem exists_leaf :
    open Matrix Module Function in
    open GroupSFM GroupSFM.Machine GroupConstrainedIP PathCube in
    ∀ {ι M α : Type} [Fintype M] (J : Finset ι) (x : ι → M → α), J.Nonempty →
      compatible J x → ∀ o : M, ∃ i ∈ J, leaf J x o i := by
  intro ι M α _ J x ne compat o
  obtain ⟨i, hi, best⟩ := exists_min_image J (fun k ↦ score o (x k)) ne
  exact ⟨i, hi, fun j hj ne ↦ constant_on (best j hj) (compat i hi j hj ne.symm)⟩

end GroupOptimization.DeltaModularIP.Shared.PathMarks

end

namespace GroupOptimization.DeltaModularIP.Shared.PathMarks

open Finset PathCube
open scoped Classical

theorem join_of (endBlock : (
    open Matrix Module Function in
    open GroupSFM GroupSFM.Machine GroupConstrainedIP in
    ∀ {ι M α : Type} [Fintype M] (J : Finset ι) (x : ι → M → α), J.Nonempty →
      compatible J x → ∀ o : M, ∃ i ∈ J, leaf J x o i)) :
    open Matrix Module Function in
    open GroupSFM GroupSFM.Machine GroupConstrainedIP in
    ∀ {ι M : Type} [Fintype M] {r : ℕ} (J : Finset ι) (B : ι → Finset (Fin r))
      (X : ι → Finset (Bits r)) (x : ι → M → Bits r) (o : M),
      (∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (B i) (B j)) →
      (∀ i ∈ J, Shape (B i) (X i)) → (∀ i ∈ J, ∀ m, x i m ∈ X i) →
      (∀ i ∈ J, x i o = 0) → compatible J x →
      ∃ Z, Shape (J.biUnion B) Z ∧ (∀ i ∈ J, ∀ v, link (X i) v → link Z v) ∧
        ∀ m, (∑ i ∈ J, x i m) ∈ Z := by
  intro ι M _ r J B X x o
  induction J using Finset.strongInductionOn with
  | _ J ih =>
  intro dis shape marks root compat
  rcases J.eq_empty_or_nonempty with rfl | ne
  · refine ⟨{0},⟨by simp,?_,?_,by simp⟩,by simp,by simp⟩
    · intro v hv
      rw [mem_singleton.mp hv]
      exact fun _ _ ↦ rfl
    · simp [axes]
  obtain ⟨i,hi,last⟩ := endBlock J x ne compat o
  let K := J.erase i
  have sub : K ⊆ J := erase_subset i J
  obtain ⟨Z,tree,links,positions⟩ := ih K (erase_ssubset hi)
    (fun a ha b hb ↦ dis a (sub ha) b (sub hb))
    (fun a ha ↦ shape a (sub ha)) (fun a ha ↦ marks a (sub ha))
    (fun a ha ↦ root a (sub ha)) (fun a ha b hb ↦ compat a (sub ha) b (sub hb))
  have apart : Disjoint (K.biUnion B) (B i) := by
    refine disjoint_left.mpr fun a ha ↦ ?_
    obtain ⟨j,hj,mem⟩ := mem_biUnion.mp ha
    exact disjoint_left.mp (dis j (sub hj) i hi (mem_erase.mp hj).1) mem
  have site : ∃ u ∈ Z, ∀ m ∈ off o (x i), (∑ j ∈ K, x j m) = u := by
    by_cases live : (off o (x i)).Nonempty
    · obtain ⟨m,hm⟩ := live
      refine ⟨_,positions m,fun t ht ↦ sum_congr rfl fun j hj ↦ ?_⟩
      exact last j (sub hj) (mem_erase.mp hj).1 t ht m hm
    exact ⟨0,tree.root,fun m hm ↦ (live ⟨m,hm⟩).elim⟩
  obtain ⟨u,hu,agree⟩ := site
  obtain ⟨whole,keep⟩ := attach_ok tree (shape i hi) apart u hu
  refine ⟨PathCube.attach Z (X i) u,?_,?_,?_⟩
  · rw [union_comm,← biUnion_insert,show insert i K = J from insert_erase hi] at whole
    exact whole
  · intro j hj v hv
    by_cases eq : j = i
    · subst j
      exact keep v (.inr hv)
    exact keep v (.inl (links j (mem_erase.mpr ⟨eq,hj⟩) v hv))
  · intro m
    rw [← add_sum_erase J (fun j ↦ x j m) hi]
    by_cases hm : m ∈ off o (x i)
    · exact mem_union_right _ (mem_image.mpr ⟨x i m,marks i hi m,by rw [agree m hm]⟩)
    have same : x i m = x i o := by
      by_contra h
      apply hm
      simp [off,h]
    rw [same,root i hi,zero_add]
    exact mem_union_left _ (positions m)

end GroupOptimization.DeltaModularIP.Shared.PathMarks

/-! # Assembling marked trees using pairwise covers -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PathMarks

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP PathCube
open scoped Classical

theorem join_ok :
    ∀ {ι M : Type} [Fintype M] {r : ℕ} (J : Finset ι) (B : ι → Finset (Fin r))
      (X : ι → Finset (Bits r)) (x : ι → M → Bits r) (o : M),
      (∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (B i) (B j)) →
      (∀ i ∈ J, Shape (B i) (X i)) → (∀ i ∈ J, ∀ m, x i m ∈ X i) →
      (∀ i ∈ J, x i o = 0) → compatible J x →
      ∃ Z, Shape (J.biUnion B) Z ∧ (∀ i ∈ J, ∀ v, link (X i) v → link Z v) ∧
        ∀ m, (∑ i ∈ J, x i m) ∈ Z := join_of exists_leaf

end GroupOptimization.DeltaModularIP.Shared.PathMarks

end
