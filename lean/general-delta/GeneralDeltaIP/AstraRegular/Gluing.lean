import GeneralDeltaChallenges.AstraRegularGluing
import GeneralDeltaIP.PathMarks.Results

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Regular

open Finset PathCube PathMarks
open scoped Classical

namespace Glue

variable {ι M : Type} [Fintype M] {r : ℕ}

private theorem rooted (J : Finset ι) (B : ι → Finset (Fin r))
    (X : ι → Finset (Bits r)) (x : ι → M → Bits r) (o : M) :
    (∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (B i) (B j)) →
    (∀ i ∈ J, Shape (B i) (X i)) → (∀ i ∈ J, ∀ m, x i m ∈ X i) →
    (∀ i ∈ J, x i o = 0) → compatible J x →
    ∃ Z, Shape (J.biUnion B) Z ∧
      (∀ i ∈ J, ∃ u, keep (B i) u = 0 ∧ ∀ v ∈ X i, v + u ∈ Z) ∧
      ∀ m, (∑ i ∈ J, x i m) ∈ Z := by
  induction J using Finset.strongInductionOn with
  | _ J ih =>
  intro dis shape marks root compat
  rcases J.eq_empty_or_nonempty with rfl | ne
  · refine ⟨{0},⟨by simp,?_,?_,by simp⟩,by simp,by simp⟩
    · intro v hv
      rw [mem_singleton.mp hv]
      exact fun _ _ ↦ rfl
    · simp [axes]
  obtain ⟨i,hi,last⟩ := exists_leaf J x ne compat o
  let K := J.erase i
  have sub : K ⊆ J := erase_subset i J
  obtain ⟨Z,tree,offsets,positions⟩ := ih K (erase_ssubset hi)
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
  obtain ⟨whole,_⟩ := attach_ok tree (shape i hi) apart u hu
  refine ⟨PathCube.attach Z (X i) u,?_,?_,?_⟩
  · rw [union_comm,← biUnion_insert,show insert i K = J from insert_erase hi] at whole
    exact whole
  · intro j hj
    by_cases eq : j = i
    · subst j
      exact ⟨u,keep_disjoint apart.symm (tree.bounds u hu),
        fun v hv ↦ mem_union_right _ (mem_image.mpr ⟨v,hv,rfl⟩)⟩
    obtain ⟨w,zero,hw⟩ := offsets j (mem_erase.mpr ⟨eq,hj⟩)
    exact ⟨w,zero,fun v hv ↦ mem_union_left _ (hw v hv)⟩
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


private theorem move {S : Finset (Fin r)} {X : Finset (Bits r)}
    (tree : Shape S X) {v} (mem : v ∈ X) : Shape S (X.image (· - v)) := by
  refine ⟨mem_image.mpr ⟨v,mem,sub_self _⟩,?_,?_,card_image_le.trans tree.size⟩
  · intro u hu
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
    intro i hi
    simp [tree.bounds x hx i hi,tree.bounds v mem i hi]
  intro i hi
  obtain ⟨x,hx,y,hy,eq⟩ := tree.steps i hi
  exact ⟨_,mem_image.mpr ⟨x,hx,rfl⟩,_,mem_image.mpr ⟨y,hy,rfl⟩,by simpa using eq⟩

theorem based (J : Finset ι) (B : ι → Finset (Fin r))
    (X : ι → Finset (Bits r)) (x : ι → M → Bits r) (o : M)
    (dis : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (B i) (B j))
    (shape : ∀ i ∈ J, Shape (B i) (X i)) (marks : ∀ i ∈ J, ∀ m, x i m ∈ X i)
    (compat : compatible J x) :
    ∃ (Z : Finset (Bits r)) (y : M → Bits r),
      Shape (J.biUnion B) Z ∧ (∀ m, y m ∈ Z) ∧
      ∀ i ∈ J, ∃ u, (∀ v ∈ X i, v + u ∈ Z) ∧
        ∀ m, keep (B i) (y m - (x i m + u)) = 0 := by
  let Y := fun i ↦ (X i).image (· - x i o)
  let a := fun i m ↦ x i m - x i o
  have trees (i) (hi : i ∈ J) : Shape (B i) (Y i) := move (shape i hi) (marks i hi o)
  have sites (i) (hi : i ∈ J) (m) : a i m ∈ Y i := mem_image.mpr ⟨_,marks i hi m,rfl⟩
  have ok : compatible J a := by
    intro i hi j hj ne
    obtain ⟨p,q,h⟩ := compat i hi j hj ne
    exact ⟨p - x i o,q - x j o,fun m ↦ (h m).imp (fun e ↦ by simp [a,e]) (fun e ↦ by simp [a,e])⟩
  obtain ⟨Z,tree,offset,flags⟩ := rooted J B Y a o dis trees sites (by simp [a]) ok
  refine ⟨Z,_,tree,flags,?_⟩
  intro i hi
  obtain ⟨u,off,embed⟩ := offset i hi
  refine ⟨- x i o + u,fun v hv ↦ ?_,fun m ↦ ?_⟩
  · rw [← add_assoc,← sub_eq_add_neg]
    exact embed _ (mem_image.mpr ⟨v,hv,rfl⟩)
  rw [← add_assoc,← sub_eq_add_neg,← add_sum_erase J (fun j ↦ a j m) hi]
  change keep (B i) (a i m + _ - (a i m + u)) = 0
  rw [add_sub_add_left_eq_sub,keep_sub,off,sub_zero,← keep_zero (B i),keep_congr]
  intro j hj
  change (LinearMap.proj j : Bits r →ₗ[ZMod 2] ZMod 2) (∑ k ∈ J.erase i, a k m) = 0
  rw [map_sum]
  exact sum_eq_zero fun k hk ↦ (trees k (mem_erase.mp hk).2).bounds _ (sites k (mem_erase.mp hk).2 m)
    j (disjoint_left.mp (dis i hi k (mem_erase.mp hk).2 (mem_erase.mp hk).1.symm) hj)

end Glue

theorem gluing : Gluing := by
  intro ι M _ r J B X x dis shape marks compat
  cases isEmpty_or_nonempty M with
  | inr h => exact Glue.based J B X x h.some dis shape marks compat
  | inl h =>
    obtain ⟨Z,_,tree,_,sites⟩ := Glue.based J B X (fun _ (_ : Unit) ↦ 0) () dis shape
      (fun i hi _ ↦ (shape i hi).root) (fun _ _ _ _ _ ↦ ⟨0,0,by simp⟩)
    refine ⟨Z,fun _ ↦ 0,tree,fun m ↦ isEmptyElim m,fun i hi ↦ ?_⟩
    obtain ⟨u,mem,_⟩ := sites i hi
    exact ⟨u,mem,fun m ↦ isEmptyElim m⟩

end GroupOptimization.GeneralDeltaIP.Astra.Regular
