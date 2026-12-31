import GeneralDeltaIP.PortDetection.Basic

/-! # Propagation from atoms detected by a proper subspace -/

namespace GroupOptimization.GeneralDeltaIP.PortSign

open Function
open scoped Classical

variable {ι : Type} [Fintype ι] {K H R : Submodule ℚ (ι → ℚ)} {a b : ι → ℚ}

namespace DetectionProof

/-- For an outside atom with minimal support away from b, every outside
word on the union must use the entire part away from b. -/
private theorem full (ha : atom K a) (meet : (support a ∩ support b).Nonempty)
    (least : ∀ c, atom K c → c ∉ H → (support c ∩ support b).Nonempty →
      (support a \ support b).ncard ≤ (support c \ support b).ncard)
    (z) (hz : z ∈ K) (sz : support z ⊆ support a ∪ support b) (out : z ∉ H) :
    support a \ support b ⊆ support z := by
  obtain ⟨c,hc,nc,sc⟩ := inside hz out
  have sub := sc.trans sz
  have touch : (support c ∩ support b).Nonempty := by
    by_contra no
    have le : support c ⊆ support a := fun i hi ↦
      (sub hi).resolve_right fun hb ↦ no ⟨i,hi,hb⟩
    obtain ⟨t,rfl⟩ := ha.2.2 c hc.1 le
    have nt : t ≠ 0 := fun e ↦ hc.2.1 (by rw [e,zero_smul])
    obtain ⟨i,hi,hb⟩ := meet
    exact no ⟨i,mul_ne_zero nt hi,hb⟩
  have sub' : support c \ support b ⊆ support a \ support b :=
    fun _ h ↦ ⟨(sub h.1).resolve_right h.2,h.2⟩
  rw [← Set.eq_of_subset_of_ncard_le sub' (least c hc nc touch)]
  exact fun _ h ↦ sc h.1

private theorem propagate (known : ∀ x, atom K x → x ∉ H → x ∈ R)
    (hb : atom K b) (someMeet : ∃ x, atom K x ∧ x ∉ H ∧
        (support x ∩ support b).Nonempty) : b ∈ R := by
  by_cases old : b ∈ H
  swap
  · exact known b hb old
  let F : Set (Set ι) := {D | ∃ x, atom K x ∧ x ∉ H ∧ (support x ∩ support b).Nonempty ∧
    support x \ support b = D}
  have ne : F.Nonempty := by
    obtain ⟨x,hx,nx,h⟩ := someMeet
    exact ⟨_,x,hx,nx,h,rfl⟩
  obtain ⟨_,⟨a,ha,na,touch,rfl⟩,least⟩ := Set.exists_min_image F Set.ncard F.toFinite ne
  have all := full (H := H) ha touch fun c hc nc m ↦ least _ ⟨c,hc,nc,m,rfl⟩
  have outside : (support a \ support b).Nonempty := by
    by_contra no
    have le : support a ⊆ support b := fun i hi ↦ by_contra fun h ↦ no ⟨i,hi,h⟩
    obtain ⟨u,hu⟩ := hb.2.2 a ha.1 le
    exact na (hu.symm ▸ H.smul_mem u old)
  obtain ⟨i,ai,bi⟩ := touch
  let w := a - (a i / b i) • b
  have wk : w ∈ K := K.sub_mem ha.1 (K.smul_mem _ hb.1)
  have wn : w ∉ H := fun h ↦ na (by
    simpa only [w,sub_add_cancel] using H.add_mem h (H.smul_mem (a i / b i) old))
  have sw : support w ⊆ support a ∪ support b := supp Set.subset_union_right Set.subset_union_left _
  obtain ⟨c,hc,nc,sc⟩ := inside wk wn
  have ci : c i = 0 := by_contra fun h ↦ sc h
    (sub_eq_zero.mpr (div_mul_cancel₀ _ (show b i ≠ 0 from bi)).symm)
  obtain ⟨t,ht⟩ := proportional outside all hc.1 (sc.trans sw) nc ha.1 Set.subset_union_left
  have small : support (a - t • c) ⊆ support b := by
    intro j hj
    by_contra no
    have aj : j ∈ support a :=
      (supp (sc.trans sw) Set.subset_union_left t hj).resolve_right no
    exact hj (sub_eq_zero.mpr (ht j ⟨aj,no⟩))
  obtain ⟨u,hu⟩ := hb.2.2 _ (K.sub_mem ha.1 (K.smul_mem t hc.1)) small
  have nz : u ≠ 0 := by
    intro zero
    exact ai (by simpa [zero,ci] using congrFun hu i)
  apply (R.smul_mem_iff nz).mp
  rw [← hu]
  exact R.sub_mem (known a ha na) (R.smul_mem _ (known c hc nc))

end DetectionProof

open DetectionProof

theorem detection : Detection := by
  intro ι _ K H R conn lt known
  let X : Set ι := {i | ∃ a, atom K a ∧ a ∉ H ∧ i ∈ support a}
  have hit (b : ι → ℚ) (h : (support b ∩ X).Nonempty) :
      ∃ a, atom K a ∧ a ∉ H ∧ (support a ∩ support b).Nonempty := by
    obtain ⟨i,hi,a,ha,na,ia⟩ := h
    exact ⟨a,ha,na,i,ia,hi⟩
  have closed : K ≤ inactive K X := by
    apply of_atoms
    intro b hb
    by_cases yes : (support b ∩ X).Nonempty
    · refine propagate ?_ hb (hit b yes)
      intro a ha na
      refine ⟨ha.1,?_⟩
      have eq : X.indicator a = a := by
        funext i
        by_cases hi : i ∈ X
        · exact Set.indicator_of_mem hi _
        have hz : a i = 0 := by_contra fun ne ↦ hi ⟨a,ha,na,ne⟩
        rw [Set.indicator_of_notMem hi,hz]
      exact eq.symm ▸ ha.1
    refine ⟨hb.1,?_⟩
    have eq : X.indicator b = 0 := by
      funext i
      by_cases hi : i ∈ X
      · rw [Set.indicator_of_mem hi]
        exact by_contra fun ne ↦ yes ⟨i,ne,hi⟩
      exact Set.indicator_of_notMem hi _
    rw [eq]
    exact K.zero_mem
  rcases conn X (fun x hx ↦ (closed hx).2) with empty|all
  · obtain ⟨a,ha,na⟩ := detect lt
    obtain ⟨i,hi⟩ := Function.ne_iff.mp ha.2.1
    have mem : i ∈ X := ⟨a,ha,na,hi⟩
    exact absurd (empty ▸ mem) (Set.notMem_empty i)
  apply of_atoms
  intro b hb
  refine propagate known hb (hit b ?_)
  rw [all,Set.inter_univ]
  exact Function.ne_iff.mp hb.2.1

end GroupOptimization.GeneralDeltaIP.PortSign
