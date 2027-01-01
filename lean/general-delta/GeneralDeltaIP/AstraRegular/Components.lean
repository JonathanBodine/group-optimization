import GeneralDeltaChallenges.AstraRegularComponents
import GeneralDeltaIP.RepairUnits.Results
import GeneralDeltaIP.RepairChart.Results
import GeneralDeltaIP.CliqueComponents.Split
import GeneralDeltaIP.CliqueTogether.Results
import GeneralDeltaIP.CliqueSection.Results

/-! # Coordinate charts and induced paths of overlapping rows -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Regular

open Relations Function PairRepair Clique
open scoped Classical

namespace Rows

variable {E : Type} [Fintype E] {U : Space E} {B S : Set E} {r : E → Bits E}
  {x : Bits E} {i : E}

private theorem one : ∀ t : ZMod 2, t ≠ 0 → t = 1 := by decide

theorem extend (hx : Pair.Elementary U x) :
    ∃ B i, i ∈ B ∧ chart U B ∧ release U B i x := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx.2.1
  have detect : sees U (insert i (support x)ᶜ) := by
    intro y hy zero
    have sub : support y ⊆ support x :=
      fun j hj ↦ by_contra fun off ↦ hj (zero j (.inr off))
    exact (WordPlane.tiny hx hy sub).resolve_right fun eq ↦ hi (eq ▸ zero i (.inl rfl))
  obtain ⟨C,sub,basis,_⟩ := chartOn U _ detect
  have mem : i ∈ C := by
    by_contra off
    exact hx.2.1 (basis.1 _ hx.1 fun j hj ↦ not_ne_iff.mp
      ((sub hj).resolve_left (fun eq ↦ off (eq ▸ hj))))
  refine ⟨C,i,mem,basis,hx.1,fun j hj ↦ ?_⟩
  split
  · subst j
    exact one _ hi
  next ne => exact not_ne_iff.mp ((sub hj).resolve_left ne)

theorem elem (h : IdentityRows U B r) (hi : i ∈ B) : Pair.Elementary U (r i) :=
  unitElementary U B h.1 i hi (r i) (h.2 i hi).1 (h.2 i hi).2

omit [Fintype E] in
theorem at_self (h : IdentityRows U B r) (hi : i ∈ B) : r i i = 1 := by
  simp [(h.2 i hi).2 i hi]

theorem expand (h : IdentityRows U B r) (hx : x ∈ U) :
    x = ∑ i ∈ B.toFinset, x i • r i := by
  have mem : ∑ i ∈ B.toFinset, x i • r i ∈ U :=
    U.sum_mem fun i hi ↦ U.smul_mem _ (h.2 i (Set.mem_toFinset.mp hi)).1
  apply sub_eq_zero.mp
  apply h.1.1 _ (U.sub_mem hx mem)
  intro j hj
  rw [Pi.sub_apply]
  unfold Bits at r
  erw [Finset.sum_apply, Finset.sum_eq_single_of_mem j (Set.mem_toFinset.mpr hj)]
  · simp [at_self h hj]
  intro i hi ne
  simp [(h.2 i (Set.mem_toFinset.mp hi)).2 j hj, ne.symm]

theorem span (h : IdentityRows U B r) : Submodule.span (ZMod 2) {x | Pair.Elementary U x} = U := by
  refine le_antisymm (Submodule.span_le.mpr fun _ hx ↦ hx.1) ?_
  intro x hx
  rw [expand h hx]
  exact Submodule.sum_mem _ fun i hi ↦ Submodule.smul_mem _ _
    (Submodule.subset_span (elem h (Set.mem_toFinset.mp hi)))

theorem intact (closed : ClosedOn U S) (hx : Pair.Elementary U x) :
    support x ⊆ S ∨ Disjoint (support x) S := by
  by_cases zero : S.indicator x = 0
  · right
    exact Set.disjoint_left.mpr fun i hi mem ↦ hi
      ((Set.indicator_of_mem mem x).symm.trans (congrFun zero i))
  have sub : support (S.indicator x) ⊆ support x ∩ S := by
    intro i hi
    by_cases mem : i ∈ S
    · exact ⟨fun e ↦ hi (by simp [mem,e]),mem⟩
    exact (hi (Set.indicator_of_notMem mem _)).elim
  exact .inl ((hx.2.2 _ (closed _ hx.1) zero (sub.trans Set.inter_subset_left)).trans
    (sub.trans Set.inter_subset_right))

omit [Fintype E] in
theorem inside (h : IdentityRows U B r) (u : Unsplit B r S) (hi : i ∈ B) (mem : i ∈ S) :
    support (r i) ⊆ S := by
  have nz : i ∈ support (r i) := by simp [at_self h hi]
  exact (u i hi).resolve_right fun dis ↦ Set.disjoint_left.mp dis nz mem

theorem closed (h : IdentityRows U B r) : ClosedOn U S ↔ Unsplit B r S := by
  refine ⟨fun c i hi ↦ intact c (elem h hi), ?_⟩
  intro u x hx
  have ind : S.indicator (∑ i ∈ B.toFinset, x i • r i) =
      ∑ i ∈ B.toFinset, S.indicator (x i • r i) := by
    funext j
    unfold Bits at r
    by_cases hj : j ∈ S <;> simp [Finset.sum_apply,hj]
  rw [expand h hx,ind]
  apply Submodule.sum_mem
  intro i hi
  have mem := Set.mem_toFinset.mp hi
  rcases u i mem with sub|dis
  · have eq : S.indicator (x i • r i) = x i • r i := by
      funext j
      by_cases hj : j ∈ S
      · exact Set.indicator_of_mem hj _
      have zero : r i j = 0 := by_contra fun ne ↦ hj (sub ne)
      simp [hj,zero]
    rw [eq]
    exact U.smul_mem _ (h.2 i mem).1
  have eq : S.indicator (x i • r i) = 0 := by
    funext j
    by_cases hj : j ∈ S
    · have zero : r i j = 0 := by_contra fun ne ↦ Set.disjoint_left.mp dis ne hj
      simp [hj,zero]
    simp [hj]
  rw [eq]
  exact U.zero_mem

theorem part (h : IdentityRows U B r) : Component U S ↔ OverlapPart B r S :=
  ⟨fun c ↦ ⟨c.1,(closed h).mp c.2.1,fun T sub ne u ↦ c.2.2 T sub ne ((closed h).mpr u)⟩,
   fun c ↦ ⟨c.1,(closed h).mpr c.2.1,fun T sub ne u ↦ c.2.2 T sub ne ((closed h).mp u)⟩⟩

theorem section_eq (h : IdentityRows U B r) (u : Unsplit B r S) :
    Block.center U Sᶜ = rows r (B ∩ S) := by
  apply le_antisymm
  · intro x hx
    obtain ⟨mem,sub⟩ := Section.mem.mp hx
    rw [expand h mem]
    apply Submodule.sum_mem
    intro i hi
    by_cases zero : x i = 0
    · simp [zero]
    exact Submodule.smul_mem _ _ (Submodule.subset_span
      (Set.mem_image_of_mem r (show i ∈ B ∩ S from ⟨Set.mem_toFinset.mp hi,sub zero⟩)))
  apply Submodule.span_le.mpr
  rintro _ ⟨i,⟨hi,mem⟩,rfl⟩
  exact Section.mem.mpr ⟨(h.2 i hi).1,inside h u hi mem⟩

variable {n : ℕ} {p : Fin n → E}

def combine (r : E → Bits E) (p : Fin n → E) (c : Fin n → ZMod 2) : Bits E :=
  ∑ i, c i • r (p i)

omit [Fintype E] in
theorem combine_at (h : IdentityRows U B r) (sub : Set.range p ⊆ B)
    (inj : Injective p) (c : Fin n → ZMod 2) (j : Fin n) :
    combine r p c (p j) = c j := by
  unfold combine
  unfold Bits at r
  erw [Finset.sum_apply,Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
  · simp [at_self h (sub ⟨j,rfl⟩)]
  intro i _ ne
  simp [(h.2 _ (sub ⟨i,rfl⟩)).2 _ (sub ⟨j,rfl⟩),inj.eq_iff, ne.symm]

omit [Fintype E] in
theorem combine_off (h : IdentityRows U B r) (sub : Set.range p ⊆ B)
    (c : Fin n → ZMod 2) (hi : i ∈ B) (off : i ∉ Set.range p) :
    combine r p c i = 0 := by
  unfold combine
  unfold Bits at r
  erw [Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro j _
  have ne : i ≠ p j := fun e ↦ off ⟨j,e.symm⟩
  simp [(h.2 _ (sub ⟨j,rfl⟩)).2 _ hi, ne]

omit [Fintype E] in
theorem common (path : Induced r p) {i j : Fin n} (next : i.val + 1 = j.val) :
    ∃ a, ∀ c : Fin n → ZMod 2, combine r p c a = c i + c j := by
  have ne : i ≠ j := by omega
  obtain ⟨a,hi,hj⟩ := (path.2 i j ne).mpr (.inl next)
  have ai := one _ hi
  have aj := one _ hj
  refine ⟨a, fun c ↦ ?_⟩
  unfold combine
  unfold Bits at r
  erw [Finset.sum_apply]
  rw [← Finset.sum_subset (Finset.subset_univ ({i,j} : Finset (Fin n)))]
  · simp [ne,ai,aj]
  intro k _ away
  simp at away
  have zero : r (p k) a = 0 := by
    by_contra nz
    have := (path.2 k i away.1).mp ⟨a,nz,hi⟩
    have := (path.2 k j away.2).mp ⟨a,nz,hj⟩
    omega
  simp [zero]

omit [Fintype E] in
theorem path_sum (h : IdentityRows U B r) (pos : 0 < n)
    (sub : Set.range p ⊆ B) (path : Induced r p) :
    let w := ∑ j, r (p j)
    Pair.Elementary U w ∧ ∀ x ∈ U, x ≠ 0 → support x ⊆ support w → x = w := by
  let w := combine r p (fun _ ↦ 1)
  have mem (c : Fin n → ZMod 2) : combine r p c ∈ U :=
    U.sum_mem fun i _ ↦ U.smul_mem _ (h.2 _ (sub ⟨i,rfl⟩)).1
  have eq : (∑ i, r (p i)) = w := by simp [w,combine]
  rw [eq]
  let a : Fin n := ⟨0,pos⟩
  have nz : w ≠ 0 := fun e ↦ one_ne_zero
    ((combine_at h sub path.1 _ a).symm.trans (congrFun e _))
  have unique : ∀ z ∈ U, z ≠ 0 → support z ⊆ support w → z = w := by
    intro z hz ne supp
    let c := z ∘ p
    have expansion : z = combine r p c := by
      apply sub_eq_zero.mp
      apply h.1.1 _ (U.sub_mem hz (mem c))
      intro j hj
      rw [Pi.sub_apply,sub_eq_zero]
      by_cases hit : j ∈ Set.range p
      · obtain ⟨i,rfl⟩ := hit
        exact (combine_at h sub path.1 c i).symm
      rw [combine_off h sub _ hj hit]
      exact by_contra fun diff ↦ supp diff (combine_off h sub _ hj hit)
    have step (i j : Fin n) (adj : i.val + 1 = j.val) : c i = c j := by
      obtain ⟨e, read⟩ := common path adj
      have zero : w e = 0 := (read (fun _ ↦ 1)).trans (by decide)
      have vanish : z e = 0 := by_contra fun hit ↦ supp hit zero
      have total := (read c).symm.trans ((congrFun expansion e).symm.trans vanish)
      exact (by decide : ∀ u v : ZMod 2, u + v = 0 → u = v) _ _ total
    have const (i : Fin n) : c i = c a := by
      cases n with
      | zero => omega
      | succ n => induction i using Fin.induction with
      | zero => rfl
      | succ i ih => exact (step i.castSucc i.succ rfl).symm.trans ih
    have live : c a ≠ 0 := by
      intro zero
      have nul : c = 0 := funext fun i ↦ (const i).trans zero
      exact ne (expansion.trans (by simp [nul,combine]))
    exact expansion.trans (congrArg (combine r p) (funext fun i ↦ (const i).trans (one _ live)))
  exact ⟨⟨mem _,nz,fun z hz ne le ↦ (unique z hz ne le).symm ▸ Set.Subset.rfl⟩,unique⟩

end Rows

theorem elementaryWords : ElementaryWords := by
  refine ⟨splitComponents,together,?_⟩
  intro E _ U
  refine ⟨fun _ hx ↦ Rows.extend hx,?_⟩
  intro B r h
  refine ⟨fun _ hi ↦ Rows.elem h hi,Rows.span h,fun _ ↦ Rows.closed h,
    fun _ ↦ Rows.part h,fun _ hu ↦ Rows.section_eq h hu,?_,
    fun _ pos sub path ↦ Rows.path_sum h pos sub path⟩
  intro x hx
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx.2.1
  obtain ⟨tag,_,parts⟩ := splitComponents U
  have comp := parts i
  have part := (Rows.part h).mp comp
  refine ⟨_,part,?_⟩
  rw [← Rows.section_eq h part.2.1]
  exact Section.mem.mpr ⟨hx.1,(Rows.intact comp.2.1 hx).resolve_right
    fun dis ↦ Set.disjoint_left.mp dis (show i ∈ support x from hi) rfl⟩

end GroupOptimization.GeneralDeltaIP.Astra.Regular
