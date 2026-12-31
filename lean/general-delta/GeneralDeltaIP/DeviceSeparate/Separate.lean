import GeneralDeltaChallenges.DeviceSlots
import GeneralDeltaIP.TerminalLoad.Basic
import GeneralDeltaIP.GroupLiteral.Basic

/-! # Independent elementary equations give separate slots -/

namespace GroupOptimization.GeneralDeltaIP.Device

open Relations Function Matrix Binary
open scoped Classical

theorem separateSlots : SeparateSlots := by
  intro E M I _ _ Y f B a tag x h ind inj spec
  let D := ⋃ i, support (x i)
  have hit (i) : ∃ e, x i e ≠ 0 := Function.ne_iff.mp (spec i).1.2.1
  choose l live using hit
  have label (i) : tag (l i) = h i := ((spec i).2.2 (live i)).2
  have distinct : Injective l := by
    intro i j eq
    apply inj
    rw [← label,← label,eq]
  have unit (i) : x i ∘ l = Pi.single i 1 := by
    funext j
    change x i (l j) = _
    by_cases eq : j = i
    · subst j
      rw [Pi.single_eq_same]
      exact nz_one (live i)
    rw [Pi.single_eq_of_ne eq]
    by_contra nz
    exact eq (inj ((label j).symm.trans ((spec i).2.2 nz).2))
  have sub (i) : support (x i) ⊆ D := Set.subset_iUnion (fun j ↦ support (x j)) i
  refine ⟨D,Set.iUnion_subset (fun i ↦ ((spec i).2.2).trans Set.inter_subset_left),
    l,distinct,Set.range_subset_iff.mpr (fun i ↦ sub i (live i)),?_⟩
  intro y hy w
  constructor
  · intro tests
    funext i
    have eq := tests (x i) (spec i).1.1 (sub i)
    rw [unit,single_dotProduct,one_mul,(spec i).2.1 y hy] at eq
    exact eq.symm
  intro price z hz small
  let part (c : E) := (tag ⁻¹' {c}).indicator z
  have each (c : E) : part c ⬝ᵥ y = (part c ∘ l) ⬝ᵥ w := by
    by_cases zero : part c = 0
    · simp [zero,Function.comp_def]
    have coords {e : E} (he : e ∈ support (part c)) : e ∈ D ∧ tag e = c := by
      have hc : e ∈ tag ⁻¹' {c} := Set.support_indicator_subset he
      exact ⟨small (by simpa only [mem_support,part,Set.indicator_of_mem hc] using he),hc⟩
    obtain ⟨e,he⟩ := Function.ne_iff.mp zero
    obtain ⟨mem,eq⟩ := coords he
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp mem
    have lab : h i = c := (show tag e = h i from ((spec i).2.2 hi).2).symm.trans eq
    have inside : support (part c) ⊆ support (x i) := by
      intro d hd
      obtain ⟨mem',eq'⟩ := coords hd
      obtain ⟨j,hj⟩ := Set.mem_iUnion.mp mem'
      have same : j = i := inj ((show tag d = h j from ((spec j).2.2 hj).2).symm.trans
        (eq'.trans lab.symm))
      exact same ▸ hj
    have same := bits_equal (Set.Subset.antisymm inside
      ((spec i).1.2.2 _ (ind {c} _ hz) zero inside))
    rw [same,unit,single_dotProduct,one_mul,(spec i).2.1 y hy]
    exact (congrFun price i).symm
  have decomp : ∑ c, part c = z := Terminal.sum_pieces tag z
  have read : (∑ c, part c ∘ l) = z ∘ l := by
    funext i
    simp only [Finset.sum_apply,Function.comp_apply]
    simpa only [Finset.sum_apply] using congrFun decomp (l i)
  rw [← read,← decomp,sum_dotProduct,sum_dotProduct]
  exact Finset.sum_congr rfl (fun c _ ↦ each c)

end GroupOptimization.GeneralDeltaIP.Device
