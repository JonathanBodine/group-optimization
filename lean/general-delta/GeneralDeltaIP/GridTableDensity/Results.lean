import GeneralDeltaChallenges.GridTableDensity
import GeneralDeltaIP.GridRows.Basic
import GeneralDeltaIP.GridGrowth.Pair
import GeneralDeltaIP.GridLoop.Results
import GeneralDeltaIP.GridSelect.Dual

/-! # Counting distinct nonzero columns and rows of a basis table -/

namespace GroupOptimization.GeneralDeltaIP.Grid

open Binary Relations Mark Block Finset
open scoped Classical

/-- The dependency with a prescribed unit coordinate outside the basis. -/
theorem Axes.fundamental {E : Type} [Fintype E] {U : Space E} {B : Set E} {w : E → Bits E}
    (axes : Axes U B w) (basis : IsBasis U B) (e : E) (off : e ∉ B) :
    ∃ y ∈ dual U, (∀ r ∈ B, y r = w r e) ∧ ∀ i ∉ B, y i = if i = e then 1 else 0 := by
  let v := B.indicator (fun r ↦ w r e)
  refine ⟨v + Pi.single e 1,mem_dual.mpr ?_,?_,?_⟩
  · intro x hx
    have read : x ⬝ᵥ v = x e := by
      have eq := congrFun (basis.expand axes hx) e
      rw [Finset.sum_apply] at eq
      refine Eq.trans ?_ eq.symm
      rw [dotProduct,← sum_subset (subset_univ B.toFinset) ?_]
      · apply sum_congr rfl
        intro r hr
        rw [Pi.smul_apply,smul_eq_mul,show v r = w r e from
          Set.indicator_of_mem (Set.mem_toFinset.mp hr) _]
      intro r _ out
      have miss : r ∉ B := fun mem ↦ out (Set.mem_toFinset.mpr mem)
      simp [v,miss]
    rw [dotProduct_add,dotProduct_single,mul_one,read]
    exact (by decide : ∀ a : ZMod 2, a + a = 0) _
  · intro r hr
    have ne : r ≠ e := fun eq ↦ off (eq ▸ hr)
    simp [v,hr,ne]
  intro i hi
  by_cases same : i = e <;> simp [v,hi,same,off]

theorem labelDensity : LabelDensity := by
  intro n a sparse E _ U D excluded live separate
  let point := fun e : E ↦ hull U {e}
  have inj : Set.InjOn point D := fun e he i hi eq ↦
    separate e he i hi (Growth.same_column eq)
  have sub : point '' D ⊆ Points U D := by
    rintro _ ⟨e,he,rfl⟩
    obtain ⟨x,hx,nz⟩ := live e he
    apply singleton_point (sub_hull U D he)
    intro loop
    apply nz
    exact (mem_hull U ∅ e).mp loop x ⟨hx,LinearMap.mem_ker.mpr
      (funext fun i ↦ (Set.notMem_empty _ i.property).elim)⟩
  rw [← inj.ncard_image]
  exact (Set.ncard_le_ncard sub).trans (sparse U excluded D)

theorem columnDensity : ColumnDensity := by
  intro n a sparse E _ U B D w excluded basis axes diff
  have rank : rk U D ≤ B.ncard := (Linking.mono U (Set.subset_univ D)).trans_eq
    ((show rk U B = rk U Set.univ from basis.2).symm.trans basis.1)
  refine le_trans (labelDensity n a sparse U D excluded ?_ ?_) (Nat.mul_le_mul_left _ rank)
  · intro e he
    obtain ⟨r,hr,nz⟩ := diff.1 e he
    exact ⟨w r,(axes r hr).1,nz⟩
  intro e he i hi eq
  exact diff.2 e he i hi (fun r hr ↦ eq _ (axes r hr).1)

/-- Pinning the dual off the basis and the test labels retains the
fundamental dependencies of the test labels, in dimension at most |L|. -/
theorem rowDensity : RowDensity := by
  intro n a sparse E _ U B D L w excluded basis axes db off diff
  let W := center (dual U) (B ∪ L)ᶜ
  have exc : OmitBoth n W := (paddedExclusion n _ _ excluded.dual).1
  have rank : rk W D ≤ L.ncard := by
    refine (Linking.mono W (Set.subset_univ D)).trans ?_
    have dim := Outside.pin_rank (dual U) (B ∪ L)ᶜ Set.univ
    rw [Set.univ_union,← nullity_add_dual_rank U (B ∪ L)] at dim
    have bound := Linking.mono U (show B ⊆ B ∪ L from Set.subset_union_left)
    rw [basis.1] at bound
    rw [nullity,Set.ncard_union_eq off] at dim
    unfold W
    omega
  have read (e : E) (he : e ∈ L) : ∃ y ∈ W, ∀ r ∈ B, y r = w r e := by
    obtain ⟨y,hy,onB,other⟩ := axes.fundamental basis e (Set.disjoint_right.mp off he)
    refine ⟨y,⟨hy,LinearMap.mem_ker.mpr ?_⟩,onB⟩
    funext i
    have miss : i.val ∉ B := fun mem ↦ i.property (.inl mem)
    have ne : i.val ≠ e := fun eq ↦ i.property (.inr (eq.symm ▸ he))
    exact (other _ miss).trans (ite_eq_right ne)
  refine le_trans (labelDensity n a sparse W D exc ?_ ?_) (Nat.mul_le_mul_left _ rank)
  · intro r hr
    obtain ⟨e,he,nz⟩ := diff.1 r hr
    obtain ⟨y,hy,eq⟩ := read e he
    exact ⟨y,hy,by rw [eq r (db hr)]; exact nz⟩
  intro r hr s hs same
  apply diff.2 r hr s hs
  intro e he
  obtain ⟨y,hy,eq⟩ := read e he
  exact (eq r (db hr)).symm.trans ((same y hy).trans (eq s (db hs)))

end GroupOptimization.GeneralDeltaIP.Grid
