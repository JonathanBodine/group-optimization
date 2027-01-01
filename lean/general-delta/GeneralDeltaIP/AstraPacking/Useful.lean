import GeneralDeltaIP.AstraPacking.Companions

/-! # Included and omitted pins comparable to essential elements -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraPacking.Word.Strips
open Finset Packing
open scoped Classical

variable {V G R : Type} [AddCommGroup G] [PartialOrder V] [Fintype V] [DecidableEq V]
  [Fintype G] [Fintype R] {f : V → G} {S : Set G} {H : AddSubgroup G}
  {X : R → Finset V} {w u : R → ℝ} {h : V → ℝ} {q L : ℕ}

def near (f : V → G) (H : AddSubgroup G) (x : V) := ∃ y, f y ∉ H ∧ y ≤ x

theorem useful (groups : ContainsGroups S H)
    (test : ∀ X : Finset V, Up X → value f X ∈ S) :
    ∃ A : Finset V, A.card ≤ Fintype.card G ∧ (∀ x ∈ A, near f H x) ∧
      ∀ X : Finset V, Up X → value f X ∉ H → ∃ x ∈ A, x ∈ X := by
  obtain ⟨Y,le,hit⟩ := pins groups f test
  refine ⟨Y.filter (near f H),(card_filter_le _ _).trans le,
    fun _ h ↦ (mem_filter.mp h).2,?_⟩
  intro X up mark
  let Z := X.filter (near f H)
  have uz : Up Z := by
    intro x hx y xy
    obtain ⟨hx,z,hz,lt⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨up _ hx _ xy,z,hz,lt.trans xy⟩
  have mz : value f Z ∉ H := by
    intro good
    apply mark
    unfold value
    rw [← sum_filter_add_sum_filter_not X (near f H)]
    refine H.add_mem good (H.sum_mem ?_)
    intro x hx
    by_contra bad
    exact (mem_filter.mp hx).2 ⟨x,bad,le_rfl⟩
  obtain ⟨x,hx,hz⟩ := hit Z uz mz
  exact ⟨x,mem_filter.mpr ⟨hx,(mem_filter.mp hz).2⟩,(mem_filter.mp hz).1⟩

theorem dual_up {X : Finset V} (up : Up X) :
    @Up (OrderDual V) _ (Xᶜ : Finset V) := by
  intro x hx y hy
  exact mem_compl.mpr (fun he ↦ mem_compl.mp hx (up y he x hy))

theorem useful_pair (groups : ContainsGroups S H)
    (test : ∀ X : Finset V, Up X → value f X ∈ S ∧ -value f Xᶜ ∈ S)
    (total : value f univ ∈ H) :
    ∃ A B : Finset V, A.card ≤ Fintype.card G ∧ B.card ≤ Fintype.card G ∧
      (∀ x ∈ A, ∃ z, f z ∉ H ∧ z ≤ x) ∧ (∀ y ∈ B, ∃ z, f z ∉ H ∧ y ≤ z) ∧
      ∀ X, Up X → value f X ∉ H → (∃ x ∈ A, x ∈ X) ∧ (∃ y ∈ B, y ∉ X) := by
  obtain ⟨A,hA,useA,hitA⟩ := useful groups (f := f) (fun X hx ↦ (test _ hx).1)
  have down (X : Finset (OrderDual V)) (hx : Up X) : value (fun i ↦ -f i) X ∈ S := by
    let Y : Finset V := X
    have h : Up Yᶜ := dual_up (V := OrderDual V) hx
    change value (fun i : V ↦ -f i) Y ∈ S
    simpa only [value,sum_neg_distrib,compl_compl] using (test Yᶜ h).2
  obtain ⟨B,hB,useB,hitB⟩ := useful (V := OrderDual V) (f := fun i ↦ -f i) groups down
  refine ⟨A,B,hA,hB,useA,?_,?_⟩
  · intro y hy
    obtain ⟨z,hz,le⟩ := useB _ hy
    exact ⟨z,fun h ↦ hz (H.neg_mem h),le⟩
  intro X up mark
  have out : value (fun i ↦ -f i) Xᶜ ∉ H := by
    intro h
    apply mark
    unfold value at *
    rw [sum_neg_distrib] at h
    rw [← sum_add_sum_compl X f] at total
    simpa using H.add_mem total h
  obtain ⟨y,hy,no⟩ := hitB (Xᶜ : Finset V) (dual_up (V := V) up) out
  exact ⟨hitA _ up mark,y,hy,mem_compl.mp no⟩

end GroupOptimization.GeneralDeltaIP.AstraPacking.Word.Strips
