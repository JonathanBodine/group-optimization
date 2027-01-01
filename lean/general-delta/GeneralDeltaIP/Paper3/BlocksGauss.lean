import GeneralDeltaChallenges.Paper3BlocksSearch
import GeneralDeltaIP.Paper3.BlocksBasis
import GeneralDeltaIP.Paper3.BlocksSearch

/-!
# Gaussian coordinate tables in a specified basis
-/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

open Function TableCluster
open Module (finrank)
open scoped Classical

namespace Test


namespace Code

variable {I E K W J : Type}

variable [Field K] [Fintype I] [Fintype E]
    {M : Matrix I E K} {X : Set E} {a b : E → E → K} {i : I} {x : E}

def Expands (M : Matrix I E K) (X : Set E) (a : E → E → K) :=
  ∀ y, ∑ z ∈ X.toFinset, a z y • M.col z = M.col y

def sweepVec (M : Matrix I E K) (i : I) (x : E) : (I → K) →ₗ[K] I → K where
  toFun v r := v r - M r x * (v i / M i x)
  map_add' v w := by ext; simp; ring
  map_smul' c v := by ext; simp; ring

theorem erase_eq (X : Set E) (x : E) (Y : Set E) (h : Y = X \ {x}) :
    Y.toFinset = X.toFinset.erase x := by
  ext z
  simp [h,and_comm]

omit [Fintype I] in
theorem reduce_expansion (hx : x ∈ X) (nz : M i x ≠ 0) (before : Expands M X a) :
    Expands (sweep M i x) (X \ {x}) a := by
  intro y
  have eq := congrArg (sweepVec M i x) (before y)
  rw [map_sum] at eq
  simp only [map_smul] at eq
  have zero : sweepVec M i x (M.col x) = 0 := by
    ext r
    simp [sweepVec,nz]
  rw [← Finset.sum_erase_add _ _ (Set.mem_toFinset.mpr hx),zero,smul_zero,add_zero] at eq
  rw [erase_eq X x _ rfl]
  exact eq

omit [Fintype I] in
theorem restore_expansion (hx : x ∈ X)
    (after : Expands (sweep M i x) (X \ {x}) b) :
    Expands M X (back M i x X b) := by
  intro y
  rw [← Finset.sum_erase_add _ _ (Set.mem_toFinset.mpr hx)]
  have replace : ∑ z ∈ X.toFinset.erase x, back M i x X b z y • M.col z =
      ∑ z ∈ X.toFinset.erase x, b z y • M.col z := by
    exact Finset.sum_congr rfl fun z hz ↦ by simp [back,(Finset.mem_erase.mp hz).1]
  rw [replace]
  ext r
  have eq := congrFun (after y) r
  rw [erase_eq X x _ rfl,Finset.sum_apply] at eq
  let S := X.toFinset.erase x
  have diff : ∑ z ∈ S, (b z y • (sweep M i x).col z) r =
      (∑ z ∈ S, b z y * M r z) - M r x * ((∑ z ∈ S, b z y * M i z) / M i x) := by
    rw [Finset.sum_div,Finset.mul_sum,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun z _ ↦ by simp [sweep, Matrix.vecMulVec]; ring
  rw [diff] at eq
  change _ = M r y - M r x * (M i y / M i x) at eq
  rw [Pi.add_apply,Finset.sum_apply]
  simp only [Pi.smul_apply,smul_eq_mul,Matrix.col_apply,back,ite_true]
  unfold S at eq
  have result := sub_eq_iff_eq_add.mp eq
  rw [result]
  ring

theorem gauss_expands (fuel : ℕ) (size : X.ncard ≤ fuel) (before : Expands M X a) :
    Expands M X (gauss M X fuel).out := by
  induction fuel generalizing M X with
  | zero =>
    have zero : X = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun e he ↦
      (Nat.not_lt_of_ge size) ((Set.ncard_pos (Set.toFinite _)).mpr ⟨e,he⟩)
    subst X
    simpa [Expands] using before
  | succ fuel ih =>
    rw [gauss]
    cases pick : first (fun r : I × E ↦ r.2 ∈ X ∧ M r.1 r.2 ≠ 0) with
    | none =>
      have zero (z) (hz : z ∈ X) : M.col z = 0 := by
        ext r
        exact by_contra fun ne ↦ first_none pick (r,z) ⟨hz,ne⟩
      intro y
      rw [← before y]
      exact Finset.sum_congr rfl fun z hz ↦ by simp [zero z (Set.mem_toFinset.mp hz)]
    | some u =>
      obtain ⟨i,x⟩ := u
      obtain ⟨hx,nz⟩ := first_some pick
      apply restore_expansion hx
      refine ih ?_ (reduce_expansion hx nz before)
      have cnt := Set.ncard_sdiff_add_ncard_of_subset (Set.singleton_subset_iff.mpr hx)
      rw [Set.ncard_singleton] at cnt
      omega

theorem gauss_table (span : cols M X = ⊤) (size : X.ncard ≤ Fintype.card I) :
    Coeff M X (gauss M X (Fintype.card I)).out := by
  obtain ⟨b,hb⟩ := coefficients _ span size
  have expand := gauss_expands _ size (a := b) (M := M) hb.expand
  refine ⟨expand,?_⟩
  let v : X → I → K := fun x ↦ M.col x.val
  have full : ⊤ ≤ Submodule.span K (Set.range v) := by
    change ⊤ ≤ Submodule.span K (Set.range fun x : X ↦ M.col x.val)
    rw [← Set.image_eq_range]
    exact span.ge
  have count : Fintype.card X = Module.finrank K (I → K) := by
    rw [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq,Module.finrank_pi]
    exact le_antisymm size (spanning_size M span)
  have independent := linearIndependent_of_top_le_span_of_card_eq_finrank full count
  intro i hi j hj
  let c := (gauss M X (Fintype.card I)).out
  have eq : ∑ z : X, (c z.val j - b z.val j) • v z = 0 := by
    simp only [sub_smul,Finset.sum_sub_distrib,v]
    rw [Finset.sum_set_coe (f := fun z ↦ c z j • M.col z),
      Finset.sum_set_coe (f := fun z ↦ b z j • M.col z),hb.expand,expand,sub_self]
  have same : c i j = b i j :=
    sub_eq_zero.mp ((Fintype.linearIndependent_iff.mp independent) _ eq ⟨i,hi⟩)
  change c i j ≠ 0 ↔ _
  rw [same,hb.unit _ hi _ hj]

end Code

end Test

end GroupOptimization.GeneralDeltaIP.Paper.S3
