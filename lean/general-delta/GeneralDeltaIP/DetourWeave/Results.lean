import GeneralDeltaChallenges.DetourWeave

/-! # Extending prescribed readings and grounding at an unused vertex -/

namespace GroupOptimization.GeneralDeltaIP.Detour

open Matrix Finset Relations Subdivision Switch
open scoped Classical

variable {E V I : Type}

private theorem section_exists (U : Relations.Rel E I) :
    ∃ L : Bits E →ₗ[ZMod 2] Bits I, ∀ x ∈ U.map (phys E I), Sum.elim x (L x) ∈ U := by
  let r := (phys E I).comp U.subtype
  obtain ⟨s,right⟩ := r.rangeRestrict.exists_rightInverse_of_surjective r.range_rangeRestrict
  obtain ⟨q,extend⟩ := s.exists_extend
  refine ⟨(marks E I).comp (U.subtype.comp q),?_⟩
  rintro _ ⟨y,hy,rfl⟩
  let v : U := ⟨y,hy⟩
  have eq : q (r v) = s (r.rangeRestrict v) := DFunLike.congr_fun extend (r.rangeRestrict v)
  have same : r (q (r v)) = r v := by
    rw [eq]
    exact congrArg Subtype.val (DFunLike.congr_fun right (r.rangeRestrict v))
  convert (q (r v)).property using 1
  funext j
  cases j with
  | inl e => exact congrFun same.symm e
  | inr i => rfl

variable [Fintype V]

/-- The discrepancy of the desired readings from a linear section
is a sum of vectors in the relation with zero physical part. -/
private theorem correct (a z : E → V) (U : Relations.Rel E I)
    (S : Set V) (y : V → Bits I) (ok : Compatible a z U S y) :
    ∃ B : I → Bits V, (∀ v ∈ S, column B v = y v) ∧
      ∀ w : Bits V, diff (ZMod 2) a z w ∈ U.map (phys E I) →
        Sum.elim (diff (ZMod 2) a z w) (applyRows B w) ∈ U := by
  obtain ⟨L,lift⟩ := section_exists U
  let B (i : I) (v : V) := if v ∈ S then y v i else L (point a z v) i
  have agree (v : V) (hv : v ∈ S) : column B v = y v := by
    funext i
    simp [column,B,hv]
  let delta (v : V) : Bits (E ⊕ I) := Sum.elim 0 (column B v - L (point a z v))
  have kernel (v : V) : delta v ∈ U := by
    by_cases hv : v ∈ S
    · have mem := ok v hv
      have physMem : point a z v ∈ U.map (phys E I) := ⟨_,mem,rfl⟩
      have eq : delta v = Sum.elim (point a z v) (y v) -
          Sum.elim (point a z v) (L (point a z v)) := by
        unfold delta
        rw [agree v hv]
        funext j
        cases j <;> simp
      rw [eq]
      exact U.sub_mem mem (lift _ physMem)
    have zero : delta v = 0 := by
      funext j
      cases j <;> simp [delta,column,B,hv]
    rw [zero]
    exact U.zero_mem
  refine ⟨B,agree,?_⟩
  intro w hw
  have expand : (∑ v, w v • (Pi.single v 1 : Bits V)) = w := by
    funext v
    simp [Finset.sum_apply,Pi.single_apply]
  have total : L (diff (ZMod 2) a z w) = ∑ v, w v • L (point a z v) := by
    conv => lhs; rw [← expand]
    simp only [map_sum,map_smul,point]
  have eq : Sum.elim (diff (ZMod 2) a z w) (applyRows B w) =
      Sum.elim (diff (ZMod 2) a z w) (L (diff (ZMod 2) a z w)) + ∑ v, w v • delta v := by
    funext j
    cases j with
    | inl e => simp [Finset.sum_apply,delta]
    | inr i =>
      rw [total]
      simp only [Pi.add_apply,Sum.elim_inr,Finset.sum_apply,Pi.smul_apply,delta,
        Pi.sub_apply,smul_eq_mul,mul_sub,Finset.sum_sub_distrib,add_sub_cancel]
      exact dotProduct_comm (B i) w
  rw [eq]
  exact U.add_mem (lift _ hw) (U.sum_mem fun v _ ↦ U.smul_mem _ (kernel v))

theorem weave : Weave := by
  intro E V I _ a z U S y o outside ok
  obtain ⟨B,agree,mem⟩ := correct a z U S y ok
  let A (i : I) := B i - Pi.single o (∑ v, B i v)
  refine ⟨A,?_,?_,?_⟩
  · intro i
    simp [A,Finset.sum_sub_distrib,Pi.single_apply]
  · intro v hv
    have ne : v ≠ o := by rintro rfl; contradiction
    rw [← agree v hv]
    funext i
    simp [column,A,ne]
  intro w hw
  let u : Bits V := w - fun _ ↦ w o
  have same : diff (ZMod 2) a z u = diff (ZMod 2) a z w := by
    funext i
    change (w (z i) - w o) - (w (a i) - w o) = w (z i) - w (a i)
    abel
  have rows : applyRows A w = applyRows B u := by
    funext i
    change A i ⬝ᵥ w = B i ⬝ᵥ u
    unfold A u
    rw [sub_dotProduct,single_dotProduct,dotProduct_sub]
    simp only [dotProduct,sum_mul]
  rw [rows,← same]
  exact mem u (same.symm ▸ hw)

end GroupOptimization.GeneralDeltaIP.Detour
