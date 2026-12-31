import GeneralDeltaChallenges.LaminarRestore
import GeneralDeltaIP.InterpolationPrepare.Results
import GeneralDeltaIP.LaminarBasics.Results
import GeneralDeltaIP.LaminarColors.Results
import GeneralDeltaIP.RepairChart.Results
import GeneralDeltaIP.RepairBasics.Results

/-! # Restoring removed rows and columns and rooting the final split system -/

namespace GroupOptimization.GeneralDeltaIP.Laminar

open Relations PairRepair Block Function Module
open scoped Classical

namespace RestoreProof

variable {I J : Type} [Fintype I]

theorem rank_sum {U V W : Space I} {a b : ℕ} (sub : U ≤ V ⊔ W)
    (left : finrank (ZMod 2) V ≤ a) (right : finrank (ZMod 2) W ≤ b) :
    finrank (ZMod 2) U ≤ a + b :=
  ((Submodule.finrank_mono sub).trans
    (Nat.le.intro (Submodule.finrank_sup_add_finrank_inf_eq V W))).trans
      (Nat.add_le_add left right)

theorem supported (A : Set I) :
    finrank (ZMod 2) (center (⊤ : Space I) Aᶜ) ≤ A.ncard := by
  have h := sectionRank (center (⊤ : Space I) Aᶜ) A
  rwa [← cut_union,Set.compl_union_self,cut_all,finrank_bot,zero_add] at h

end RestoreProof

theorem editTriangle : EditTriangle := by
  intro I J _ _ f g h R a b left right
  apply RestoreProof.rank_sum (V := rows (f-g) R) (W := rows (g-h) R) _ left right
  apply Submodule.span_le.mpr
  rintro _ ⟨i,hi,rfl⟩
  exact Submodule.mem_sup.mpr ⟨_,Submodule.subset_span ⟨i,hi,rfl⟩,
    _,Submodule.subset_span ⟨i,hi,rfl⟩,sub_add_sub_cancel _ _ _⟩

theorem restore : Restore := by
  intro I J _ _ f g S A B r sub lam supp low
  let h (i : J) (x : I) := if x ∈ A then if i ∈ S then g i x else 0 else f i x
  have agree (i) (hi : i ∈ S) (x) (hx : x ∈ A) : h i x = g i x := by simp [h,hx,hi]
  refine ⟨h,fun i x hx ↦ by simp [h,hx],?_,?_⟩
  · intro i _ j _ full
    obtain ⟨x,hx,ix,jx⟩ := full 1 1
    have hi : i ∈ S := by_contra fun out ↦ by simp [h,hx,out] at ix
    have hj : j ∈ S := by_contra fun out ↦ by simp [h,hx,out] at jx
    have both : x ∈ support (g i) ∩ support (g j) := by
      rw [agree i hi x hx] at ix
      rw [agree j hj x hx] at jx
      simp [ix,jx]
    rcases lam i hi j hj with ij|ji|dis
    · obtain ⟨y,hy,iy,jy⟩ := full 1 0
      rw [agree i hi y hy] at iy
      rw [agree j hj y hy] at jy
      exact ij (show y ∈ support (g i) by simp [iy]) jy
    · obtain ⟨y,hy,iy,jy⟩ := full 0 1
      rw [agree i hi y hy] at iy
      rw [agree j hj y hy] at jy
      exact ji (show y ∈ support (g j) by simp [jy]) iy
    exact Set.disjoint_left.mp dis both.1 both.2
  -- Removed rows are unrestricted. On S the extra error lives only on A \ B.
  have bound := Interpolation.split_span (f-h) Set.univ Sᶜ
  rw [show Set.univ \ Sᶜ = S by ext; simp] at bound
  unfold edit
  rw [Nat.add_assoc]
  refine bound.trans (Nat.add_le_add_left ?_ _)
  let v (i : J) := B.indicator (f i)
  refine RestoreProof.rank_sum (W := rows (v-g) S) ?_ (RestoreProof.supported (A \ B)) low
  apply Submodule.span_le.mpr
  rintro _ ⟨i,hi,rfl⟩
  refine Submodule.mem_sup.mpr ⟨(f-h) i - (v-g) i,mem_cut.mpr ⟨trivial,?_⟩,
    _,Submodule.subset_span ⟨i,hi,rfl⟩,sub_add_cancel _ _⟩
  intro x off
  by_cases xb : x ∈ B
  · simp [v,h,hi,sub xb,xb]
  have xa : x ∉ A := fun hit ↦ off ⟨hit,xb⟩
  have zero : g i x = 0 := by_contra fun ne ↦ xb (supp i hi ne)
  simp [v,h,xa,xb,zero]

theorem finishRoot : FinishRoot := by
  intro I J _ _ f good
  obtain ⟨g,flip,_,lam⟩ := rootCompatible f Set.univ Set.univ good
  refine ⟨g,lam,?_⟩
  have low := ColorsProof.cost (fun _ : I ↦ ()) (f-g) Set.univ
    (fun i hi x y _ ↦ flip i hi Set.univ rfl x trivial y trivial)
  simpa using low

end GroupOptimization.GeneralDeltaIP.Laminar
