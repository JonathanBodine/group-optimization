import GeneralDeltaIP.AstraDisk.LocalGeometry

/-! # Parity on an interval by subdivision -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Metric
open scoped Classical

variable {x y z d w : Plane} {S : Set (Plane × Plane)} {A B C D : Set Plane}
    {r t : ℝ} {U V : Set Sphere}

lemma intervalParity (T : Set ℝ) (hf : T.Finite) (P : ℝ → Prop)
    (J : Set ℝ) (gap : ∀ I : Set ℝ, I ⊆ J → IsPreconnected I → Disjoint I T → ∀ x ∈ I, ∀ y ∈ I, P x ↔ P y)
    (flip : ∀ z ∈ T, ∀ a b : ℝ, a < z → z < b → Icc a b ⊆ J → Icc a b ∩ T = {z} →
      ∃ x ∈ Ico a z, ∃ y ∈ Ioc z b, ¬ (P x ↔ P y))
    (a b : ℝ) (le : a ≤ b) (dom : Icc a b ⊆ J) (ha : a ∉ T) (hb : b ∉ T) :
    (P a ↔ P b) ↔ Even (Icc a b ∩ T).ncard := by
  suffices aux : ∀ n : ℕ, ∀ a b : ℝ, a ≤ b → Icc a b ⊆ J → a ∉ T → b ∉ T →
      (Icc a b ∩ T).ncard < n → ((P a ↔ P b) ↔ Even (Icc a b ∩ T).ncard) from
    aux _ a b le dom ha hb (Nat.lt_succ_self _)
  clear ha hb a b le dom
  intro n
  induction n with
  | zero => intros; omega
  | succ n ih =>
    intro a b le dom ha hb lim
    by_cases sub : (Icc a b ∩ T).Subsingleton
    · rcases sub.eq_empty_or_singleton with emp|⟨z,eq⟩
      · have h := gap _ dom isPreconnected_Icc (Set.disjoint_iff_inter_eq_empty.mpr emp)
          a (left_mem_Icc.mpr le) b (right_mem_Icc.mpr le)
        simp [h,emp]
      have m : z ∈ Icc a b ∩ T := eq.ge rfl
      have az := m.1.1.lt_of_ne fun e ↦ ha (e.symm ▸ m.2)
      have zb := m.1.2.lt_of_ne fun e ↦ hb (e ▸ m.2)
      obtain ⟨x,hx,y,hy,h⟩ := flip z m.2 a b az zb dom eq
      have left : Disjoint (Ico a z) T := by
        apply Set.disjoint_left.mpr
        intro u hu ht
        exact hu.2.ne (eq.le ⟨⟨hu.1,(hu.2.trans zb).le⟩,ht⟩)
      have right : Disjoint (Ioc z b) T := by
        apply Set.disjoint_left.mpr
        intro u hu ht
        exact hu.1.ne' (eq.le ⟨⟨(az.trans hu.1).le,hu.2⟩,ht⟩)
      rw [eq,Set.ncard_singleton,gap _ ((Ico_subset_Icc_self.trans (Icc_subset_Icc le_rfl zb.le)).trans dom) isPreconnected_Ico left a ⟨le_rfl,az⟩ x hx,
        gap _ ((Ioc_subset_Icc_self.trans (Icc_subset_Icc az.le le_rfl)).trans dom) isPreconnected_Ioc right b ⟨zb,le_rfl⟩ y hy]
      simp [h]
    obtain ⟨x,hx,y,hy,ne⟩ := Set.not_subsingleton_iff.mp sub
    obtain ⟨u,hu,v,hv,uv⟩ : ∃ u ∈ Icc a b ∩ T, ∃ v ∈ Icc a b ∩ T, u < v := by
      rcases ne.lt_or_gt with lt|lt
      · exact ⟨x,hx,y,hy,lt⟩
      exact ⟨y,hy,x,hx,lt⟩
    obtain ⟨z,hz,off⟩ := (Set.Ioo_infinite uv).exists_notMem_finite hf
    have az := hu.1.1.trans hz.1.le
    have zb := hz.2.le.trans hv.1.2
    have dl : Disjoint (Icc a z ∩ T) (Icc z b ∩ T) := by
      apply Set.disjoint_left.mpr
      intro w l r
      exact off ((l.1.2.antisymm r.1.1) ▸ l.2)
    have eq : Icc a b ∩ T = Icc a z ∩ T ∪ Icc z b ∩ T := by
      rw [← union_inter_distrib_right,Icc_union_Icc_eq_Icc az zb]
    have card := congrArg Set.ncard eq
    rw [Set.ncard_union_eq dl (hf.inter_of_right _) (hf.inter_of_right _)] at card
    have pos₁ : 0 < (Icc a z ∩ T).ncard := Set.ncard_pos (hf.inter_of_right _) |>.mpr
      ⟨u,⟨hu.1.1,hz.1.le⟩,hu.2⟩
    have pos₂ : 0 < (Icc z b ∩ T).ncard := Set.ncard_pos (hf.inter_of_right _) |>.mpr
      ⟨v,⟨hz.2.le,hv.1.2⟩,hv.2⟩
    rw [card,Nat.even_add,← ih _ _ az ((Icc_subset_Icc le_rfl zb).trans dom) ha off (by omega),← ih _ _ zb ((Icc_subset_Icc az le_rfl).trans dom) off hb (by omega)]
    tauto

end GroupOptimization.GeneralDeltaIP.Astra.Disk
