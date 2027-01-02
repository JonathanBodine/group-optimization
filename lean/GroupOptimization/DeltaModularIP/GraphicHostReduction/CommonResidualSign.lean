import GroupOptimization.DeltaModularIP.GraphicHostReduction.CommonResidualSignHelpers
import GroupOptimization.DeltaModularIP.GraphicHostReduction.PrivateBasesAndResiduals
import GroupOptimization.DeltaModularIP.GraphicHostReduction.ThreeResidualDirections

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Matrix Module GroupSFM.Machine
open scoped Classical
open GraphicHost

section

variable {m : ℕ} {H : Host m} {X : Finset (Fin H.h)} (D : Coordinates H X 2)
    (dim : finrank ℚ (shared H X) = 2)

include dim in
private theorem commonResidualSign_aux_w (j) : D.w j ∈ D.residuals .X := by
  let B := privateBasesAndResiduals_aux_basis D .X
  let c : ↥(Side.X.labels X) := ⟨D.J j,D.inX j⟩
  refine ⟨B,c,?_⟩
  let T := privateBasesAndResiduals_aux_project B
  have van : Submodule.span ℚ (Set.range ((overQ H.C).col ∘ D.I .X)) ≤ LinearMap.ker T := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change T ((overQ H.C).col (D.I .X i)) = 0
    rw [show D.I .X i = (B.B i).val from rfl,← privateBasesAndResiduals_aux_rho]
    let A := threeResidualDirections_aux_cols H X .X
    have eq : B.ρ (B.B i) =
        (Shared.Schur.residual (D.privateMatrix .X) A B.B).col (B.B i) := by
      rw [privateBasesAndResiduals_aux_rho,Shared.Schur.residual]
      change _ = A.col (B.B i) - (A.submatrix id B.B * B.matrix⁻¹ * (D.privateMatrix .X)).col _
      rw [col_mul_eq_mulVec_col,← mulVec_mulVec]
      rfl
    exact eq.trans ((Shared.PortMinor.clear _ A _ B.nonsingular).1 i)
  have e : T ((overQ H.C).col (D.J j) - D.w j) = 0 := van (D.residual j)
  rw [map_sub,sub_eq_zero] at e
  rw [privateBasesAndResiduals_aux_rho]
  refine e.trans ?_
  change D.w j - privateBasesAndResiduals_aux_lift B *ᵥ B.matrix⁻¹ *ᵥ D.part .X (D.w j) = _
  rw [privateBasesAndResiduals_aux_zero D dim (D.inShared j),mulVec_zero,mulVec_zero,sub_zero]

private theorem commonResidualSign_aux_classes {d : ℕ} (v w : Fin d → ℚ)
    (a b : ℤ) (ha : |a| ≤ 1) (hb : |b| ≤ 1) (η : ℤˣ) :
    let u := (a : ℚ) • v + (b : ℚ) • w
    u = 0 ∨ commonResidualSign_aux_pm u v ∨ commonResidualSign_aux_pm u w ∨
      commonResidualSign_aux_pm u (v + ((η : ℤ) : ℚ) • w) ∨
      commonResidualSign_aux_pm u (v + ((↑(-η) : ℤ) : ℚ) • w) := by
  rw [abs_le] at ha hb
  have hη := Int.isUnit_iff.mp η.isUnit
  dsimp only [commonResidualSign_aux_pm]
  rw [Units.val_neg]
  rcases (show a = 0 ∨ a = 1 ∨ a = -1 by omega) with rfl|rfl|rfl <;>
    rcases (show b = 0 ∨ b = 1 ∨ b = -1 by omega) with rfl|rfl|rfl <;>
    rcases hη with e|e <;> simp [e,add_comm]

private theorem commonResidualSign_aux_test {x y v} (h : commonResidualSign_aux_pm y v)
    (bound : |commonResidualSign_aux_det D x y| ≤ 1) :
    |commonResidualSign_aux_det D x v| ≤ 1 := by
  rcases h with rfl|rfl
  · exact bound
  have eq : commonResidualSign_aux_det D x (-v) = -commonResidualSign_aux_det D x v := by
    simp only [commonResidualSign_aux_det,commonResidualSign_aux_neg,Pi.neg_apply]
    ring
  rwa [eq,abs_neg] at bound

private theorem commonResidualSign_aux_signed {d : ℕ} {u v : Fin d → ℚ}
    (h : commonResidualSign_aux_pm u v) : u ∈ Submodule.span ℚ {v} := by
  rcases h with rfl|rfl
  · exact Submodule.subset_span (Set.mem_singleton _)
  · exact Submodule.neg_mem _ (Submodule.subset_span (Set.mem_singleton _))

private theorem commonResidualSign_aux_result (η : ℤˣ) {u}
    (h : u = 0 ∨ commonResidualSign_aux_pm u (D.w 0) ∨ commonResidualSign_aux_pm u (D.w 1)
      ∨ commonResidualSign_aux_pm u (commonResidualSign_aux_pair D η)) :
    u = 0 ∨ u ∈ D.T η ∨ -u ∈ D.T η := by
  have mem (v) (hv : v = D.w 0 ∨ v = D.w 1 ∨ v = commonResidualSign_aux_pair D η) :
      v ∈ D.T η := by
    simp [Coordinates.T,Coordinates.separatorColumns,Fin.sum_univ_two,
      List.ofFn_succ]
    simpa [commonResidualSign_aux_pair] using hv
  rcases h with h|h|h|h
  · exact Or.inl h
  · rcases h with rfl|rfl <;> simp [mem _ (Or.inl rfl)]
  · rcases h with rfl|rfl <;> simp [mem _ (Or.inr (Or.inl rfl))]
  · rcases h with rfl|rfl <;> simp [mem _ (Or.inr (Or.inr rfl))]

end

/-- Claim 3 in the proof of Lemma F.5 (Common sign). Assume the configuration and
basis of (ii) in the case of a least separation of order two. For one sign η all
residuals on both sides are zero or signed copies of w₁, w₂ or w₁ + η w₂. -/
theorem commonResidualSign {b : Block} (K : Configuration b) (X : Finset (Fin K.H.h))
    (least : LeastSeparation K.H 2 X) (D : Coordinates K.H X 2) :
    ∃ η : ℤˣ, ∀ Z, ∀ u ∈ D.residuals Z, u = 0 ∨ u ∈ D.T η ∨ -u ∈ D.T η := by
  have claims := privateBasesAndResiduals K 2 X least D
  have three := threeResidualDirections K X least D
  have dim : finrank ℚ (shared K.H X) = 2 := least.2.1.1
  have integ {Z} {u} (hu : u ∈ D.residuals Z) (i) : ∃ z : ℤ, D.common u i = (z : ℚ) := by
    obtain ⟨B,c,rfl⟩ := hu
    obtain ⟨z,hz⟩ := claims.2.2.1 Z B c
    exact ⟨z (D.pos (.inr i)),congrFun hz _⟩
  have bound {x y} (hx : x ∈ D.residuals .X) (hy : y ∈ D.residuals .Y) :
      |commonResidualSign_aux_det D x y| ≤ 1 := by
    obtain ⟨B,c,rfl⟩ := hx
    obtain ⟨B',c',rfl⟩ := hy
    have h := claims.2.1 B B' 1 (by decide) (fun _ ↦ c) (fun _ ↦ c')
    simp only [Matrix.det_fin_two,Matrix.of_apply,Fin.val_zero,Fin.val_one,
      Nat.zero_lt_one,lt_self_iff_false,ite_true,ite_false] at h
    rw [commonResidualSign_aux_det,mul_comm (D.common (B.ρ c) 1)]
    rcases privateBasesAndResiduals_aux_sign.mp h with e|e
    · rw [e,abs_zero]; norm_num
    · exact e.le
  obtain ⟨x,hx,_,n₀,n₁⟩ := commonResidualSign_aux_outside (three .X) (D.w 0) (D.w 1)
  obtain ⟨η,bad⟩ := commonResidualSign_aux_pick D n₀ n₁
    (commonResidualSign_aux_expand D dim hx) (integ hx)
  let v := commonResidualSign_aux_pair D η
  let w := commonResidualSign_aux_pair D (-η)
  have classify {Z} {u} (hu : u ∈ D.residuals Z)
      (a : |D.common u 0| ≤ 1) (b : |D.common u 1| ≤ 1)
      (exclude : ¬commonResidualSign_aux_pm u w) :
      u = 0 ∨ commonResidualSign_aux_pm u (D.w 0) ∨
        commonResidualSign_aux_pm u (D.w 1) ∨ commonResidualSign_aux_pm u v := by
    obtain ⟨s,hs⟩ := integ hu 0
    obtain ⟨t,ht⟩ := integ hu 1
    rw [hs] at a
    rw [ht] at b
    have h := commonResidualSign_aux_classes (D.w 0) (D.w 1) s t
      (by exact_mod_cast a) (by exact_mod_cast b) η
    have ex := commonResidualSign_aux_expand D dim hu
    rw [hs,ht] at ex
    dsimp only at h
    rw [← ex] at h
    exact h.imp_right (fun h ↦ h.imp_right fun h ↦ h.imp_right fun h ↦ h.resolve_right exclude)
  have cy {y} (hy : y ∈ D.residuals .Y) :
      y = 0 ∨ commonResidualSign_aux_pm y (D.w 0) ∨ commonResidualSign_aux_pm y (D.w 1) ∨
        commonResidualSign_aux_pm y v := by
    apply classify hy
    · simpa [commonResidualSign_aux_det,commonResidualSign_aux_coord] using
        bound (commonResidualSign_aux_w D dim 1) hy
    · simpa [commonResidualSign_aux_det,commonResidualSign_aux_coord] using
        bound (commonResidualSign_aux_w D dim 0) hy
    exact fun h ↦ bad.not_ge (commonResidualSign_aux_test D h (bound hx hy))
  refine ⟨η,?_⟩
  intro Z u hu
  apply commonResidualSign_aux_result D
  cases Z with
  | Y => exact cy hu
  | X =>
    have test {a b c : Fin K.H.d → ℚ} (classify' : ∀ y ∈ D.residuals .Y,
        y = 0 ∨ commonResidualSign_aux_pm y a ∨ commonResidualSign_aux_pm y b ∨
          commonResidualSign_aux_pm y c) :
        |commonResidualSign_aux_det D u a| ≤ 1 := by
      obtain ⟨y,hy,ny,nb,nc⟩ := commonResidualSign_aux_outside (three .Y) b c
      rcases classify' y hy with eq|h|h|h
      · exact (ny eq).elim
      · exact commonResidualSign_aux_test D h (bound hu hy)
      · exact (nb (commonResidualSign_aux_signed h)).elim
      · exact (nc (commonResidualSign_aux_signed h)).elim
    have t₀ := test (a := D.w 0) (b := D.w 1) (c := v) (fun _ h ↦ cy h)
    have t₁ := test (a := D.w 1) (b := D.w 0) (c := v) (by
      intro y hy; have := cy hy; tauto)
    have td := test (a := v) (b := D.w 0) (c := D.w 1) (by
      intro y hy; have := cy hy; tauto)
    apply classify hu
    · simpa [commonResidualSign_aux_det,commonResidualSign_aux_coord] using t₁
    · simpa [commonResidualSign_aux_det,commonResidualSign_aux_coord] using t₀
    intro h
    have di : 1 < |commonResidualSign_aux_det D w v| := by
      unfold w v
      rw [commonResidualSign_aux_det,(commonResidualSign_aux_diag D _).1,
        (commonResidualSign_aux_diag D _).2,(commonResidualSign_aux_diag D _).1,
        (commonResidualSign_aux_diag D _).2,Units.val_neg]
      rcases Int.isUnit_iff.mp η.isUnit with e|e <;> norm_num [e]
    rcases h with rfl|rfl
    · exact di.not_ge td
    · rw [commonResidualSign_aux_detneg,abs_neg] at td
      exact di.not_ge td

end GroupOptimization.DeltaModularIP
end
