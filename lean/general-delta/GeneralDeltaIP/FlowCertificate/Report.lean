import GeneralDeltaIP.FlowCertificate.Optimal

/-! # Listing only attained thresholds and bounding all coordinate losses -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Cone.Tariff

open Finset Matrix
open scoped Classical

open FiniteLP

variable {V I : Type} [LinearOrder V] [Fintype V] [Fintype I]
  {f : I → Dart V} {c : I → ℤ} {trial : Bool} {Z : Witness (Row I) (Col V I)}

variable {x : Col V I → ℤ} {e : I} {a : ℤ} {z : I → ℤ}

def report (f : I → Dart V) (Z : Witness (Row I) (Col V I)) : Report V I where
  scale := Z.p
  price := price Z.x
  loss := height Z.x
  shore := fun i v ↦ cut Z.x i (level Z.x i v)
  active := fun i v ↦ 0 < height Z.x i ∧ crosses (cut Z.x i (level Z.x i v)) (f i)

omit [Fintype I] in
theorem representative (ctl : Control f x) (ha : a ∈ band f x e) :
    ∃ v, cut x e (level x e v) = cut x e a := by
  obtain ⟨v,hv,least⟩ := (cut x e a).exists_min_image (level x e) ⟨_,(cut_ends ctl ha).1⟩
  refine ⟨v,Finset.ext fun w ↦ ?_⟩
  exact ⟨fun h ↦ mem_filter.mpr ⟨mem_univ w,
    (mem_filter.mp hv).2.trans (mem_filter.mp h).2⟩,
    fun h ↦ mem_filter.mpr ⟨mem_univ w,least w h⟩⟩

theorem pointwise (H : (model f c false).Cert Z) (j : I) :
    price Z.x ⬝ᵥ Values f j ≤ (Z.p:ℤ) * c j + height Z.x j := by
  obtain ⟨r,ctl,main⟩ := (primal_iff _).mp H.primal
  have e := main j
  rw [lhs,r.2 rfl,zero_add,dotProduct_comm,← add_sum_erase _ _ (mem_univ j)] at e
  have nn : 0 ≤ ∑ i ∈ univ.erase j, charge Z.x i j := by
    refine sum_nonneg fun i hi ↦ ?_
    exact (abs_nonneg _).trans (ctl.other i j (mem_erase.mp hi).1)
  unfold height
  linarith

theorem charge_cover (H : (model f c false).Cert Z) (b : bits z) (flow : flux f z = 0)
    (no : ¬∃ i v, (report f Z).active i v ∧ load f z ((report f Z).shore i v) ≤ 2) (i : I) :
    2 * height Z.x i ≤ charge Z.x i ⬝ᵥ z := by
  have ctl := ((primal_iff _).mp H.primal).2.1
  have valid := binaryValid f z b flow
  have eq : 2 * height Z.x i = ∑ _ ∈ band f Z.x i, (2:ℤ) := by
    rw [sum_const,nsmul_eq_mul,band_size ctl,mul_comm]
  rw [eq]
  refine le_trans (sum_le_sum fun a ha ↦ ?_) (bill_lower ctl valid.nonneg i)
  have big : ¬ load f z (cut Z.x i a) ≤ 2 := by
    obtain ⟨v,h⟩ := representative ctl ha
    have pos : 0 < height Z.x i := by
      rw [← band_size ctl]
      exact_mod_cast Finset.card_pos.mpr ⟨a,ha⟩
    intro small
    refine no ⟨i,v,⟨pos,?_⟩,?_⟩
    · rw [h]
      exact cut_cross ctl ha
    simpa [report,h] using small
  have := load_even flow (cut Z.x i a)
  have := b i
  omega

theorem report_cover (H : (model f c false).Cert Z) (z : I → ℤ) (b : bits z) (flow : flux f z = 0) :
    2 * ∑ i, height Z.x i ≤ (Z.p:ℤ) * (c ⬝ᵥ z) ∨
      ∃ i v, (report f Z).active i v ∧ load f z ((report f Z).shore i v) ≤ 2 := by
  obtain ⟨r,_,main⟩ := (primal_iff _).mp H.primal
  refine or_iff_not_imp_right.mpr fun no ↦ ?_
  rw [Finset.mul_sum]
  refine le_trans (sum_le_sum fun i _ ↦ charge_cover H b flow no i) ?_
  have eq := total_lhs f Z.x z
  rw [r.2 rfl,flow,dotProduct_zero,zero_mul,zero_add,zero_add,dotProduct_comm] at eq
  rw [← eq]
  change lhs f Z.x ⬝ᵥ z ≤ (Z.p:ℤ) * (c ⬝ᵥ z)
  rw [← smul_eq_mul,← smul_dotProduct]
  exact sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (main i)
    ((binaryValid f z b flow).nonneg i)

theorem report_valid (H : (model f c false).Cert Z) : (report f Z).Valid f c := by
  have ctl := ((primal_iff _).mp H.primal).2.1
  constructor
  · change 0 < (Z.p:ℤ)
    exact_mod_cast H.pos
  · intro i
    change 0 ≤ -charge Z.x i i
    exact neg_nonneg.mpr (ctl.diag i)
  · exact pointwise H
  · intro i v a
    exact both_hard (e := i) (a := level Z.x i v) H a.1 a.2
  · exact report_cover H

end GroupOptimization.GeneralDeltaIP.Flow.Cone.Tariff
