import GeneralDeltaChallenges.Paper6Shore
import GeneralDeltaIP.FlowCertificate.Results
import GeneralDeltaIP.FlowTariff.Results

/-! # Collecting the threshold counts gives all dual coefficients -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Shore

open Finset Matrix GeneralDeltaIP.Flow Flow.Cone Flow.Cone.Tariff FiniteLP
open GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

variable {n m : ℕ} {f : Fin m → Dart (Fin n)} {c x : Fin m → ℤ}
    {Z : Witness (Row (Fin m)) (Col (Fin n) (Fin m))}

theorem dartBound (d : Dart (Fin n)) (v : Fin n) : |d.val v| ≤ 1 := by
  have h := d.diff
  simp only [Dart.val,Pi.sub_apply,atom,sgn]
  split_ifs <;> norm_num <;> grind

theorem ternary (f : Fin m → Dart (Fin n)) (c : Fin m → ℤ) (t : Bool) :
    (model f c t).Small 1 := by
  rintro (d|j|⟨i,j,d⟩) (k|v|⟨l,v⟩|⟨l,k⟩)
  all_goals
    apply Nat.size_le.mpr
    simp only [model,Matrix.of_apply,entry,cap,u,Tariff.slope,factor,axis,sgn]
    try first | decide | split_ifs <;> norm_num
  have h := abs_le.mp <| dartBound (f j) v
  unfold Values
  omega

def dual (Z : Witness (Row (Fin m)) (Col (Fin n) (Fin m))) : Dual n m :=
  ⟨Z.p,price Z.x,level Z.x,height Z.x⟩

theorem counted (D : Dual n m) (f : Fin m → Dart (Fin n)) (e j : Fin m) :
    (∑ S ∈ D.support f e, D.α f e S * q f S e j) =
      ∑ a ∈ D.rangeOf f e, bill (D.shore e a) f e j := by
  have eq := sum_fiberwise_of_maps_to' (s := D.rangeOf f e) (t := D.support f e)
    (g := D.shore e) (fun a ha ↦ mem_image_of_mem _ ha) (fun S ↦ q f S e j)
  simp only [sum_const,nsmul_eq_mul] at eq
  simpa [Dual.α,q,bill] using eq

theorem final (H : (model f c false).Cert Z) : (dual Z).Final f c := by
  obtain ⟨r,ctl,main⟩ := (primal_iff _).mp H.primal
  refine ⟨⟨H.pos,?_,?_,?_,?_,?_⟩,ternary _ _ _,Z,H,rfl⟩
  · intro e
    have sub : (dual Z).support f e ⊆ univ.image (fun v ↦ cut Z.x e (level Z.x e v)) := by
      intro S h
      obtain ⟨a,ha,rfl⟩ := mem_image.mp h
      obtain ⟨v,hv⟩ := representative (e := e) ctl ha
      exact mem_image.mpr ⟨v,mem_univ _,hv⟩
    exact (card_le_card sub).trans (card_image_le.trans (by simp))
  · intro e S
    simp [Dual.α,Dual.support,Finset.card_pos,Finset.Nonempty]
  · intro e S h
    obtain ⟨a,ha,rfl⟩ := mem_image.mp h
    have pos : 0 < height Z.x e := by
      rw [← band_size ctl]
      exact_mod_cast Finset.card_pos.mpr ⟨a,ha⟩
    have hit := cut_cross (i := e) (a := a) ctl ha
    exact ⟨hit,both_hard H pos hit⟩
  · intro j
    have main := main j
    rw [lhs,r.2 rfl,zero_add,dotProduct_comm] at main
    have hj : (dual Z).cuts f j ≤ ∑ i, charge Z.x i j := by
      refine sum_le_sum fun e _ ↦ ?_
      rw [counted]
      exact bill_sum ctl e j
    change 0 ≤ (Z.p:ℤ) * c j - price Z.x ⬝ᵥ Values f j - (dual Z).cuts f j
    linarith
  intro j
  unfold Dual.r
  ring

end GroupOptimization.GeneralDeltaIP.Paper.S6.Shore
