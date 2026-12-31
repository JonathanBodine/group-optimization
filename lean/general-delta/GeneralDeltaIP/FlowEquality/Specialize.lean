import GeneralDeltaChallenges.FlowEqualitySkew
import GeneralDeltaIP.FlowEquality.WickMap
import GeneralDeltaIP.FlowEquality.Match

/-! # Nonvanishing at the reference matching -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Equality

open Matrix Finset Wick
open scoped Classical

variable {V I G R S : Type} [AddCommGroup G] [CommRing R] [CommRing S]
  [Fintype V] [Fintype I] (f : I → Dart V)

theorem adjacency_map (c : I ⊕ V → R) (g : R →+* S) :
    (adjacency f c).map g = adjacency f (fun e ↦ g (c e)) := by
  ext x y
  simp only [adjacency,Matrix.map_apply,Matrix.sum_apply,alt,of_apply,map_sum,map_sub]
  exact sum_congr rfl fun _ _ ↦ by split_ifs <;> simp

theorem generic_eq (c : I ⊕ V → ℂ) :
    generic f c = adjacency f (fun e ↦ algebraMap (Pol V I) (Fn V I)
      (MvPolynomial.X e * MvPolynomial.C (c e))) := adjacency_map f _ _

theorem generic_skew (c : I ⊕ V → ℂ) :
    (generic f c)ᵀ = -generic f c := by
  rw [generic_eq]
  ext x y
  simp only [adjacency,transpose_apply,Matrix.neg_apply,Matrix.sum_apply,alt,of_apply]
  rw [← sum_neg_distrib]
  apply sum_congr rfl
  intro i _
  rw [neg_sub]

private def setting : I ⊕ V → ℂ := Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)

private def canonical (V : Type) : Matrix (State V) (State V) ℂ :=
  of fun x y ↦ if mate x = y then (if x.2 then 1 else -1) else 0

private theorem ref_eq (c : I ⊕ V → ℂ) (one : ∀ v, c (.inr v) = 1) :
    (poly f c).map (MvPolynomial.eval setting) = canonical V := by
  rw [poly,adjacency_map]
  ext ⟨v,a⟩ ⟨u,b⟩
  cases a <;> cases b <;> simp [adjacency,Matrix.sum_apply,Fintype.sum_sum_type,alt,
    leftEnd,rightEnd,setting,one,canonical,mate,ite_and,Finset.sum_ite_eq',sum_sub_distrib]
  by_cases h : v = u
  · simp [h]
  simp [h,Ne.symm h]

private theorem ref_inv (V : Type) [Fintype V] : canonical V * -canonical V = 1 := by
  ext ⟨v,a⟩ ⟨u,b⟩
  rw [Matrix.mul_apply,sum_eq_single (mate (v,a))]
  · cases a <;> cases b <;> by_cases h : v = u <;> simp [canonical,mate,Matrix.one_apply,h]
  · intro z _ h
    simp [canonical,Ne.symm h]
  · simp

theorem generic_unit (c : I ⊕ V → ℂ) (one : ∀ v, c (.inr v) = 1) :
    IsUnit (generic f c).det := by
  apply isUnit_iff_ne_zero.mpr
  intro z
  replace z := ((algebraMap (Pol V I) (Fn V I)).map_det (poly f c)).trans z
  have hp := (IsFractionRing.injective (Pol V I) (Fn V I)).eq_iff.mp
    (z.trans (map_zero _).symm)
  have ev := (MvPolynomial.eval setting).map_det (poly f c)
  rw [hp,map_zero] at ev
  change 0 = ((poly f c).map (MvPolynomial.eval setting)).det at ev
  rw [ref_eq f c one] at ev
  have eq := congrArg Matrix.det (ref_inv V)
  rw [det_mul,← ev,zero_mul,det_one] at eq
  exact zero_ne_one eq

omit [Fintype V] in
private theorem ref_pf (L : List V) (nd : L.Nodup) :
    pf (fun x y ↦ canonical V x y) (states L) = 1 := by
  induction L with
  | nil => rfl
  | cons v L ih =>
    have ⟨no,tail⟩ := List.nodup_cons.mp nd
    change pf _ ((v,true) :: (v,false) :: states L) = 1
    rw [pf_cons,contract,ih tail,contract_zero]
    · simp [canonical,mate]
    intro x hx
    have ne : mate (v,true) ≠ x := fun eq ↦ no (by rw [← eq] at hx; exact (states_mem _ _).mp hx)
    simp [canonical,ne]

theorem generic_pf (c : I ⊕ V → ℂ) (one : ∀ v, c (.inr v) = 1)
    (L : List V) (nd : L.Nodup) :
    pf (fun x y ↦ generic f c x y) (states L) ≠ 0 := by
  let φ := algebraMap (Pol V I) (Fn V I)
  let ε : Pol V I →+* ℂ := MvPolynomial.eval setting
  let R := fun a b ↦ ∃ p : Pol V I, φ p = a ∧ ε p = b
  have ok := pf_rel R ⟨1,map_one _,map_one _⟩ ⟨0,map_zero _,map_zero _⟩
    (fun ⟨p,h,k⟩ ⟨q,u,v⟩ ↦ ⟨p*q,by rw [map_mul,h,u],by rw [map_mul,k,v]⟩)
    (fun ⟨p,h,k⟩ ⟨q,u,v⟩ ↦ ⟨p-q,by rw [map_sub,h,u],by rw [map_sub,k,v]⟩)
    id (fun x y ↦ generic f c x y) (fun x y ↦ canonical V x y)
    (fun x y ↦ ⟨poly f c x y,rfl,congrArg (fun T ↦ T x y) (ref_eq f c one)⟩) (states L)
  obtain ⟨p,a,b⟩ := ok
  rw [List.map_id,ref_pf L nd] at b
  intro z
  have hp := (IsFractionRing.injective (Pol V I) (Fn V I)).eq_iff.mp
    ((a.trans z).trans (map_zero _).symm)
  simp [hp] at b

end GroupOptimization.GeneralDeltaIP.Flow.Equality
