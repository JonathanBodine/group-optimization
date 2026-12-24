import TrimodularIP.RepresentativeCode.Names
import TrimodularIP.RepresentativeCode.Equations
import TrimodularIP.Representatives.Trivial

/-! # Recognizing the components of a unit space from a computed circuit basis -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.RepresentativeCode

open Matrix Finset Circuits Representatives Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

variable {m n p : ℕ} {M : Mat ℤ m n}

open Sites Function

namespace Pieces

variable {A : Mat ℚ n m} {i j : Fin n}

def edges (C : Mat ℤ n m) (f : Fin m → Fin n) : Mat ℚ (m*n) n := of fun t ↦
  let a := (finProdFinEquiv.symm t).1
  let b := (finProdFinEquiv.symm t).2
  fun i ↦ if C b a = 0 then 0 else
    (if i = b then 1 else 0) - (if i = f a then 1 else 0)

theorem edges_iff (C : Mat ℤ n m) (f : Fin m → Fin n) (x : Fin n → ℚ) :
    edges C f *ᵥ x = 0 ↔ ∀ a b, C b a ≠ 0 → x b = x (f a) := by
  have eq (a : Fin m) (b : Fin n) :
      (edges C f *ᵥ x) (finProdFinEquiv (a,b)) =
        if C b a = 0 then 0 else x b - x (f a) := by
    simp only [edges,mulVec,dotProduct,of_apply,Equiv.symm_apply_apply]
    by_cases h : C b a = 0
    · simp [h]
    simp [h,sub_mul,sum_sub_distrib,ite_mul]
  constructor
  · intro h a b hn
    simpa [h,hn,eq_comm,sub_eq_zero] using eq a b
  intro h
  ext t
  obtain ⟨⟨a,b⟩,rfl⟩ := finProdFinEquiv.surjective t
  rw [eq]
  split
  · rfl
  next hn => rw [h _ _ hn,sub_self];rfl

variable (hv : UnitSpace (image A))

def key (hv : UnitSpace (image A)) := names (edges (integralColumns hv) (pivot A))

theorem column (a : Fin A.rank) : Circuits.Circuit (image A) ((integralColumns hv).col a) :=
  (Toolkit.coord_spec (pivotBasis hv) (Equiv.ofInjective _ (pivot_inj A) a)).1

theorem same {a : Fin A.rank} (hi : integralColumns hv i a ≠ 0) :
    key hv i = key hv (pivot A a) :=
  (names_iff _ _ _).mpr fun _ hx ↦ (edges_iff _ _ _).mp hx a i hi

theorem related (hi : ∃ x ∈ image A, x i ≠ 0) (he : key hv i = key hv j) :
    j ∈ piece (image A) i := by
  let x : Fin n → ℚ := fun b ↦ if b ∈ piece (image A) i then 1 else 0
  have hx : edges (integralColumns hv) (pivot A) *ᵥ x = 0 := by
    apply (edges_iff _ _ _).mpr
    intro a b hn
    have h : pivot A a ∈ piece (image A) b :=
      ⟨_,column hv a,hn,by simp [atPivot]⟩
    have iff : b ∈ piece (image A) i ↔ pivot A a ∈ piece (image A) i :=
      ⟨fun k ↦ piece_trans hv k h,fun k ↦ piece_trans hv k (piece_symm h)⟩
    simp [x,iff]
  simpa [x,piece_self hv hi,eq_comm] using (names_iff _ _ _).mp he x hx

theorem expandInt {v : Fin n → ℤ} (hm : realVec v ∈ image A) :
    integralColumns hv *ᵥ (fun a ↦ v (pivot A a)) = v := by
  ext i
  apply Int.cast_injective (α := ℝ)
  have e := rebuild A hm
  rw [← integralEq hv] at e
  simpa [realVec,realMat,mulVec,dotProduct] using congrFun e i

theorem name_eq (hj : j ∈ piece (image A) i) : key hv i = key hv j := by
  obtain ⟨q,hq,hi,hj⟩ := hj
  let s := {k | key hv i = key hv k}
  let v := hide sᶜ q
  have h : integralColumns hv *ᵥ (fun a ↦ v (pivot A a)) = v := by
    ext k
    by_cases hk : k ∈ s
    · rw [show v k = q k from hide_of_notMem _ (by simpa using hk),
        ← congrFun (expandInt hv hq.elementary.mem) k]
      simp only [mulVec,dotProduct]
      apply sum_congr rfl
      intro a _
      by_cases he : integralColumns hv k a = 0
      · simp [he]
      have ha : pivot A a ∈ s := Eq.trans hk (same hv he)
      rw [show v (pivot A a) = q (pivot A a) from hide_of_notMem _ (by simpa using ha)]
    rw [show v k = 0 from hide_of_mem _ hk]
    simp only [mulVec,dotProduct]
    apply sum_eq_zero
    intro a _
    by_cases he : integralColumns hv k a = 0
    · simp [he]
    have ha : pivot A a ∉ s := fun h ↦ hk (Eq.trans h (same hv he).symm)
    rw [show v (pivot A a) = 0 from hide_of_mem _ ha,mul_zero]
  have hm : realVec v ∈ image A := by
    rw [← integralRange hv]
    refine ⟨realVec (fun a ↦ v (pivot A a)),?_⟩
    ext k
    have e := congrArg (Int.cast (R := ℝ)) (congrFun h k)
    simpa [realVec,realMat,mulVec,dotProduct] using e
  have hn : realVec v ≠ 0 := fun e ↦ hi (by simpa [v,hide,s] using congrFun e i)
  have hs : support (realVec v) ⊆ support (realVec q) := by
    simp only [support_realVec]
    rw [show v = hide sᶜ q from rfl,hide_support]
    exact Set.sdiff_subset
  have he := hq.elementary.minimal _ hm hn hs
  by_contra hh
  have : j ∈ support (realVec v) := he.symm ▸ (show j ∈ support (realVec q) by simpa)
  exact this (by simp [v,hide,s,hh])

theorem active :
    (∃ x ∈ image A, x i ≠ 0) ↔ ∃ a, integralColumns hv i a ≠ 0 := by
  constructor
  · rintro ⟨x,hx,hn⟩
    by_contra! h
    have e := rebuild A hx
    rw [← integralEq hv] at e
    exact hn (by rw [← congrFun e i];simp [mulVec,dotProduct,realMat,h])
  rintro ⟨a,ha⟩
  exact ⟨_,(column hv a).elementary.mem,by simpa using ha⟩

theorem trivial_iff (p : ℕ) (h : Fin n → ℤ) :
    i ∈ trivialPositions (image A) p h ↔
      (∃ a, integralColumns hv i a ≠ 0) ∧ ∀ a, key hv i = key hv (pivot A a) →
        (p : ℤ) ∣ h ⬝ᵥ (integralColumns hv).col a := by
  constructor
  · rintro ⟨hi,hb⟩
    refine ⟨(active hv).mp hi,fun a ha ↦ hb _ (column hv a).elementary.mem ?_⟩
    rw [piece_eq hv (related hv hi ha)]
    exact circuit_piece (column hv a) (by simp [atPivot])
  rintro ⟨ha,hb⟩
  refine ⟨(active hv).mpr ha,?_⟩
  intro v hm hs
  rw [← expandInt hv hm,dotProduct_mulVec]
  unfold dotProduct
  apply Finset.dvd_sum
  intro a _
  by_cases hq : v (pivot A a) = 0
  · simp [hq]
  exact dvd_mul_of_dvd_left (hb a (name_eq hv (hs hq))) _

end Pieces

end GroupOptimization.TrimodularIP.RepresentativeCode
