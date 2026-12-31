import GeneralDeltaChallenges.FlowEqualityLink

/-! # Lifting a clean specialization -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Equality

open Matrix Finset
open scoped Classical

variable {U I V K : Type} [Field K] {S T : Finset U}

theorem clean_iff (B : Matrix U U K) :
    CleanMinor B S T ↔ ∀ x : T → K, (B.submatrix ((↑) : S → U) ((↑) : T → U)) *ᵥ x = 0 → x = 0 := by
  constructor
  · intro clean x zero
    let u : U → K := fun i ↦ if h : i ∈ T then x ⟨i,h⟩ else 0
    have eq := clean u (fun i hi ↦ by simp [u,hi]) (by
      intro i hi
      have e := congrFun zero ⟨i,hi⟩
      rw [← sum_attach]
      rw [Finset.attach_eq_univ]
      simpa [u,mulVec,dotProduct] using e)
    ext i
    simpa [u] using eq i
  · intro clean x off van i
    by_cases hi : i ∈ T
    · have eq := clean (fun j ↦ x j) (by
        ext j
        have e := van j j.property
        rw [← sum_attach] at e
        rw [Finset.attach_eq_univ] at e
        exact e)
      exact congrFun eq ⟨i,hi⟩
    exact off i hi

theorem clean_det (B : Matrix U U K) (e : T ≃ S) :
    CleanMinor B S T ↔ (B.submatrix (fun x ↦ (e x).val) ((↑) : T → U)).det ≠ 0 := by
  rw [clean_iff,Ne,← exists_mulVec_eq_zero_iff]
  constructor
  · rintro h ⟨x,nz,hx⟩
    apply nz
    apply h
    ext i
    obtain ⟨j,rfl⟩ := e.surjective i
    exact congrFun hx j
  · intro h x hx
    by_contra nz
    exact h ⟨x,nz,funext fun j ↦ congrFun hx (e j)⟩

theorem clean_generic (B : Matrix U U (Pol V I)) (a : I ⊕ V → ℂ)
    (sz : S.card = T.card) (h : CleanMinor (B.map (MvPolynomial.eval a)) S T) :
    CleanMinor (B.map (algebraMap (Pol V I) (Fn V I))) S T := by
  let e : T ≃ S := Fintype.equivOfCardEq (by simpa using sz.symm)
  rw [clean_det _ e] at h ⊢
  let A := B.submatrix (fun x ↦ (e x).val) ((↑) : T → U)
  intro z
  replace z := ((algebraMap (Pol V I) (Fn V I)).map_det A).trans z
  have hp := (IsFractionRing.injective (Pol V I) (Fn V I)).eq_iff.mp
    (z.trans (map_zero _).symm)
  exact h (((MvPolynomial.eval a).map_det A).symm.trans (by rw [hp,map_zero]))

end GroupOptimization.GeneralDeltaIP.Flow.Equality
