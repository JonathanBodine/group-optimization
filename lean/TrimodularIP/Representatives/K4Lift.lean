import TrimodularIP.Representatives.K4Minor

/-! # Lifting the six edges across an independent contraction in Appendix B.1 -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Representatives

open Matrix Function Sites Circuits Module

variable {ι : Type} {V : Submodule ℝ (ι → ℝ)} {a b : ι} {S : Set ι}
  {e : Fin 6 ↪ ι} {s : Fin 6 → ℤ} {P : Triple →ₗ[ℝ] (ι → ℝ)}

theorem contraction_inj (hs : ∀ i, |s i| = 1) (hc : inside V (S \ Set.range e) = ⊥) :
    Set.InjOn (signedProjection e s) (inside V S : Set (ι → ℝ)) := by
  intro x hx y hy he
  have hxy := (inside V S).sub_mem hx hy
  obtain ⟨hm,hsub⟩ := mem_inside.mp hxy
  suffices x - y ∈ inside V (S \ Set.range e) by
    rw [hc,Submodule.mem_bot] at this
    exact sub_eq_zero.mp this
  refine mem_inside.mpr ⟨hm,fun i hi ↦ ⟨hsub hi,?_⟩⟩
  rintro ⟨j,rfl⟩
  have hn : (s j:ℝ) ≠ 0 := by
    exact_mod_cast (show s j ≠ 0 from fun eq ↦ by simpa [eq] using hs j)
  apply hi
  rw [Pi.sub_apply]
  exact sub_eq_zero.mpr (mul_left_cancel₀ hn (congrFun he j))

theorem k4Lift (hs : ∀ i, |s i| = 1) (hc : inside V (S \ Set.range e) = ⊥)
    (hm : (inside V S).map (signedProjection e s) = null k4Equations) :
    ∃ P : Triple →ₗ[ℝ] (ι → ℝ), Injective P ∧ LinearMap.range P = inside V S ∧
      ∀ t, signedProjection e s (P t) = k4Pattern t := by
  have h (t : Triple) : ∃ x ∈ inside V S, signedProjection e s x = k4Pattern t := by
    change k4Pattern t ∈ (inside V S).map (signedProjection e s)
    rw [hm,k4Pattern_iff];exact ⟨t,rfl⟩
  choose p hp he using h
  have hin := contraction_inj hs hc
  let P : Triple →ₗ[ℝ] (ι → ℝ) :=
    { toFun := p
      map_add' := by
        intro t u
        apply hin (hp _) ((inside V S).add_mem (hp t) (hp u))
        rw [map_add,he,he,he]
        ext i
        fin_cases i <;> simp [k4Pattern] <;> ring
      map_smul' := by
        intro c t
        apply hin (hp _) ((inside V S).smul_mem _ (hp t))
        rw [map_smul,he,he,RingHom.id_apply]
        ext i
        fin_cases i <;> simp [k4Pattern] <;> ring }
  refine ⟨P,?_,le_antisymm ?_ ?_,he⟩
  · intro t u eq
    have ht := (he t).symm.trans ((congrArg (signedProjection e s) eq).trans (he u))
    ext i
    fin_cases i
    · exact congrFun ht 0
    · exact congrFun ht 1
    · exact congrFun ht 2
  · rintro _ ⟨t,rfl⟩
    exact hp t
  intro x hx
  have hz : signedProjection e s x ∈ null k4Equations := by
    rw [← hm];exact ⟨x,hx,rfl⟩
  obtain ⟨t,ht⟩ := (k4Pattern_iff _).mp hz
  exact ⟨t,hin (hp _) hx ((he t).trans ht)⟩

end GroupOptimization.TrimodularIP.Representatives
