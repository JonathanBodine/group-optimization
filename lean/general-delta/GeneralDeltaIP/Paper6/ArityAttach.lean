import GeneralDeltaIP.Paper6.ArityCost

/-! # Reattaching signed terminals and assigning disjoint internal sites -/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Arity.Local.Splice

open Finset Matrix Module Function Polyhedra Binary PortMinor PortSign
open Gain.Reading Stable.Clause
open scoped Classical

variable {I Y : Type} {s t w r : ℕ} {h m n v : I → ℕ}
  {A : Panel Y t h m n} {R : ∀ i, Network (m i) (n i) (v i)}
  {e : Fin t ⊕ Fresh R ≃ Fin s}

theorem site_lift (f : Fin t → Fin s) (b : Flag t) :
    site (lift f b) = (site b).map f := by cases b <;> rfl

theorem site_lift_eq (f : Fin t → Fin s) (hf : Injective f) (a b : Flag t)
    (h : site (lift f a) = site (lift f b)) : site a = site b := by
  rw [site_lift,site_lift] at h
  cases ha : site a <;> cases hb : site b <;> simp [ha,hb,hf.eq_iff] at h ⊢
  exact h

theorem site_ne_fresh (b : Flag t) (q : Fresh R) :
    site (lift (e ∘ Sum.inl) b) ≠ some (e (.inr q)) := by
  rw [site_lift]
  cases site b <;> simp

theorem assign_old (ok : ∀ i, (R i).Replaces (A.block i)) (i : I) (j : Site (m i)) :
    assign A R e i ((R i).original j) = lift (e ∘ Sum.inl) (A.labels i j) := by
  have h : (R i).original j ∈ Set.range (R i).original := ⟨j,rfl⟩
  rw [assign,dite_eq_left h,(ok i).injective (Classical.choose_spec h)]

theorem assign_new (i : I) (j : Fin (v i+1)) (h : j ∉ Set.range (R i).original) :
    assign A R e i j = some (e (.inr ⟨i,j,h⟩),true) := by
  rw [assign,dite_eq_right h]

theorem distinct [DecidableEq I] (hd : A.Ready)
    (ok : ∀ i, (R i).Replaces (A.block i)) (i : I) :
    Injective (site ∘ assign A R e i) := by
  intro j k eq
  simp only [Function.comp_apply] at eq
  by_cases hj : j ∈ Set.range (R i).original
  · obtain ⟨a,rfl⟩ := hj
    rw [assign_old ok] at eq
    by_cases hk : k ∈ Set.range (R i).original
    · obtain ⟨b,rfl⟩ := hk
      rw [assign_old ok] at eq
      exact congrArg _ (hd.distinct i (site_lift_eq _
        (e.injective.comp Sum.inl_injective) _ _ eq))
    rw [assign_new i k hk] at eq
    exact (site_ne_fresh _ _ eq).elim
  rw [assign_new i j hj] at eq
  by_cases hk : k ∈ Set.range (R i).original
  · obtain ⟨b,rfl⟩ := hk
    rw [assign_old ok] at eq
    exact (site_ne_fresh _ _ eq.symm).elim
  rw [assign_new i k hk] at eq
  simpa [site] using eq

theorem simple_fixed [DecidableEq I] (hd : A.Ready) (y : Y) :
    Gain.Reading.Simple (link (fixed A R e y).1 (fixed A R e y).2) := by
  refine simple_link _ _ fun he ↦ ?_
  have h := hd.simple y (site_lift_eq (e ∘ Sum.inl)
    (e.injective.comp Sum.inl_injective) (A.fixed y).1 (A.fixed y).2 he)
  exact congrArg (lift (e ∘ Sum.inl)) h

end GroupOptimization.GeneralDeltaIP.Paper.S6.Arity.Local.Splice
