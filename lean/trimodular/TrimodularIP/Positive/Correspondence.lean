import TrimodularIP.Positive.Restriction

/-!
# Full-coordinate projection of a patch
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.Positive

open Circuits Matrix Sites Representatives Marked Negative Finset Function
open scoped Classical

variable {ι κ τ : Type} {n : ℕ} {D : Matrix ι (Fin n) ℤ} {F : Matrix κ (Fin n) ℝ}
  {γ : Fin n → ℤ} {v y z : Fin n → ℝ} {j : κ} {L : (Fin n → ℝ) →ₗ[ℝ] ℝ}

variable {S : Set ι} {J A : Finset ι}

variable [Fintype ι] [Fintype κ] {I : Finset ι} {q : Fin n → ℤ} {m : κ → ℤ}

variable {s : ℕ} {P : Matrix (Fin n) (Fin s) ℤ} {u : Fin s → S}

variable {D' : Matrix ι (Fin s) ℤ} {F' : Matrix κ (Fin s) ℝ} {γ' : Fin s → ℤ}
  {p k : ι} {a : ι → ℝ}

structure Corresponds (D : Matrix ι (Fin n) ℤ) (F : Matrix κ (Fin n) ℝ)
    (S : Set ι) (I : Finset ι) (D' : Matrix ι (Fin s) ℤ) (F' : Matrix κ (Fin s) ℝ) : Prop where
  proj : ∀ a, Projection.Feasible D' F' I a ↔ ∃ x, Fiber D F S I a x

omit [Fintype κ] in
theorem Patch.project (h : Patch D F γ j S I) (hi : I.Nonempty) :
    ∃ (s : ℕ) (D' : Matrix ι (Fin s) ℤ) (F' : Matrix κ (Fin s) ℝ) (γ' : Fin s → ℤ),
      Projection.LocalData D' F' γ' I ∧ Projection.Excludes D' F' γ' ∧
      Corresponds D F S I D' F' := by
  obtain ⟨s,P,u,c,hb⟩ := Face.build_chart h.data.rows S
  refine ⟨s,D*P,F*realMat P,γ ᵥ* P,h.data.chart_data hi c hb,?_,⟨?_⟩⟩
  · intro r hr ht
    apply h.excludes (P *ᵥ r)
    · rw [realVec_mulVec];exact c.supported _
    · rw [realVec_mulVec]; exact (restrict_slab D F P _).mp hr
    unfold TargetResidue at *
    rwa [dotProduct_mulVec]
  intro a
  constructor
  · rintro ⟨x,hx,he⟩
    refine ⟨_,c.supported x,(restrict_slab D F P x).mp hx,?_⟩
    rw [← restrict_eval];exact he
  rintro ⟨x,hx⟩
  have he := c.inverse x hx.onFace
  refine ⟨_,(restrict_slab D F P _).mpr (by rw [he];exact hx.slab),?_⟩
  rw [restrict_eval,he]
  exact hx.readings


omit [Fintype ι] [Fintype κ] in
theorem Corresponds.lift (c : Corresponds D F S I D' F')
    (ho : On D S y) (hy : InQ3 D F y) :
    Projection.Feasible D' F' I (realMat D *ᵥ y) :=
  (c.proj _).mpr ⟨y,ho,hy,fun _ _ ↦ rfl⟩

omit [Fintype ι] [Fintype κ] in
theorem Corresponds.projected (c : Corresponds D F S I D' F')
    (h : ProjectedVertex D' F' Set.univ I a) : ProjectedVertex D F S I a := by
  intro x y hx hy ho ho' he i hi
  obtain ⟨x',hx',hex⟩ := c.lift ho hx
  obtain ⟨y',hy',hey⟩ := c.lift ho' hy
  have hp := h x' y' hx' hy' (fun _ _ ↦ trivial) (fun _ _ ↦ trivial) (by
    intro k hk
    rw [hex k hk,hey k hk]
    exact he k hk) i hi
  rwa [hex i hi] at hp

theorem Corresponds.hit (c : Corresponds D F S I D' F')
    (h : Patch D F γ j S I) (hc : Projection.LocalData D' F' γ' I)
    (hp : p ∈ I) : Projection.Hit hc {p} := by
  by_contra hn
  have he := (Projection.one_anchor hp hn).feasible
  rw [Projection.point_self] at he
  obtain ⟨x,hx⟩ := (c.proj _).mp he
  exact h.units _ hp _ hx

end GroupOptimization.TrimodularIP.Positive
