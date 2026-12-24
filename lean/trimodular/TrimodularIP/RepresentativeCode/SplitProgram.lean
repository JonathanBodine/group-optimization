import TrimodularIP.RepresentativeCode.ProjectedSolve

/-! # Uniform signed-split representative program, cleared boxes -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.RepresentativeCode

open Matrix Finset Circuits Representatives Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

variable {m n p : ℕ} {M : Mat ℤ m n}


open Slots Minimum Sites Function

structure SplitAvailable {Ω : Type} (E : Env Ω) (P : Ω → SplitData) : Prop where
  m : SP E (fun u ↦ .idx (P u).m)
  p : SP E (fun u ↦ .idx (P u).p)
  C : SP E (fun u ↦ .integerMatrix (P u).C)
  h : SP E (fun u ↦ .integerVector (P u).h)
  x : SP E (fun u ↦ .integerVector (P u).x)
  b : SP E (fun u ↦ .rats (P u).b)
  plus : SP E (fun u ↦ .mask (Minimum.plus (P u).a))
  negative : SP E (fun u ↦ .mask (Minimum.negative (P u).a))
  D : SP E (fun u ↦ .mask (P u).D)

/-- Minimize on the retained exterior projection. The output vanishes on
both the split support and the discarded components of the actual batch. -/
theorem splitProjectedCode {Ω : Type} {E : Env Ω} {P : Ω → SplitData} (H : SplitAvailable E P) :
    ∃ g : ∀ u, Fin (P u).n → ℤ, SP E (fun u ↦ .integerVector (g u)) ∧
      ∀ u, (P u).Result (g u) ∧
        ∃ (r a : Fin (P u).n → ℤ)
          (e : ExpansionData (overQ (P u).C) (P u).D (rows (P u).D r)
            (Slots.active (P u).D r) (P u).p r (P u).h a)
          (hc : Covers (project (image (overQ (P u).C)) (P u).D) (P u).p a
            (fun i ↦ ((P u).b i : ℝ)) 18),
          ∀ i ∈ omittedRows (P u).D (e.start (P u).nonneg hc (P u).member' (P u).nn).D,
            g u i = 0 := by
  have ht := fun u ↦ (P u).tu
  obtain ⟨r,hr,he⟩ := signedCode H.C H.m H.h H.plus H.negative (hideCode H.D H.x)
    ht (fun u ↦ rfl) (fun u ↦ (P u).split.represents) (fun u ↦ (P u).bound)
    (fun u ↦ hide_nonneg _ (P u).nn)
  choose a ha hc using fun u ↦ (P u).data (he u).1 (he u).2.1 (he u).2.2.1
  have hq : SP E (fun u ↦ .mat (overQ (P u).C)) := H.C
  obtain ⟨R,w,hR,hU,hw,hs⟩ := projectedExpansionCode hq H.m H.D (rowsCode H.D hr) (activeCode H.D hr)
    H.p hr H.b H.x ha (fun u ↦ (P u).nonneg) hc (fun u ↦ (P u).member') (fun u ↦ (P u).nn)
  obtain ⟨g,hg,hb⟩ := projectedCode H.C H.m hw H.x ht (fun _ ↦ rfl) (fun u ↦ (P u).nn)
    hU (fun u ↦ (hs u).2.1)
  refine ⟨g,hg,fun u ↦ ?_⟩
  have h := hs u
  rw [image_columns] at h
  obtain ⟨hzero,eq,z,hz,hl,hu,hv⟩ := hb u
  rw [hR u] at hzero
  refine ⟨⟨fun v hm ↦ ?_,?_⟩,r u,a u,ha u,hc u,hzero⟩
  · have hgv : g u ⬝ᵥ v = w u ⬝ᵥ v := by
      apply Int.cast_injective (α := ℝ)
      rw [← realVec_dot,← realVec_dot,eq _ hm]
    rw [hgv]
    exact h.1 v hm
  linarith only [hv,h.2.2.1 z hz hl hu,(P u).bound_row (he u).2.2.2,(P u).bound_price]

theorem splitCode {Ω : Type} {E : Env Ω} {P : Ω → SplitData} (H : SplitAvailable E P) :
    ∃ g : ∀ u, Fin (P u).n → ℤ, SP E (fun u ↦ .integerVector (g u)) ∧
      ∀ u, (P u).Result (g u) := by
  obtain ⟨g,hg,h⟩ := splitProjectedCode H
  exact ⟨g,hg,fun u ↦ (h u).1⟩

end GroupOptimization.TrimodularIP.RepresentativeCode
