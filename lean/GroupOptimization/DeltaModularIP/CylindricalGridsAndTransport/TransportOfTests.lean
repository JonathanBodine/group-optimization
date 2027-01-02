import GroupOptimization.DeltaModularIP.CylindricalGridsAndTransport.CylindricalGridsHelpers
import GroupOptimization.DeltaModularIP.Shared.Transport.Pairs

noncomputable section

namespace GroupOptimization.DeltaModularIP.Disk

open Module Function Filter
open scoped Classical
open PlaneWall (Sphere)

variable {U E F I J O R C : Type} {n : ℕ}

variable {G : Graph U E}

open private longVectors_aux_limit from GroupOptimization.DeltaModularIP.GraphicReadouts

/-- Proposition 9.9 (Transport of tests). For a full-row-rank system, the sparse or
laminar test at every basis gives bounded vertex or gap error. For explicit readings,
vertex error bounds sparse distance after differencing and gap error bounds laminar
distance. Annular transport, zero pins and projections of physical elements preserve
each error bound. After filling a disk with at least two listed vertices, gap error b
puts V within b of a graphic amalgam and vertex error b does the same for its dual. -/
theorem transportOfTests :
    ((∀ c : ℕ, ∃ b₂ : ℕ, ∀ {I F : Type} [Fintype I] [Fintype F] {n : ℕ}
       (R : Matrix I F (ZMod 2)) (H : Matrix I (Fin (n+1)) (ZMod 2)),
       LinearIndependent (ZMod 2) R.row → testsAtBases R H c →
       error .vertex (equations R H) b₂ ∨ error .gap (equations R H) b₂) ∧
     (∀ b : ℕ, ∃ c : ℕ, ∀ {F : Type} [Fintype F] {n : ℕ}
       (P : Matrix F (Fin (n+1)) (ZMod 2)),
       (error .vertex (equations (1 : Matrix F F (ZMod 2)) P) b → sparseDiff P.row c) ∧
       (error .gap (equations (1 : Matrix F F (ZMod 2)) P) b → lmdLE P.row Set.univ c))) ∧
    (∀ {I F : Type} [Fintype I] [Fintype F] {n : ℕ}
       (R : Matrix I F (ZMod 2)) (H : Matrix I (Fin (n+1)) (ZMod 2)),
       LinearIndependent (ZMod 2) R.row →
       let Q := equations R H
       ∀ kind b, preservesPins kind Q b ∧
         ∀ {U E : Type} [Fintype U] [Fintype E] {G : Graph U E} {m : ℕ}
           (L : Drawing G) (outer : Fin (n+1) → U) (inner : Fin (m+1) → U),
           transportDrawing L outer inner →
           let Q' := transport Q G outer inner
           (error kind Q b → error kind Q' b) ∧ preservesPins kind Q' b) ∧
    (∀ {I F U E : Type} [Fintype I] [Fintype F] [Fintype U] [Fintype E]
       {G : Graph U E} {n : ℕ} (R : Matrix I F (ZMod 2)) (H : Matrix I (Fin (n+1)) (ZMod 2)),
       LinearIndependent (ZMod 2) R.row → 2 ≤ n+1 →
       ∀ (L : Drawing G) (v : Fin (n+1) → U), diskDrawing L v →
       ∀ (V : BinarySpace (F ⊕ E)), fillDisk (equations R H) G v V → ∀ b,
         (error .gap (equations R H) b → nearAmalgam V (Set.range Sum.inl) b) ∧
         (error .vertex (equations R H) b → nearAmalgam (dual V) (Set.range Sum.inl) b)) := by
  refine ⟨⟨transportOfTests_aux_forward,transportOfTests_aux_converse⟩,?_,?_⟩
  · intro I F _ _ n R H _ Q kind b
    have rep := transportOfTests_aux_solutions R H
    refine ⟨transportOfTests_aux_pins rep kind b,?_⟩
    intro U E _ _ G m L outer inner drawing Q'
    have new := transportOfTests_aux_series rep G outer inner
    refine ⟨?_,transportOfTests_aux_pins new kind b⟩
    cases kind with
    | gap =>
      intro err
      apply (transportOfTests_aux_error (transportOfTests_aux_gap new) b).mpr
      have ann := transportOfTests_aux_annulus L outer inner drawing
      exact (Shared.Transport.annularTransfer _ _ _ _ b
        (transportOfTests_aux_translation R H) ann).2 ((transportOfTests_aux_error (transportOfTests_aux_gap rep) b).mp err)
    | vertex =>
      intro err
      apply (transportOfTests_aux_error (transportOfTests_aux_vertex new) b).mpr
      exact Shared.Transport.edgeTransfer _ _ _ _ _
        ((transportOfTests_aux_error (transportOfTests_aux_vertex rep) b).mp err)
  · intro I F U E _ _ _ _ G n R H _ size L v rim V fill b
    have result := transportOfTests_aux_fill (transportOfTests_aux_solutions R H) G v V fill b
    refine ⟨result.1 ?_,result.2⟩
    exact transportOfTests_aux_order F L v rim

end GroupOptimization.DeltaModularIP.Disk
end
