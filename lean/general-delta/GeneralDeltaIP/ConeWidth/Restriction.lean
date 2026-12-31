import GeneralDeltaIP.ConeWidth.Transfer
import GeneralDeltaIP.Collective.Results
import GeneralDeltaIP.LiftPad.Results

/-!
# Descending to the collective support after pinning

Annihilation of zero-residue words descends by zero padding. The
explicit pins from both stages suffice on the original cone.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Gain.ConeWidth

open Finset Matrix Module Cap
open scoped Classical

variable {N h r a d : ℕ} {T : Matrix (Fin h) (Fin N) ℤ} {W : Matrix (Fin r) (Fin N) ℤ}
variable {b : Fin r → ℤ} {M c k : ℕ}

theorem Kill.restrict (kill : Kill T W M b) (F : Finset (Fin N)) :
    Kill (restrictCols F T) (restrictCols F W) M b := by
  intro x box ker dv
  obtain ⟨z,hz,bz,rfl⟩ := pad_word F x box
  rw [restrict_int T hz] at ker
  simp only [restrict_int W hz] at dv ⊢
  exact kill z bz ker dv

theorem restrict_regular (fit : Fits TUFamily T) (F : Finset (Fin N)) :
    Fits TUFamily (restrictCols F T) := by
  have eq : rowSpace (restrictCols F T) =
      Replication.copies (Binary.project (rowSpace T) (F : Set (Fin N))) (F.orderIsoOfFin rfl) := by
    rw [Replication.copies, Binary.project, ← Submodule.map_comp]
    exact Replication.span_read T (F.orderEmbOfFin rfl)
  rw [Fits,TUFamily,eq,Replication.rho_copies (F.orderIsoOfFin rfl).surjective]
  exact (rho_project_le _ _).trans fit

theorem lift_pins (S : Finset (Fin N)) (F : Finset (Fin N))
    (support : ∀ x, Cone T (univ \ S) x → On F x)
    (small : Small (restrictCols F T) (restrictCols F W) b c) :
    Small T W b (S.card + c) := by
  obtain ⟨Y,hy,ann⟩ := small
  let f := F.orderEmbOfFin rfl
  refine ⟨S ∪ Y.image f,(card_union_le ..).trans
    (Nat.add_le_add_left (card_image_le.trans hy) _),?_⟩
  intro x hx
  have hf : On F x := support x
    ⟨fun i hi ↦ hx.1 i fun e ↦ hi (sdiff_subset_sdiff Subset.rfl subset_union_left e), hx.2⟩
  rw [← restrict_real W hf]
  refine ann (x ∘ f) ⟨?_,fun i ↦ hx.2.1 _,(restrict_real T hf).trans hx.2.2⟩
  intro i hi
  have mem : i ∈ Y := by simpa using hi
  exact hx.1 (f i) fun e ↦ (mem_sdiff.mp e).2 (mem_union_right _ (mem_image_of_mem f mem))

theorem Small.mono (h : Small T W b c) (le : c ≤ k) : Small T W b k := by
  obtain ⟨S,hS,ann⟩ := h
  exact ⟨S,hS.trans le,ann⟩

theorem loss (step : KillAt k d M c)
    (reg : Fits TUFamily T) (frame : Frame T W d) (kill : Kill T W M b)
    (S : Finset (Fin N)) (rank : gainRank T W (collective T (univ \ S)) ≤ k) :
    Small T W b (S.card + c) := by
  let F := collective T (univ \ S)
  exact lift_pins S F (fun _ hx ↦ hx.on_collective)
    (step _ _ (restrict_regular reg F) (frame.restricted_cap F) rank _ (kill.restrict F))

end GroupOptimization.GeneralDeltaIP.Gain.ConeWidth
