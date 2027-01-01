import GeneralDeltaIP.Paper3.DiamondTrack
import GeneralDeltaIP.Paper3.DiamondBalance

/-!
# Ordered horizontal and vertical tracks
-/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

namespace Diamond

open Binary Relations Function
open Module (finrank)
open scoped Classical

variable {n m r k : ℕ} {I : Type}
variable {w : Bits (Tile n)} {u : Bits (Place n)} {A B X K : Set (Place n)} {e : Tile n}

structure Lines (w : Bits (Tile n)) (u : Bits (Place n)) (m : ℕ) where
  h : Fin (m+1) → ℕ → ℕ
  path : ∀ i, Track w u (h i)
  order : ∀ x ≤ 2*n, StrictMono (fun i ↦ h i x)

theorem arrange (wide : 0 < n) (pack : Pack w u m) : Nonempty (Lines w u m) := by
  obtain ⟨D,apart,join⟩ := pack
  choose h path live using fun i ↦ asTrack wide (join i)
  have inj (x) (bound : x ≤ 2*n) : Injective (fun i ↦ h i x) := by
    intro i j eq
    by_contra ne
    change h i x = h j x at eq
    have hit := live i x bound
    rw [eq] at hit
    exact Set.disjoint_left.mp (apart ne) hit (live j x bound)
  let A := Finset.univ.image (fun i ↦ h i 0)
  have card : A.card = m+1 := by rw [Finset.card_image_of_injective _ (inj 0 (by omega))]; simp
  let f := A.orderEmbOfFin card
  have lift (i) : ∃ j, h j 0 = f i :=
    (Finset.mem_image.mp (A.orderEmbOfFin_mem card i)).imp fun _ h ↦ h.2
  choose j reads using lift
  have mono : StrictMono (fun i ↦ h (j i) 0) := by simp only [reads]; exact f.strictMono
  refine ⟨fun i ↦ h (j i),fun i ↦ path (j i),?_⟩
  intro x bound i l lt
  change h (j i) x < h (j l) x
  have jl : j i ≠ j l := fun eq ↦ lt.ne (mono.injective (congrArg (fun p ↦ h p 0) eq))
  induction x with
  | zero => exact mono lt
  | succ x ih =>
    have ne : h (j i) (x+1) ≠ h (j l) (x+1) := (inj _ bound).ne jl
    have := ih (by omega)
    have := (path (j i)).even x (by omega)
    have := (path (j l)).even x (by omega)
    have := (path (j i)).speed x bound
    have := (path (j l)).speed x bound
    omega

theorem mesh (w : Bits (Tile n)) (wide : 8*m < n) :
    ∃ u, Nonempty (Lines w u m) ∧ Nonempty (Lines (rotate w) (rotate u) m) := by
  obtain ⟨u,⟨h,v⟩,_⟩ := run w wide
  exact ⟨u,arrange (by omega) h,arrange (by omega) v⟩

end Diamond

end GroupOptimization.GeneralDeltaIP.Paper.S3
