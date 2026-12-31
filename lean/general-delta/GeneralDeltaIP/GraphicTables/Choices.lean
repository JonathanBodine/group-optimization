import GeneralDeltaIP.GraphicTables.Network

/-!
# Presenting all tags in a packing by a finite network

We need arcs only for the given finite family. A zero trace uses
coincident endpoints. Each high arc is available on every numbered
lane, so one number avoiding the deletion set works for all of them.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Packing.Lanes

open Finset Matrix Gain GroupConstrainedIP
open scoped Classical
open Assembly StarRefinement GraphPorts

variable {G I A : Type} [AddCommGroup G] {a k v : ℕ}
  {P : Tables I a G} {D : Graph v a} {N : Network P k A}

theorem as_root {T : TransferTable G} {t : Transfer} {b : Tag G} (ok : T.allow t b) :
    ∃ j l, t = root j l := by
  by_cases h : t = 0
  · exact ⟨0, 0, by funext j; simp [h, root]⟩
  obtain ⟨j,l,_,e⟩ := tiny_root (T.small _ _ ok) (T.balanced _ _ ok) h
  exact ⟨j,l,e⟩

def Represents (N : Network P k A) (z : Fin a → ℤ) (τ : I → Tag G) : Prop :=
  ∀ j : Fin (k+1), ∃ f : I → A, ∀ i, N.slot (f i) = i ∧
    root (N.src (f i)) (N.dst (f i)) = P.read z i ∧ N.tag (f i) = τ i ∧
      (N.lane (f i) = none ∨ N.lane (f i) = some j)

theorem present {H : Type} (k : ℕ) (z : H → Fin a → ℤ) (τ : H → I → Tag G)
    (ok : ∀ h i, (P.entry i).allow (P.read (z h) i) (τ h i)) :
    ∃ N : Network P k (H × I × Fin (k+1)), ∀ h, Represents N (z h) (τ h) := by
  choose s d eq using fun h i ↦ as_root (ok h i)
  let N : Network P k (H × I × Fin (k+1)) := {
    slot := fun e ↦ e.2.1
    lane := fun e ↦ if P.read (z e.1) e.2.1 ∈ (P.entry e.2.1).high then some e.2.2 else none
    src := fun e ↦ s e.1 e.2.1
    dst := fun e ↦ d e.1 e.2.1
    tag := fun e ↦ τ e.1 e.2.1
    allow := fun e ↦ by rw [← eq]; exact ok _ _
    low := fun e ↦ by rw [← eq]; split <;> rename_i h <;> simp [h]
  }
  refine ⟨N, fun h j ↦ ⟨fun i ↦ (h,i,j), fun i ↦ ⟨rfl, (eq h i).symm, rfl, ?_⟩⟩⟩
  simp only [N]
  split <;> simp

theorem free_lane (X : Finset (Channel I k)) (small : X.card ≤ k) :
    ∃ j : Fin (k+1), ∀ c ∈ X, c.2.1 ≠ some j := by
  by_contra! cover
  have sub : (univ.image (some : Fin (k+1) → Option _)) ⊆ X.image (fun c ↦ c.2.1) := by
    intro y hy
    obtain ⟨j, _, rfl⟩ := mem_image.mp hy
    obtain ⟨c, hc, eq⟩ := cover j
    exact mem_image.mpr ⟨c,hc,eq⟩
  have h := (card_le_card sub).trans (card_image_le.trans small)
  rw [card_image_of_injective _ (fun _ _ e ↦ Option.some.inj e), card_univ, Fintype.card_fin] at h
  omega

end GroupOptimization.GeneralDeltaIP.Packing.Lanes
