import GeneralDeltaIP.ClauseBonus.Results

/-! # Returning vertex sets from a numbered graph -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Stable

open Finset
open scoped Classical

variable {V H : Type} {L : Numbering V}

def pushSet (L : Numbering V) (S : Finset (Fin L.n)) := S.map L.e.toEmbedding

theorem in_pushSet {x : Fin L.n} {S : Finset (Fin L.n)} :
    L.e x ∈ pushSet L S ↔ x ∈ S := by
  simp [pushSet]

theorem pushSum [AddCommMonoid H] (w : V → H) (S : Finset (Fin L.n)) :
    ∑ x ∈ pushSet L S, w x = ∑ i ∈ S, w (L.e i) := by
  rw [pushSet, sum_map]
  rfl

theorem pushBits (L : Numbering V) (S : Finset (Fin L.n)) :
    L.bits (pushSet L S) = (Numbering.fin L.n).bits S := by
  unfold Numbering.bits Numbering.table
  congr 1
  funext i
  simp only [in_pushSet]
  congr 2

theorem pushIndependent {G : Graph V} {S : Finset (Fin L.n)} :
    Independent G (pushSet L S) ↔
      ∀ ⦃x⦄, x ∈ S → ∀ ⦃y⦄, y ∈ S → ¬ G.adj (L.e x) (L.e y) := by
  constructor
  · exact fun h _ hx _ hy ↦ h (in_pushSet.mpr hx) (in_pushSet.mpr hy)
  intro h x hx y hy
  obtain ⟨a,ha,rfl⟩ := mem_map.mp hx
  obtain ⟨b,hb,rfl⟩ := mem_map.mp hy
  exact h ha hb

end GroupOptimization.GeneralDeltaIP.Stable
