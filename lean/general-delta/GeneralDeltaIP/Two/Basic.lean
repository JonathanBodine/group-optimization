import GeneralDeltaIP.Two.Binary
import GeneralDeltaIP.One.Transfer

/-! # Compressing to the outside and three representative labels -/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Two

open Binary Replication Saturation

variable {ι : Type} [Fintype ι]

theorem card_labels (X : Set ι) (a : Fin 3 → X) :
    Nat.card ↥(labels X a) ≤ Nat.card ↥(Xᶜ : Set ι) + 3 := by
  classical
  let f : ↥(Xᶜ : Set ι) ⊕ Fin 3 → labels X a :=
    Sum.elim (fun i => ⟨i.val, Or.inl i.property⟩) (representative X a)
  have hf : Function.Surjective f := by
    rintro ⟨i, hi | ⟨j, rfl⟩⟩
    · exact ⟨.inl ⟨i, hi⟩, rfl⟩
    · exact ⟨.inr j, rfl⟩
  simpa [Nat.card_eq_fintype_card] using Fintype.card_le_of_surjective f hf

/-- A regular augmented binary wing suffices to compress the rational input
and recover its saturated reduction by one triangle matching and readings. -/
theorem compression : Compression := by
  intro ι _ L X r J a hEq hJ hA
  obtain ⟨hd, _, B, hb, ht, hp, hz, hm⟩ := hA
  have hdis (i) : (J i).val ∉ labels X a := by
    rintro (hi | ⟨j, hj⟩)
    · exact hi (J i).property
    · exact hd i j (Subtype.ext hj.symm)
  obtain ⟨κ, hκ, M, hM, hc, f, hf⟩ :=
    One.transfer L X J (labels X a) hEq hJ (fun _ h => Or.inl h) hdis
  refine ⟨κ, hκ, M, hM, hc.trans_le (card_labels X a), ?_⟩
  have hs (v : Fin r → ZMod 2) : ∃ p ∈ sectionSpace (modTwo L) X, ∀ i, p (J i) = v i := by
    obtain ⟨p, he⟩ := hJ.2 v
    rw [hEq]
    exact ⟨p.val, p.property, congrFun he⟩
  obtain ⟨g, hg⟩ := reconstruct _ X J a B hs hp hz hm
  have hr : Expansion (modTwo M) (residual (modTwo L) X J a) := by
    rw [residual, hf]
    exact Expansion.refl.read f
  have he := hr.triangle hb ht (b := representative X a) (residual_triangle _ X J a B ht hp hm)
  exact hg.symm ▸ he.read g

end GroupOptimization.GeneralDeltaIP.Two
