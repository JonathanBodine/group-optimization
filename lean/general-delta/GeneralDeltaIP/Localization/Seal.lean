import GeneralDeltaChallenges.Localization

/-!
# Restriction at a gate with zero trace

A zero-trace atom splits into two disjoint restrictions. Indivisibility
puts it on just one private side. Adding the three trace positions to
the old boundary therefore seals both new regions.
-/

namespace GroupOptimization.GeneralDeltaIP.Packing.Localize

open Finset Matrix Gain

variable {N n e : ℕ} {D : Arena N n e} {R B : Finset (Fin n)}

theorem atom_side (g : D.Gate) {u : Fin n → ℤ} (atom : Atom D.E u)
    (zero : u ∘ g.σ = 0) : On g.L u ∨ On g.R u := by
  obtain ⟨v, w, ker, _, left, right, eq⟩ := g.split u atom.ker zero
  have keep (a) : v a = 0 ∨ v a = u a := by
    by_cases ha : a ∈ g.L
    · right
      rw [← eq, Pi.add_apply, right a (disjoint_left.mp g.apart ha), add_zero]
    · exact Or.inl (left a ha)
  rcases atom.indiv v ker keep with gone | all
  · rw [gone, zero_add] at eq
    exact Or.inr (eq ▸ right)
  · exact Or.inl (all ▸ left)

theorem on_both {A : Finset (Fin n)} {u : Fin n → ℤ} (r : On R u) (a : On A u) :
    On (R ∩ A) u := by
  intro j hj
  by_cases h : j ∈ R
  · exact a j (fun ha ↦ hj (mem_inter.mpr ⟨h, ha⟩))
  · exact r j h

def boundary (B : Finset (Fin n)) (g : D.Gate) := B ∪ univ.image g.σ

theorem boundary_card (B : Finset (Fin n)) (g : D.Gate) :
    (boundary B g).card ≤ B.card + 3 := by
  refine (card_union_le _ _).trans (Nat.add_le_add_left ?_ _)
  exact card_image_le.trans (by simp)

theorem seal_side (sealed : D.Seal R B) (g : D.Gate) (A : Finset (Fin n))
    (side : A = g.L ∨ A = g.R) : D.Seal (R ∩ A) (boundary B g) := by
  constructor
  · apply disjoint_left.mpr
    intro x hx hb
    obtain ⟨hr, ha⟩ := mem_inter.mp hx
    rcases mem_union.mp hb with h | h
    · exact disjoint_left.mp sealed.1 hr h
    obtain ⟨j, _, rfl⟩ := mem_image.mp h
    rcases side with rfl | rfl
    · exact g.left j ha
    · exact g.right j ha
  · intro u atom zero
    have trace : u ∘ g.σ = 0 :=
      funext fun j ↦ zero _ (mem_union_right _ (mem_image_of_mem _ (mem_univ j)))
    have outside (h : On Rᶜ u) : On (R ∩ A)ᶜ u := by
      intro a ha
      have ha' : a ∈ R ∩ A := by simpa using ha
      exact h a (by simpa using (mem_inter.mp ha').1)
    rcases sealed.2 u atom (fun a ha ↦ zero a (mem_union_left _ ha)) with onR | offR
    · have other {C : Finset (Fin n)} (disj : Disjoint A C) (onC : On C u) :
          On (R ∩ A)ᶜ u := by
        intro a ha
        have ha' : a ∈ R ∩ A := by simpa using ha
        exact onC _ (disjoint_left.mp disj (mem_inter.mp ha').2)
      rcases atom_side g atom trace with left | right <;> rcases side with eq | eq
      · exact Or.inl (on_both onR (eq.symm ▸ left))
      · exact Or.inr (other (eq.symm ▸ g.apart.symm) left)
      · exact Or.inr (other (eq.symm ▸ g.apart) right)
      · exact Or.inl (on_both onR (eq.symm ▸ right))
    · exact Or.inr (outside offR)

end GroupOptimization.GeneralDeltaIP.Packing.Localize
