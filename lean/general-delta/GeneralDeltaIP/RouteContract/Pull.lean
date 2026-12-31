import GeneralDeltaIP.RouteContract.Basic

/-! # A failed contraction gives a tight separation -/

namespace GroupOptimization.GeneralDeltaIP.Routing.Contraction

open Signed
open scoped Classical

variable {V I : Type} {G : Net V} {C : I → Set V} {Z A B : Set V}
    {u v : V} {b : ZMod 2}

theorem pull_cut (π : V → V) (cut : Cut (G.image π) A B) :
    Cut G (π ⁻¹' A) (π ⁻¹' B) := by
  refine ⟨fun x ↦ cut.cover (π x),?_⟩
  intro x y c e hx away
  change π y ∈ A
  by_cases eq : π x = π y
  · rw [← eq]
    exact hx
  exact cut.edge (b := c) ⟨eq,x,y,rfl,rfl,e⟩ hx away

theorem pull (ok : Eligible C Z u v)
    (h : Encloses (G.image (sink u v)) (fun i ↦ sink u v '' C i) Z A B) :
    Encloses G C Z (sink u v ⁻¹' A) (sink u v ⁻¹' B) := by
  obtain ⟨cut,sub,i,dis⟩ := h
  refine ⟨pull_cut _ cut,?_,i,Set.disjoint_left.mpr ?_⟩
  · intro x hx
    change sink u v x ∈ A
    rw [terminal ok hx]
    exact sub hx
  exact fun x hx h ↦ Set.disjoint_left.mp dis (Set.mem_image_of_mem _ hx) h

theorem failed [Fintype V] (free : Free G C Z) (edge : G.adj u v b)
    (ok : Eligible C Z u v)
    (bad : ¬ Free (G.image (sink u v)) (fun i ↦ sink u v '' C i) Z) :
    ∃ A B, Tight G C Z A B ∧ u ∈ A ∩ B ∧ v ∈ A ∩ B := by
  unfold Free at bad
  push Not at bad
  obtain ⟨A,B,enc,small⟩ := bad
  have old := pull ok enc
  have lower : Z.ncard ≤ (sink u v ⁻¹' (A ∩ B)).ncard := free _ _ old
  have on : u ∈ A ∩ B := by
    by_contra off
    have sub : sink u v ⁻¹' (A ∩ B) ⊆ A ∩ B := by
      intro x hx
      change sink u v x ∈ A ∩ B at hx
      by_cases eq : x = v
      · rw [eq,moved] at hx
        exact (off hx).elim
      rwa [fixed u eq] at hx
    exact small.not_ge (lower.trans (Set.ncard_le_ncard sub))
  have sub : sink u v ⁻¹' (A ∩ B) ⊆ insert v (A ∩ B) := by
    intro x hx
    rcases eq_or_ne x v with eq|ne
    · exact .inl eq
    exact .inr (show x ∈ A ∩ B from (fixed u ne) ▸ (show sink u v x ∈ A ∩ B from hx))
  have upper := (Set.ncard_le_ncard sub).trans (Set.ncard_insert_le _ _)
  refine ⟨_,_,⟨old,?_⟩,?_,?_⟩
  · change (sink u v ⁻¹' (A ∩ B)).ncard = Z.ncard
    omega
  · change sink u v u ∈ A ∩ B
    rwa [fixed u (G.ne edge)]
  change sink u v v ∈ A ∩ B
  rwa [moved]

end GroupOptimization.GeneralDeltaIP.Routing.Contraction
