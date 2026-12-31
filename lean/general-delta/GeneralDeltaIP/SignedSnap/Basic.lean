import GeneralDeltaChallenges.SignedCollapse
import GeneralDeltaIP.SignedBalanced.Results

/-! # Contract intact branches to their selected roots -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Signed

open Finset Function
open scoped Classical

variable {V I : Type} {G H : Net V} {A B S T L R U : Set V}
    {x y z u v : V} {a b c : ZMod 2} {w : Cost V} {d e k n : ℕ}

variable {C : I → Set V} {r : I → V} {F : Set I} {π : V → V} {i j l : I}

def beyond (C : I → Set V) (F : Set I) := {x | ∀ i ∈ F, x ∉ C i}

theorem Rooted.inj (h : Rooted G C r) : Injective r := by
  intro i j eq
  by_contra ne
  exact Set.disjoint_left.mp (h.apart ne) (h.root i) (eq.symm ▸ h.root j)

theorem Rooted.out (h : Rooted G C r) (off : i ∉ F) : C i ⊆ beyond C F :=
  fun _ m j f ↦ Set.disjoint_left.mp (h.apart (show i ≠ j from fun eq ↦ off (eq.symm ▸ f))) m

theorem Rooted.snap (h : Rooted G C r) (F : Set I) :
    ∃ π, Snap C r F π ∧ ∀ v, Connected G.clean (π ⁻¹' {v}) := by
  have one (x : V) : ∃ y, (∀ i ∈ F, x ∈ C i → y = r i) ∧ (x ∈ beyond C F → y = x) := by
    by_cases ex : ∃ i ∈ F, x ∈ C i
    · obtain ⟨i,f,m⟩ := ex
      refine ⟨r i,?_,fun out ↦ (out i f m).elim⟩
      intro j _ n
      by_cases eq : i = j
      · rw [eq]
      exact (Set.disjoint_left.mp (h.apart eq) m n).elim
    exact ⟨x,fun j f m ↦ (ex ⟨j,f,m⟩).elim,fun _ ↦ rfl⟩
  choose π pin stay using one
  refine ⟨π,⟨fun i f x m ↦ pin x i f m,stay⟩,?_⟩
  intro v
  by_cases ex : ∃ i ∈ F, r i = v
  · obtain ⟨i,f,rfl⟩ := ex
    have eq : π ⁻¹' {r i} = C i := by
      apply Set.Subset.antisymm _ (fun x m ↦ pin x i f m)
      intro x hx
      change π x = r i at hx
      by_contra out
      have off : x ∈ beyond C F := by
        intro j u m
        exact out ((h.inj ((pin x j u m).symm.trans hx)) ▸ m)
      rw [stay x off] at hx
      exact out (hx.symm ▸ h.root i)
    rw [eq]
    exact h.tree i
  have unique (x) (m : x ∈ π ⁻¹' {v}) : x = v := by
    have off : x ∈ beyond C F := fun j f t ↦ ex ⟨j,f,(pin x j f t).symm.trans m⟩
    exact (stay x off).symm.trans m
  intro x hx y hy
  rw [← (unique x hx).trans (unique y hy).symm]
  exact Joined.refl hx

theorem Snap.path (snap : Snap C r F π) (p : Path G x y b S) (off : S ⊆ beyond C F) :
    Path (G.image π) x y b S :=
  p.transfer fun _ h _ k _ edge ↦ ⟨G.ne edge,_,_,snap.2 _ (off h),snap.2 _ (off k),edge⟩

theorem Rooted.complete (h : Rooted G C r) (snap : Snap C r F π)
    (hi : i ∈ F) (hj : j ∈ F) (ne : i ≠ j) : (G.image π).adj (r i) (r j) 0 := by
  obtain ⟨x,hx,y,hy,e⟩ := h.link _ _ ne
  exact ⟨h.inj.ne ne,x,y,snap.1 i hi x hx,snap.1 j hj y hy,e⟩

end GroupOptimization.GeneralDeltaIP.Signed
