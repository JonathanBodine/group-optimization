import GeneralDeltaChallenges.AstraWalksShifts
import GeneralDeltaIP.AstraWalks.Support

/-! # Telescoping on both sheets -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Returns
open GeneralDeltaIP.Flow GainGraphs Finset Marks DirectedPaths FenceClosure Orbits
open scoped Classical

variable {V I G : Type} {f : I → Dart V} {γ δ : I → G} {X R : Finset V} {S : Finset I}
  {x y z : State V} {T : Finset (State V)} {i : I} {φ : State V → G}
  {Ω : Finset V → Finset (State V)} {D : Digraph (State V)} {r w n m b p : ℕ}



variable [AddCommGroup G]

theorem shifted (h : Potential φ) (a : (f i).Goes x y) :
    shift f γ φ i = γ i + φ x - φ y := by
  rcases a with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rfl
  unfold shift
  rw [h,h]
  abel

theorem shifts : Shifts := by
  intro V I G _ f γ φ h δ
  have walk (L : List (I × Bool)) : ∀ x y, Follows (base f) x L y →
      total δ L = total γ L + φ x - φ y := by
    induction L with
    | nil =>
      intro x y h
      obtain rfl : x = y := h
      simp [total]
    | cons e L ih =>
      intro x y a
      obtain ⟨rfl,b⟩ := a
      have t := shifted (γ := γ) h (Equality.reading f (fun _ ↦ (0:ℤ)) e)
      change shift f γ φ e.1 + total δ L = γ e.1 + total γ L + _ - _
      rw [ih _ _ b,t]
      unfold base
      abel
  have closed (x L) (a : Follows (base f) x L x) : total δ L = total γ L := by
    simpa using walk L _ _ a
  refine ⟨fun _ _ _ a ↦ shifted h a,fun x L ↦ walk L x,closed,?_,?_⟩
  · intro S z
    exact (wordAdjust (γ := γ) (δ := δ) (h := φ) (fun _ _ _ _ a ↦ shifted h a) z).2
  intro Ω n
  have eq (T) : generates f δ T = generates f γ T := by
    have same (C : SimpleCycle (base f)) : total δ C.arcs = total γ C.arcs := by
      simpa [C.closed] using walk C.arcs _ _ C.follows
    simp only [generates,same]
  exact ⟨fun F ↦ ⟨F.component,F.stable,fun X a ↦ eq _ ▸ F.full X a⟩,
    fun F ↦ ⟨F.component,F.stable,fun X a ↦ (eq _).symm ▸ F.full X a⟩⟩

end GroupOptimization.GeneralDeltaIP.AstraWalks.Returns

