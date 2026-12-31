import GeneralDeltaChallenges.PortMatching
import GeneralDeltaIP.CriticalLift.Sites
import GeneralDeltaIP.BalancedSheets.Results

/-! # Odd port cycles force negative physical walks

A sheet on a balanced region colors exactly one literal over each
site. Both the unused-site edge and every transition join distinct
colors. An adjacent permutation would therefore have even support.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow

open Finset Matrix Module Cap
open scoped Classical

open Packing BrambleWall DirectedPaths

variable {I V : Type} {f : I → Dart V}
    {R H X : Finset V} {S T : Finset (State V)} {x y : State V} {k t : ℕ}
variable {D : Digraph (State V)} {U : Type} {E : U → U → Prop} {A : Finset U}

theorem Displays.symmetric (h : Displays f D) (e : Edge D x y) : Edge D y x := by
  rcases e with rfl | e
  · exact Or.inl (mate_twice _).symm
  exact Or.inr (by simpa only [mate_twice] using h.2 e)

theorem Covers.even_of_coloring (h : Covers E A) (w : U → ℕ)
    (alt : ∀ x ∈ A, ∀ y ∈ A, E x y → w x + w y = 1) : Even A.card := by
  obtain ⟨σ,bij,ok⟩ := h
  have sum : ∑ x ∈ A, w (σ x) = ∑ x ∈ A, w x := by
    exact sum_bij (fun x _ ↦ σ x) (fun _ m ↦ bij.1 m)
      (fun _ m _ n e ↦ bij.2.1 m n e) (fun _ m ↦ by obtain ⟨x,hx,eq⟩ := bij.2.2 m; exact ⟨x,hx,eq⟩) (fun _ _ ↦ rfl)
  refine ⟨∑ x ∈ A, w x,?_⟩
  calc
    _ = ∑ _x ∈ A, 1 := by simp
    _ = ∑ x ∈ A, (w x + w (σ x)) := sum_congr rfl fun x h ↦
      (alt _ h _ (bij.1 h) (ok _ h)).symm
    _ = _ := by rw [sum_add_distrib,sum]

theorem noOddSheet : NoOddSheet := by
  intro V I _ f D showD S flex
  by_contra good
  obtain ⟨A,_,coh,select,close⟩ := Gain.balancedSheets (lift (Set.range f)) (both (sites S))
    (both_stable f _) good
  have rev (v : State V) (hv : v ∈ S) : mate v ∈ A ↔ v ∉ A :=
    ⟨fun m h ↦ coh.1 _ h (mate_distinct _) m,
      fun h ↦ (select v (both_sites _ hv)).resolve_left h⟩
  have even : Even S.card := by
    apply flex.2.2.1.even_of_coloring (fun x ↦ if x ∈ A then 1 else 0)
    intro x hx y hy edge
    have eq : x ∈ A ↔ mate y ∈ A := by
      rcases edge with rfl|e
      · rw [mate_twice]
      have mem : mate y ∈ both (sites S) := both_stable f _ y (both_sites _ hy)
      have step := lift_edge (showD.1 e)
      exact ⟨fun hit ↦ close x hit _ mem step,fun hit ↦ close _ hit x (both_sites _ hx)
        ((lift (Set.range f)).symm step)⟩
    rw [rev y hy] at eq
    by_cases mem : y ∈ A <;> simp [eq,mem]
  exact Nat.not_even_iff_odd.mpr flex.2.1 even

end GroupOptimization.GeneralDeltaIP.Flow
