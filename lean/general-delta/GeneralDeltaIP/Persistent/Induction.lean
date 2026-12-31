import GeneralDeltaIP.CriticalLift.Packing
import GeneralDeltaIP.Topological.Results
import GeneralDeltaIP.SetPacking.Results

/-! # Induction on the number of physically disjoint cyclic supports

Bounding the size of a persistent component is unnecessary. It is
enough to rule out its persistence through every small deletion.
All subproblems use the same edge indices as the original graph.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow

open Finset Matrix Module Cap
open scoped Classical

open Packing BrambleWall DirectedPaths

variable {I V : Type} {f : I → Dart V}
    {R H X : Finset V} {S T : Finset (State V)} {x y : State V} {k t : ℕ}

def Regional (f : I → Dart V) (R : Finset V) (n : ℕ) : Prop :=
  Limit (fun A ↦ SiteCycle f A ∧ A ⊆ R) n

private theorem Regional.drop (lim : Regional f R (k+1)) (sub : H ⊆ R)
    (out : ∃ A ⊆ R, SiteCycle f A ∧ Disjoint A H) : Regional f H k := by
  obtain ⟨A,inR,cyc,apart⟩ := out
  intro n g hg dis
  exact Limit.beside lim ⟨cyc,inR⟩ n g (fun i ↦
    ⟨⟨(hg i).1,(hg i).2.trans sub⟩,apart.mono_right (hg i).2⟩) dis

theorem regional_bound (step : CriticalStep) (exclude : NoCenter) (p a d : ℕ) (hd : 0 < d)
    (n : ℕ) : ∃ k : ℕ, ∀ {V I : Type} [Fintype V] [Fintype I] (f : I → Dart V)
      (R : Finset V), (lift (Set.range f)).Pack univ p → Degree f d →
      Limited (Values f) a → Regional f R n → SiteClear f R k := by
  obtain ⟨t,avoid⟩ := exclude p a d hd
  induction n with
  | zero =>
    refine ⟨0,?_⟩
    intro V I _ _ f R _ _ _ lim
    refine ⟨∅,by simp,?_⟩
    intro A sub cyc _
    exact Nat.not_succ_le_zero 0 (lim 1 (fun _ ↦ A) (fun _ ↦ ⟨cyc,sub⟩)
      (fun _ _ ne ↦ (ne (Subsingleton.elim _ _)).elim))
  | succ n ih =>
    obtain ⟨b,small⟩ := ih
    obtain ⟨k,large⟩ := step a b t
    refine ⟨k,?_⟩
    intro V I _ _ f R pack degree words lim
    by_contra h
    exact avoid f R pack degree words (large f R words (fun H sub out ↦
      small f H pack degree words (lim.drop sub out)) h)

theorem feedback_of_critical (step : CriticalStep) : CriticalReduction := by
  intro exclude p d a hd
  obtain ⟨k,bound⟩ := regional_bound step exclude p a d hd (p+a)
  refine ⟨k,?_⟩
  intro I V _ _ f pack degree words
  obtain ⟨X,size,hit⟩ := bound f univ pack degree words
    (fun n g h ↦ sitePacking f p a pack words n g (fun i ↦ (h i).1))
  exact ⟨X,size,siteOrder f X (fun R ↦ hit R (subset_univ _))⟩

end GroupOptimization.GeneralDeltaIP.Flow
