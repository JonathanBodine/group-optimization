import GeneralDeltaChallenges.LaminarCollapse
import GeneralDeltaIP.LaminarTwo.Results

/-! # A finite rank budget for successive merges -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Laminar

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair

variable {I J L K : Type} {A B C D X Y Z : Set I} {P Q : Set (Set I)}
    {R S T : Set J} {f g h : J → Bits I} {i j l : J} {x y z : I} {m n k r t : ℕ}

private theorem last_part [Fintype I] [Fintype J] [Nonempty I] (cover : ⋃₀ P = Set.univ)
    (last : ¬∃ A ∈ P, ∃ B ∈ P, A ≠ B) (start : initial g Set.univ P)
    (first : edit f g Set.univ r) (budget : r+1 ≤ k) :
    Interpolation.laminarCost f Set.univ k := by
  obtain ⟨x⟩ := ‹Nonempty I›
  obtain ⟨A,ha,_⟩ := Set.mem_sUnion.mp (show x ∈ ⋃₀ P by rw [cover]; trivial)
  have all : A = Set.univ := by
    apply Set.eq_univ_of_forall
    intro y
    obtain ⟨B,hb,hy⟩ := Set.mem_sUnion.mp (show y ∈ ⋃₀ P by rw [cover]; trivial)
    have eq : A = B := by_contra fun ne ↦ last ⟨A,ha,B,hb,ne⟩
    exact eq.symm ▸ hy
  have co := start A ha
  rw [all] at co
  obtain ⟨h,lam,dist⟩ := finishRoot g co
  exact ⟨h,lam,le_trans (editTriangle _ _ _ _ _ _ first dist) budget⟩

theorem collapse_of_shrink (move : Shrink) : Collapse := by
  intro H pos n
  induction n with
  | zero =>
    intro r
    refine ⟨r+1,by omega,?_⟩
    intro I J _ _ _ f g _ first P _ num cover start
    refine last_part cover ?_ start first le_rfl
    rintro ⟨A,ha,_⟩
    have bound := Set.ncard_le_ncard (Set.singleton_subset_iff.mpr ha)
    rw [Set.ncard_singleton] at bound
    omega
  | succ n ih =>
    intro r
    obtain ⟨b,merge⟩ := twoParts (H r) (pos r)
    obtain ⟨k,large,rest⟩ := ih (r+b)
    refine ⟨k+1,by omega,?_⟩
    intro I J _ _ _ f g avoid first P spl num cover start
    by_cases pair : ∃ A ∈ P, ∃ B ∈ P, A ≠ B
    · obtain ⟨A,ha,B,hb,diff⟩ := pair
      obtain ⟨h,off,good,cost⟩ := merge g (avoid r (by omega) g first)
        A B (spl ha hb diff) (start A ha) (start B hb)
      obtain ⟨part,lt,eq,ok⟩ := move g h P A B spl start ha hb diff off good
      obtain ⟨u,lam,rank⟩ := rest f h (fun a le ↦ avoid a (le.trans (by omega)))
        (editTriangle _ _ _ _ _ _ first cost) _ part (by omega) (eq.trans cover) ok
      exact ⟨u,lam,rank.trans (by omega)⟩
    exact last_part cover pair start first (by omega)

end GroupOptimization.GeneralDeltaIP.Laminar
