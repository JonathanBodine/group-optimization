import GeneralDeltaIP.MatchExterior.Terminals
import GeneralDeltaIP.PlainReturn.Walk

/-! # Labelling both ends of regular exterior paths

Record the initial state and the mate of the final state. The two
labels on one path differ by physical simplicity, and different paths
use disjoint sets of physical sites.
-/

namespace GroupOptimization.GeneralDeltaIP.Flow.MatchExterior

open Finset
open scoped Classical

variable {V : Type} {D : Digraph (State V)} {S : Finset (State V)} {m w : ℕ}
  {τ : Terminals V w} {P : Fin m → List (State V)}

theorem labels (reg : ∀ i, RegularPath D S (P i))
    (dis : Pairwise fun i j ↦ Disjoint (used (P i)) (used (P j)))
    (pool : S ⊆ terminals τ false ∪ terminals τ true) :
    ∃ M : Ports m w, (∀ x, τ (M x) ∈ S) ∧
      ∀ i, ∃ h : P i ≠ [], τ (M (i,false)) = (P i).head h ∧
        mate (τ (M (i,true))) = (P i).getLast h := by
  choose ne ends using fun i ↦ (reg i).2.2
  let g := fun x : Fin m × Bool ↦
    if x.2 then mate ((P x.1).getLast (ne x.1)) else (P x.1).head (ne x.1)
  have mem (x) : g x ∈ S := by
    obtain ⟨i, d⟩ := x
    cases d
    · exact (ends i).1
    exact (ends i).2
  have site (x) : (g x).1 ∈ used (P x.1) := by
    obtain ⟨i, d⟩ := x
    cases d
    · exact PlainReturn.on_used (List.head_mem (ne i))
    exact PlainReturn.on_used (x := (P i).getLast (ne i)) (List.getLast_mem (ne i))
  have diff (i) : g (i,true) ≠ g (i,false) := by
    intro eq
    have physical := congrArg Prod.fst eq
    have same := List.inj_on_of_nodup_map (reg i).2.1
      (List.getLast_mem (ne i)) (List.head_mem (ne i)) physical
    exact mate_distinct _ (eq.trans same.symm)
  have inj : Function.Injective g := by
    rintro ⟨i, d⟩ ⟨j, e⟩ eq
    have ij : i = j := by
      by_contra h
      have m := site (i,d)
      rw [eq] at m
      exact disjoint_left.mp (dis h) m (site (j,e))
    subst j
    cases d <;> cases e
    · rfl
    · exact (diff i eq.symm).elim
    · exact (diff i eq).elim
    rfl
  choose f hf using fun x ↦ index (pool (mem x))
  let M : Ports m w := ⟨f, fun x y e ↦ inj ((hf x).symm.trans ((congrArg τ e).trans (hf y)))⟩
  have label (x) : τ (M x) = g x := hf x
  refine ⟨M, fun x ↦ by rw [label]; exact mem x, fun i ↦ ⟨ne i, label _, ?_⟩⟩
  rw [label]
  exact mate_twice _

end GroupOptimization.GeneralDeltaIP.Flow.MatchExterior
