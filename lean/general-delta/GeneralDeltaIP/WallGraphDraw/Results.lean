import GeneralDeltaChallenges.WallGraphEdges

/-! # Drawing the chosen subdivision in the ambient graph -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.WallGraph

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallRegion Clique Compass

variable {M V : Type} {a b : M → V} {X Y B I O J : Set M} {A P D : Set V}

open Interior Subdivision Grid Wall

variable {E H U : Type} {l r : E → H} {u v x y : V} {S T : Set V}

theorem realize_of_edges (path : Travel) (real : Edges) : Realize := by
  intro M V E H a b X l r o C dist corridors
  obtain ⟨inj,joined,limits,meet⟩ := corridors
  have each (i : E) : ∃ d : ℕ, ∃ p : Fin (d+1+1) → V, Walk a b X p ∧
      p 0 = o (l i) ∧ p (Fin.last (d+1)) = o (r i) ∧ Set.range p ⊆ C i := by
    obtain ⟨left,right,tie⟩ := joined i
    obtain ⟨n,p,walk,first,last,sub⟩ := path a b X _ tie _ left _ right
    cases n with
    | zero =>
      exact (dist.1 i (inj (first.symm.trans last))).elim
    | succ d => exact ⟨d,p,walk,first,last,sub⟩
  choose d p walk first last sub using each
  let mid := fun i (j : Fin (d i)) ↦ p i j.castSucc.succ
  have inner (i) (j : Fin (d i)) : mid i j ∈ C i :=
    sub i (Set.mem_range_self _)
  have fresh (i) (j : Fin (d i)) (h) : mid i j ≠ o h := by
    intro eq
    have hit : o h ∈ C i := eq ▸ inner i j
    rcases limits i h hit with rfl|rfl
    · have num := (walk i).1 (eq.trans (first i).symm)
      simp at num
    have num := (walk i).1 (eq.trans (last i).symm)
    have := congrArg Fin.val num
    simp only [Fin.val_succ,Fin.val_castSucc,Fin.val_last] at this
    omega
  let q : Nodes H d → V := Sum.elim o fun i ↦ mid i.1 i.2
  have qi : Injective q := by
    rintro (h|⟨i,j⟩) (g|⟨k,z⟩) eq
    · exact congrArg Sum.inl (inj eq)
    · exact (fresh k z h eq.symm).elim
    · exact (fresh i j g eq).elim
    change mid i j = mid k z at eq
    by_cases h : i = k
    · subst k
      have num := (walk i).1 eq
      have val := congrArg Fin.val num
      have same : j = z := Fin.ext (by simpa using val)
      rw [same]
    obtain ⟨y,hy⟩ := meet i k h _ (inner i j) (eq.symm ▸ inner k z)
    exact (fresh i j y hy.symm).elim
  refine real a b X l r d q dist qi ?_
  rintro ⟨i,j⟩
  have src : q (source l d ⟨i,j⟩) = p i j.castSucc := by
    cases j using Fin.cases
    · exact (first i).symm
    rfl
  have tgt : q (target r d ⟨i,j⟩) = p i j.succ := by
    cases j using Fin.lastCases
    · rw [target,Fin.lastCases_last,Fin.succ_last]
      exact (last i).symm
    simp only [target,Fin.lastCases_castSucc]
    rfl
  rw [src,tgt]
  exact (walk i).2 j

end GroupOptimization.GeneralDeltaIP.WallGraph
