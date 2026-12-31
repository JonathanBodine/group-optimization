import GeneralDeltaChallenges.BoxBranch
import GeneralDeltaIP.GridBasis.Edges

/-! # Realizing the clique and the cone from connected branch sets -/

namespace GroupOptimization.GeneralDeltaIP.BoxGrid

open Grid Interior Relations Prune

theorem cliqueMinor_of_branch (branch : BranchMinor) : CliqueMinor := by
  intro E V m a z A sep inhabited tied bridge
  let s : Clique.Edge m → Fin m := fun e ↦ e.val.1
  let t : Clique.Edge m → Fin m := fun e ↦ e.val.2
  have lt (i) : s i < t i := i.property
  have distinct : Distinct s t := by
    refine ⟨fun i ↦ (lt i).ne,?_⟩
    rintro i j (⟨fst,snd⟩|⟨fst,snd⟩)
    · exact Subtype.ext (Prod.ext fst snd)
    have order := lt i
    rw [fst,snd] at order
    exact (lt_asymm order (lt j)).elim
  have eq : Clique.cuts s t = Clique.difference m := by
    apply LinearMap.ext
    intro u
    funext i
    exact (by decide : ∀ x y : ZMod 2, x+y = x-y) (u (s i)) (u (t i))
  rw [Clique.gradient,← eq]
  exact branch a z s t A distinct sep inhabited tied fun i ↦ bridge _ _ (lt i).ne

namespace Apex

variable {m : ℕ}

def start : Cone m → Option (Vertex m) := Sum.elim (some ∘ left) some
def finish : Cone m → Option (Vertex m) := Sum.elim (some ∘ right) (fun _ ↦ none)

theorem distinct : Distinct (start (m := m)) finish := by
  constructor
  · rintro (e|v)
    · exact fun h ↦ GridBasis.different e (Option.some.inj h)
    simp [start,finish]
  rintro (i|v) (j|w) h <;> simp [start,finish] at h ⊢
  case inr.inr => exact h
  apply GridBasis.distinguish
  intro u
  have read (e : Edge m) : difference m u e = u (left e) + u (right e) :=
    GridBasis.value u e
  rw [read,read]
  rcases h with ⟨l,r⟩|⟨l,r⟩
  · rw [l,r]
  rw [l,r,add_comm]

/-- Ground the apex by shifting every potential by its value there. -/
theorem range_eq : LinearMap.range (Clique.cuts start finish) = cone m := by
  ext x
  constructor
  · rintro ⟨u,rfl⟩
    refine ⟨fun v ↦ u (some v) + u none,?_⟩
    funext i
    rcases i with e|v
    · change difference m (fun v ↦ u (some v) + u none) e = u (some (left e)) + u (some (right e))
      rw [GridBasis.value]
      exact (by decide : ∀ a b c : ZMod 2, a+c+(b+c) = a+b)
        (u (some (left e))) (u (some (right e))) (u none)
    rfl
  rintro ⟨u,rfl⟩
  refine ⟨fun i ↦ i.elim 0 u,?_⟩
  funext i
  rcases i with e|v
  · exact (GridBasis.value u e).symm
  exact add_zero (u v)

end Apex

theorem coneMinor_of_branch (branch : BranchMinor) : ConeMinor := by
  intro E V m a z A D sep inhabited tied nonempty connected disjoint along spoke
  let B : Option (Vertex m) → Set V := fun i ↦ i.elim D A
  rw [← Apex.range_eq]
  refine branch a z Apex.start Apex.finish B Apex.distinct ?_ ?_ ?_ ?_
  · rintro (_|i) (_|j) v hi hj
    · rfl
    · exact (Set.disjoint_left.mp (disjoint j) hj hi).elim
    · exact (Set.disjoint_left.mp (disjoint i) hi hj).elim
    exact congrArg some (sep i j v hi hj)
  · rintro (_|i)
    · exact nonempty
    exact inhabited i
  · rintro (_|i)
    · exact connected
    exact tied i
  rintro (e|v)
  · exact along e
  exact spoke v

end GroupOptimization.GeneralDeltaIP.BoxGrid
