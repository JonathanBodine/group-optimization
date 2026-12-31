import GeneralDeltaIP.TerminalAssign.Send
import GeneralDeltaChallenges.TerminalUnfuse

/-! # Lifting the connections inside a fiber through a contracted arc -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Terminal

open Finset Matrix Module Binary Function Clique Relations Block
open scoped Classical

variable {V : Type} {U T J S X Y : Set V} {N L : V → Set V} {u v : V}
variable {g : V → V}

theorem bond (hu : u ∈ U) (hv : v ∈ N u) (same : g u = g v) :
    pair u v ∈ Bonds U N g := Submodule.subset_span ⟨u,hu,v,hv,same,rfl⟩

theorem through {a b c : V} (B : Space V) (hab : pair a b ∈ B) (hbc : pair b c ∈ B) :
    pair a c ∈ B := (pair_chain a b c) ▸ B.add_mem hab hbc

theorem unfuse_bonds (hu : u ∈ U) (hv : v ∈ N u) (ne : u ≠ v) :
    Bonds (U \ {u}) (Fuse N u v) g ≤ Bonds U N (g ∘ shift u v) := by
  let f := g ∘ shift u v
  have fv : f v = g v := by simp [f,shift,ne.symm]
  have uv : pair u v ∈ Bonds U N f := bond hu hv (by simp [f,shift,ne.symm])
  have follow (x : V) : pair x (shift u v x) ∈ Bonds U N f := by
    by_cases eq : x = u
    · simpa [eq,shift] using uv
    simp [shift,eq,self_pair]
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨x,hx,_,⟨y,hy,rfl⟩,eq,rfl⟩
  have nx : x ≠ u := hx.2
  have fx : f x = f y := by simpa [f,shift,nx] using eq
  have edge : pair x y ∈ Bonds U N f := by
    split at hy
    next xy =>
      rcases hy with h|h
      · exact bond hx.1 h fx
      subst x
      have rev : pair v u ∈ Bonds U N f := by rw [show pair v u = pair u v from add_comm ..]; exact uv
      exact through _ rev (bond hu h (by rw [← fx,fv]; simp [f,shift]))
    next => exact bond hx.1 hy fx
  exact through _ edge (follow _)

theorem unfuse : Unfuse := by
  intro V _ U N T J z u v g board hu hv ne sol
  have next (x : V) (hx : x ∈ U) : shift u v x ∈ U \ {u} ∨ shift u v x ∈ T := by
    by_cases eq : x = u
    · rw [shift,ite_eq_left eq]
      exact (board.targets _ hu hv).1.imp_left fun h ↦ ⟨h,ne.symm⟩
    rw [shift,ite_eq_right eq]
    exact .inl ⟨hx,eq⟩
  refine ⟨?_,?_,?_,by rw [send_comp]; exact sol.odd⟩
  · intro x hx
    have nx : x ≠ u := fun h ↦ Set.disjoint_left.mp board.apart (h.symm ▸ hu) hx
    simpa [shift,nx] using sol.fixes x hx
  · intro x hx
    rcases next x hx with h|h
    · exact sol.sends _ h
    rwa [Function.comp_apply,sol.fixes _ h]
  intro x hx
  have first : pair x (shift u v x) ∈ Bonds U N (g ∘ shift u v) := by
    by_cases eq : x = u
    · subst x
      rw [shift,ite_eq_left rfl]
      exact bond hu hv (by simp [shift,ne.symm])
    rw [shift,ite_eq_right eq,self_pair]
    exact Submodule.zero_mem _
  apply through _ first
  change pair (shift u v x) (g (shift u v x)) ∈ _
  rcases next x hx with h|h
  · exact unfuse_bonds hu hv ne (sol.paths _ h)
  rw [sol.fixes _ h,self_pair]
  exact Submodule.zero_mem _

end GroupOptimization.GeneralDeltaIP.Terminal
