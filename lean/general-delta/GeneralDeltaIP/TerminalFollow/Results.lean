import GeneralDeltaIP.TerminalFollow.Basic
import GeneralDeltaIP.TerminalAssign.Unfuse

/-! # Following matching arcs to distinct terminals -/

namespace GroupOptimization.GeneralDeltaIP.Terminal

open Relations Following
open scoped Classical

theorem follow : Follow := by
  intro V _ U N T D p apart sub choices next
  let g : V → V := fun x ↦ if h : ∃ t, Reaches U T p x t then h.choose else x
  have eq {x t} (path : Reaches U T p x t) : g x = t := by
    have h : ∃ t, Reaches U T p x t := ⟨t,path⟩
    rw [show g x = h.choose from dite_eq_left h]
    exact h.choose_spec.unique apart path
  have path {x} (hx : x ∈ D) : Reaches U T p x (g x) := by
    obtain ⟨t, ht⟩ := arrive choices next sub x hx
    rwa [eq ht]
  refine ⟨g, fun _ ht ↦ eq (.stop ht), fun _ hx ↦ (path hx).target, ?_, ?_⟩
  · intro x hx y hy same
    let X := {u ∈ U ∪ T | Reaches U T p u (g x)}
    have closed : ∀ u ∈ X, u ∈ U → p u ∈ X := by
      intro u hu um
      refine ⟨(next _ um).1, ?_⟩
      have route := hu.2
      change Reaches U T p (p u) (g x)
      generalize g x = t at route ⊢
      cases route with
      | stop ht => exact (Set.disjoint_left.mp apart um ht).elim
      | step _ h => exact h
    have only : X ∩ T ⊆ {g x} := fun _ h ↦ (eq (.stop h.2)).symm.trans (eq h.1.2)
    have le := (count choices next X (fun _ h ↦ h.1) closed).trans (Set.ncard_le_ncard only)
    rw [Set.ncard_singleton] at le
    exact Set.ncard_le_one_iff_subsingleton.mp le ⟨⟨sub hx,path hx⟩,hx⟩
      ⟨⟨sub hy,same.symm ▸ path hy⟩,hy⟩
  have connected {x t} (route : Reaches U T p x t) : pair x t ∈ Bonds U N g := by
    induction route with
    | stop => rw [self_pair]; exact Submodule.zero_mem _
    | step hu r ih =>
      exact through _ (bond hu (choices.2 _ hu) ((eq (.step hu r)).trans (eq r).symm)) ih
  exact fun _ hx ↦ connected (path hx)

end GroupOptimization.GeneralDeltaIP.Terminal
