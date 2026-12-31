import GeneralDeltaIP.TimeChoice.Fare
import GeneralDeltaIP.TimeChoice.Replace
import GeneralDeltaIP.CompletePorts.Results

/-! # A timed routing with a secondary relative minimality requirement

Prices are fixed before the secondary graph is chosen. Restrict
minimal replacement to its union with the original routing. Every
new step is free or was present in the first permutation, hence the
permutation completing the new routing is tight for the same prices.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow

open Finset Matrix Module Cap
open scoped Classical

open DirectedPaths

variable {I V U : Type} {f : I → Dart V} {D G H : Digraph (State V)}
  {x y : State V} {S : Finset (State V)} {n : ℕ}

open Prices

theorem timeChoice : TimeChoice := by
  intro V I inst f D H disp refs sub S n sheet j
  obtain ⟨T,st,lo,hi,cov⟩ := loose_permutation disp j
  have small : Sheet T := fun x hx m ↦ sheet _ (st hx) (st m)
  obtain ⟨σ,u,bij,edge,ok,tight⟩ :=
    Prices.extend (fun _ _ a ↦ disp.symmetric a) (Prices.symmetric refs) (Prices.nonneg H) cov
  obtain ⟨P,start,finish,old⟩ := extractPorts small bij edge
  refine ⟨T,st,lo,hi,u,?_⟩
  intro G hg
  obtain ⟨L,l,r,allowed,minimal⟩ := subReplacement P (hg.trans sub)
  have left := l.trans start
  have right := r.trans finish
  obtain ⟨τ,perm,adj,next,has,unused⟩ := completePorts L left right
  have value : ∀ x ∈ available T, u x + u (τ x) = 2 * fare H x (τ x) := by
    apply Prices.transfer bij perm tight (fun x hx ↦ ok (adj x hx))
    intro x hx
    rcases next x hx with fixed | a
    · rw [fixed,base]
      exact Prices.nonneg _ _ _
    rcases allowed a with b | b
    · have h := free (hg b)
      rw [mate_twice] at h
      rw [h]
      exact Prices.nonneg _ _ _
    have e := (old b).2
    rw [mate_twice] at e
    rw [e]
  refine ⟨L,left,right,timetable sub ok ?_ ?_,minimal⟩
  · intro x y a
    obtain ⟨m,e,ne⟩ := has a
    exact ⟨ne,by rw [← e]; exact value _ m⟩
  intro x miss
  obtain ⟨m,e⟩ := unused _ miss
  have h := value x m
  rw [e,base,mul_zero] at h
  exact h

end GroupOptimization.GeneralDeltaIP.Flow
