import GeneralDeltaIP.AstraDisk.Euler

/-! # Starting a closed trail at a specified incidence in either direction -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Function Relations
open scoped Classical

namespace Book

variable {I J E V F : Type} {a b : E → V} {c d : E → F}
    {l r : I → F} {x y z : F} {u v : V}
    {s t : Mark I F} {L M N : List (Mark I F)}
    {S T : Finset I} {i : I}

lemma Trail.first (p : Trail l r L x x) (m : i ∈ used L) :
    ∃ s N, Trail l r (s::N) s.src s.src ∧ s.key = i ∧ used (s::N) = used L := by
  obtain ⟨s,sm,rfl⟩ := mem_used.mp m
  obtain ⟨P,Q,rfl⟩ := List.mem_iff_append.mp sm
  exact ⟨_,_,p.cycle,rfl,by ext; simp [used,or_comm]⟩

lemma Local.first [Fintype I] (g : Local l r S) (m : i ∈ S)
    (k : z ∈ ({l i,r i} : Set F)) :
    ∃ s N, Trail l r (s::N) z z ∧ s.key = i ∧ used (s::N) = S := by
  obtain ⟨L,x,t,rfl⟩ := g.tour m
  obtain ⟨s,N,h,rfl,eq⟩ := t.first m
  rcases (h.step s (by simp)).ge k with a|a
  · exact ⟨s,N,a.symm ▸ h,rfl,eq⟩
  have hit : z = s.dst := a
  subst z
  have hr : Trail l r (rev N ++ [flip s]) s.src s.src := by
    simpa only [rev,List.reverse_cons,List.map_append,List.map_singleton] using h.reverse
  exact ⟨flip s,rev N,hr.cycle,rfl,by
    rw [← eq]
    simp [used,rev,List.map_reverse,show Mark.key ∘ flip = (Mark.key : Mark I F → I) from rfl,
      show (flip s).key = s.key from rfl]⟩

end Book

end GroupOptimization.GeneralDeltaIP.Astra.Disk
