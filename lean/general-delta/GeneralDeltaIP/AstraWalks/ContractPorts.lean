import GeneralDeltaIP.AstraWalks.PortBalance

/-! # Contraction of words and unbalanced circuits, preserving disjoint vertices -/
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Returns
open GeneralDeltaIP.Flow GainGraphs Finset Marks DirectedPaths FenceClosure Orbits
open scoped Classical

variable {V I G : Type} {f : I → Dart V} {γ δ : I → G} {X R : Finset V} {S : Finset I}
  {x y z : State V} {T : Finset (State V)} {i : I} {φ : State V → G}
  {Ω : Finset V → Finset (State V)} {D : Digraph (State V)} {r w n m b p : ℕ}


open Atoms
variable {a d e j : Cell r w} {h : a.Next d} {k : e.Next j} {F : Mosaic D r w}
  {s l q : ℕ} {A B : Set V} {C : Set (Cell r w)}

namespace Cuts
open Trails
variable {P : Type} {o : P} {t : Bool}

namespace Split
variable [Fintype P] {J : Split f P} {S T : Finset (Edge I P)} {d : Edge I P}


omit [Fintype P] in
theorem value (J : Split f P) (p : P) (v : V) :
    (J.dart (.inr (p,false))).val (.inl v) + (J.dart (.inr (p,true))).val (.inl v) =
      (f (J.pick p)).val v := by
  have eq (x : State V) : atom (mate x) v = -atom x v := by
    rcases x with ⟨x,b⟩
    cases b <;> by_cases h : v = x <;> simp [atom,h,mate,sgn]
  have a (x : State V) : atom (old (P := P) x) (.inl v) = atom x v := by simp [old,atom]
  have b : atom (pin p) (Sum.inl v) = 0 := by simp [atom,pin]
  simp only [dart,Dart.val,Pi.sub_apply,a,b]
  rcases J.goes p with ⟨c,d⟩|⟨c,d⟩ <;> rw [c,d] <;> try simp only [eq]
  all_goals abel

theorem shrink_ne (h : S.Nonempty) (k : paired S) (J : Split f P) : (J.shrink S).Nonempty := by
  obtain ⟨d,p⟩ := h
  refine ⟨J.origin d,mem_shrink.mpr ?_⟩
  rcases d with i|⟨o,_|_⟩
  · exact .inl p
  · exact .inr ⟨o,p,(k o).mp p,rfl⟩
  exact .inr ⟨o,(k o).mpr p,p,rfl⟩

local instance (priority := high) : DecidableEq (Node V P) := Classical.typeDecidableEq _

theorem sites_shrink (J : Split f P) (S : Finset (Edge I P)) (v : V)
    (m : v ∈ vertices f (J.shrink S)) : Sum.inl v ∈ vertices J.dart S := by
  obtain ⟨i,g,h⟩ := mem_biUnion.mp m
  apply mem_biUnion.mpr
  simp only [mem_insert,mem_singleton] at h
  rcases mem_shrink.mp g with z|⟨p,a,b,rfl⟩
  · exact ⟨_,z,by simp only [mem_insert,mem_singleton,dart,old,Sum.inl.injEq]; exact h⟩
  have e : v = (J.src p).1 ∨ v = (J.dst p).1 := by
    rcases J.goes p with ⟨c,d⟩|⟨c,d⟩ <;> rw [c,d]
    · exact h
    exact h.symm
  rcases e with rfl|rfl
  · exact ⟨_,a,mem_insert_self ..⟩
  exact ⟨_,b,mem_insert_of_mem (mem_singleton_self _)⟩

theorem contracts [AddCommGroup G] (zero : ∀ o, γ (J.pick o) = 0) : Contracts J γ := by
  intro S h
  refine ⟨?_,circuit_map h,negative.mp,J.sites_shrink S⟩
  intro k
  have p := word_paired k
  refine ⟨p,⟨shrink_ne k.1 p J,?_⟩,?_⟩
  · ext v
    have a := congrFun k.2 (.inl v)
    simp only [Finset.sum_apply,Pi.zero_apply] at a ⊢
    rw [sum_contract h p (fun i ↦ (f i).val v) (fun d ↦ (J.dart d).val (.inl v)) ?_ (fun o ↦ J.value o v)] at a
    · exact a
    intro i
    simp [Dart.val,dart,old,atom]
  exact (sum_contract h p γ (gain γ) (fun _ ↦ rfl) (by intro o; simp [gain,zero])).symm

end Split
end Cuts
end GroupOptimization.GeneralDeltaIP.AstraWalks.Returns
