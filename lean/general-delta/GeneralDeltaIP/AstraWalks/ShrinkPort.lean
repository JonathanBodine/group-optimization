import GeneralDeltaChallenges.AstraWalksSplitPorts

/-! # The signed incidence constraint across a subdivided edge -/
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


theorem mem_shrink : i ∈ J.shrink S ↔
    Sum.inl i ∈ S ∨ ∃ o, Sum.inr (o,false) ∈ S ∧ Sum.inr (o,true) ∈ S ∧ J.pick o = i := by
  simp [shrink,and_assoc]

theorem pick_mem (h : J.legal S) : J.pick o ∈ J.shrink S ↔
    Sum.inr (o,false) ∈ S ∧ Sum.inr (o,true) ∈ S := by
  simp [mem_shrink,h o,J.pick.injective.eq_iff]

omit [Fintype P] in
theorem reads (J : Split f P) (σ : V → Bool) (o : P) :
    recolor σ (J.src o) = recolor σ (J.dst o) ↔
      recolor σ (f (J.pick o)).tail = recolor σ (f (J.pick o)).head := by
  rcases J.goes o with ⟨a,b⟩|⟨a,b⟩
  · rw [a,b]
  rw [a,b]
  simp [recolor,mate,eq_comm]

theorem negative : Negative J.dart S ↔ Negative f (J.shrink S) := by
  apply not_congr
  constructor
  · rintro ⟨τ,p⟩
    refine ⟨fun v ↦ τ (.inl v),?_⟩
    intro i m
    rcases mem_shrink.mp m with e|⟨o,a,b,rfl⟩
    · exact p _ e
    exact (J.reads _ _).mp ((p _ a).trans (p _ b))
  rintro ⟨σ,p⟩
  let τ : Node V P → Bool := Sum.elim σ (fun o ↦
    if Sum.inr (o,false) ∈ S then recolor σ (J.src o) else recolor σ (J.dst o))
  have c (o) : recolor τ (pin o) =
      if Sum.inr (o,false) ∈ S then recolor σ (J.src o) else recolor σ (J.dst o) := by
    simp [τ,recolor,pin]
  refine ⟨τ,?_⟩
  rintro (i|⟨o,_|_⟩) e
  · exact p _ (mem_shrink.mpr (.inl e))
  · change recolor σ (J.src o) = recolor τ (pin o)
    rw [c,ite_eq_left e]
  change recolor τ (pin o) = recolor σ (J.dst o)
  rw [c]
  split
  · rename_i k
    exact (J.reads _ _).mpr (p _ (mem_shrink.mpr (.inr ⟨o,k,e,rfl⟩)))
  rfl

omit [Fintype P] in
theorem sub (h : J.legal S) (k : T ⊆ S) : J.legal T := fun o t ↦ h o (k t)

theorem restrict (J : Split f P) (S : Finset (Edge I P)) (X : Finset I) (a : X ⊆ J.shrink S) :
    J.shrink (S.filter fun d ↦ J.origin d ∈ X) = X := by
  ext i
  constructor
  · intro k
    rcases mem_shrink.mp k with m|⟨_,m,_,rfl⟩ <;> exact (mem_filter.mp m).2
  intro m
  apply mem_shrink.mpr
  rcases mem_shrink.mp (a m) with e|⟨o,y,z,rfl⟩
  · exact .inl (mem_filter.mpr ⟨e,m⟩)
  exact .inr ⟨o,mem_filter.mpr ⟨y,m⟩,mem_filter.mpr ⟨z,m⟩,rfl⟩

theorem circuit_map (h : J.legal S) (k : circuit J.dart S) :
    paired S ∧ circuit f (J.shrink S) := by
  have b (X) (a : X ⊆ J.shrink S) (p : Negative f X) : S.filter (fun d ↦ J.origin d ∈ X) = S :=
    k.2 _ (filter_subset _ S) (negative.mpr (by rw [restrict _ _ _ a]; exact p))
  have p := negative.mp k.1
  have m (o : P) (t : Bool) (c : Sum.inr (o,t) ∈ S) :
      Sum.inr (o,false) ∈ S ∧ Sum.inr (o,true) ∈ S := by
    rw [← b _ (Subset.refl _) p] at c
    exact (pick_mem h).mp (mem_filter.mp c).2
  refine ⟨fun o ↦ ⟨fun e ↦ (m _ _ e).2,fun e ↦ (m _ _ e).1⟩,p,?_⟩
  intro X a u
  have g := J.restrict S X a
  rwa [b _ a u,eq_comm] at g

end Split
end Cuts
end GroupOptimization.GeneralDeltaIP.AstraWalks.Returns
