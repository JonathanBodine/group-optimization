import GeneralDeltaChallenges.CliqueNoThrough
import GeneralDeltaIP.CliqueInner.Results
import GeneralDeltaIP.CliqueThroughSlots.Basic

/-! # Consequences of balance in the graph of retained contacts -/

namespace GroupOptimization.GeneralDeltaIP.Clique.Elimination

open Relations Block Signed
open scoped Classical

variable {E M I : Type} {k : ℕ} {A : Space E} {tag : E → E}
    {f : Bits E →ₗ[ZMod 2] Bits M} {g : Bits E →ₗ[ZMod 2] Bits (Fin k)}
    {T : E → Set M} {R O Z : Set M} {D : Set (M ⊕ E)}

theorem inner_sub (T : E → Set M) (R : Set M) (i : E) :
    inners T R i ⊆ T i ∩ R := by
  unfold inners
  split
  · exact Set.Subset.rfl
  · exact Set.empty_subset _

theorem old_full {L : I → Set (M ⊕ E)} (full : Full (stars (inners T R)) L) :
    Full (stars T) L := by
  have sub : (stars (inners T R)).Sub (stars T) := by
    rintro (x|i) (y|j) a edge
    · exact False.elim edge
    · exact ⟨(inner_sub T R j edge.1).1,trivial⟩
    · exact ⟨(inner_sub T R i edge.1).1,trivial⟩
    exact False.elim edge
  refine ⟨full.1,full.2.1,?_,?_⟩
  · intro i x hx y hy
    obtain ⟨a,S,inside,path⟩ := full.2.2.1 i x hx y hy
    exact ⟨a,S,inside,path.sub sub⟩
  intro i j ne
  obtain ⟨a,x,hx,y,hy,adj⟩ := full.2.2.2 i j ne
  exact ⟨a,x,hx,y,hy,sub adj⟩

/-- A nonzero through gain makes both labels available at the same
contact. Balance precludes this once both ends lie in the new region. -/
theorem vanish
    (inside : D ⊆ retained Z)
    (closed : Closed (stars (inners (boundary A tag f) R)) (retained Z) D)
    (bal : ∀ β, ∃ p, Balanced (arms (inners (boundary A tag f) R)
      (ThroughBit A tag f g R O β)) D p)
    {i : E} {u v : M} {x : Bits E} (hu : u ∈ R) (hv : v ∈ R)
    (du : u ∈ publicPart D) (dv : v ∈ publicPart D) (ne : u ≠ v)
    (elem : Pair.Elementary (privateSpace (fold A f O) tag i) x)
    (eq : f x = pair u v) : g x = 0 := by
  let T := boundary A tag f
  obtain ⟨tu,tv⟩ := ThroughSlots.ends elem.1 eq ne
  have two : (T i ∩ R).Nontrivial := ⟨u,⟨tu,hu⟩,v,⟨tv,hv⟩,ne⟩
  have iu : u ∈ inners T R i := by rw [inners,ite_eq_left two]; exact ⟨tu,hu⟩
  have iv : v ∈ inners T R i := by rw [inners,ite_eq_left two]; exact ⟨tv,hv⟩
  have di := ClearRegion.center_mem inside closed du dv iu iv ne
  funext β
  obtain ⟨p,agree⟩ := bal β
  by_contra nz
  have bit : g x β = 1 := (by decide : ∀ a : ZMod 2, a ≠ 0 → a = 1) _ nz
  have zero := agree (.inl u) du (.inr i) di 0 ⟨iu,.inl rfl⟩
  have one := agree (.inl u) du (.inr i) di 1
    ⟨iu,.inr ⟨u,hu,v,hv,ne,x,elem,eq,bit⟩⟩
  exact zero_ne_one (zero.trans one.symm)

end GroupOptimization.GeneralDeltaIP.Clique.Elimination
