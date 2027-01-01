import GeneralDeltaIP.AstraWalks.AnchorTerm

/-! # Two families of ends with a complete choice of target side -/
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

namespace Anchor
open AstraWalks.Returns.Mosaic Cuts
variable {O : Box r w} {i t u : Fin r} {j k : Fin w} {τ L N : ℕ} {pos : 0 < r}
  {T B : Finset (State V)} {side : Bool}


variable {A : Set V} {S : Finset (Fin n)} {E : Bool → Fin n → State V}

def Packed (f : I → Dart V) (A : Set V) (S : Finset (Fin n)) (E : Bool → Fin n → State V) :=
  ∀ b, ∀ i ∈ S, ∃ c, ∀ j ∈ S, Crawl (directed f) A (E b i) (E c j)

theorem one_bucket (k : Packed f A S E) (s : Bool) :
    ∃ b, (b = s ∨ ∃ i ∈ S, ∀ j ∈ S, Crawl (directed f) A (E s i) (E b j)) ∧
      ∀ i ∈ S, ∀ j ∈ S, Crawl (directed f) A (E b i) (E b j) := by
  by_cases h : ∃ i ∈ S, ∀ j ∈ S, Crawl (directed f) A (E s i) (E (!s) j)
  · by_cases g : ∃ i ∈ S, ∀ j ∈ S, Crawl (directed f) A (E (!s) i) (E s j)
    · obtain ⟨a,r,z⟩ := g
      refine ⟨s,.inl rfl,?_⟩
      intro i v j w
      obtain ⟨b,p⟩ := k s i v
      by_cases e : b = s
      · subst b; exact p j w
      have eq : b = !s := by cases s <;> cases b <;> first | rfl | contradiction
      rw [eq] at p
      exact (p a r).trans (z j w)
    refine ⟨!s,.inr h,?_⟩
    intro i v
    obtain ⟨b,p⟩ := k (!s) i v
    by_cases e : b = s
    · subst b; exact (g ⟨i,v,p⟩).elim
    have eq : b = !s := by cases s <;> cases b <;> first | rfl | contradiction
    rwa [eq] at p
  refine ⟨s,.inl rfl,?_⟩
  intro i v
  obtain ⟨b,p⟩ := k s i v
  by_cases e : b = s
  · subst b;exact p
  have eq : b = !s := by cases s <;> cases b <;> first | rfl | contradiction
  rw [eq] at p
  exact (h ⟨i,v,p⟩).elim

theorem uniform {P : Bool → Finset V → Prop}
    (h : ∀ X : Finset V, X.card ≤ 2*L → ∃ s, P s X)
    (d : ∀ s X Y, X ⊆ Y → P s Y → P s X) :
    ∃ s, ∀ X : Finset V, X.card ≤ L → P s X := by
  by_contra! z
  obtain ⟨a,p,u⟩ := z true
  obtain ⟨b,q,v⟩ := z false
  obtain ⟨s,e⟩ := h (a ∪ b) ((card_union_le ..).trans (by omega))
  cases s
  · exact v (d _ _ _ subset_union_right e)
  exact u (d _ _ _ subset_union_left e)

end Anchor
end GroupOptimization.GeneralDeltaIP.AstraWalks.Returns
