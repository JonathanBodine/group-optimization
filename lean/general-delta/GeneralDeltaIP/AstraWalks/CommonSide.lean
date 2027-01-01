import GeneralDeltaIP.AstraWalks.GoodPool
import GeneralDeltaIP.AstraWalks.ReachableSheet

/-! # A single side works for all small deletions -/
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Returns
open GeneralDeltaIP.Flow GainGraphs Finset Marks DirectedPaths FenceClosure Orbits
open scoped Classical

variable {V I G : Type} {f : I → Dart V} {γ δ : I → G} {X R : Finset V} {S : Finset I}
  {x y z : State V} {T : Finset (State V)} {i : I} {φ : State V → G}
  {Ω : Finset V → Finset (State V)} {D : Digraph (State V)} {r w n m b p : ℕ}


open Atoms
variable {a d e j : Cell r w} {F : Mosaic D r w}
  {s l q : ℕ} {A B : Set V} {C : Set (Cell r w)}

namespace Anchor
open AstraWalks.Returns.Mosaic Cuts
variable {O : Box r w} {i t u : Fin r} {j k : Fin w} {τ L N : ℕ} {pos : 0 < r}
  {T B : Finset (State V)} {side : Bool}

variable {P : Pool F pos f n} {Z : Fin N → Box r w} {z : Fin N} {v : Fin n}

def Majority (D : Digraph (State V)) (E : Fin n → State V) (X : Finset V) :=
  ∃ S : Finset (Fin n), n < 2*S.card ∧
    ∀ i ∈ S, ∀ j ∈ S, Crawl D (X : Set V)ᶜ (E i) (E j)

theorem Majority.restrict {E : Fin n → State V} {Y : Finset V}
    (h : Majority D E Y) (d : X ⊆ Y) : Majority D E X := by
  obtain ⟨S,s,q⟩ := h
  exact ⟨S,s,fun i a j b ↦ (q i a j b).mono le_rfl (fun _ k g ↦ k (d g))⟩

theorem sharedSide (N' : Named f D) (c : Separated Z l τ τ) (hl : 0 < l)
    (width : 2*(2*L+m+1) ≤ τ) (big : 4*(8*(2*L+m)+12*l) < n)
    (late : lateAt P Z (2*L+m) z) {d} (std : (Z z).standard l τ d)
    (small : X.card ≤ m) (side : Bool) :
    ∃ b, ∀ Y : Finset V, Y.card ≤ L →
      Majority (inside f (reach f (grounds F (Z z) X) F pos side)) (indexEnd P b) Y := by
  refine uniform ?_ (fun _ _ _ d h ↦ h.restrict d)
  intro Y t
  let W := Y ∪ X
  have s : W.card ≤ 2*L+m := (card_union_le ..).trans (by omega)
  let A := grounds F (Z z) W
  have a : A ⊆ grounds F (Z z) X :=
    Set.compl_subset_compl.mpr (Set.union_subset_union_left _ (by
      exact fun _ e ↦ mem_union_right _ e))
  have e : A ⊆ (Y : Set V)ᶜ := fun _ h k ↦ h (Or.inl (mem_union_left _ k))
  let S := chosen P Z (2*L+m) l z W
  have u : Packed f A S (indexEnd P) := packed N' c hl width s
  obtain ⟨b,v,r⟩ := one_bucket u side
  refine ⟨b,S,chosen_size late std big s,?_⟩
  intro i g j k
  have z' : indexEnd P b i ∈ reach f (grounds F (Z z) X) F pos side := by
    rcases v with rfl|⟨i',m,h⟩
    · exact ⟨_,.refl (a (r i g i g).1)⟩
    exact ⟨_,(h i g).mono le_rfl a⟩
  exact (stay z' (r i g j k) a).2.mono le_rfl e

end Anchor
end GroupOptimization.GeneralDeltaIP.AstraWalks.Returns
