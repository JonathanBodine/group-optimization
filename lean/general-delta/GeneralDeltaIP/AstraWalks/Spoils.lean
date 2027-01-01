import GeneralDeltaIP.AstraWalks.FreeRows
import GeneralDeltaIP.AstraWalks.Tag

/-! # Spoilage on assigned coordinates, with optional extra damaged lines -/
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

namespace Mosaic

def firsts {H : Type} (F : Mosaic D r w) (i : Cell r w → H) (a : H) :=
  {v | ∃ u d x, F.On u d x ∧ x.1 = v ∧ i u = a}

theorem firsts_disjoint {H : Type} (F : Mosaic D r w) (i : Cell r w → H) :
    Pairwise fun a b ↦ Disjoint (F.firsts i a) (F.firsts i b) := by
  intro a b n
  apply Set.disjoint_left.mpr
  rintro _ ⟨_,_,_,m,rfl,rfl⟩ ⟨_,_,_,k,h,rfl⟩
  exact n (congrArg i (m.unique k h.symm).1)

def clipped (x : Fin n) (d : ℕ) :=
  univ.filter fun y : Fin n ↦ x.val ≤ y.val+d ∧ y.val ≤ x.val+d

theorem clipped_size (x : Fin n) (d : ℕ) : (clipped x d).card ≤ 2*d+1 := by
  rw [← card_range (2*d+1)]
  refine card_le_card_of_injOn (fun y ↦ y.val+d-x.val) ?_ ?_
  · intro y p
    have := (mem_filter.mp p).2
    apply mem_range.mpr
    dsimp only
    omega
  intro i h j k e
  dsimp only at e
  have := (mem_filter.mp h).2
  have := (mem_filter.mp k).2
  omega

def Safe (F : Mosaic D r w) (X : Finset V) (extra : Finset (Fin w)) (u : Cell r w) :=
  (∀ i : Fin r, u.1.val ≤ i.val+3 → i.val ≤ u.1.val+3 → F.firsts Prod.fst i ⊆ (X : Set V)ᶜ) ∨
  (∀ i : Fin w, u.2.val ≤ i.val+3 → i.val ≤ u.2.val+3 →
    F.firsts Prod.snd i ⊆ (X : Set V)ᶜ ∧ i ∉ extra)

theorem spoils (F : Mosaic D r w) (X : Finset V) (extra : Finset (Fin w))
    (h : extra.card ≤ X.card) :
    ∃ S : Finset (Tag r w), S.card ≤ 2646*X.card^2 ∧
      ∀ u d x, F.On u d x → F.tag u d x ∉ S → F.Safe X extra u := by
  let R := hits (F.firsts Prod.fst) univ X
  let C := hits (F.firsts Prod.snd) univ X ∪ extra
  let U := R.biUnion (fun i ↦ clipped i 3)
  let W := C.biUnion (fun i ↦ clipped i 3)
  have a : U.card ≤ X.card*7 := (card_biUnion_le_card_mul R _ 7
    (fun i _ ↦ clipped_size i 3)).trans
    (Nat.mul_le_mul_right _ (hits_bound _ _ _ (F.firsts_disjoint _)))
  have b : W.card ≤ 2*X.card*7 := (card_biUnion_le_card_mul C _ 7
    (fun i _ ↦ clipped_size i 3)).trans (Nat.mul_le_mul_right _ ((card_union_le _ _).trans
      (by rw [two_mul]; exact Nat.add_le_add (hits_bound _ _ _ (F.firsts_disjoint _)) h)))
  let M (u : Cell r w) := ((clipped u.1 1 ×ˢ clipped u.2 1) ×ˢ (univ : Finset (Fin 3))).image
    (fun v ↦ (u,v))
  have f (u : Cell r w) : (M u).card ≤ 27 := by
    refine card_image_le.trans ?_
    rw [card_product,card_product,card_univ,Fintype.card_fin]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (clipped_size _ 1) (clipped_size _ 1))
  refine ⟨(U ×ˢ W).biUnion M,(card_biUnion_le_card_mul _ M _ (fun u _ ↦ f u)).trans ?_,?_⟩
  · rw [card_product]
    exact (Nat.mul_le_mul_right 27 (Nat.mul_le_mul a b)).trans (by ring_nf; exact le_rfl)
  intro u d x m t
  by_contra bad
  unfold Safe at bad
  push Not at bad
  obtain ⟨⟨i,l,k,p⟩,⟨j,n,q,s⟩⟩ := bad
  have hi : i ∈ R := mem_filter.mpr ⟨mem_univ _,p⟩
  have hj : j ∈ C := by
    by_cases e : j ∈ extra
    · exact mem_union_right _ e
    exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,fun z ↦ e (s z)⟩)
  have o : u ∈ U ×ˢ W := mem_product.mpr
    ⟨mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨mem_univ _,k,l⟩⟩,
     mem_biUnion.mpr ⟨j,hj,mem_filter.mpr ⟨mem_univ _,q,n⟩⟩⟩
  apply t
  refine mem_biUnion.mpr ⟨u,o,mem_image.mpr ⟨(d,(F.tag u d x).2.2),?_,rfl⟩⟩
  have := m.step.dist
  simp only [mem_product,clipped,mem_filter,mem_univ,true_and,and_true]
  omega

end Mosaic
end GroupOptimization.GeneralDeltaIP.AstraWalks.Returns
