import GeneralDeltaIP.AstraWalks.Ballot

/-! # A ring in a majority component is rooted in the generating family -/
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

open BrambleWall RootedWall LinkageWall
open private component component_spec scc_strong scc_mem from GroupOptimization.EP.QuotientWallBridge

variable [Fintype V] {E : Fin n → State V} {Z : Finset (State V)}


variable {Y : Set (State V)} {W : WallSubdivision (inside f Y) q} {P : Pool F pos f n}

omit [Fintype V] in
theorem wallInside (h : wallState W x) : x ∈ Y := by
  obtain ⟨_,_,e,m⟩ := h
  by_cases z : x = (W.arcPath e).start
  · have a := List.isChain_iff_getElem.mp (W.arcPath e).chain 0 (W.positiveLength e)
    rw [z,DirPath.start,DirWalk.start,List.head_eq_getElem]
    exact a.2.1
  obtain ⟨y,k⟩ := local_arc m z
  exact (is_arc k).1.2.2

def statesAbove (Y : Set (State V)) (X : Finset V) := univ.filter fun x ↦ x ∈ Y ∧ x.1 ∈ X

theorem over_size (h : ∀ x ∈ Y, mate x ∉ Y) (X : Finset V) :
    (statesAbove Y X).card ≤ X.card := by
  refine card_le_card_of_injOn Prod.fst (fun _ t ↦ (mem_filter.mp t).2.2) ?_
  intro x a y b eq
  exact (mate_cases eq).resolve_right
    (fun e ↦ h _ (mem_filter.mp b).2.1 (e ▸ (mem_filter.mp a).2.1))

theorem componentWithin (c : IsSCCAfter (inside f Y) (statesAbove Y X) T) (yT : y ∈ T) (yY : y ∈ Y) :
    ∀ x ∈ T, x.1 ∉ X := by
  intro x m g
  obtain ⟨P,h,k,_⟩ := (scc_strong c).2 y yT x m
  have u : x ∈ Y := by
    by_cases e : x = P.start
    · rwa [e,h]
    obtain ⟨_,a⟩ := local_arc (P := P) (by rw [← k];exact List.getLast_mem _) e
    exact (is_arc a).1.2.2
  exact (scc_mem c m).1 (mem_filter.mpr ⟨mem_univ _,u,g⟩)

theorem towardFamily (c : IsSCCAfter (inside f Y) (statesAbove Y X) T) (yT : y ∈ T) (yY : y ∈ Y)
    (m : x ∈ T) : Communicate f X x y := by
  have a := componentWithin c yT yY
  have l : inside f Y ≤ directed f := fun {_ _} e ↦ e.1
  have e (x y) (i : x ∈ T) (j : y ∈ T) : Route f X x y := by
    obtain ⟨P,rfl,rfl,h⟩ := (scc_strong c).2 x i y j
    exact (crawl (A := (X : Set V)ᶜ) (P := P) (fun _ k ↦ a _ (h _ k))).mono l le_rfl
  exact ⟨e _ _ m yT,e _ _ yT m⟩

omit [Fintype V] in
theorem present [AddCommGroup G] (fam : Family f γ Ω n) (h : steady F pos Ω n)
    (size : 2*X.card < n) (w : wins (indexEnd P side) T) :
    ∃ x ∈ T, x ∈ Ω X := by
  obtain ⟨S,z,m⟩ := w
  let B := univ.filter fun j ↦ F.top pos j ∉ Ω X ∨ F.bottom pos j ∉ Ω X
  have g : B.card ≤ X.card := h X (by omega)
  have k : B.card < (S.image (P side).src).card := by
    rw [card_image_of_injective _ (P side).src.injective]
    omega
  obtain ⟨j,u,t⟩ := exists_mem_notMem_of_card_lt_card k
  obtain ⟨i,v,rfl⟩ := mem_image.mp u
  simp only [B,mem_filter,mem_univ,true_and,not_or,not_not] at t
  refine ⟨_,m _ v,?_⟩
  cases side
  · exact fam.stable _ (by omega) _ t.1
  exact t.2

theorem rooted [AddCommGroup G] (fam : Family f γ Ω n) (h : steady F pos Ω n)
    (hs : 2 ≤ s) (hq : s < q) (height : s+(s-1)*wallBound q ≤ L) (cost : 2*s ≤ n)
    (sheet : ∀ x ∈ Y, mate x ∉ Y)
    (major : ∀ X : Finset V, X.card ≤ L → Majority (inside f Y) (indexEnd P side) X) :
    ∃ W : WallSubdivision (inside f Y) q,
      (∀ x, wallState W x → ¬wallState W (mate x)) ∧ Rooted W Ω s := by
  obtain ⟨W,d⟩ := ballotWall major hs hq height
  refine ⟨W,fun _ a b ↦ sheet _ (wallInside a) (wallInside b),?_⟩
  intro X k
  obtain ⟨T,c,b,i,g⟩ := d (statesAbove Y X) ((over_size sheet X).trans_lt k)
  obtain ⟨x,u,v⟩ := present (X := X) fam h (by omega) b
  refine ⟨i,?_⟩
  intro y m
  have yY : y ∈ Y := by
    obtain ⟨_,_,e,_,_,t⟩ := m
    exact wallInside (W := W) ⟨_,_,e,t⟩
  exact (fam.component X (by omega)).maximal x v _ (towardFamily c (g m) yY u)

end Anchor
end GroupOptimization.GeneralDeltaIP.AstraWalks.Returns
