import GeneralDeltaIP.AstraWalks.ParentEnds
import GeneralDeltaIP.AstraWalks.Grid

/-! # Large directed linkages from each side of the fence -/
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


structure Fleet (F : Mosaic D r w) (pos : 0 < r) (f : I → Dart V) (side : Bool) (n : ℕ) where
  paths : Linkage (directed f) n
  src : Fin n ↪ Fin w
  dst : Fin n ↪ Fin w
  start : ∀ i, (paths.paths i).start = term F pos side (src i)
  finish : ∀ i, (paths.paths i).finish = mate (term F pos (!side) (dst i))

theorem terminals {G : Type} [AddCommGroup G] {γ : I → G} (fam : Family f γ Ω n)
    (h : steady F pos Ω n) (w0 : n ≤ w) (s : X.card < n) (side : Bool) :
    ∃ j, Crawl (directed f) (X : Set V)ᶜ (term F pos side j) (mate (term F pos (!side) j)) := by
  obtain ⟨j,_,k⟩ := exists_mem_notMem_of_card_lt_card ((h X s.le).trans_lt
    (show X.card < (univ : Finset (Fin w)).card by simp;omega))
  simp only [mem_filter,mem_univ,true_and,not_or,not_not] at k
  have q : Crawl (directed f) (X : Set V)ᶜ (F.bottom pos j) (F.top pos j) :=
    ((fam.component _ s.le).comm k.2 k.1).1
  refine ⟨j,?_⟩
  cases side <;> simp [term,mate_twice]
  · exact q.rev
  exact q

theorem fleet [AddCommGroup G] [Fintype V] (fam : Family f γ Ω n)
    (h : steady F pos Ω n) (w0 : n ≤ w) (side : Bool) : Nonempty (Fleet F pos f side n) := by
  let S := univ.image (term F pos side)
  let T := univ.image (fun j ↦ mate (term F pos (!side) j))
  have a : ∀ Z : Finset (State V), Z.card < n →
      ∃ x ∈ S, ∃ y ∈ T, WalkAvoiding (directed f) x y Z := by
    intro Z p
    obtain ⟨j,q⟩ := terminals (X := sites Z) fam h w0 (card_image_le.trans_lt p) side
    exact ⟨_,mem_image_of_mem _ (mem_univ j),_,mem_image_of_mem _ (mem_univ j),
      Route.avoids Z q⟩
  obtain ⟨P,c,d⟩ := (menger _ _ _ _).mpr a
  choose u _ e using fun i ↦ mem_image.mp (c (mem_image_of_mem _ (mem_univ i)))
  choose v _ g using fun i ↦ mem_image.mp (d (mem_image_of_mem _ (mem_univ i)))
  have inj (m : Fin n → Fin w) (v : Fin w → State V) (k : ∀ i, v (m i) ∈ (P.paths i).verts) :
      Function.Injective m := by
    intro i j eq
    by_contra ne
    exact P.disjoint ne (k i) (by rw [eq]; exact k j)
  exact ⟨⟨P,⟨u,inj u (term F pos side) (fun i ↦ by rw [e]; exact List.head_mem _)⟩,
    ⟨v,inj v (fun j ↦ mate (term F pos (!side) j)) (fun i ↦ by rw [g];exact List.getLast_mem _)⟩,
    fun i ↦ (e i).symm,fun i ↦ (g i).symm⟩⟩

end Anchor
end GroupOptimization.GeneralDeltaIP.AstraWalks.Returns
