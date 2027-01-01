import GeneralDeltaIP.AstraWalks.BoxGrid
import GeneralDeltaIP.AstraWalks.Tape

/-! # Menger for any two lists of ports up to the demand -/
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

variable {O : Box r w} {N : Named f D} {τ υ : ℕ}

variable {K : Cut F O} {J : Split f (Port O)} {p q : Port O}

variable {X : Finset (Site V O)} {j k : Fin w} {i t : Fin r}

open AstraWalks.Returns.Mosaic

theorem innerTurn (K : Cut F O) {j k : Column O} (u : intact F X j.val) (v : intact F X k.val)
    (h : O.first.val + 2*(X.card + 1) ≤ O.last.val+1) :
    Crawl (network K) (X : Set _)ᶜ (pin (j,false)) (pin (k,true)) := by
  obtain ⟨t,a,b,d,m⟩ := freeRow (X := X.toLeft) F j.val k.val (l := O.first.val)
    (u := O.last.val+1) (by have := old_bound X; omega) O.last.isLt
  apply (fromInput K u).trans
  refine Crawl.trans (upInner K ?_) (toOutput K v)
  let A := O.vertices F ∩ (X.toLeft : Set V)ᶜ
  have at_j := j.property
  have at_k := k.property
  simp only [Box.cols,Set.mem_Icc,tsub_zero] at at_j at_k
  have e (C : Set (Cell r w)) (s : C ⊆ O.inside) (l : F.Support C ⊆ (X.toLeft : Set V)ᶜ) :
      F.tight.Support C ⊆ A :=
    fun _ p ↦ ⟨subSupport s p,l p⟩
  apply turn (F := F.tight) (i := O.first) (u := O.last) (by omega) (by omega) d
  · exact e _ (by
      simp only [shaft,Box.inside,Box.cols,Box.rows,Set.ofPred_subset_ofPred,Set.mem_Icc]
      intro x;omega) (shaftIn.trans u.free)
  · exact e _ (by
      simp only [plank,Between,Box.inside,Box.cols,Box.rows,Set.ofPred_subset_ofPred,Set.mem_Icc]
      intro x;omega) (plankIn.trans m)
  exact e _ (by
    simp only [shaft,Box.inside,Box.cols,Box.rows,Set.ofPred_subset_ofPred,Set.mem_Icc]
    intro x;omega) (shaftIn.trans v.free)

theorem routes [Fintype V] (K : Cut F O) (h : O.Proper l τ υ) (n : ℕ) (room : 2*n ≤ l) :
    routePorts K n := by
  intro ν small input output
  let S := univ.image fun j ↦ pin (V := V) (P := Port O) (input j,false)
  let T := univ.image fun j ↦ pin (V := V) (P := Port O) (output j,true)
  have ok : ∀ Z : Finset (State (Site V O)), Z.card < ν →
      ∃ x ∈ S, ∃ y ∈ T, WalkAvoiding (network K) x y Z := by
    intro Z z
    let X := Z.image Prod.fst
    have size : X.card < ν := card_image_le.trans_lt z
    obtain ⟨j,u⟩ := someIntact F input size
    obtain ⟨k,v⟩ := someIntact F output size
    have g := innerTurn K u v (by have := h.1;omega)
    exact ⟨_,mem_image_of_mem _ (mem_univ j),_,mem_image_of_mem _ (mem_univ k),
      Avoid.walk (D := network K) (P := fun z ↦ z.1 ∉ X) g (fun _ a m ↦ a (mem_image_of_mem _ m))⟩
  obtain ⟨L,b,d⟩ := (menger _ _ _ _).mpr ok
  refine ⟨L,?_,?_⟩
  · intro i
    obtain ⟨j,_,e⟩ := mem_image.mp (b (mem_image_of_mem _ (mem_univ i)))
    exact ⟨j,e⟩
  intro i
  obtain ⟨j,_,e⟩ := mem_image.mp (d (mem_image_of_mem _ (mem_univ i)))
  exact ⟨j,e⟩

end Cuts
end GroupOptimization.GeneralDeltaIP.AstraWalks.Returns
