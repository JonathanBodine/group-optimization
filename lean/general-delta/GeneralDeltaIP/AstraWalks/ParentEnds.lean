import GeneralDeltaIP.AstraWalks.AnchorTerm

/-! # Recover complete anchoring at the selected parents -/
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


theorem safeColumn (h : Anchored F pos Ω n) (w0 : 101*n < w) (small : X.card ≤ n) :
    ∃ j, F.column j ⊆ (X : Set V)ᶜ ∧ F.top pos j ∈ Ω X ∧ F.bottom pos j ∈ Ω X := by
  let Z := univ.filter fun j ↦ F.top pos j ∉ Ω X ∨ F.bottom pos j ∉ Ω X
  have q := h X small
  have z := hits_bound _ univ X F.cols_disjoint
  have e : (Z ∪ hits F.column univ X).card < (univ : Finset (Fin w)).card :=
    (card_union_le ..).trans_lt (by rw [card_univ,Fintype.card_fin];change Z.card ≤ _ at q;omega)
  obtain ⟨j,_,k⟩ := exists_mem_notMem_of_card_lt_card e
  simp only [Z,hits,mem_union,mem_filter,mem_univ,true_and,not_or,not_not] at k
  exact ⟨j,k.2,k.1⟩

theorem endsInside (N : Named f D) (c : Component f X (Ω X))
    (y : F.column k ⊆ (X : Set V)ᶜ)
    (g : F.top pos k ∈ Ω X) (h : F.bottom pos k ∈ Ω X)
    (q : F.column j ⊆ (X : Set V)ᶜ)
    (t : 2*(X.card+1) ≤ i.val) (u : i.val+2*(X.card+1) < r) :
    F.recv (i,j) ∈ Ω X ∧ F.send (i,j) ∈ Ω X := by
  obtain ⟨a,_,l,d,z⟩ := freeRow (X := X) F k j (l := 0) (u := i.val) (by omega) i.isLt.le
  obtain ⟨b,p,_,f,w⟩ := freeRow (X := X) F j k (l := i.val+1) (u := r) (by omega) le_rfl
  have up : Crawl D (X : Set V)ᶜ (F.top pos k) (F.recv (i,j)) :=
    (downRecv (i := ⟨0,pos⟩) (shaftIn.trans y) (t := a) (Nat.zero_le _)).trans
      ((horizontalWalk z d).trans (descending q l (fun _ _ _ ↦ rfl)))
  have down : Crawl D (X : Set V)ᶜ (F.send (i,j)) (F.bottom pos k) :=
    (descending q (show i < b from p) (fun _ _ _ ↦ rfl)).trans
      ((horizontalWalk w f).trans (downSend (t := ⟨r-1,by omega⟩)
        (shaftIn.trans y) (by simp only [Fin.le_def];omega)))
  have v := useCore q (i,j) rfl
  exact ⟨confined c g h (up.mono N.le le_rfl) ((v.trans down).mono N.le le_rfl),
    confined c g h ((up.trans v).mono N.le le_rfl) (down.mono N.le le_rfl)⟩

variable {R W lo left z : ℕ} {Y : Mosaic D R W} {e : Fin w ↪o Fin W}

theorem anchor [AddCommGroup G] (N : Named f D)
    (fam : Family f γ Ω n) (pos0 : 0 < R) (h : Anchored Y pos0 Ω n)
    (rect : Rectangle Y F lo left z e) (pos : 0 < r)
    (upper : 2*(n+1) ≤ lo) (lower : lo+r+2*(n+1) ≤ R) (w0 : 101*n < W)
    (hr : 2*τ < r) (hw : p < w) (hp : p ≤ n) :
    steady F pos Ω n ∧ F.nailProperty Ω τ τ p := by
  have point (X : Finset V) (s : X.card ≤ n) (i : Fin r) (j : Fin w)
      (q : Y.column (e j) ⊆ (X : Set V)ᶜ) :
      F.recv (i,j) ∈ Ω X ∧ F.send (i,j) ∈ Ω X := by
    obtain ⟨k,y,g,a⟩ := safeColumn h w0 s
    rw [rect.recv,rect.send]
    exact endsInside N (fam.component _ s) y g a q
      (by dsimp only;omega) (by dsimp only;omega)
  constructor
  · intro X s
    refine (card_le_card ?_).trans (hits_bound (Y.column ∘ e) univ X
      (fun i j d ↦ Y.cols_disjoint (e.injective.ne d)))
    intro j m
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    intro k
    exact (mem_filter.mp m).2.elim
      (fun a ↦ a (point _ s ⟨0,pos⟩ j k).1)
      (fun a ↦ a (point _ s ⟨r-1,by omega⟩ j k).2)
  intro X s
  obtain ⟨j,k⟩ := freeIn Y.cols_disjoint e e.injective (s.trans_lt hw)
  let i : Fin r := ⟨τ,by omega⟩
  exact ⟨(i,j),le_rfl,by dsimp only [i];omega,_,(point _ (s.trans hp) i j k).1,.inl rfl⟩

end Anchor
end GroupOptimization.GeneralDeltaIP.AstraWalks.Returns
