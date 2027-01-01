import GeneralDeltaIP.AstraWalks.AnchorTerm

/-! # Buffered transfers to an arbitrary surviving end -/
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


structure Wide (F : Mosaic D r w) (O : Box r w) (X : Finset V) (l τ : ℕ) : Prop where
  pos : 0 < l
  proper : O.Proper l τ τ
  space : 2*(X.card+1) ≤ τ

namespace Wide

variable (h : Wide F O X l τ)
include h

theorem upper (j k : Fin w) :
    ∃ t : Fin r, t.val < τ ∧ leads t j k ∧ F.row t ⊆ grounds F O X := by
  have := h.proper
  unfold Box.Proper at this
  obtain ⟨t,_,u,d,m⟩ := freeRow (X := X) F j k (l := 0) (u := τ)
    (by simpa using h.space) (by omega)
  exact ⟨t,u,d,freeBuffer h.proper h.pos (.inl u) m⟩

theorem lower (j k : Fin w) :
    ∃ t : Fin r, r ≤ t.val+τ ∧ leads t j k ∧ F.row t ⊆ grounds F O X := by
  have a := h.proper
  have b := h.space
  unfold Box.Proper at a
  obtain ⟨t,u,_,d,m⟩ := freeRow (X := X) F j k (l := r-τ) (u := r) (by omega) le_rfl
  exact ⟨t,by omega,d,freeBuffer h.proper h.pos (.inr (by omega)) m⟩

theorem full (pos : 0 < r) (a : F.column j ⊆ grounds F O X)
    (b : F.column k ⊆ grounds F O X) :
    Crawl D (grounds F O X) (F.top pos j) (F.bottom pos k) := by
  obtain ⟨t,_,d,m⟩ := h.upper j k
  exact turn (i := ⟨0,pos⟩) (u := ⟨r-1,by omega⟩)
    (Nat.zero_le _) (by simp only [Fin.le_def]; omega) d (shaftIn.trans a)
    (plankIn.trans m) (shaftIn.trans b)

theorem passage (N : Named f D) (pos : 0 < r) (side : Bool)
    (a : F.column j ⊆ grounds F O X) (b : F.column k ⊆ grounds F O X) :
    Crawl (directed f) (grounds F O X) (mate (term F pos (!side) j)) (term F pos side k) := by
  cases side
  · exact ((h.full pos b a).mono N.le le_rfl).rev
  simpa [term,mate_twice] using (h.full pos a b).mono N.le le_rfl

theorem topAccess (pos : 0 < r) (d : τ ≤ i.val) (a : F.column j ⊆ grounds F O X)
    (b : F.column k ⊆ grounds F O X) :
    Crawl D (grounds F O X) (F.top pos j) (F.recv (i,k)) := by
  obtain ⟨t,l,z,m⟩ := h.upper j k
  exact (downRecv (i := ⟨0,pos⟩) (t := t) (shaftIn.trans a) (Nat.zero_le _)).trans
    ((horizontalWalk m z).trans (descending b (show t < i by omega) (fun _ _ _ ↦ rfl)))

theorem bottomAccess (pos : 0 < r) (d : i.val+τ < r) (a : F.column j ⊆ grounds F O X)
    (b : F.column k ⊆ grounds F O X) :
    Crawl D (grounds F O X) (F.send (i,j)) (F.bottom pos k) := by
  obtain ⟨t,l,z,m⟩ := h.lower j k
  exact (descending a (show i < t by omega) (fun _ _ _ ↦ rfl)).trans
    ((horizontalWalk m z).trans (downSend (t := ⟨r-1,by omega⟩) (shaftIn.trans b)
      (by simp only [Fin.le_def];omega)))

theorem continuation (N : Named f D) (pos : 0 < r) {O' : Box r w}
    (p : O'.Proper l τ τ) (e : x.1 ∈ O'.forbidden F)
    (v : F.Support (band O' l) ⊆ grounds F O X) :
    ∃ side, ∀ j, F.column j ⊆ grounds F O X →
      Crawl (directed f) (grounds F O X) x (term F pos side j) := by
  obtain ⟨a,i,d,k,y,m,g⟩ := O'.padded (by have := p.1; have := h.pos;omega) h.pos e
  have u : τ ≤ a.1.val ∧ d.1.val+τ < r := by
    unfold Box.Proper at p
    simp only [Box.region,Box.rows,Set.mem_ofPred_eq,Set.mem_Icc] at i k
    omega
  have col (a : Cell r w) (i : a ∈ O'.region l) : F.column a.2 ⊆ grounds F O X :=
    (subSupport (C := {b : Cell r w | b.2 = a.2}) (H := band O' l)
      (fun b e ↦ by change b.2 = _ at e; change b.2.val ∈ O'.cols l;rw [e];exact i.2)).trans v
  obtain ⟨s,t⟩ := throughCells m i.2 k.2 v
  rcases mate_cases g.symm with rfl|eq
  · exact ⟨true,fun _ b ↦ (t.trans (h.bottomAccess pos u.2 (col _ k) b)).mono N.le le_rfl⟩
  rw [eq]
  exact ⟨false,fun _ b ↦ (((h.topAccess pos u.1 b (col _ i)).trans s).mono N.le le_rfl).rev⟩

end Wide
end Anchor
end GroupOptimization.GeneralDeltaIP.AstraWalks.Returns
