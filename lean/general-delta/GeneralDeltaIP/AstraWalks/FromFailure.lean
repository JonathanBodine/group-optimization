import GeneralDeltaIP.AstraWalks.BallotRoot
import GeneralDeltaIP.AstraWalks.BadIndices

/-! # A rooted wall from the failure of the usable box alternative -/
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

open LinkageWall

structure Enough (s q L m l N n τ : ℕ) : Prop where
  order : 2 ≤ s
  rings : s < q
  height : s+(s-1)*wallBound q ≤ L
  budget : 2*s ≤ n
  margin : 2*(2*L+m+1) ≤ τ
  paths : 4*(8*(2*L+m)+12*l) < n
  many : 8*(2*L+m+1) ≤ N
  pos : 0 < l

def Found (f : I → Dart V) (Ω : Finset V → Finset (State V)) (s q : ℕ) :=
    ∃ (D : Digraph (State V)) (_ : Named f D) (W : WallSubdivision D q),
      (∀ x, wallState W x → ¬wallState W (mate x)) ∧ Rooted W Ω s

theorem fromFailure [Fintype V] [AddCommGroup G]
    (N' : Named f D) (fam : Family f γ Ω n) (ok : steady F pos Ω n) (w0 : n ≤ w)
    (c : Separated Z l τ τ)
    (bad : ∀ i, (∃ j, (Z i).standard l τ j) ∧ ¬ Usable F pos f (Z i) m)
    (enough : Enough s q L m l N n τ) :
    Found f Ω s q := by
  let P : Pool F pos f n := fun b ↦ Classical.choice (fleet fam ok w0 b)
  obtain ⟨z,d⟩ := lateAt_some P c enough.pos enough.many
  obtain ⟨⟨_,t⟩,no⟩ := bad z
  obtain ⟨X,u,b,v⟩ := obstruction no
  obtain ⟨a,y⟩ := sharedSide N' c enough.pos enough.margin enough.paths d t u b
  obtain ⟨W,w,h⟩ := rooted fam ok enough.order enough.rings enough.height enough.budget (sheet v) y
  exact ⟨_,Classical.choice (named _ _),W,w,h⟩

theorem eitherBoxes [Fintype V] [AddCommGroup G] {c d : ℕ}
    (N' : Named f D) (fam : Family f γ Ω n) (ok : steady F pos Ω n) (w0 : n ≤ w)
    (num : c+N ≤ d) (hr : 2*τ + 3*l*d ≤ r) (hw : 3*l*d ≤ w)
    (enough : Enough s q L m l N n τ) :
    (∃ B : Fin c → Box r w, Separated B l τ τ ∧ ∀ i, Usable F pos f (B i) m) ∨
    Found f Ω s q := by
  rcases dichotomy F f pos m num enough.pos hr hw with a|⟨Z,c,e⟩
  · exact Or.inl a
  exact Or.inr (fromFailure N' fam ok w0 c e enough)

end Anchor
end GroupOptimization.GeneralDeltaIP.AstraWalks.Returns
