import GeneralDeltaIP.AstraWalks.FromFailure
import GeneralDeltaIP.AstraWalks.ParentEnds
import GeneralDeltaIP.AstraWalks.Subrectangle

/-! # Anchoring and thinning the input fence -/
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


variable {R W c d : ℕ}

def Productive [AddCommGroup G] (f : I → Dart V) (γ : I → G)
    (Ω : Finset V → Finset (State V)) (c l p m : ℕ) :=
  ∃ (φ : State V → G) (D' : Digraph (State V)) (N : Named f D') (r w τ : ℕ)
    (F : Mosaic D' r w) (pos : 0 < r) (B : Fin c → Box r w),
    Potential φ ∧ l ≤ τ ∧ F.Blank (N.cost (shift f γ φ)) ∧ F.nailProperty Ω τ τ p ∧
    Separated B l τ τ ∧ ∀ i, Usable F pos f (B i) m

theorem initial [Fintype V] [AddCommGroup G] [Fintype G]
    (N' : Named f D) (Y : Mosaic D R W) (pos0 : 0 < R)
    (fam : Family f γ Ω n) (h : Anchored Y pos0 Ω n)
    (space : r+4*n+4 ≤ R) (size : w*(Fintype.card G)^(2*r) ≤ W)
    (num : c + N ≤ d) (hr : 2*τ + 3*l*d ≤ r) (hw : 3*l*d ≤ w)
    (width : 101*n < w) (hp : p < s) (ht : l ≤ τ)
    (enough : Enough s q L m l N n τ) :
    Productive f γ Ω c l p m ∨ Found f Ω s q := by
  have hl := enough.pos
  have hd : 0 < d := by have := enough.many;omega
  have hr' : 2*τ < r := by
    have : 0 < 3*l*d := by positivity
    omega
  have pos : 0 < r := by omega
  have hp' : p ≤ n := by have := enough.budget;omega
  have wide : w ≤ W := (Nat.le_mul_of_pos_right _ (by positivity)).trans size
  obtain ⟨F,φ,e,rect,k,blank⟩ := rectangle (r := r) (w := w) (lo := 2*(n+1)) (left := 0)
    (n := W) Y N' γ (by omega) (by omega) (by omega) size
  obtain ⟨ok,nail⟩ := anchor N' fam pos0 h rect pos le_rfl (by omega)
    (width.trans_le wide) hr' (p := p) (by omega) hp'
  rcases eitherBoxes N' fam ok (by omega) num hr hw enough with ⟨B,sep,usable⟩|a
  · exact Or.inl ⟨φ,D,N',r,w,τ,F,pos,B,k,ht,blank,nail,sep,usable⟩
  exact Or.inr a

end Anchor
end GroupOptimization.GeneralDeltaIP.AstraWalks.Returns