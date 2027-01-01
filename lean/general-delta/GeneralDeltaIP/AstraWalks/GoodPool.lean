import GeneralDeltaIP.AstraWalks.PathLoss
import GeneralDeltaIP.AstraWalks.EarlyAverage
import GeneralDeltaIP.AstraWalks.Buffers
import GeneralDeltaIP.AstraWalks.Buckets

/-! # A large set of indices with access to at least one whole side -/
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

def forbids (F : Mosaic D r w) (Z : Fin N → Box r w) (z : Fin N) := (Z z).forbidden F

def lateAt (P : Pool F pos f n) (Z : Fin N → Box r w) (L : ℕ) (z : Fin N) :=
  4*(loss (forbids F Z) P L z).card ≤ n

theorem lateAt_some (P : Pool F pos f n) (c : Separated Z l τ τ) (hl : 0 < l)
    (enough : 8*(L+1) ≤ N) : ∃ z, lateAt P Z L z := by
  apply late_box _ _ enough
  intro i j d
  exact (bands c d).mono (forbiddenBand _ (c.1 _) hl) (forbiddenBand _ (c.1 _) hl)

def chosen (P : Pool F pos f n) (Z : Fin N → Box r w) (L l : ℕ) (z : Fin N) (X : Finset V) :=
  univ \ (loss (forbids F Z) P L z ∪ damage (P true) (Z z) l X ∪ damage (P false) (Z z) l X)

theorem chosen_size (late : lateAt P Z L z) {d} (std : (Z z).standard l τ d)
    (big : 4*(8*L+12*l) < n) (h : X.card ≤ L) :
    n < 2*(chosen P Z L l z X).card := by
  unfold lateAt at late
  unfold chosen
  rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
  have u := (card_union_le ..).trans (Nat.add_le_add (card_union_le
    (loss (forbids F Z) P L z) (damage (P true) (Z z) l X)) (losses (P false) std X))
  have := losses (P true) std X
  omega

def indexEnd (P : Pool F pos f n) (s : Bool) (v : Fin n) :=
  term F pos s ((P s).src v)

theorem chosen_live (h : v ∈ chosen P Z L l z X) (c : Separated Z l τ τ) (hl : 0 < l)
    (s : Bool) :
    (∀ x ∈ ((P s).paths.paths v).verts, x.1 ∉ X) ∧
    F.column ((P s).src v) ⊆ grounds F (Z z) X ∧ F.column ((P s).dst v) ⊆ grounds F (Z z) X := by
  apply good_path (c.1 _) hl
  simp only [chosen,mem_sdiff,mem_union,not_or] at h
  cases s
  · exact h.2.2
  exact h.2.1.2

theorem packed (N' : Named f D) (c : Separated Z l τ τ) (hl : 0 < l)
    (width : 2*(L+1) ≤ τ) (s : X.card ≤ L) :
    Packed f (grounds F (Z z) X) (chosen P Z L l z X) (indexEnd P) := by
  intro b i a
  have d := chosen_live a c hl b
  have u : i ∉ loss (forbids F Z) P L z := fun e ↦ (mem_sdiff.mp a).2 (mem_union_left _ (mem_union_left _ e))
  have h := not_early u b
  have wide : Wide F (Z z) X l τ := ⟨hl,c.1 _,by omega⟩
  rcases late h d.1 (bands c) s with e|⟨j,ne,y,x,g,k⟩
  · rw [(P b).start,(P b).finish] at e
    exact ⟨b,fun v u ↦ e.trans (wide.passage N' pos b d.2.2 (chosen_live u c hl b).2.1)⟩
  have t : F.Support (band (Z j) l) ⊆ grounds F (Z z) X :=
    fun _ m hit ↦ hit.elim (y m)
      (fun u ↦ Set.disjoint_left.mp (bands c ne) m (forbiddenBand _ (c.1 _) hl u))
  obtain ⟨r,k'⟩ := wide.continuation N' pos (c.1 j) g t
  rw [(P b).start] at k
  exact ⟨r,fun v u ↦ k.trans (k' _ (chosen_live u c hl r).2.1)⟩

end Anchor
end GroupOptimization.GeneralDeltaIP.AstraWalks.Returns
