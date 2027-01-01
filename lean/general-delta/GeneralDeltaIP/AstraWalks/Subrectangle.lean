import GeneralDeltaIP.AstraWalks.Slim

/-! # Cutting down to a rectangle of prescribed dimensions -/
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

variable {R W : ℕ} {u v : Cell R W}

variable {Y : Mosaic D R W} {lo left : ℕ}

def shiftsBy (k : ℕ) (h : k + r ≤ R) : Fin r ↪o Fin R :=
  ⟨⟨fun s ↦ ⟨k+s.val,by omega⟩,by intro a b eq; simpa [Fin.ext_iff] using eq⟩,
    by intro a b; change k + a.val ≤ k + b.val ↔ a.val ≤ b.val; omega⟩

structure Rectangle (Y : Mosaic D R W) (F : Mosaic D r w)
    (lo left n : ℕ) (e : Fin w ↪o Fin W) : Prop where
  height : lo+r ≤ R
  bound : ∀ k, left ≤ (e k).val ∧ (e k).val < left+n
  recv : ∀ a, F.recv a = Y.recv (⟨lo+a.1.val,by omega⟩,e a.2)
  send : ∀ a, F.send a = Y.send (⟨lo+a.1.val,by omega⟩,e a.2)
  arc : ∀ {x y}, F.Arc x y → Y.Arc x y
  tiles : ∀ {a d x}, F.On a d x → ∃ u v, Y.On u v x ∧ u.1.val = lo+a.1.val ∧
    v.1.val = lo+d.1.val ∧ left ≤ u.2.val ∧ u.2.val < left+n ∧ left ≤ v.2.val ∧ v.2.val < left+n

namespace Narrow

theorem retained (N : Narrow r w R W) (p : N.Retains a d u v)
    (z : ∀ k, left ≤ (N.col k).val ∧ (N.col k).val < left+n) :
    u.1 = N.row a.1 ∧ v.1 = N.row d.1 ∧
    left ≤ u.2.val ∧ u.2.val < left+n ∧ left ≤ v.2.val ∧ v.2.val < left+n := by
  rcases p with ⟨_,rfl,rfl⟩|⟨_,rfl,rfl⟩|⟨t,p,q,_⟩
  · exact ⟨rfl,rfl,(z _).1,(z _).2,z _⟩
  · exact ⟨rfl,rfl,(z _).1,(z _).2,z _⟩
  refine ⟨p.1,q.1.trans (congrArg N.row t.1),?_⟩
  have h := p.2
  have k := q.2
  have x := z a.2
  have y := z d.2
  split at h <;> rename_i u <;> simp only [u,↓reduceIte] at k <;> omega

end Narrow

theorem rectangle [AddCommGroup G] [Fintype G] (Y : Mosaic D R W) (L : Named f D) (γ : I → G)
    (hi : lo+r ≤ R) (even : lo%2 = 0) (hj : left+n ≤ W)
    (hn : w * Fintype.card G ^ (2*r) ≤ n) :
    ∃ (F : Mosaic D r w) (φ : State V → G) (e : Fin w ↪o Fin W),
      Rectangle Y F lo left n e ∧ Potential φ ∧ F.Blank (L.cost (shift f γ φ)) := by
  let N : Narrow r n R W :=
    ⟨shiftsBy lo hi,shiftsBy left hj,fun a d t ↦ by change lo+a.val+1=lo+d.val; omega,
      fun s ↦ by change (lo+s.val)%2=s.val%2; omega⟩
  have z (k : Fin n) : left ≤ (N.col k).val ∧ (N.col k).val < left+n := by
    change left ≤ left+k.val ∧ left+k.val < left+n
    omega
  obtain ⟨Y',p⟩ := N.select Y
  have g : 0 < Fintype.card G := Fintype.card_pos
  obtain ⟨e,F,φ,q,k,b⟩ := Narrow.slim (Y := Y') (w := w) L γ
    ((Nat.mul_le_mul_left w (Nat.pow_le_pow_right g (by omega))).trans hn)
  refine ⟨F,φ,e.trans N.col,⟨hi,fun a ↦ z (e a),fun a ↦ (q.recv a).trans (p.recv _),
    fun a ↦ (q.send a).trans (p.send _),fun t ↦ p.arc (q.arc t),?_⟩,k,b⟩
  intro a d x m
  obtain ⟨a',d',s',m'⟩ := q.tiles m
  obtain ⟨u,v,s,m⟩ := p.tiles m'
  obtain ⟨eq,eq',c⟩ := N.retained s z
  obtain ⟨eq₁,eq₂,_⟩ := (Narrow.trim e).retained s' (left := 0) (n := n) (by simp)
  change a'.1 = a.1 at eq₁
  change d'.1 = d.1 at eq₂
  rw [eq₁] at eq
  rw [eq₂] at eq'
  exact ⟨u,v,m,congrArg Fin.val eq,congrArg Fin.val eq',c⟩

end GroupOptimization.GeneralDeltaIP.AstraWalks.Returns
