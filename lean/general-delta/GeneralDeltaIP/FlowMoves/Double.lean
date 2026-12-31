import GeneralDeltaIP.FlowMoves.Iterate
import GeneralDeltaChallenges.Numbering

/-! # Two identical copies coupled by signed links

Each copy sends its prescribed divergence through the same set of links.
The construction has no loops, even for a single vertex.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Cone.Moves

open Finset Matrix
open scoped Classical

open Stable

abbrev Vertex (n : ℕ) := Fin n ⊕ Fin n
abbrev Edge (n m : ℕ) := Fin m ⊕ Fin m ⊕ (Fin n × Fin m)

def vertices (n : ℕ) := (Numbering.fin n).sum (Numbering.fin n)

def edges (n m : ℕ) := (Numbering.fin m).sum
  ((Numbering.fin m).sum ((Numbering.fin n).prod (Numbering.fin m)))

variable {n m : ℕ} (f : Fin m → Dart (Fin n)) (d : Fin n → ℤ)

def embed {V W : Type} (u : V → W) (h : Function.Injective u) (e : Dart V) : Dart W where
  tail := (u e.tail.1,e.tail.2)
  head := (u e.head.1,e.head.2)
  diff := mt (@h _ _) e.diff

theorem embed_val {V W : Type} (u : V → W) (h : Function.Injective u) (e : Dart V) (v : V) :
    (embed u h e).val (u v) = e.val v := by
  simp [Dart.val,atom,embed,h.eq_iff]

def link (i : Fin n) : Dart (Vertex n) where
  tail := (.inl i,decide (d i < 0))
  head := (.inr i,decide (0 ≤ d i))
  diff := by simp

def double : Edge n m → Dart (Vertex n)
  | .inl e => embed Sum.inl Sum.inl_injective (f e)
  | .inr (.inl e) => embed Sum.inr Sum.inr_injective (f e)
  | .inr (.inr a) => link d a.1

def sign (a : ℤ) : ℤ := if a < 0 then 1 else -1

theorem link_left (i j : Fin n) :
    (link d i).val (.inl j) = if j = i then sign (d i) else 0 := by
  simp [link,Dart.val,atom,sgn,sign]

theorem link_right (i j : Fin n) :
    (link d i).val (.inr j) = if j = i then sign (d i) else 0 := by
  by_cases h : d i < 0
  · simp [link,Dart.val,atom,sgn,sign,h,not_le.mpr h,neg_ite]
  simp [link,Dart.val,atom,sgn,sign,h,not_lt.mp h,neg_ite]

def first (z : Edge n m → ℤ) (i : Fin m) := z (.inl i)
def second (z : Edge n m → ℤ) (i : Fin m) := z (.inr (.inl i))
def both (z : Edge n m → ℤ) (i : Fin n × Fin m) := z (.inr (.inr i))

theorem left (z : Edge n m → ℤ) (j : Fin n) :
    flux (double f d) z (.inl j) = flux f (first z) j +
      (∑ k : Fin m, both z (j,k)) * sign (d j) := by
  rw [flux_apply,Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_prod_type,flux_apply]
  have off (e : Dart (Fin n)) :
      (embed (Sum.inr : Fin n → Vertex n) Sum.inr_injective e).val (.inl j) = 0 := by
    simp [embed,Dart.val,atom]
  simp [Values,double,embed_val,off,link_left,mul_ite,first,both,sum_mul]

theorem right (z : Edge n m → ℤ) (j : Fin n) :
    flux (double f d) z (.inr j) = flux f (second z) j +
      (∑ k : Fin m, both z (j,k)) * sign (d j) := by
  rw [flux_apply,Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_prod_type,flux_apply]
  have off (e : Dart (Fin n)) :
      (embed (Sum.inl : Fin n → Vertex n) Sum.inl_injective e).val (.inr j) = 0 := by
    simp [embed,Dart.val,atom]
  simp [Values,double,embed_val,off,link_right,mul_ite,second,both,sum_mul]

end GroupOptimization.GeneralDeltaIP.Flow.Cone.Moves
