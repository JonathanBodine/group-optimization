import GeneralDeltaIP.AstraWalks.EarlyRows
import GeneralDeltaIP.AstraWalks.Fleet

/-! # Averaging over short initial lists of boxes -/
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


def rowsOf (E : Fin n → Finset (Fin N)) (z : Fin N) :=
  univ.filter fun i ↦ z ∈ E i

theorem sparse (E : Fin n → Finset (Fin N)) (h : ∀ i, 4*(E i).card ≤ N) (p : 0 < N) :
    ∃ z, 4*(rowsOf E z).card ≤ n := by
  by_contra! z
  have t : ∑ z, (rowsOf E z).card = ∑ i, (E i).card := by
    unfold rowsOf
    simp only [Finset.card_eq_sum_ones,sum_filter]
    rw [sum_comm]
    exact sum_congr rfl fun i _ ↦ by simp
  have h₁ := sum_lt_sum_of_nonempty (show (univ : Finset (Fin N)).Nonempty from
    ⟨⟨0,p⟩,mem_univ _⟩) (fun i _ ↦ z i)
  have h₂ := sum_le_sum (s := univ) (fun i _ ↦ h i)
  simp only [← mul_sum,t,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at h₁ h₂
  rw [mul_comm N] at h₁
  exact h₁.not_ge h₂

abbrev Pool (F : Mosaic D r w) (pos : 0 < r) (f : I → Dart V) (n : ℕ) :=
  ∀ side, Fleet F pos f side n

def exception (U : Fin N → Set V) (P : Pool F pos f n) (L : ℕ) (i : Fin n) :=
  early U ((P true).paths.paths i) L ∪ early U ((P false).paths.paths i) L

def loss (U : Fin N → Set V) (P : Pool F pos f n) (L : ℕ) :=
  rowsOf (exception U P L)

theorem late_box {U : Fin N → Set V} (d : Pairwise fun a b ↦ Disjoint (U a) (U b))
    (P : Pool F pos f n) (b : 8*(L+1) ≤ N) :
    ∃ z, 4*(loss U P L z).card ≤ n := by
  apply sparse _ _ (by omega)
  intro i
  have h (p : Bool) := early_count d ((P p).paths.paths i) L
  apply le_trans (Nat.mul_le_mul_left _ ((card_union_le ..).trans (Nat.add_le_add (h true) (h false))))
  omega

theorem not_early {z : Fin N} {U : Fin N → Set V} {P : Pool F pos f n}
    {i : Fin n} (v : i ∉ loss U P L z) (a : Bool) :
    z ∉ early U ((P a).paths.paths i) L := by
  intro t
  apply v
  apply mem_filter.mpr
  refine ⟨mem_univ _,?_⟩
  cases a
  · exact mem_union_right _ t
  exact mem_union_left _ t

end Anchor
end GroupOptimization.GeneralDeltaIP.AstraWalks.Returns
