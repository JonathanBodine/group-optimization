import TrimodularIP.Obstruction.Five
import TrimodularIP.Sites.Omitted

/-! # Midpoint in the projected slab for every isolated triple (Lemma 6.11) -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Obstruction

open Circuits Representatives Sites Sites.Projection Linkage Matrix Finset Function
open scoped Classical

variable {ι κ τ : Type} [Fintype ι] {n : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ r e u : Fin n → ℤ} {I J S T U : Finset ι}
  {x y z d : Fin n → ℝ} {i j a b : ι} {k : κ} {P Q : Form n}
  {h : LocalData D F γ I}

variable [Fintype κ] {q : Index ι κ → ℤ} {p l : ι} {w : ι → ℝ}

structure Isolated (h : LocalData D F γ I) (S : Finset ι) : Prop where
  subset : S ⊆ I
  hit : ∀ i ∈ S, Hit h {i}
  unlinked : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ¬ Hit h {i,j}
  missing : ∀ i ∈ S, ∀ j ∈ S, ∀ l ∈ S, i ≠ j → i ≠ l → j ≠ l → ¬ Covered h {i,j,l}

def mid (p i j : ι) : ι → ℝ := spread i j {p} (1/2) (1/2)

theorem mid_dot (w : ι → ℝ) (p i j : ι) :
    w ⬝ᵥ mid p i j = (1/2)*w i + (1/2)*w j + w p := by
  rw [mid,spread_dot,sum_singleton]

omit [Fintype ι] in
theorem mid_value (p i j a : ι) : mid p i j a =
    (if a = i then 1/2 else 0) + (if a = j then 1/2 else 0) + (if a = p then 1 else 0) := by
  simp [mid,spread,bit,Pi.single_apply,mul_ite]

namespace Isolated
variable (H : Isolated h S)
include H

theorem restrict (ht : T ⊆ S) : Isolated h T :=
  ⟨ht.trans H.subset,fun i hi ↦ H.hit i (ht hi),
    fun i hi j hj ↦ H.unlinked i (ht hi) j (ht hj),
    fun i hi j hj l hl ↦ H.missing i (ht hi) j (ht hj) l (ht hl)⟩

theorem anchor (hi : i ∈ S) (hj : j ∈ S) (hij : i ≠ j) : Anchors h i j :=
  ⟨H.subset hi,H.subset hj,H.unlinked i hi j hj hij,fun _ ↦ H.hit i hi⟩

theorem failure (hex : Excludes D F γ) (hi : i ∈ S) (hj : j ∈ S) (hl : l ∈ S)
    (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) : Failure h i j {l} := by
  refine ⟨⟨singleton_subset_iff.mpr (H.subset hl),by simp [hil],by simp [hjl]⟩,
    H.missing i hi j hj l hl hij hil hjl,fun R hr ↦ ?_⟩
  have hc := card_lt_card hr
  rw [card_singleton] at hc
  simpa [anchors,card_eq_zero.mp (show R.card = 0 by omega)] using (H.anchor hi hj hij).cover hex

theorem omitted (hex : Excludes D F γ) (hi : i ∈ S) (hj : j ∈ S) (hl : l ∈ S)
    (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l)
    (hq : Cancellation D F I q) (hb : beta q = 1)
    (ha : normal h q i = 1) (ha' : normal h q j = 1) : normal h q l = -1 := by
  refine (H.failure hex hi hj hl hij hil hjl).omitted (H.anchor hi hj hij) hex
    (mem_singleton_self l) hq hb ?_
  simp [anchors,ha,ha']


omit H in
theorem other_bound (h : LocalData D F γ I) (hq : Cancellation D F I q)
    (hb : beta q ≠ 1/3) (hb' : beta q ≠ 1) (hi : i ∈ I) : normal h q i ≤ beta q / 2 := by
  obtain ⟨a,b,ha,hb'',hd,h₁,h₂,h₃,h₄⟩ := thirds h hq ⟨i,hi⟩
  have h₅ : b ≠ 1 := by intro e; rw [e,Int.cast_one] at hb'';apply hb;linarith
  have h₆ : b ≠ 3 := by intro e; rw [e] at hb'';norm_num at hb'';apply hb';linarith
  have h₇ : 2 * (a:ℝ) ≤ b := by exact_mod_cast (show 2*a ≤ b by omega)
  rw [normal_in h q hi]
  linarith

theorem midpoint (hex : Excludes D F γ) (hp : p ∈ S) (hi : i ∈ S) (hj : j ∈ S)
    (hpi : p ≠ i) (hpj : p ≠ j) (hij : i ≠ j) : Feasible D F I (mid p i j) := by
  rw [feasible_iff h]
  intro q hq
  rw [mid_dot]
  by_cases hb : beta q = 1/3
  · have h₁ := (H.anchor hp hi hpi).hit_miss hq hb
    have h₂ := (H.anchor hp hj hpj).hit_miss hq hb
    have h₃ := (H.anchor hi hj hij).hit_miss hq hb
    rcases normal_hit h hq hb (H.subset hp) with a|a
    · linarith [h₁ a,h₂ a]
    rcases normal_hit h hq hb (H.subset hi) with b|b
    · linarith [h₃ b]
    rcases normal_hit h hq hb (H.subset hj) with c|c <;> linarith
  by_cases hc : beta q = 1
  · rcases normal_cover h hq hc (H.subset hp) with a|a|a
    all_goals try linarith [(abs_le.mp (normal_bound h hq i)).2,(abs_le.mp (normal_bound h hq j)).2]
    have h₁ := H.omitted hex hp hi hj hpi hpj hij hq hc a
    have h₂ := H.omitted hex hp hj hi hpj hpi hij.symm hq hc a
    rcases normal_cover h hq hc (H.subset hi) with b|b|b <;>
      rcases normal_cover h hq hc (H.subset hj) with c|c|c <;>
      first | linarith | linarith [h₁ b] | linarith [h₂ c]
  linarith [other_bound h hq hb hc (H.subset hi),other_bound h hq hb hc (H.subset hj),
    other_bound h hq hb hc (H.subset hp)]

end Isolated
end GroupOptimization.TrimodularIP.Obstruction
