import GeneralDeltaIP.AstraPacking.Tests

/-! # Charging marked restrictions in a strip to separated pairs of useful pins -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraPacking.Word.Strips
open Finset Packing
open scoped Classical

variable {V G R : Type} [AddCommGroup G] [PartialOrder V] [Fintype V] [DecidableEq V]
  [Fintype G] [Fintype R] {f : V → G} {S : Set G} {H : AddSubgroup G}
  {X : R → Finset V} {w u : R → ℝ} {h : V → ℝ} {q L : ℕ}

def mass (w : R → ℝ) (P : R → Prop) : ℝ := ∑ i, if P i then w i else 0

theorem union (nn : ∀ i, 0 ≤ w i) {P Q K : R → Prop}
    (cover : ∀ i, P i → Q i ∨ K i) :
    mass w P ≤ mass w Q + mass w K := by
  unfold mass
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro i _
  have := cover i
  have := nn i
  split_ifs <;> grind

variable {a b r C d : ℝ}

theorem cost (groups : ContainsGroups S H) (card : Fintype.card G ≤ q)
    (ctl : Control X w f H h r C) (up : ∀ i, Up (X i)) (nn : ∀ i, 0 ≤ w i)
    (pos : 0 ≤ C) (le : a ≤ b) (width : b - a ≤ d)
    (lo : Safe h f S H a) (hi : Safe h f S H b) (nonneg : 0 ≤ 4*d + r + C*d) :
    mass w (fun i ↦ value (fun x : band h a b ↦ f x) (trim _ (X i)) ∉ H) ≤
      (q : ℝ)*q*(4*d + r + C*d) := by
  obtain ⟨total,test⟩ := tests ctl.mono le lo hi
  obtain ⟨A,B,nA,nB,essA,essB,hit⟩ := useful_pair groups test total
  let split (i : R) (x y : band h a b) := if x.val ∈ X i ↔ y.val ∈ X i then 0 else w i
  have charge : mass w (fun i ↦ value (fun x : band h a b ↦ f x) (trim _ (X i)) ∉ H) ≤ ∑ i, ∑ x ∈ A, ∑ y ∈ B, split i x y := by
    apply sum_le_sum
    intro i _
    have pos (x y) (_ : y ∈ B) : 0 ≤ split i x y := by unfold split; split <;> simp [nn]
    have head (x) (_ : x ∈ A) : 0 ≤ ∑ y ∈ B, split i x y := sum_nonneg (pos x)
    split
    next mark =>
      obtain ⟨⟨x,hx,inc⟩,⟨y,hy,out⟩⟩ := hit _ (trim_up (up i)) mark
      refine le_trans ?_ (single_le_sum head hx)
      simpa [split,trim_mem.mp inc,mt trim_mem.mpr out] using single_le_sum (pos x) hy
    next => exact sum_nonneg head
  apply charge.trans
  calc
    _ = ∑ x ∈ A, ∑ y ∈ B, cutDistance X w x.val y.val := by
      rw [sum_comm]
      exact sum_congr rfl (fun _ _ ↦ sum_comm)
    _ ≤ ∑ _x ∈ A, ∑ _y ∈ B, (4*d+r+C*d) := by
      refine sum_le_sum (fun x hx ↦ sum_le_sum (fun y hy ↦ ?_))
      obtain ⟨z,hz,zx⟩ := essA _ hx
      obtain ⟨t,ht,yt⟩ := essB _ hy
      exact distance ctl nn pos width x.property y.property z.property t.property zx yt hz ht
    _ = (A.card : ℝ)*B.card*(4*d+r+C*d) := by simp only [sum_const,nsmul_eq_mul,mul_assoc]
    _ ≤ _ := by
      have a := nA.trans card
      have b := nB.trans card
      gcongr

end GroupOptimization.GeneralDeltaIP.AstraPacking.Word.Strips
