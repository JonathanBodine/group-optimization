import GeneralDeltaIP.AstraPacking.Straight
import GeneralDeltaIP.AstraPacking.Cycle

/-! # Charging the packing to the two corrected price functions -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraPacking.Word
open Matrix Finset Gain
open scoped Classical

variable {N h n e b l : ℕ} {G : Type} [AddCommGroup G]
  {T : Matrix (Fin h) (Fin N) ℤ}
open Packing
variable {A : Arm G} {m q J : ℕ} {t s : Transfer} {z : G}
variable [Fintype G] {D : Axes} {x y : Transfer} {a b : G} {K B : ℕ}
variable {S : Set G} {H : AddSubgroup G} {B' : Arm G}
  {I : Type} [Fintype I] {w : I → ℝ} {τ : I → Transfer} {k : ℕ}

theorem unmarked_price {c d : Transfer →+ G} (groups : ContainsGroups S H)
    (join : joins A B' S)
    (hc : line D A c 0 (off (Fintype.card G)))
    (hd : line D B' d 0 (off (Fintype.card G)))
    (tiny : Tiny t) (ok : valid D.I t) : c t + d t ∈ H := by
  apply unmarked groups
  intro i hi
  have v : valid D.I (i • t) := by simpa using valid_multiple ok (i : ℤ)
  have box := multiple_box tiny i
    (hi.trans (show Fintype.card G ≤ sq (Fintype.card G) from
      Nat.le_mul_of_pos_right _ Fintype.card_pos))
  simpa only [map_nsmul,zero_add,smul_add] using join _ _ _ (hc.2.2 _ v box) (hd.2.2 _ v box)

structure Sample (A : Arm G) (w : I → ℝ) (τ : I → Transfer)
    (x : I → Fin A.n → ℤ) : Prop where
  ok : ∀ i, A.Lift (x i)
  read : ∀ i, x i ∘ A.σ = τ i
  load : ∀ j ∈ A.F, ∑ i, w i * (x i j : ℝ) ≤ 1

theorem sample_bound (groups : ContainsGroups S H) (ih : Below S H k)
    {x : I → Fin A.n → ℤ} (sx : Sample A w τ x) (nn : ∀ i, 0 ≤ w i)
    {c : Transfer →+ G} (small : localLabels A D c ⊂ S)
    (Z : Finset I) (ok : ∀ i ∈ Z, valid D.I (τ i) ∧ A.label (x i) + c (τ i) ∉ H) :
    ∑ i ∈ Z, w i ≤ (k : ℝ) := by
  rw [← sum_attach Z w]
  refine projected groups ih A.tu A.F (cut A D.I) (corrected A c) small
    (fun i : Z ↦ x i) (fun i ↦ w i) ?_ ?_ (fun i ↦ nn i) ?_
  · intro i
    exact restricted.mpr ⟨sx.ok i, by rw [sx.read]; exact (ok i i.property).1⟩
  · intro i
    change A.label (x i) + c (x i ∘ A.σ) ∉ H
    rw [sx.read]
    exact (ok i i.property).2
  · intro j hj
    change ∑ i ∈ Z.attach, w i * (x i j : ℝ) ≤ 1
    rw [sum_attach Z (fun i ↦ w i * (x i j : ℝ))]
    refine (sum_le_sum_of_subset_of_nonneg (subset_univ Z) ?_).trans (sx.load j hj)
    intro i _ _
    have nz : 0 ≤ (x i j : ℝ) := by rcases (sx.ok i).bits j hj with h|h <;> simp [h]
    exact mul_nonneg (nn i) nz

theorem bent_bound (groups : ContainsGroups S H) (ih : Below S H k) (rigid : Rigid S)
    (join : joins A B' S) (s1 : D.stock A (stock (Fintype.card G)))
    (s2 : D.stock B' (stock (Fintype.card G))) (b1 : Bent D A) (b2 : Bent D B')
    {x : I → Fin A.n → ℤ} {y : I → Fin B'.n → ℤ}
    (sx : Sample A w τ x) (sy : Sample B' w τ y)
    (mark : ∀ i, A.label (x i) + B'.label (y i) ∉ H)
    (nn : ∀ i, 0 ≤ w i) (tiny : ∀ i, Tiny (τ i)) :
    ∑ i ∈ univ.filter (fun i ↦ valid D.I (τ i)), w i ≤ (k : ℝ) + k := by
  obtain ⟨d,hd,left⟩ := strict join rigid s1 b2
  have rev : joins B' A S := fun t a b ha hb ↦ by rw [add_comm]; exact join t b a hb ha
  obtain ⟨c,hc,right⟩ := strict rev rigid s2 b1
  let F := univ.filter (fun i ↦ valid D.I (τ i))
  let P i := A.label (x i) + d (τ i) ∉ H
  rw [← sum_filter_add_sum_filter_not F P]
  refine add_le_add (sample_bound groups ih sx nn left _ ?_)
    (sample_bound groups ih sy nn right _ ?_)
  · intro i hi
    obtain ⟨mem,h⟩ := mem_filter.mp hi
    exact ⟨(mem_filter.mp mem).2,h⟩
  · intro i hi
    obtain ⟨mem,h⟩ := mem_filter.mp hi
    have v := (mem_filter.mp mem).2
    refine ⟨v, fun bad ↦ mark i ?_⟩
    have eq := unmarked_price groups join hc hd (tiny i) v
    have a : A.label (x i) + d (τ i) ∈ H := not_not.mp h
    have e : A.label (x i) + B'.label (y i) =
        (A.label (x i) + d (τ i)) + (B'.label (y i) + c (τ i)) - (c (τ i) + d (τ i)) := by abel
    rw [e]
    exact H.sub_mem (H.add_mem a bad) eq

end GroupOptimization.GeneralDeltaIP.AstraPacking.Word
