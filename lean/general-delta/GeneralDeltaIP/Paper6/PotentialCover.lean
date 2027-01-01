import GeneralDeltaIP.BoxBranch.Search
import GeneralDeltaIP.PairPins.Results
import GeneralDeltaIP.PolynomialHits.Results
import GeneralDeltaIP.CubeDegree.Results

/-! # Small outward-bound guesses for every low-degree cube label -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Potential

open Finset Matrix Stable Stable.Box
open Stable.Clause (Literal)
open GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

variable {n g d t : ℕ} {H : Type} [AddCommGroup H] [Fintype H]

def patch (x y : Fin n → ℤ) (S : Finset (Fin n)) (i : Fin n) :=
  if i ∈ S then y i else x i

def Local (d : ℕ) (f : (Fin n → ℤ) → H) :=
  ∀ x y, PolyHit.Degree d (fun S ↦ f (patch x y S))

def merit (a : Fin n → ℤ) (P N : Finset (Fin n)) :=
  (∑ i ∈ P, a i) - (∑ i ∈ N, a i)

theorem validMerit (R : Motion.Rules (Fin n)) (a : Fin n → ℤ) :
    Motion.PairReward (Motion.pair R) (merit a) := by
  constructor
  · simp [Motion.pair,Motion.forward,Motion.backward]
  · intro P N Q M h k
    convert h.union k using 3
  · intro P N Q M h k
    refine ⟨?_,?_,fun i j e hi ↦
      mem_inter.mpr ((mem_inter.mp hi).imp (h.2.2 i j e) (k.2.2 i j e))⟩
    · convert h.1.inter k.1 using 3
    · convert h.2.1.inter k.2.1 using 3
  · intro P N h
    convert h.reduce using 3
  · simp [merit]
  · intro P N Q M _ _
    have z (U W : Finset (Fin n)) :
        (∑ i ∈ U ∪ W, a i) + (∑ i ∈ U ∩ W, a i) =
          (∑ i ∈ U, a i) + ∑ i ∈ W, a i := sum_union_inter
    unfold merit
    linarith [z P Q,z N M]
  intro P N _
  have split (U W : Finset (Fin n)) :
      (∑ i ∈ U \ W, a i) + (∑ i ∈ U ∩ W, a i) = ∑ i ∈ U, a i := by
    have sep : Disjoint (U \ W) (U ∩ W) := disjoint_left.mpr fun _ hu hw ↦
      (mem_sdiff.mp hu).2 (mem_inter.mp hw).2
    rw [← sum_union sep,show U \ W ∪ U ∩ W = U by simp]
  have r := split N P
  rw [inter_comm N P] at r
  unfold merit
  linarith [split P N]

theorem pinsCount {V : Type} (s : Step V) (T : Finset V) : (s.pins T).card ≤ T.card :=
  card_image_le

theorem cover {C : Stable.Box.System (Fin n)} {w x : Fin n → ℤ}
    {f : (Fin n → ℤ) → H} (hit : PolyHit.HitAt H d t)
    (loc : Local d f) (sep : separates C.k w)
    (hx : holds C x) (optimal : ∀ y, holds C y → f y = f x → w ⬝ᵥ y ≤ w ⬝ᵥ x)
    (attained : ∃ z, best C (allLimits x) w z) :
    ∃ P : Finset (Literal (Fin n)), P.card ≤ t ∧
      ∀ u, best C (limits C x P) w (grid u) → ∀ i, |u i - 2 * x i| ≤ 1 := by
  obtain ⟨z,opt⟩ := attained
  obtain ⟨u,_,rfl⟩ := halfGrid _ _ _ _ sep opt
  obtain ⟨s,close⟩ := find_step opt.1
  let R := s.rules C (grid u)
  let a := s.orient w
  let l := fun S ↦ f (x + s.offset S)
  have degree : PolyHit.Degree d l := by
    have eq : l = fun S ↦ f (patch x (x+s.offset univ) S) := by
      funext S
      apply congrArg f
      ext i
      by_cases h : i ∈ S <;> simp [patch,Step.offset,h]
    rw [eq]
    exact loc _ _
  have zero (P N) (h : Motion.pair R P N) (dis : Disjoint P N)
      (sum : l P = l ∅) : merit a P N ≤ 0 := by
    have neg : 0 ≤ ∑ i ∈ N, s.orient w i := by
      have le := nonpositive _ _ _ _ _ opt (backStep _ _ _ _ hx close opt.1 N h.2.1)
      rw [s.back_profit,neg_nonpos] at le
      exact_mod_cast le
    have safe : Motion.safe R P := ⟨h.1,fun i j e hi hj ↦
      disjoint_left.mp dis hj (h.2.2 i j e hi)⟩
    have label : f (x + s.offset P) = f x := by
      have emp : s.offset ∅ = 0 := by ext; simp [Step.offset]
      simpa only [l,emp,add_zero] using sum
    have le := optimal _ (safeStep _ _ _ _ hx close opt.1 P safe) label
    rw [dotProduct_add,s.profit_move] at le
    unfold merit a
    omega
  obtain ⟨T,card,h⟩ := Motion.pairPins hit (validMerit R a) degree zero
  let U := T ∩ s.D
  have cert : best C (limits C x (s.pins U)) w (grid u) := by
    refine sufficient _ _ _ _ (relax opt.1 _) ?_
    intro v hv
    obtain ⟨fix,mov,bd⟩ := splitStep _ _ _ _ hx close opt.1 U inter_subset_right v hv
    rw [s.split_profit]
    refine add_nonpos (nonpositive _ _ _ _ _ opt fix) (Motion.thresholds R a U ?_ _ mov bd)
    intro P N p dis
    exact sub_nonpos.mp (h P N p (disjoint_left.mpr fun _ hi hj ↦
      disjoint_left.mp dis hi (mem_inter.mpr ⟨hj,p.1.1 hi⟩)))
  exact ⟨s.pins U,(pinsCount s U).trans ((card_le_card inter_subset_left).trans card),
    fun y hy i ↦ near_grid (C := C) (x := x) (t := y)
      ((Box.unique _ _ _ _ _ sep cert hy) ▸ opt.1) i⟩

end GroupOptimization.GeneralDeltaIP.Paper.S6.Potential
