import GeneralDeltaChallenges.Splitting
import GeneralDeltaIP.Binary.Projection

/-! # Internal direct sums by clearing disjoint coordinates

The clearing argument works over either coefficient ring. Only the
surviving section needs to contain every supported word of the ambient
space. A private summand can be smaller than the corresponding section.
-/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Splitting

open Binary Saturation

variable {ι κ R : Type} {S : Set ι}

@[simp] theorem pad_val [Zero R] (x : S → R) (e : S) : pad S x e = x e :=
  dite_eq_left e.property

theorem pad_off [Zero R] (x : S → R) {e : ι} (h : e ∉ S) : pad S x e = 0 :=
  dite_eq_right h

theorem pad_restrict [Zero R] (x : ι → R) (h : ∀ e ∉ S, x e = 0) :
    pad S (fun e => x e) = x := by
  funext e
  by_cases he : e ∈ S
  · exact pad_val (fun e : S => x e) ⟨e, he⟩
  · exact (pad_off _ he).trans (h e he).symm

theorem pad_mem_iff {K : Type} [Field K] {U : Submodule K (ι → K)} (x : S → K) :
    pad S x ∈ U ↔ x ∈ sectionSpace U S := by
  rw [mem_sectionSpace]
  constructor
  · intro h
    exact ⟨_, h, funext fun i => pad_off x i.property, funext (pad_val x)⟩
  · rintro ⟨y, hy, hz, rfl⟩
    exact (pad_restrict y (S := S) (fun i hi => congrFun hz ⟨i, hi⟩)).symm ▸ hy

theorem pad_integral_iff {L : Submodule ℚ (ι → ℚ)} (x : S → ℤ) :
    pad S x ∈ integralPoints L ↔ x ∈ integralPoints (sectionSpace L S) := by
  have he : (fun e => ((pad S x e : ℤ) : ℚ)) = pad S (fun e => (x e : ℚ)) := by
    funext e
    by_cases h : e ∈ S
    · change ((pad S x (⟨e, h⟩ : S) : ℤ) : ℚ) = pad S (fun f => (x f : ℚ)) (⟨e, h⟩ : S)
      rw [pad_val, pad_val]
    · rw [pad_off _ h, pad_off _ h, Int.cast_zero]
  change (fun e => ((pad S x e : ℤ) : ℚ)) ∈ L ↔ _
  rw [he, pad_mem_iff]
  rfl

variable [Fintype κ] [CommRing R] {X : κ → Set ι} {r : κ → ℕ}
  {J : ∀ i, Fin (r i) → X i} {P : ∀ i, Submodule R (X i → R)}
  {U : Submodule R (ι → R)}

theorem sum_on_shore (hd : Pairwise (fun i j => Disjoint (X i) (X j)))
    (p : ∀ i, P i) (i : κ) (e : X i) :
    (∑ j, pad (X j) (p j).val) e = (p i).val e := by
  rw [Finset.sum_apply, Finset.sum_eq_single_of_mem i (Finset.mem_univ i), pad_val]
  intro j _ hji
  exact pad_off _ fun he => Set.disjoint_left.mp (hd hji) he e.property

theorem exists_matching_sum (hd : Pairwise (fun i j => Disjoint (X i) (X j)))
    (hs : ∀ i, Function.Surjective (fun x : P i => fun j => x.val (J i j)))
    (x : ι → R) :
    ∃ p : ∀ i, P i, ∀ e ∉ survivors X J, (∑ i, pad (X i) (p i).val) e = x e := by
  choose p hp using fun i => hs i (fun j => x (J i j))
  refine ⟨p, ?_⟩
  intro e he
  by_contra hn
  apply he
  intro i j heq
  subst e
  exact hn ((sum_on_shore hd p i (J i j)).trans (congrFun (hp i) j))

theorem splits_of_bijective (hd : Pairwise (fun i j => Disjoint (X i) (X j)))
    (hb : ∀ i, Function.Bijective (fun x : P i => fun j => x.val (J i j)))
    (hp : ∀ i (p : P i), pad (X i) p.val ∈ U)
    {C : Submodule R (↥(survivors X J) → R)}
    (hc : ∀ y, pad (survivors X J) y ∈ U ↔ y ∈ C) :
    Splits U X (survivors X J) P C := by
  let Y := survivors X J
  have eval (p : (∀ i, P i) × C) (i : κ) (j : Fin (r i)) :
      assemble X Y P C p (J i j) = (p.1 i).val (J i j) := by
    have hj : (J i j).val ∉ Y := fun h => h i j rfl
    rw [assemble, Pi.add_apply, sum_on_shore hd, pad_off _ hj, add_zero]
  have mem (p : ∀ i, P i) : (∑ i, pad (X i) (p i).val) ∈ U :=
    U.sum_mem fun i _ => hp i (p i)
  constructor
  · rintro ⟨p, c⟩ ⟨q, d⟩ he
    have heq : p = q := by
      funext i
      apply (hb i).1
      funext j
      exact (eval (p, c) i j).symm.trans
        ((congrFun he (J i j)).trans (eval (q, d) i j))
    subst q
    have hpad : pad Y c.val = pad Y d.val := add_left_cancel he
    exact Prod.ext rfl (Subtype.ext (funext fun e =>
      (pad_val c.val e).symm.trans ((congrFun hpad e).trans (pad_val d.val e))))
  · apply Set.ext
    intro x
    constructor
    · rintro ⟨p, rfl⟩
      exact U.add_mem (mem p.1) ((hc _).mpr p.2.property)
    · intro hx
      obtain ⟨p, he⟩ := exists_matching_sum hd (fun i => (hb i).2) x
      let w := ∑ i, pad (X i) (p i).val
      have hy : pad Y (fun e => (x - w) e) = x - w := by
        apply pad_restrict
        intro e h
        exact sub_eq_zero.mpr (he e h).symm
      have hc' : (fun e : Y => (x - w) e) ∈ C := by
        rw [← hc, hy]
        exact U.sub_mem hx (mem p)
      refine ⟨(p, ⟨_, hc'⟩), ?_⟩
      change w + pad Y (fun e => (x - w) e) = x
      rw [hy, add_sub_cancel]

end GroupOptimization.GeneralDeltaIP.Splitting
