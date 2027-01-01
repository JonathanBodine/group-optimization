import GeneralDeltaIP.Paper7.Reach

/-! # Enforcing the box and minimizing real prices

The first application of the midpoint argument shows that every lattice
site of the hull has minimum box distance zero. A second application then
uses actual minimum costs in those boxes.
-/

namespace GroupOptimization.GeneralDeltaIP.Paper.S7

open Matrix Finset Gain Gain.Site
open private positive_part from GeneralDeltaIP.Penalty.Convex

variable {ι : Type} [Fintype ι] {N h r m H : ℕ} {G : Type} [AddCommGroup G]
  {T : Matrix (Fin h) (Fin N) ℤ} {W : Matrix (Fin r) (Fin N) ℤ}
  {γ : Fin N → G} {f : Fin h → ℤ} {t : Fin r → ℤ} {g : G}
  {v : ι → Fin r → ℤ} {x : ι → Fin N → ℤ} {w : ι → ℝ} {z : Fin r → ℤ}

private theorem interpolate_local
    (hH : 4 ≤ H) (hc : 2 * Fintype.card ι ≤ H + 2)
    (hh : Halves T W γ m)
    (hx : ∀ i, Site T W γ m f t g ((H : ℤ) • v i) (x i))
    (A : (Fin N → ℤ) → Prop) (p : (Fin N → ℤ) → ℝ)
    (hA : ∀ i, A (x i))
    (ha : ∀ z, (∃ u, Feasible H v z u) →
      ∃ y, Site T W γ m f t g z y ∧ A y ∧
        ∀ y', Site T W γ m f t g z y' → A y' → p y ≤ p y')
    (hb : ∀ a b c d, A a → A b → c + d = a + b →
      (∀ i, min (a i) (b i) ≤ c i ∧ c i ≤ max (a i) (b i)) →
        A c ∧ A d ∧ p c + p d ≤ p a + p b)
    (hw : Feasible H v z w) :
    ∃ y, Site T W γ m f t g z y ∧ A y ∧ (H : ℝ) * p y ≤ ∑ i, w i * p (x i) := by
  classical
  choose! y hy hAy hymin using ha
  let F := fun a => p (y a)
  have hmid (a b c : Fin r → ℤ) (ha : ∃ u, Feasible H v a u)
      (hb' : ∃ u, Feasible H v b u) (hc' : ∃ u, Feasible H v c u) (he : a + b = (2 : ℤ) • c) :
      2 * F c ≤ F a + F b := by
    obtain ⟨l, u, hl, hu, heq, hin⟩ := (hy a ha).midpoint (hy b hb') hh he
    obtain ⟨hl', hu', hp⟩ := hb _ _ _ _ (hAy _ ha) (hAy _ hb') heq hin
    rw [two_mul]
    exact (add_le_add (hymin _ hc' _ hl hl') (hymin _ hc' _ hu hu')).trans hp
  refine ⟨y z, hy z ⟨w,hw⟩, hAy z ⟨w,hw⟩, (Lattice.bound hw hmid hH hc).trans ?_⟩
  apply sum_le_sum
  intro i _
  have hi : Feasible H v ((H : ℤ) • v i) (fun j => if j = i then H else 0) := by
    refine ⟨fun j => by dsimp; split <;> positivity, by simp, fun j => ?_⟩
    simp [ite_mul]
  exact mul_le_mul_of_nonneg_left (hymin _ ⟨_,hi⟩ _ (hx i) (hA i)) (hw.1 i)

private def dist (l u y : Fin N → ℤ) : ℤ :=
  ∑ i, (max (l i - y i) 0 + max (y i - u i) 0)

private theorem dist_nonneg (l u y : Fin N → ℤ) : 0 ≤ dist l u y :=
  sum_nonneg fun _ _ => add_nonneg (le_max_right ..) (le_max_right ..)

private theorem dist_zero {l u y : Fin N → ℤ} : dist l u y = 0 ↔ y ∈ Set.Icc l u := by
  unfold dist
  rw [sum_eq_zero_iff_of_nonneg (fun _ _ => add_nonneg (le_max_right ..) (le_max_right ..))]
  constructor
  · intro he
    have bounds (i : Fin N) : l i ≤ y i ∧ y i ≤ u i := by
      have hi : max (l i - y i) 0 + max (y i - u i) 0 = 0 := he i (mem_univ _)
      omega
    exact ⟨fun i => (bounds i).1, fun i => (bounds i).2⟩
  · rintro ⟨hl, hu⟩ i _
    have hlo : l i ≤ y i := hl i
    have hup : y i ≤ u i := hu i
    change max (l i - y i) 0 + max (y i - u i) 0 = 0
    omega

private theorem dist_between (l u a b c d : Fin N → ℤ) (he : c + d = a + b)
    (hd : ∀ i, min (a i) (b i) ≤ c i ∧ c i ≤ max (a i) (b i)) :
    dist l u c + dist l u d ≤ dist l u a + dist l u b := by
  unfold dist
  rw [← sum_add_distrib, ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  have hs : c i + d i = a i + b i := congrFun he i
  have := hd i
  rw [add_add_add_comm, add_add_add_comm (max (l i - a i) 0)]
  exact add_le_add (positive_part (by omega) (by omega) (by omega))
    (positive_part (by omega) (by omega) (by omega))

private theorem reach_box
    (hH : 4 ≤ H) (hc : 2 * Fintype.card ι ≤ H + 2)
    (hh : Halves T W γ m)
    (hx : ∀ i, Site T W γ m f t g ((H : ℤ) • v i) (x i))
    {l u : Fin N → ℤ} (hbox : ∀ i, x i ∈ Set.Icc l u)
    (hr : ∀ z, (∃ w, Feasible H v z w) → ∃ y, Site T W γ m f t g z y)
    (hw : Feasible H v z w) :
    ∃ y, Site T W γ m f t g z y ∧ y ∈ Set.Icc l u := by
  obtain ⟨y, hy, _, hle⟩ := interpolate_local hH hc hh hx (fun _ => True)
    (fun y => (dist l u y : ℝ)) (fun _ => trivial) (by
      intro a ha
      obtain ⟨b, hb⟩ := hr a ha
      let P := fun c => ∃ y, Site T W γ m f t g a y ∧ c = dist l u y
      have hbd : ∃ b, ∀ c, P c → b ≤ c := by
        refine ⟨0, ?_⟩
        rintro c ⟨y, _, rfl⟩
        exact dist_nonneg _ _ _
      obtain ⟨c, ⟨y, hy, rfl⟩, hmin⟩ := Int.exists_least_of_bdd hbd ⟨_, b, hb, rfl⟩
      exact ⟨y, hy, trivial, fun b hb _ => Int.cast_le.mpr (hmin _ ⟨b, hb, rfl⟩)⟩)
    (by
      intro a b c d _ _ he hi
      refine ⟨trivial, trivial, ?_⟩
      exact_mod_cast dist_between l u a b c d he hi) hw
  refine ⟨y, hy, dist_zero.mp ?_⟩
  have he (i) := dist_zero.mpr (hbox i)
  simp only [he, Int.cast_zero, mul_zero, sum_const_zero] at hle
  have hp : (0 : ℝ) < H := by exact_mod_cast (by omega : 0 < H)
  exact le_antisymm (Int.cast_nonpos.mp (nonpos_of_mul_nonpos_right hle hp)) (dist_nonneg ..)

theorem price_box
    (hH : 4 ≤ H) (hc : 2 * Fintype.card ι ≤ H + 2)
    (hh : Halves T W γ m)
    (hx : ∀ i, Site T W γ m f t g ((H : ℤ) • v i) (x i))
    {l u : Fin N → ℤ} (hbox : ∀ i, x i ∈ Set.Icc l u)
    (hr : ∀ z, (∃ w, Feasible H v z w) → ∃ y, Site T W γ m f t g z y)
    (hw : Feasible H v z w) (c : Fin N → ℝ) :
    ∃ y, Site T W γ m f t g z y ∧ y ∈ Set.Icc l u ∧
      (H : ℝ) * (c ⬝ᵥ fun j => (y j : ℝ)) ≤ ∑ i, w i * (c ⬝ᵥ fun j => (x i j : ℝ)) := by
  classical
  let p := fun y : Fin N → ℤ => (c ⬝ᵥ fun j => (y j : ℝ))
  refine interpolate_local hH hc hh hx (fun y => y ∈ Set.Icc l u) p hbox ?_ ?_ hw
  · rintro a ⟨b,hb⟩
    obtain ⟨y, hy, hin⟩ := reach_box hH hc hh hx hbox hr hb
    have fin : {y | Site T W γ m f t g a y ∧ y ∈ Set.Icc l u}.Finite :=
      (Set.Finite.pi (fun i => Set.finite_Icc (l i) (u i))).subset
        fun y h i _ => ⟨h.2.1 i, h.2.2 i⟩
    obtain ⟨y', hy', hmin⟩ := fin.toFinset.exists_min_image p
      ⟨y, fin.mem_toFinset.mpr ⟨hy, hin⟩⟩
    obtain ⟨ht, hb'⟩ := fin.mem_toFinset.mp hy'
    exact ⟨y', ht, hb', fun b h h' => hmin _ (fin.mem_toFinset.mpr ⟨h,h'⟩)⟩
  · intro a b y y' ha hb he hi
    have hd := dist_between l u a b y y' he hi
    rw [dist_zero.mpr ha, dist_zero.mpr hb] at hd
    have h1 := dist_nonneg l u y
    have h2 := dist_nonneg l u y'
    refine ⟨dist_zero.mp (by omega), dist_zero.mp (by omega), le_of_eq ?_⟩
    unfold p
    rw [← dotProduct_add, ← dotProduct_add]
    congr 1
    funext j
    simp only [Pi.add_apply]
    exact_mod_cast (show y j + y' j = a j + b j from congrFun he j)

end GroupOptimization.GeneralDeltaIP.Paper.S7
