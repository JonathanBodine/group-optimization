import GeneralDeltaIP.Paper6.ShoreBudget

/-! # Each residual call controls the gap by the support of a comparator -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Shore

open Finset Matrix GeneralDeltaIP.Flow Flow.Cone Flow.Cone.Tariff FiniteLP
open GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

open Moves Stable.Box
open private halve from GeneralDeltaIP.FlowMoves.Iterate

variable {n m : ℕ} {f : Fin m → Dart (Fin n)} {c x y z : Fin m → ℤ}

def Next (f : Fin m → Dart (Fin n)) (c x y : Fin m → ℤ) :=
  ∃ Z, (model (turn f x) (tilt m (cost c x)) true).Cert Z ∧
    y = toggle x (extract (usage Z.y) (rate Z.x))

theorem Next.progress (h : Next f c x y) (hx : good f x) : Progress f c x y := by
  obtain ⟨Z,H,rfl⟩ := h
  exact Moves.progress _ _ _ _ hx (improving (optimalDensity _ _ _ H))

theorem ratio {p a : ℤ} (w : Fin m → ℤ)
    (h : Density f (tilt m w) z p a) (hy : good f y)
    {L : ℤ} (hL : gain y ≤ L) : L * (w ⬝ᵥ extract z a) ≤ w ⬝ᵥ y := by
  have nonpos := (improving h).2.2.1
  have lp := (mass_bound hy.1).1.trans hL
  rcases le_total 0 (w ⬝ᵥ y) with lo|lo
  · exact (mul_nonpos_of_nonneg_of_nonpos lp nonpos).trans lo
  rcases h.sign.eq_or_lt with ha|ha
  · have le := (improving h).2.2.2 _ hy.1 hy.2
    have eq : extract z a = 0 := by funext; simp [extract,ha]
    simpa [eq] using le
  obtain ⟨b,_,pos,eq⟩ := Tariff.choose h ha
  calc
    _ ≤ gain y * (w ⬝ᵥ extract z a) := mul_le_mul_of_nonpos_right hL nonpos
    _ ≤ gain (extract z a) * (w ⬝ᵥ y) := average h b eq hy.1 hy.2
    _ ≤ _ := by simpa using mul_le_mul_of_nonpos_right (show 1 ≤ gain (extract z a) by omega) lo

theorem gap (h : Next f c x z) (hx : good f x) (hy : good f y)
    {L : ℤ} (hL : gain (toggle x y) ≤ L) :
    c ⬝ᵥ x - c ⬝ᵥ y ≤ L * (c ⬝ᵥ x - c ⬝ᵥ z) := by
  obtain ⟨Z,H,rfl⟩ := h
  have hf := flux_add f x (toggle x y) hx.1
  rw [toggle_twice,hx.2,hy.2,zero_add] at hf
  have hm := ratio (Moves.price c x) (optimalDensity _ _ _ H)
    ⟨toggle_bits x y hy.1,hf.symm⟩ hL
  have he := cost_add c x (toggle x y) hx.1
  rw [toggle_twice] at he
  rw [cost_add _ _ _ hx.1,he]
  linarith

namespace Job

variable {J : Job} {next : (Fin J.reduce.N → ℤ) → Fin J.reduce.N → ℤ}

def Steps (J : Job) (next : (Fin J.reduce.N → ℤ) → Fin J.reduce.N → ℤ) :=
  ∀ x, Next J.reduce.f J.reduce.c x (next x)

theorem Steps.good (h : Steps J next) (t : ℕ) : Moves.good J.reduce.f (path next t) :=
  path_good J.reduce.f J.reduce.c next (fun x hx ↦ (h x).progress hx) t

theorem Steps.best (h : Steps J next) (y) (hy : Moves.good J.reduce.f y) :
    J.reduce.c ⬝ᵥ path next (rounds J.m) ≤ J.reduce.c ⬝ᵥ y := by
  let c := J.reduce.c
  let g (t : ℕ) := c ⬝ᵥ path next t - c ⬝ᵥ y
  have mono : Antitone g := antitone_nat_of_succ_le fun t ↦
    sub_le_sub ((h _).progress (h.good t)).decrease le_rfl
  have dec (j : ℕ) : g j ≤ ((8*J.m : ℕ) : ℤ) * (g j - g (j+1)) := by
    unfold g
    rw [sub_sub_sub_cancel_right]
    apply gap (h _) (h.good j) hy
    push_cast
    exact changeBound (f := J.f) (d := J.d) (h.good j) hy
  have growth (l : ℕ) (pos : 0 < g ((8*J.m+1)*l)) :
      (2 : ℤ)^l * g ((8*J.m+1)*l) < (2:ℤ)^blocks J.m := by
    induction l with
    | zero =>
      simp only [pow_zero,one_mul,Nat.mul_zero,g,path,dotProduct_zero,zero_sub]
      exact (neg_le_abs _).trans_lt (diameter J hy)
    | succ l ih =>
      rw [Nat.mul_succ] at pos ⊢
      have d := halve mono dec _ pos
      rw [pow_succ,mul_assoc]
      exact (mul_le_mul_of_nonneg_left d (by positivity)).trans_lt (ih (by omega))
  by_contra! bad
  have pos : 0 < g ((8*J.m+1)*blocks J.m) := sub_pos.mpr bad
  exact (growth _ pos).not_ge (le_mul_of_one_le_right (by positivity) pos)

def result (J : Job) (next : (Fin J.reduce.N → ℤ) → Fin J.reduce.N → ℤ) :=
  first (unpack (n := J.n) (m := J.m) (path next (rounds J.m)))

theorem Steps.project (h : Steps J next) :
    Optimal J.f J.d J.c (J.result next) (flux J.f (J.result next) = J.d) := by
  obtain ⟨feas,cmp⟩ := recover J.f J.d (Pricing.weights J.c) _ (h.good (rounds J.m)) h.best
  refine ⟨feas,fun y hy hd ↦ ?_⟩
  have p := cmp y hy hd
  exact ⟨p.1,(Moves.compare J.c _ _ (feas p.1).1 hy).mp p.2⟩

theorem Steps.trace (h : Steps J next) : J.Trace (J.result next) := by
  refine ⟨J.reduce,rounds J.m,path next,lpCount J.m,rfl,rfl,fun j _ ↦ ?_⟩
  obtain ⟨Z,cert,eq⟩ := h (path next j)
  refine ⟨ternary _ _ _,Z,cert,?_⟩
  rw [path,eq]
  exact fun i ↦ rfl

end Job

end GroupOptimization.GeneralDeltaIP.Paper.S6.Shore
