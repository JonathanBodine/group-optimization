import GroupOptimization.GroupConstrainedIP.Lemmas.Displacement.IntegralPoint

/-!
# Corollary 2.4. Reduction to bounded displacements
-/

noncomputable section

namespace GroupOptimization

namespace IP.Instance

open Polyhedra Matrix

variable {p n : ℕ} {G : Type} [AddCommGroup G] [Fintype G] (P : Instance p n G)

/-- A rational improving direction of the unlabelled LP in Corollary 2.4. -/
def RelaxedRay (d : Vec ℚ n) : Prop :=
  overQ P.T *ᵥ d = 0 ∧
    (∀ j l, P.lower j = some l → 0 ≤ d j) ∧
    (∀ j u, P.upper j = some u → d j ≤ 0) ∧ P.c ⬝ᵥ d < 0

/-- Optimal before imposing the label in Corollary 2.4. -/
def Baseline (x : Vec ℤ n) : Prop :=
  P.Contains x ∧ ∀ y, P.Contains y → evaluate P.c x ≤ evaluate P.c y

/-- The displacement radius m − 1 of Corollary 2.4. -/
def radius (G : Type) [Fintype G] : ℤ := ↑(Fintype.card G - 1)

/-- The reduced system of Corollary 2.4 has right-hand side zero and a box containing the
unlabelled optimum zero. -/
def Centered : Prop :=
  P.b = 0 ∧ P.Baseline 0 ∧ ∀ j, ∃ l u,
    P.lower j = some l ∧ P.upper j = some u ∧
    -radius G ≤ l ∧ l ≤ 0 ∧ 0 ≤ u ∧ u ≤ radius G

end IP.Instance

namespace GroupConstrainedIP

open Polyhedra Matrix GroupSFM.Machine Center

/-- Corollary 2.4 keeps the cost for a finite LP optimum and uses zero for an unbounded LP. -/
def WorkingCost (I : Data) (c : IP.Fractions I.n) : Prop :=
  (c.val = I.c.val ∧ ∃ x, I.problem.Relaxed x ∧
    ∀ y, I.problem.Relaxed y → I.c.val ⬝ᵥ x ≤ I.c.val ⬝ᵥ y) ∨
  (c.val = 0 ∧ (∃ x, I.problem.Relaxed x) ∧ ∃ d, I.problem.RelaxedRay d)

end GroupConstrainedIP
end GroupOptimization
end

namespace GroupOptimization.IP.Instance
open Polyhedra Matrix
variable {p n : ℕ} {G : Type} [AddCommGroup G] [Fintype G] (P : Instance p n G)
/-- Translate by the supplied point and clip both ends of every interval. -/
def center (x₀ : Vec ℤ n) : Instance p n G where
  T := P.T
  b := 0
  lower j := some (max (-radius G) ((P.lower j).elim (-radius G) fun l ↦ l - x₀ j))
  upper j := some (min (radius G) ((P.upper j).elim (radius G) fun u ↦ u - x₀ j))
  c := P.c
  γ := P.γ
  r := P.r - evaluate P.γ x₀

omit [AddCommGroup G] in
private theorem lower_iff (l : Option ℤ) (x d R : ℤ) :
    max (-R) (l.elim (-R) fun a ↦ a - x) ≤ d ↔
      (∀ a, l = some a → a ≤ x + d) ∧ -R ≤ d := by
  cases l <;> simp
  omega

omit [AddCommGroup G] in
private theorem upper_iff (u : Option ℤ) (x d R : ℤ) :
    d ≤ min R (u.elim R fun a ↦ a - x) ↔
      (∀ a, u = some a → x + d ≤ a) ∧ d ≤ R := by
  cases u <;> simp
  omega

/-- The new unlabelled system is exactly the translate intersected with the box. -/
theorem center_contains {x₀ : Vec ℤ n} (h₀ : P.Contains x₀) (d : Vec ℤ n) :
    (P.center x₀).Contains d ↔
      P.Contains (x₀ + d) ∧ ∀ j, |d j| ≤ radius G := by
  simp only [System.Contains, Within, center, Option.some.injEq, forall_eq', lower_iff, upper_iff,
    mulVec_add, h₀.1, add_eq_left, Pi.add_apply, abs_le, forall_and]
  constructor
  · rintro ⟨he, ⟨hl, hl'⟩, hu, hu'⟩
    exact ⟨⟨he, hl, hu⟩, hl', hu'⟩
  · rintro ⟨⟨he, hl, hu⟩, hl', hu'⟩
    exact ⟨he, ⟨hl, hl'⟩, hu, hu'⟩

/-- The target shift records exactly the label of the original variables. -/
theorem center_feasible {x₀ : Vec ℤ n} (h₀ : P.Contains x₀) (d : Vec ℤ n) :
    (P.center x₀).Feasible d ↔
      P.Feasible (x₀ + d) ∧ ∀ j, |d j| ≤ radius G := by
  simp only [Feasible, P.center_contains h₀]
  have e (x y) : evaluate P.γ (x+y) = evaluate P.γ x + evaluate P.γ y :=
    map_add (GroupConstrainedIP.Distance.label P.γ) x y
  simp only [e, center, eq_sub_iff_add_eq,
    add_comm (evaluate P.γ d)]
  exact ⟨fun h ↦ ⟨⟨h.1.1, h.2⟩, h.1.2⟩, fun h ↦ ⟨⟨h.1.1, h.2⟩, h.1.2⟩⟩

/-- A baseline is sent to zero, with no additional assumption on the original box. -/
theorem center_centered {x₀ : Vec ℤ n} (h₀ : P.Baseline x₀) :
    (P.center x₀).Centered := by
  have hR : 0 ≤ radius G := by unfold radius; positivity
  have hzero := (P.center_contains h₀.1 0).mpr
    ⟨by simpa using h₀.1, fun _ ↦ by simpa using hR⟩
  refine ⟨rfl, ⟨hzero, ?_⟩, ?_⟩
  · intro d hd
    have h := h₀.2 _ ((P.center_contains h₀.1 d).mp hd).1
    change evaluate P.c 0 ≤ evaluate P.c d
    simpa [evaluate,add_smul,Finset.sum_add_distrib] using h
  · intro j
    refine ⟨_, _, rfl, rfl, le_max_left _ _, ?_, ?_, min_le_left _ _⟩
    · exact hzero.2.1 j _ rfl
    · exact hzero.2.2 j _ rfl

open GroupConstrainedIP

theorem translated (ht : TotallyUnimodular P.T) {x : Vec ℤ n} (hx : P.Baseline x)
    {y : Vec ℤ n} (hy : P.Feasible y) :
    ∃ d, (P.center x).Feasible d ∧ evaluate P.c (x+d) ≤ evaluate P.c y := by
  obtain ⟨v,hv,hb,_⟩ := proximityInTUSystem G p n P x ht hx.1 hx.2 ⟨y,hy⟩
  refine ⟨v-x,(P.center_feasible hx.1 _).mpr ?_,?_⟩
  · rw [add_sub_cancel]
    refine ⟨hv.1,fun i ↦ ?_⟩
    rw [Pi.sub_apply,← Int.natCast_natAbs]
    exact Int.ofNat_le.mpr (hb i)
  rw [add_sub_cancel]
  exact hv.2 y hy

theorem lift_opt (ht : TotallyUnimodular P.T) {x : Vec ℤ n} (hx : P.Baseline x)
    {z : Vec ℤ n} (hz : (P.center x).Correct (.optimal z)) :
    P.Correct (.optimal (x + z)) := by
  refine ⟨((P.center_feasible hx.1 _).mp hz.1).1,fun y hy ↦ ?_⟩
  obtain ⟨d,hd,le⟩ := P.translated ht hx hy
  have e (u v) : evaluate P.c (u+v) = evaluate P.c u + evaluate P.c v :=
    map_add (Distance.label P.c) u v
  rw [e] at le ⊢
  exact (add_le_add_right (hz.2 d hd) _).trans le

theorem no_ray {x : Vec ℤ n} (r : Vec ℤ n) (hr : (P.center x).Recession r) : r = 0 := by
  funext i
  exact le_antisymm (hr.2.2 i _ rfl) (hr.2.1 i _ rfl)

end GroupOptimization.IP.Instance
