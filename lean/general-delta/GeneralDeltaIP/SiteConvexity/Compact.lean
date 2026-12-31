import GeneralDeltaChallenges.SiteConvexity
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Instances.Int
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # An extremal integer site and a choice of its weights

Scale the weights to have total mass m. The integer sites lie in a
bounded box. We first maximize the violation of the desired inequality,
then maximize the sum of squared weights on the maximizing set. This
second maximization also distinguishes representations of the same site.
-/

set_option autoImplicit false

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Gain.Site

variable {r : ℕ} {ι : Type} [Fintype ι]

def Feasible (m : ℕ) (v : ι → Fin r → ℤ) (z : Fin r → ℤ) (w : ι → ℝ) : Prop :=
  (∀ i, 0 ≤ w i) ∧ ∑ i, w i = (m : ℝ) ∧
    ∀ j, ∑ i, w i * (v i j : ℝ) = (z j : ℝ)

def gap (m : ℕ) (F : (Fin r → ℤ) → ℤ) (v : ι → Fin r → ℤ) (z : Fin r → ℤ) (w : ι → ℝ) :=
  (m : ℝ) * F z - ∑ i, w i * (F ((m : ℤ) • v i) : ℝ)

def energy (w : ι → ℝ) := ∑ i, (w i)^2

variable {m : ℕ} {v : ι → Fin r → ℤ} {z : Fin r → ℤ} {w : ι → ℝ}

theorem Feasible.le (h : Feasible m v z w) (i) : w i ≤ m := by
  rw [← h.2.1]
  exact Finset.single_le_sum (fun i _ => h.1 i) (Finset.mem_univ i)

theorem Feasible.bound (h : Feasible m v z w) (j) :
    |z j| ≤ ∑ i, (m : ℤ) * |v i j| := by
  have hh : |(z j : ℝ)| ≤ ∑ i, (m : ℝ) * |(v i j : ℝ)| := by
    rw [← h.2.2 j]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
    intro i _
    rw [abs_mul, abs_of_nonneg (h.1 i)]
    exact mul_le_mul_of_nonneg_right (h.le i) (abs_nonneg _)
  exact_mod_cast hh

private theorem compact (m : ℕ) (v : ι → Fin r → ℤ) :
    IsCompact {p : (Fin r → ℤ) × (ι → ℝ) | Feasible m v p.1 p.2} := by
  let b := fun j => ∑ i, (m : ℤ) * |v i j|
  let box := Set.Icc (-b) b ×ˢ Set.Icc (0 : ι → ℝ) (fun _ => (m : ℝ))
  have hb : IsCompact box := isCompact_Icc.prod isCompact_Icc
  let total := fun p : (Fin r → ℤ) × (ι → ℝ) => ∑ i, p.2 i
  let coord := fun (j : Fin r) (p : (Fin r → ℤ) × (ι → ℝ)) => ∑ i, p.2 i * (v i j : ℝ)
  have ht : Continuous total := continuous_finsetSum _ fun i _ =>
    (continuous_apply i).comp continuous_snd
  have hc (j) : Continuous (coord j) := continuous_finsetSum _ fun i _ =>
    ((continuous_apply i).comp continuous_snd).mul continuous_const
  have hz (j : Fin r) : Continuous (fun p : (Fin r → ℤ) × (ι → ℝ) => (p.1 j : ℝ)) :=
    (continuous_of_discreteTopology (f := fun u : Fin r → ℤ => (u j : ℝ))).comp continuous_fst
  have h := (hb.inter_right (isClosed_eq ht (continuous_const (y := (m : ℝ))))).inter_right
    (isClosed_iInter fun j => isClosed_eq (hc j) (hz j))
  suffices box ∩ {p | total p = (m : ℝ)} ∩ (⋂ j, {p | coord j p = (p.1 j : ℝ)}) =
      {p : (Fin r → ℤ) × (ι → ℝ) | Feasible m v p.1 p.2} by rwa [← this]
  ext p
  constructor
  · rintro ⟨⟨hb', ht'⟩, hc'⟩
    exact ⟨hb'.2.1, ht', fun j => Set.mem_iInter.mp hc' j⟩
  · intro hp
    exact ⟨⟨⟨⟨fun j => (abs_le.mp (hp.bound j)).1, fun j => (abs_le.mp (hp.bound j)).2⟩,
      hp.1, hp.le⟩, hp.2.1⟩, Set.mem_iInter.mpr hp.2.2⟩

def Optimal (m : ℕ) (F : (Fin r → ℤ) → ℤ) (v : ι → Fin r → ℤ)
    (z : Fin r → ℤ) (w : ι → ℝ) : Prop :=
  Feasible m v z w ∧ ∀ y u, Feasible m v y u →
    gap m F v y u ≤ gap m F v z w ∧
    (gap m F v y u = gap m F v z w → energy u ≤ energy w)

theorem exists_optimal (F : (Fin r → ℤ) → ℤ) (h : Feasible m v z w) :
    ∃ y u, Optimal m F v y u := by
  let g := fun p : (Fin r → ℤ) × (ι → ℝ) => gap m F v p.1 p.2
  let e := fun p : (Fin r → ℤ) × (ι → ℝ) => energy p.2
  have hf : Continuous (fun p : (Fin r → ℤ) × (ι → ℝ) => (F p.1 : ℝ)) :=
    (continuous_of_discreteTopology (f := fun u => (F u : ℝ))).comp continuous_fst
  have hg : Continuous g := (continuous_const.mul hf).sub
    (continuous_finsetSum _ fun i _ => ((continuous_apply i).comp continuous_snd).mul
      continuous_const)
  have he : Continuous e := continuous_finsetSum _ fun i _ =>
    ((continuous_apply i).comp continuous_snd).pow 2
  obtain ⟨p, hp, hmax⟩ := (compact m v).exists_isMaxOn ⟨(z,w), h⟩ hg.continuousOn
  have hc := (compact m v).inter_right (isClosed_eq hg (continuous_const (y := g p)))
  obtain ⟨q, ⟨hq, heq⟩, hbest⟩ := hc.exists_isMaxOn ⟨p, hp, rfl⟩ he.continuousOn
  change g q = g p at heq
  refine ⟨q.1, q.2, hq, fun y u hy => ?_⟩
  change g (y,u) ≤ g q ∧ (g (y,u) = g q → e (y,u) ≤ e q)
  rw [heq]
  exact ⟨hmax hy, fun h' => hbest ⟨hy, h'⟩⟩

end GroupOptimization.GeneralDeltaIP.Gain.Site
