import GroupOptimization.GroupConstrainedIP.Lemmas.SplittingAndOptimization

/-!
# Layers of an anchored potential

Apply Lemma 2.2 to the transpose of an incidence matrix with unit
columns. This supplies simultaneous conformal increments for all arcs
and terminal traces.
-/

noncomputable section
namespace GroupOptimization.GroupConstrainedIP.Potentials
open Polyhedra ResiduePatterns Ports Finset
open scoped Classical

variable {G V : Type*} {n e k : ℕ}

/-- Differences on a list of arcs. -/
def differences (a b : Fin e → V) : (V → ℤ) →+ (Fin e → ℤ) where
  toFun φ i := φ (b i) - φ (a i)
  map_zero' := by ext; simp
  map_add' φ ψ := by ext; simp only [Pi.add_apply]; abel

/-- Cyclic differences in the manuscript's terminal order. -/
def trace (v : Fin 3 → V) := differences v (fun i ↦ v (i - 1))

theorem trace_lattice (v : Fin 3 → V) (φ : V → ℤ) : trace v φ ∈ W := by
  change φ (v 2) - φ (v 0) + (φ (v 0) - φ (v 1)) + (φ (v 1) - φ (v 2)) = 0
  abel

/-- Additive cost or group contribution. -/
def weight [AddCommGroup G] (w : Fin e → G) : (Fin e → ℤ) →+ G where
  toFun x := ∑ i, x i • w i
  map_zero' := by simp
  map_add' x y := by simp [add_zsmul, sum_add_distrib]

theorem meet_join (x y : V → ℤ) : (x ⊓ y) + (x ⊔ y) = x + y := by
  ext i
  change min (x i) (y i) + max (x i) (y i) = x i + y i
  omega

theorem meet_difference (x y : V → ℤ) (a b : Fin e → V) :
    Between (differences a b x) (differences a b y) (differences a b (x ⊓ y)) := by
  intro i
  change min (x (b i) - x (a i)) (y (b i) - y (a i)) ≤
    min (x (b i)) (y (b i)) - min (x (a i)) (y (a i)) ∧
    min (x (b i)) (y (b i)) - min (x (a i)) (y (a i)) ≤
    max (x (b i) - x (a i)) (y (b i) - y (a i))
  omega

theorem join_difference (x y : V → ℤ) (a b : Fin e → V) :
    Between (differences a b x) (differences a b y) (differences a b (x ⊔ y)) := by
  intro i
  have h : differences a b (x ⊓ y) + differences a b (x ⊔ y) =
      differences a b x + differences a b y := by
    rw [← map_add, meet_join, map_add]
  have := meet_difference x y a b i
  have he := congrFun h i
  simp only [Pi.add_apply] at he
  omega

variable {o : Fin n} {z : Fin n → ℤ}

/-- A common list for every vertex pair, including the pairs in each trace. -/
structure Layers (o : Fin n) (z : Fin n → ℤ) where
  size : ℕ
  step : Fin size → Fin n → ℤ
  total : (∑ i, step i) = z
  anchor : ∀ i, step i o = 0
  small : ∀ i a b, |step i b - step i a| ≤ 1
  follows : ∀ i a b, min 0 (z b - z a) ≤ step i b - step i a ∧
    step i b - step i a ≤ max 0 (z b - z a)

open Matrix in
theorem layers (h : z o = 0) : Nonempty (Layers o z) := by
  -- Record all differences. Subtracting the anchor from each circuit
  -- preserves those differences and makes the steps sum to z.
  let m := Fintype.card (Fin n × Fin n)
  let e := (Fintype.equivFin (Fin n × Fin n)).symm
  let s (i : Fin m) := (e i).1
  let t (i : Fin m) := (e i).2
  let N : Matrix (Fin m) (Fin n) ℤ :=
    fun i j ↦ (if s i = j then 1 else 0) - (if t i = j then 1 else 0)
  let A := (1 : Matrix (Fin m) (Fin m) ℤ).fromCols N
  have tu : TotallyUnimodular A := by
    have hn : TotallyUnimodular N := (OrdinaryOptimization.incidenceOfFunctions s t).transpose
    apply (transpose_isTotallyUnimodular_iff _).mp
    unfold A
    rw [transpose_fromCols,transpose_one]
    exact (one_fromRows_isTotallyUnimodular_iff _).mpr hn.transpose
  have ker (x : Fin m ⊕ Fin n → ℤ) : A *ᵥ x = 0 ↔
      ∀ i, x (.inl i) = x (.inr (t i)) - x (.inr (s i)) := by
    simp only [funext_iff, A, fromCols_mulVec, one_mulVec, Pi.add_apply, Pi.zero_apply]
    apply forall_congr'
    intro i
    simp [N,mulVec,dotProduct,sub_mul,ite_mul,sum_sub_distrib]
    omega
  let p (x : Fin n → ℤ) := Sum.elim (fun i ↦ x (t i) - x (s i)) x
  obtain ⟨cs,he,hc⟩ := liftSteps tu (p z) ((ker _).mpr (fun _ ↦ rfl))
  let shift : ((Fin m ⊕ Fin n) → ℤ) →+ Vec ℤ n :=
    { toFun := fun x j ↦ x (.inr j) - x (.inr o)
      map_zero' := by ext; simp
      map_add' := by intros; ext; simp; abel }
  let f := fun i ↦ shift (cs.get i)
  have pair (i) (a b : Fin n) :
      |f i b - f i a| ≤ 1 ∧ min 0 (z b - z a) ≤ f i b - f i a ∧
      f i b - f i a ≤ max 0 (z b - z a) := by
    obtain ⟨hk,hb,hs⟩ := hc _ (cs.get_mem i)
    obtain ⟨j,hj⟩ := e.surjective (a,b)
    have eq := (ker _).mp hk j
    have le := hb (.inl j)
    have sign := hs (.inl j)
    simp only [s,t,hj,p,Sum.elim_inl] at eq sign
    simp only [f,shift,AddMonoidHom.coe_mk,ZeroHom.coe_mk,sub_sub_sub_cancel_right]
    rw [← eq]
    exact ⟨le,sign⟩
  refine ⟨⟨cs.length,f,?_,fun i ↦ sub_self _,fun i a b ↦ (pair i a b).1,
    fun i a b ↦ (pair i a b).2⟩⟩
  unfold f
  rw [← map_sum, ← Fin.sum_ofFn,List.ofFn_get,he]
  ext j
  simp [shift,p,h]

end GroupOptimization.GroupConstrainedIP.Potentials
