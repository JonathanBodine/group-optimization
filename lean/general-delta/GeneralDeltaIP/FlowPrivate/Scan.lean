import GeneralDeltaIP.FlowPrivate.One
import GeneralDeltaIP.FarmExceptions.Encode

/-! # All bounded trace and label guesses, retaining precisely the successful ones -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.FlowPrivate

open Matrix PortMap Gain GroupSFM GroupSFM.Machine GroupConstrainedIP
open ResiduePatterns
open scoped Classical


namespace Query

open Finset Graphic.Grid Terrain.Sorted.Exc

variable {n r p : ℕ} {D : Board (Fin n) r} {I : Gain.Box n}

private theorem dotBound (v x : Fin n → ℤ) (small : ∀ i, |v i| ≤ 1) (box : I.Contains x) :
    |v ⬝ᵥ x| ≤ (n : ℤ) := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin n, (1 : ℤ) := sum_le_sum fun i _ ↦ by
      rw [abs_mul]
      have h : |x i| ≤ 1 := by
        rw [abs_le]
        have := box i
        have := I.bounds i
        omega
      exact (mul_le_mul (small i) h (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    _ = _ := by simp

theorem bound (valid : D.Valid) {x} (box : I.Contains x) (j : Fin 3) :
    |FlowPrivate.trace D x j| ≤ (2 : ℤ) * n := by
  have tern (i : Fin (r+3)) (l) : |rows D i l| ≤ 1 := by
    obtain ⟨a,h⟩ := (rows_tu valid).apply i l
    rw [← h]
    cases a <;> decide
  have a := dotBound D.a x (tern 0) box
  have b' := dotBound (-D.b) x (tern (Fin.succ (Fin.succ 0))) box
  rw [neg_dotProduct,abs_neg] at b'
  fin_cases j
  · exact a.trans (by omega)
  · change |D.b ⬝ᵥ x - D.a ⬝ᵥ x| ≤ _
    exact (abs_sub _ _).trans (by omega)
  · change |-(D.b ⬝ᵥ x)| ≤ _
    rw [abs_neg]
    omega

variable {L : Labelling.{0} p} {b : Fin r → ℤ} {γ : Fin n → L.G} {c : Fin n → ℤ}

abbrev N (n m : ℕ) := width (2*n) m

theorem unique {B m : ℕ} {i j : Fin (width B m)}
    (h : heights B m i = heights B m j) (a : col i = col j) : i = j := by
  have co {x y : Fin (side B)} (e : coord B x = coord B y) : x = y := by
    unfold coord at e
    exact Fin.ext (by omega)
  have pair {s t : ℕ} {x y : Fin (s*t)} (e : row x = row y) (f : col x = col y) : x = y :=
    (finProdFinEquiv (m := s) (n := t)).symm.injective (Prod.ext e f)
  exact pair (pair (pair (co (congrFun h 0)) (co (congrFun h 1))) (co (congrFun h 2))) a

def Valid (D : Board (Fin n) r) (b : Fin r → ℤ) (I : Gain.Box n) (L : Labelling.{0} p)
    (γ : Fin n → L.G) (c : Fin n → ℤ) (y : Fin (N n L.m) → Reply n) : Prop :=
  ∀ i, Solved D b I γ c (heights (2*n) L.m i) (target (2*n) L i) (y i)

def good {m : ℕ} (y : Fin m → Reply n) := univ.filter fun i ↦ (y i).yes = true

def idx {m : ℕ} (y : Fin m → Reply n) := (good y).orderEmbOfFin rfl

theorem live {m : ℕ} {y : Fin m → Reply n} (j : Fin (good y).card) : (y (idx y j)).yes = true :=
  (mem_filter.mp ((good y).orderEmbOfFin_mem rfl j)).2

variable {y : Fin (N n L.m) → Reply n}

def assemble (ok : Valid D b I L γ c y) : Menu L.G where
  size := (good y).card
  q i := heights (2*n) L.m (idx y i)
  h i := target (2*n) L (idx y i)
  c i := c ⬝ᵥ (y (idx y i)).x
  valid i := ((ok _).1 (live i)).2.2.1 ▸ lattice D _
  distinct := by
    intro i j h
    exact (idx y).injective (unique (congrArg Prod.fst h) (L.e.injective (congrArg Prod.snd h)))

theorem correct (valid : D.Valid) (ok : Valid D b I L γ c y) :
    Correct D b I γ c (assemble ok) (fun i ↦ (y (idx y i)).x) := by
  constructor
  · intro i
    obtain ⟨hx,eq,key,mark⟩ := (ok _).1 (live i)
    exact ⟨hx,eq,key,mark,rfl⟩
  · intro x hx h
    obtain ⟨j,hj,gj⟩ := encode (B := 2*n) L (FlowPrivate.trace D x) (Gain.label γ x)
      (fun i ↦ by simpa using bound valid hx i)
    obtain ⟨yes,best⟩ := (ok j).2 x ⟨hx,h,hj.symm,gj.symm⟩
    have mem : j ∈ good y := mem_filter.mpr ⟨mem_univ _,yes⟩
    obtain ⟨i,rfl⟩ := ((good y).range_orderEmbOfFin rfl).ge mem
    exact ⟨i,hj,gj,best⟩
  · intro i j
    have h := (ok _).1 (live (y := y) i)
    change |heights (2*n) L.m (idx y i) j| ≤ _
    rw [← h.2.2.1]
    exact bound valid h.1 j

end Query
end GroupOptimization.GeneralDeltaIP.FlowPrivate
