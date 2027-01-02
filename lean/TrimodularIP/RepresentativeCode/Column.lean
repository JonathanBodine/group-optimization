import TrimodularIP.RepresentativeCode.SignedCode

/-! # Computing the representative on TU column spaces -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.RepresentativeCode

open Matrix Finset Circuits Representatives Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

variable {m n p : ℕ} {M : Mat ℤ m n}


open GroupConstrainedIP.Certificates
namespace SignedLP

variable {A : Mat ℤ m n} {h x : Vec ℤ m} {c : Vec ℚ m}

theorem solution (hx : realVec x ∈ columns A) (hn : 0 ≤ x) (hc : 0 ≤ c) :
    let r := answer A (intVec ℚ x) c h
    SignedSplit (columns A) (realVec h) (realVec x)
      (LP.toReal (overQ A *ᵥ head r.x)) (LP.toReal (overQ A *ᵥ tail r.x))
      (LP.toReal (rowA r.y)) (LP.toReal (rowB r.y)) ∧
    (∀ q ∈ columns A, 0 ≤ q → 30 * (LP.toReal c ⬝ᵥ q) ≤ LP.toReal (rowB r.y) ⬝ᵥ q) ∧
    exteriorCost (LP.toReal (rowB r.y)) (realVec x)
      (LP.toReal (overQ A *ᵥ head r.x)) (LP.toReal (overQ A *ᵥ tail r.x)) ≤
      30 * (LP.toReal c ⬝ᵥ realVec x) := by
  have hn' : 0 ≤ intVec ℚ x := fun i ↦ by simpa [intVec] using hn i
  have hc' : 0 ≤ LP.toReal c := by rw [← LP.real_zero,LP.cast_le]; exact hc
  obtain ⟨hp,hw,hd,hs⟩ := cert A h c hn'
  simpa only [LP.cast_int] using result (x := intVec ℚ x)
    (by rw [LP.cast_int];exact hx) hc' hp hw hd hs

abbrev instanceOf (ht : A.IsTotallyUnimodular) (hp : p = 2 ∨ p = 3)
    (hb : ∀ q, Circuits.Circuit (columns A) q → |h ⬝ᵥ q| ≤ 3)
    (hx : realVec x ∈ columns A) (hn : 0 ≤ x) (hc : 0 ≤ c)
    (hcov : Covers (columns A) p h (LP.toReal c) 1) : SplitData where
  n := m
  m := n
  p := p
  C := A
  h := h
  x := x
  y := LP.toReal (overQ A *ᵥ head (answer A (intVec ℚ x) c h).x)
  z := LP.toReal (overQ A *ᵥ tail (answer A (intVec ℚ x) c h).x)
  a := LP.toReal (rowA (answer A (intVec ℚ x) c h).y)
  b := rowB (answer A (intVec ℚ x) c h).y
  W := LP.toReal c ⬝ᵥ realVec x
  tu := ht
  modulus := hp
  bound := hb
  member := hx
  nn := hn
  split := (solution (h := h) hx hn hc).1
  cover := by
    intro q hq hnq hch
    have hq' : 0 ≤ realVec q := fun i ↦ by simpa using hnq i
    exact le_trans (by linarith [hcov q hq hnq hch])
      ((solution (h := h) hx hn hc).2.1 _ hq.elementary.mem hq')
  budget := (solution (h := h) hx hn hc).2.2

variable {Ω : Type} {E : Env Ω} {m n p : Ω → ℕ} {A : ∀ u, Mat ℤ (m u) (n u)}
    {x h : ∀ u, Vec ℤ (m u)} {c : ∀ u, Vec ℚ (m u)}

theorem core (ha : SP E (fun u ↦ .integerMatrix (A u))) (hn : SP E (fun u ↦ .idx (n u)))
    (hp : SP E (fun u ↦ .idx (p u))) (hh : SP E (fun u ↦ .integerVector (h u)))
    (hx : SP E (fun u ↦ .integerVector (x u))) (hc : SP E (fun u ↦ .rats (c u)))
    (ht : ∀ u, (A u).IsTotallyUnimodular) (hp' : ∀ u, p u = 2 ∨ p u = 3)
    (hb : ∀ u q, Circuits.Circuit (columns (A u)) q → |h u ⬝ᵥ q| ≤ 3)
    (hm : ∀ u, realVec (x u) ∈ columns (A u)) (hx' : ∀ u, 0 ≤ x u) (hc' : ∀ u, 0 ≤ c u)
    (hcov : ∀ u, Covers (columns (A u)) (p u) (h u) (LP.toReal (c u)) 1) :
    ∃ g : ∀ u, Vec ℤ (m u), SP E (fun u ↦ .integerVector (g u)) ∧
      ∀ u, (∀ v, realVec v ∈ columns (A u) → g u ⬝ᵥ v ≡ h u ⬝ᵥ v [ZMOD p u]) ∧
        cost (realVec (g u)) (realVec (x u)) ≤ 1170 * (LP.toReal (c u) ⬝ᵥ realVec (x u)) := by
  let P := fun u ↦ instanceOf (ht u) (hp' u) (hb u) (hm u) (hx' u) (hc' u) (hcov u)
  have hs := solveCode ha hn (x := fun u ↦ intVec ℚ (x u)) hx hc hh
  obtain ⟨hy,hz⟩ := halves hn hs.snd.snd.fst
  obtain ⟨hr,hw⟩ := readRows ha.len hs.snd.fst
  have hq : SP E (fun u ↦ .mat (overQ (A u))) := ha
  exact splitCode (P := P) (E := E)
    ⟨hn,hp,ha,hh,hx,hw,(signsCode hr).1,(signsCode hr).2,
      unionCode (hq.mulVec hy) (hq.mulVec hz)⟩

end SignedLP
open Toolkit

theorem timedRepresentative : TimedRepresentative := by
  intro Ω E m n p A h x c ha hn hp hh hx hc ht hm hb hmem hx' hc' hcov
  have pos (u) : 0 < (factor (x u) : ℝ) := by exact_mod_cast positive (x u)
  have inV (u) : realVec (clearVec (x u)) ∈ columns (A u) := by
    rw [clear_real]
    exact (columns (A u)).smul_mem _ (hmem u)
  have nonneg (u) : 0 ≤ clearVec (x u) := by
    have hq : 0 ≤ realVec (clearVec (x u)) := by
      rw [clear_real]
      exact smul_nonneg (pos u).le (fun i ↦ by simpa using hx' u i)
    exact fun i ↦ by simpa using hq i
  obtain ⟨g,hg,he⟩ := SignedLP.core ha hn hp hh (clearProgram hx) hc.fractionValues
    ht hm hb inV nonneg hc' hcov
  refine ⟨g,hg,fun u ↦ ⟨(he u).1,?_⟩⟩
  have e := (he u).2
  change (fun i ↦ |realVec (g u) i|) ⬝ᵥ realVec (clearVec (x u)) ≤ _ at e
  rw [clear_real,dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul,
    mul_left_comm (1170:ℝ)] at e
  exact le_of_mul_le_mul_left e (pos u)

end GroupOptimization.TrimodularIP.RepresentativeCode
