module

public import GroupOptimization.Elementary.Routes
import all GroupOptimization.EP.BrambleDichotomy
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# An elementary hitting threshold

The two terminal thresholds are instantiated separately. The first
uses the actual number of wall arcs as its route count. The second
uses the number of carrier cycles. Each use of the route formula
adds only a fixed height to a tower bound. The last construction
specializes the BrambleWall dichotomy.
-/

namespace GroupOptimization.Elementary

open DirectedPaths LinkageWall BrambleWall
open scoped Classical

noncomputable section

public def stride (z n m : ℕ) := 1 + (4*z*n + m)

public def hitting (q z K : ℕ) : ℕ :=
  let v := Fintype.card (WallVert q)
  let e := Fintype.card (WallArc q)
  let δ (n : ℕ) : ℝ := 1/(2*(n : ℝ))
  let a := stride z v (2*(2*e+1)*routes z K e)
  let c := v + v^3 * intersectionBound z K a (δ v) + 1
  let p := stride z c (2*routes z K c)
  let s := c + c^2 * intersectionBound z K p (δ c) + 1
  let d := 1 + s*(2*p + (intersectionBound z K p (δ c)+1)*a)
  2*d*(d+1)

public theorem Small.stride {α : Type*} {s x y t : α → ℕ}
    (z : Small s x) (n : Small s y) (m : Small s t) :
    Small s (fun i ↦ Elementary.stride (x i) (y i) (t i)) :=
  (const 1).add ((((const 4).mul z).mul n).add m)

public theorem Small.hitting {α : Type*} {s x y t : α → ℕ}
    (q : Small s t) (z : Small s x) (k : Small s y) :
    Small s (fun i ↦ Elementary.hitting (t i) (x i) (y i)) := by
  have one := const (s := s) 1
  have two := const (s := s) 2
  have v := q.vertices
  have e := q.arcs
  have a := z.stride v ((two.mul ((two.mul e).add one)).mul (z.routes k e))
  have c := (v.add ((v.pow (const 3)).mul (z.intersection k a v))).add one
  have p := z.stride c (two.mul (z.routes k c))
  have b := z.intersection k p c
  have u := (c.add ((c.pow two).mul b)).add one
  have d := one.add (u.mul ((two.mul p).add ((b.add one).mul a)))
  exact (two.mul d).mul (d.add one)

end
end GroupOptimization.Elementary

namespace GroupOptimization.BrambleWall

open GroupOptimization.DirectedPaths GroupOptimization.LinkageWall GroupOptimization.Elementary
open scoped Classical

universe u

public theorem explicit (q z K : ℕ) (hq : 2 ≤ q) (hz : 1 ≤ z) (_hK : 1 ≤ K) :
    ∃ T : ℕ, T = hitting q z K ∧ 1 ≤ T ∧
      ∀ (V : Type u) [Fintype V] [DecidableEq V] (D : SimpleDigraph V) (ℬ : Finset (Finset V)),
        SimpleIsIntersectingBramble D.val ℬ → SimpleHittingNumberGe ℬ T →
          Nonempty (WallSubdivision D.val q) ∨ LinkageAlternative D.val z K := by
  let v := Fintype.card (WallVert q)
  let e := Fintype.card (WallArc q)
  let δ (n : ℕ) : ℝ := 1/(2*(n : ℝ))
  have upper (n m : ℕ) : 2*(z:ℝ)/δ n ≤ stride z n m := by
    have eq : 2*(z:ℝ)/δ n = ((4*z*n : ℕ):ℝ) := by
      unfold δ
      rw [div_div_eq_mul_div, div_one]
      push_cast
      ring
    rw [eq]
    exact_mod_cast (show 4*z*n ≤ stride z n m by unfold stride; omega)
  let a := stride z v (2*(2*e+1)*routes z K e)
  let c := v + v^3 * intersectionBound z K a (δ v) + 1
  let p := stride z c (2*routes z K c)
  let s := c + c^2 * intersectionBound z K p (δ c) + 1
  let d := 1 + s*(2*p + (intersectionBound z K p (δ c)+1)*a)
  have pos : 1 ≤ d := by dsimp only [d]; omega
  refine ⟨2*d*(d+1), rfl, by nlinarith, ?_⟩
  intro V _ _ D ℬ br order
  by_cases alt : LinkageAlternative D.val z K
  · exact Or.inr alt
  obtain ⟨P,A,_,onPath,card,wl⟩ := hittingPathTerminals d pos V D ℬ br order
  have rr := intersectionRerouting A wl alt hz
  have select := disjointRouteSelection (thresholds z K) rr
  have cycles := disjointTerminalCycles hz wl rr select
  have wall := wallFromCycles hz wl rr select
  obtain ⟨C,rich⟩ := cycles c a (by dsimp only [c]; omega) (by dsimp only [a,stride]; omega)
    p s (upper ..) (by dsimp only [p,stride]; omega) (Nat.lt_succ_self _)
    (by rw [card]; exact Nat.le_add_left _ 1) ⟨P,onPath⟩
  obtain ⟨_,_,W,_⟩ := wall q hq a c (upper ..) (by dsimp only [a,stride,e]; omega)
    (Nat.lt_succ_self _) C rich
  exact Or.inl ⟨W⟩

end GroupOptimization.BrambleWall
