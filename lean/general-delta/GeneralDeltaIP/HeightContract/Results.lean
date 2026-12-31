import GeneralDeltaIP.HeightContract.Paths

/-! # Descending height solutions through zero pins

Every height function on the quotient pulls back to the same tests.
For the converse on the retained support the empty tests force equal
heights. The odd difference of two point indicators detects every
nonfixed class, so a forced zero must project to a fixed class.
-/

namespace GroupOptimization.GeneralDeltaIP.Terrain

open Finset Matrix Gain
open scoped Classical

namespace Collapse

variable {n k H : ℕ} {D : Atlas n} {F : Finset (Fin n)}

private theorem pull {x : Fin n → ℝ} {p : Label D F → ℝ}
    (real : (atlas D F).Realizes x p) : D.Realizes x (p ∘ label D F) :=
  ⟨fun v ↦ real.1 (label D F v),real.2⟩

private theorem descend {x : Fin n → ℝ} {p : Label D F → ℝ}
    (real : D.Realizes x (p ∘ label D F)) : (atlas D F).Realizes x p := by
  refine ⟨?_,real.2⟩
  intro u
  obtain ⟨v,rfl⟩ := onto D F u
  exact real.1 v

private theorem valid (ok : D.Valid) (F : Finset (Fin n)) : (atlas D F).Valid := by
  refine ⟨localTests D F ok.toLocal,?_,?_,?_⟩
  · intro x p q hp hq
    have eq := ok.unique x _ _ (pull hp) (pull hq)
    funext u
    obtain ⟨v,rfl⟩ := onto D F u
    exact congrFun eq v
  · intro l u p ord odd tests
    obtain ⟨x,hx,real⟩ := ok.lift l u (p ∘ label D F) ord (fun v ↦ odd (label D F v)) tests
    exact ⟨x,hx,descend (D := D) (F := F) (p := p) real⟩
  intro l u p ord odd ints tests
  obtain ⟨x,hx,real⟩ := ok.lattice l u (p ∘ label D F) ord (fun v ↦ odd (label D F v))
    (fun v ↦ ints (label D F v)) tests
  exact ⟨x,hx,descend (D := D) (F := F) (p := p) real⟩

private theorem bounded (bound : D.Bounded F H) : (atlas D F).Bounded F H := by
  intro x p supp box real u
  obtain ⟨v,rfl⟩ := onto D F u
  exact bound x _ supp box (pull real) v

private theorem equalEnds {x : Fin n → ℝ} {p : D.V → ℝ}
    (supp : On F x) (real : D.Realizes x p) (j) (pin : D.live F j = ∅) :
    p (D.left j) = p (D.right j) := by
  apply sub_eq_zero.mp
  change D.value j p = 0
  rw [← real.2 j,Atlas.reads,dotProduct]
  refine sum_eq_zero fun i _ ↦ ?_
  by_cases hi : i ∈ F
  · have zero : D.z j i = 0 := by
      by_contra nz
      have mem : i ∈ D.live F j := mem_filter.mpr ⟨hi,nz⟩
      rw [pin] at mem
      exact notMem_empty _ mem
    simp [realGain,zero]
  rw [supp i hi,mul_zero]

private theorem constant {x : Fin n → ℝ} {p : D.V → ℝ}
    (supp : On F x) (real : D.Realizes x p) {v w} (path : Joined D F v w) : p v = p w := by
  induction path with
  | refl => rfl
  | edge j pin => exact equalEnds supp real j pin
  | opposite j pin => rw [real.1,real.1,equalEnds supp real j pin]
  | symm _ ih => exact ih.symm
  | trans _ _ ih ij => exact ih.trans ij

private theorem presents {U : Matrix (Fin k) (Fin n) ℤ} (pres : D.Presents U F) :
    (atlas D F).Presents U F := by
  intro x supp
  rw [pres x supp]
  constructor
  · rintro ⟨p,real⟩
    let q : Label D F → ℝ := Quotient.lift p (fun _ _ h ↦ constant supp real h)
    exact ⟨q,descend (D := D) (F := F) (p := q) real⟩
  rintro ⟨q,real⟩
  exact ⟨_,pull real⟩

private theorem fixed (v : D.V) (force : D.Forced F v) :
    turn D F (label D F v) = label D F v := by
  by_contra ne
  let a := fun u : Label D F ↦ if u = label D F v then (1 : ℝ) else 0
  let p := fun w ↦ a (label D F w) - a (turn D F (label D F w))
  have odd : D.Odd p := by
    intro w
    change a (turn D F (label D F w)) - a (turn D F (turn D F (label D F w))) = -p w
    rw [inv D F,neg_sub]
  have zeros (j) (pin : D.live F j = ∅) : D.value j p = 0 := by
    unfold Atlas.value p
    rw [(same D F).mpr (.edge j pin),sub_self]
  have eq := force p odd zeros
  simp [p,a,ne] at eq

end Collapse

theorem contract : Contract := by
  intro n k H D U F ok pres bound
  exact ⟨Collapse.atlas D F,Collapse.label D F,Collapse.valid ok F,Collapse.clean D F,
    Collapse.presents pres,Collapse.bounded bound,Collapse.contraction ok.toLocal F,
    fun v force ↦ Collapse.fixed v force⟩

end GroupOptimization.GeneralDeltaIP.Terrain
