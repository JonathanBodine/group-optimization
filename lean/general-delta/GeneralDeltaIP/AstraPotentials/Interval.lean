import GeneralDeltaChallenges.AstraReadings
import GeneralDeltaIP.AstraPotentials.Convention

/-! # An interval of readings as a zero-cost table of triples -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Potentials

open Matrix Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

open Finset Paper.S6 Paper.S6.Potential FlowPrivate ResiduePatterns Stable Stable.Box

def pairKey (z : ℤ) : Triple := ![z,-z,0]

def line (l : ℤ) (m : ℕ) : Rows where
  m := m
  q j := pairKey (l+j.val)
  c _ := 0
  valid j := by simp [W,pairKey]

theorem flat (l : ℤ) (m : ℕ) : (line l m).Scalar := by
  apply scalar
  intro _
  let lo : Triple := ![l,-(l+m-1),0]
  let hi : Triple := ![l+m-1,-l,0]
  refine ⟨lo,hi,fun _ ↦ 0,⟨fun j ↦ ?_,?_,fun _ ↦ le_rfl⟩,fun _ _ _ _ _ _ _ _ _ _ ↦ le_rfl⟩
  · change Fin m at j
    change Tables.Box lo hi (pairKey (l+j.val))
    refine ⟨by simp [pairKey,W],fun i ↦ ?_,fun i ↦ ?_⟩ <;>
      fin_cases i <;> simp [pairKey,lo,hi] <;> omega
  rintro x ⟨hx,a,b⟩
  have xa := a 0
  have xb := b 0
  have ya := a 2
  have yb := b 2
  simp [W,lo,hi] at xa xb ya yb hx
  let j : Fin m := ⟨(x 0-l).toNat,by omega⟩
  refine ⟨j,?_,rfl⟩
  change pairKey (l+j.val) = x
  funext i
  fin_cases i <;> simp [pairKey,j] <;> omega

namespace Part

variable (J : Part)

def expand : Component :=
  ⟨J.n,J.s,J.C,J.c,fun i ↦ line (J.l i) (J.len i),J.p⟩

theorem system_valid {q} (h : J.packed q) : J.expand.Valid q :=
  ⟨fun _ ↦ flat _ _,h.1,h.2⟩

theorem key (i : Fin J.s) (x : Fin J.n → ℤ) :
    J.expand.key i x = pairKey (diff (J.R i) x) := by
  funext a
  fin_cases a <;> simp [Component.key,pairKey,expand,p,diff,Fin.reduceFinMk]

theorem entry {x : J.expand.Point} (h : J.expand.feasible x) (i : Fin J.s) :
    diff (J.R i) x.1 = J.l i + (x.2 i).val := by
  have t := h.2 i
  exact (congrFun (t.trans (J.key i x.1)) 0).symm

theorem accepts {x : J.expand.Point} (h : J.expand.feasible x) : J.valid x.1 := by
  refine ⟨h.1,fun i ↦ ?_⟩
  have v : (x.2 i).val < J.len i := (x.2 i).isLt
  rw [entry J h]
  omega

theorem extend {x : Fin J.n → ℤ} (h : J.valid x) : ∃ y, J.expand.feasible y ∧ y.1 = x := by
  have le (i) := h.2 i
  let j : ∀ i, Fin (J.len i) := fun i ↦ ⟨(diff (J.R i) x - J.l i).toNat,by
    have := le i
    omega⟩
  refine ⟨⟨x,j⟩,⟨h.1,fun i ↦ ?_⟩,rfl⟩
  refine Eq.trans ?_ (J.key i x).symm
  change pairKey (J.l i + (j i).val) = pairKey (diff (J.R i) x)
  have := le i
  congr 1
  change J.l i + ((diff (J.R i) x - J.l i).toNat:ℤ) = diff (J.R i) x
  omega

end Part

end GroupOptimization.GeneralDeltaIP.Astra.Potentials
