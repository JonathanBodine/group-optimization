import TrimodularIP.BitCode.Coefficients

/-!
# A trial mask and the remaining Hamming budget
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.Nearby.Job

open Matrix Circuits Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine Finset Margin UnitBox
open scoped Classical

variable (I : Job)

def flipped (F : Finset (Fin I.m)) (j : Fin I.m) :=
  if j ∈ F then 1 - I.X.nearest I.u j else I.X.nearest I.u j

theorem pattern (F : Finset (Fin I.m)) : Pattern I.J (I.flipped F) := by
  intro j _
  unfold flipped nearest
  split_ifs <;> simp

def changes (x : Vec ℤ I.n) := I.X.exceptions I.u I.J x

def reaches (F : Finset (Fin I.m)) (d : ℕ) (x : Vec ℤ I.n) :=
  F ⊆ I.changes x ∧ (I.changes x \ F).card ≤ d

def found (out : Value) := ∃ x : Vec ℤ I.n,
  out = .pair (.bit true) (.integerVector x) ∧ I.X.Qualifies I.w I.t x

def miss := Value.pair (.bit false) (.bit false)

def result (F : Finset (Fin I.m)) (d : ℕ) (out : Value) :=
  I.found out ∨ out = miss ∧
    ∀ x, I.X.Qualifies I.w I.t x → ¬I.reaches F d x

theorem matched {F : Finset (Fin I.m)} {x : Vec ℤ I.n}
    (hx : I.X.Qualifies I.w I.t x) (hr : I.reaches F 0 x) :
    ∀ i ∈ I.J, I.flipped F i = I.X.bits x i := by
  have he : I.changes x = F := Finset.Subset.antisymm
    (sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (Nat.eq_zero_of_le_zero hr.2))) hr.1
  intro i hi
  have hi' : i ∈ F ↔ I.X.bits x i ≠ I.X.nearest I.u i := by
    rw [← he]
    simp [changes,exceptions,hi]
  have hb := integer_bit hx.1 i
  unfold flipped
  simp only [hi']
  unfold nearest
  split_ifs <;> omega

theorem onFace {F : Finset (Fin I.m)} {x : Vec ℤ I.n} (hx : I.X.Qualifies I.w I.t x)
    (hr : I.reaches F 0 x) :
    I.X.Compatible I.J I.p I.coeff (I.flipped F) ∧ I.X.Face I.J (I.flipped F) (realVec x) :=
  bits_compatible I.computed_dependence hx.1 (I.matched hx hr)

theorem separated (h : I.result ∅ I.K miss) : I.X.MarginOne I.u I.w I.t (I.X.cutRow I.u I.J) := by
  apply cut_of_no_nearby I.close_computed
  rcases h with ⟨x,hx,_⟩|⟨_,h⟩
  · simp [miss] at hx
  intro x hx
  apply lt_of_not_ge
  intro he
  exact h x hx ⟨empty_subset _,by simpa [changes] using he⟩

end GroupOptimization.TrimodularIP.Nearby.Job
