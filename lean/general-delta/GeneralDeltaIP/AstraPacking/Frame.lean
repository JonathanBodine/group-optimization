import GeneralDeltaIP.AstraPacking.Axes

/-! # Selecting axes among large one-sided roots

Two different root lines either already have a common head or tail, or
make a directed path. In the latter case use the shortcut and the second
edge. The shortcut costs one midpoint rounding.
-/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraPacking.Word
open Matrix Finset Gain
open scoped Classical

variable {N h n e b l : ℕ} {G : Type} [AddCommGroup G]
  {T : Matrix (Fin h) (Fin N) ℤ}
open Packing
variable {A : Arm G} {m q J : ℕ} {t s : Transfer} {z : G}
open private Motions.vanish from GeneralDeltaIP.Motions.Frame
open private Motions.midpoint from GeneralDeltaIP.Motions.Price

def large (A : Arm G) (m : ℕ) (t : Transfer) :=
  A.Can (((2*(2*m) : ℕ) : ℤ) • t)

def Axes.covers (D : Axes) (A : Arm G) (m : ℕ) :=
  ∀ t, Root t → large A m t → valid D.I t

private theorem third {a b : Fin 3} (ne : a ≠ b) :
    ∃ c, a ≠ c ∧ b ≠ c ∧ (∀ i, i = a ∨ i = b ∨ i = c) ∧
      ∀ x : Transfer, x 0 + x 1 + x 2 = 0 → x a + x b + x c = 0 := by
  have ex : ∃ c : Fin 3, a ≠ c ∧ b ≠ c ∧ (∀ i, i = a ∨ i = b ∨ i = c) := by
    revert a b
    decide
  obtain ⟨c,ha,hb,h⟩ := ex
  refine ⟨c,ha,hb,h,?_⟩
  intro x hx
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp at ne ha hb ⊢ <;> omega

private theorem path {a b : Fin 3} {e : ℤ} (he : e = 1 ∨ e = -1)
    (ne : a ≠ b) (rt : Root t) (rs : Root s) (ta : t a = e) (tb : t b = 0)
    (sa : s a = 0) (sb : s b = -e) (ht : large A m t) (hs : large A m s) :
    ∃ D : Axes, D.stock A m ∧ D.covers A m := by
  obtain ⟨c,ha,_,all,bal⟩ := third ne
  have tc := bal _ rt.2.1
  have sc := bal _ rs.2.1
  have ea : (t+s) a = e := by simp [ta,sa]
  have eb : (t+s) b = -e := by simp [tb,sb]
  have ec : (t+s) c = 0 := by simp only [Pi.add_apply]; omega
  have r : Root (t+s) := by
    refine ⟨?_,?_,?_⟩
    · intro i
      rcases all i with rfl|rfl|rfl
      · rw [ea]; rcases he with rfl|rfl <;> decide
      · rw [eb]; rcases he with rfl|rfl <;> decide
      · rw [ec]; decide
    · have := rt.2.1
      have := rs.2.1
      simp only [Pi.add_apply]
      omega
    · intro eq
      rw [eq,Pi.zero_apply] at ea
      omega
  let D := axes he ha r (Or.inr rs) ea ec sa (Or.inr (by omega))
  refine ⟨D,⟨?_,half hs⟩,?_⟩
  · apply Motions.midpoint ht hs
    change _ = (2 : ℤ) • (((2*m : ℕ) : ℤ) • (t+s))
    rw [Nat.cast_mul,Nat.cast_ofNat,← smul_add,mul_smul]
  · intro x rx _
    exact ⟨rx.2.1, by simp [keep,D,axes,rs.2.2]⟩

theorem frame (A : Arm G) (m : ℕ) : ∃ D : Axes, D.stock A m ∧ D.covers A m := by
  by_cases active : ∃ t, Root t ∧ large A m t
  · obtain ⟨t,rt,ht⟩ := active
    obtain ⟨p,b,tp,tb⟩ := rt.positions
    by_cases single : ∀ x, Root x → large A m x → x b = 0
    · have ne : p ≠ b := by rintro rfl; omega
      let D := axes (e := 1) (s := 0) (Or.inl rfl) ne rt (Or.inl rfl) tp tb rfl (Or.inl rfl)
      refine ⟨D, ⟨half ht,?_⟩, fun x rx hx ↦ ⟨rx.2.1,?_⟩⟩
      · simpa [D,axes] using can_zero A
      · simpa [keep,D,axes] using single x rx hx
    push Not at single
    obtain ⟨s,rs,hs,nz⟩ := single
    obtain ⟨_,a,_,sa⟩ := rs.positions
    have ne : a ≠ b := by rintro rfl; contradiction
    have nn : t a ≠ 0 := fun h ↦ rt.2.2 (Motions.vanish rt.2.1 ne h tb)
    have te : t a = 1 ∨ t a = -1 := by have := abs_le.mp (rt.1 a); omega
    by_cases same : s b = t a
    · let D := axes te ne rt (Or.inr rs) rfl tb sa (Or.inr same)
      exact ⟨D,⟨half ht,half hs⟩,fun x rx _ ↦ ⟨rx.2.1, by simp [keep,D,axes,rs.2.2]⟩⟩
    have := abs_le.mp (rs.1 b)
    exact path te ne rt rs rfl tb sa (by omega) ht hs
  exact ⟨empty, ⟨by simpa [empty] using can_zero A, by simpa [empty] using can_zero A⟩,
    fun t rt ht ↦ (active ⟨t,rt,ht⟩).elim⟩

end GroupOptimization.GeneralDeltaIP.AstraPacking.Word
