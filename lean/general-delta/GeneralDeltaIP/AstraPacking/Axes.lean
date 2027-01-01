import GeneralDeltaIP.AstraPacking.ManyMoves
import GeneralDeltaIP.Motions.Price

/-! # Integral trace coordinates on a face cut out by zero entries -/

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

structure Axes where
  I : Finset (Fin 3)
  t : Transfer
  s : Transfer
  rt : t = 0 ∨ Root t
  rs : s = 0 ∨ Root s
  basis : RootBasis t s ∨ RootBasis (-t) (-s) ∨ (t = 0 ∧ s = 0)
  α : Transfer →+ ℤ
  β : Transfer →+ ℤ
  expand : ∀ x, valid I x → α x • t + β x • s = x
  bound : ∀ J x, Box J x → |α x| ≤ (J : ℤ) ∧ |β x| ≤ (J : ℤ)

def Axes.stock (D : Axes) (A : Arm G) (r : ℕ) :=
  A.Can (((2*r : ℕ) : ℤ) • D.t) ∧ A.Can (((2*r : ℕ) : ℤ) • D.s)

def Axes.diag (D : Axes) (k : ℕ) := (k : ℤ) • (D.t + D.s)

theorem Axes.supply {D : Axes} (h : D.stock A m) : A.Can (D.diag m) := by
  apply Motions.midpoint h.1 h.2
  rw [Nat.cast_mul,Nat.cast_ofNat,← smul_add,mul_smul]
  rfl

theorem can_zero (A : Arm G) : A.Can 0 := by
  obtain ⟨u,h,e,_⟩ := zero A
  exact ⟨u,h,e⟩

theorem half (h : A.Can (((2*m : ℕ) : ℤ) • t)) : A.Can ((m : ℤ) • t) := by
  apply Motions.midpoint h (can_zero A)
  rw [add_zero,Nat.cast_mul,Nat.cast_ofNat,mul_smul]

def entry (e : ℤ) (a : Fin 3) : Transfer →+ ℤ where
  toFun x := e*x a
  map_zero' := by simp
  map_add' _ _ := by simp [mul_add]

def axes {a b : Fin 3} {e : ℤ} (he : e = 1 ∨ e = -1)
    (ne : a ≠ b) (rt : Root t) (rs : s = 0 ∨ Root s) (ta : t a = e) (tb : t b = 0)
    (sa : s a = 0) (sb : s = 0 ∨ s b = e) : Axes where
  I := if s = 0 then {b} else ∅
  t := t
  s := s
  rt := Or.inr rt
  rs := rs
  basis := by
    rcases he with rfl | rfl
    · exact Or.inl ⟨rt,rs,a,b,ne,ta,tb,sa,sb⟩
    refine .inr (.inl ⟨rt.neg, rs.imp (fun h ↦ by simp [h]) Root.neg, a,b,ne, ?_,?_,?_,?_⟩)
    · simp [ta]
    · simp [tb]
    · simp [sa]
    · rcases sb with h|h
      · left; simp [h]
      · right; simp [h]
  α := entry e a
  β := entry e b
  expand := by
    intro x hx
    apply sub_eq_zero.mp
    apply Motions.vanish _ ne
    · change e*x a * t a + e*x b * s a - x a = 0
      rw [ta,sa]
      rcases he with rfl|rfl <;> ring
    · change e*x a * t b + e*x b * s b - x b = 0
      rw [tb]
      rcases sb with z|hb
      · rw [hx.2 b (by simp [z])]
        ring
      rw [hb]
      rcases he with rfl|rfl <;> ring
    · have ht := rt.2.1
      have hs : s 0 + s 1 + s 2 = 0 := rs.elim (fun h ↦ by simp [h]) (fun h ↦ h.2.1)
      have xx := hx.1
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply,smul_eq_mul]
      linear_combination (entry e a x) * ht + (entry e b x) * hs - xx
  bound := by
    intro J x hx
    rcases he with rfl|rfl <;> simpa [entry] using And.intro (hx a) (hx b)

def empty : Axes where
  I := univ
  t := 0
  s := 0
  rt := Or.inl rfl
  rs := Or.inl rfl
  basis := Or.inr (Or.inr ⟨rfl,rfl⟩)
  α := 0
  β := 0
  expand x hx := by
    have eq : x = 0 := funext fun i ↦ hx.2 i (mem_univ _)
    simp [eq]
  bound := by simp

end GroupOptimization.GeneralDeltaIP.AstraPacking.Word
