import GeneralDeltaChallenges.Paper6Solver
import GeneralDeltaIP.Paper6.CompactMenu
import GeneralDeltaIP.Pricing.WeightsCode
import GroupOptimization.Graphic.GridProgram

/-! # Strongly polynomial reduction of the entire displayed price array -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Balance

open Finset GroupSFM GroupSFM.Machine GroupConstrainedIP FlowPrivate Terminals Flow.Tables
open Paper.S6.Compact Graphic.Grid TrimodularIP.PriceReduction
open scoped Classical

namespace Task

variable (J : Task) (g : ℕ)

def width := (∑ i, (J.T i).size) + 1
def entries := (J.s + 1) * J.width
def cap := 3 * J.width + 1
def cutoff := J.entries * bound (27*g) J.cap + 1
def scale := dilation (27*g) J.cap

theorem width_pos : 0 < J.width := Nat.succ_pos _
theorem entries_pos : 0 < J.entries := Nat.mul_pos (Nat.succ_pos _) J.width_pos

theorem fits (i) : (J.T i).size ≤ J.width :=
  (single_le_sum (f := fun j ↦ (J.T j).size) (fun _ _ ↦ Nat.zero_le _) (mem_univ i)).trans
    (Nat.le_succ _)

theorem length_le : J.s ≤ J.width := by
  have h := sum_le_sum (s := univ) (f := fun _ ↦ 1) fun i _ ↦ J.live i
  simpa [width] using h.trans (Nat.le_succ _)

def first : Pick J.T := fun i ↦ ⟨0,J.live i⟩

def idx (i : Fin J.s) (j : Fin (J.T i).size) : Fin J.entries :=
  Graphic.Grid.pack i.castSucc (j.castLE (J.fits i))

def atCell (r : Fin (J.s+1)) (t : Fin J.width) : ℤ :=
  if h : r.val < J.s then
    let i : Fin J.s := ⟨r.val,h⟩
    if e : t.val < (J.T i).size then (J.T i).c ⟨t.val,e⟩ else 0
  else 0

def prices (a : Fin J.entries) : ℤ := J.atCell (row a) (col a)

theorem read (i j) : J.prices (J.idx i j) = (J.T i).c j := by
  rw [prices,idx,row_pack,col_pack]
  simp [atCell]

def raw := rounded J.prices (J.cutoff g)

theorem preserves : Preserves J.prices (J.raw g) (bound (27*g) J.cap) := by
  intro b hb
  have h : ∑ i, |b i| < (J.cutoff g : ℤ) := by
    refine lt_of_le_of_lt (sum_le_sum (fun i _ ↦ hb i)) ?_
    simp [cutoff]
  rw [dotProduct_comm b,dotProduct_comm b]
  exact (rounded_spec J.prices J.entries_pos (show 0 < J.cutoff g from Nat.succ_pos _)).2 b h

def menu (i : Fin J.s) : Menu J.L.G :=
  reprice (J.T i) (J.first i) fun j ↦ J.scale g * J.raw g (J.idx i j)

theorem menu_exchange (ord : J.L.m ≤ g) (i) (ex : (J.T i).Exchange) :
    (J.menu g i).Exchange := by
  have size : Fintype.card J.L.G ≤ g := by
    rw [← Fintype.card_congr J.L.e,Fintype.card_fin]; exact ord
  exact Compact.exchange ex size (show 3*(J.T i).size + 1 ≤ J.cap by
    have := J.fits i; unfold cap; omega) (J.first i) _ _ (J.preserves g) _ (J.read i)

theorem comparison (x y : Pick J.T) :
    cost (J.menu g) x ≤ cost (J.menu g) y ↔ cost J.T x ≤ cost J.T y := by
  let key := fun (a : Pick J.T) i ↦ J.idx i (a i)
  let v a := count (key a) univ
  have plain (a) : v a ⬝ᵥ J.prices = cost J.T a := by
    unfold v
    rw [dot_count]
    simp [key,read,cost]
  have short (a) : (J.scale g : ℤ) * (v a ⬝ᵥ J.raw g) = cost (J.menu g) a := by
    unfold v
    rw [dot_count,Finset.mul_sum]
    rfl
  have small (a i) : 0 ≤ v a i ∧ v a i ≤ (J.s : ℤ) := by
    unfold v count
    refine ⟨Nat.cast_nonneg _,?_⟩
    exact_mod_cast (card_le_univ _).trans (Fintype.card_fin _).le
  have test := J.preserves g (v y - v x) (fun i ↦ by
    rw [Pi.sub_apply,abs_le]
    have a := small x i
    have b := small y i
    have c := J.length_le
    have h := bound_ge (27*g) J.cap
    unfold cap at h ⊢
    omega)
  have pos : 0 < (J.scale g : ℤ) := by unfold scale; exact_mod_cast dilation_pos (27*g) J.cap
  rw [← short x,← short y,mul_le_mul_iff_right₀ pos]
  rwa [sub_dotProduct,sub_dotProduct,plain,plain,sub_nonneg,sub_nonneg] at test

end Task
end GroupOptimization.GeneralDeltaIP.Paper.S6.Balance
