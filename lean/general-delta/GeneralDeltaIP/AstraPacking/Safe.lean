import GeneralDeltaIP.AstraPacking.Companions

/-! # A safe threshold at a bounded distance above any prescribed height -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraPacking.Word.Strips
open Finset Packing
open scoped Classical

variable {V G R : Type} [AddCommGroup G] [PartialOrder V] [Fintype V] [DecidableEq V]
  [Fintype G] [Fintype R] {f : V → G} {S : Set G} {H : AddSubgroup G}
  {X : R → Finset V} {w u : R → ℝ} {h : V → ℝ} {q L : ℕ}

def count (q : ℕ) := q*(2*q+1)
def width (q L : ℕ) : ℝ := count q * (2*(L : ℝ)+1)

theorem enough (feas : Feasible f h S q L) (groups : ContainsGroups S H)
    (card : Fintype.card G ≤ q) (mono : Monotone h) (z : ℝ) :
    ∃ t, z ≤ t ∧ t ≤ z + width q L ∧ Safe h f S H t := by
  let p (i : Fin (count q)) := z + (i.val : ℝ) * (2*(L : ℝ)+1)
  have gap {i j} (ne : i < j) : p i + 2*L < p j := by
    have le : (i.val : ℝ)+1 ≤ j.val := by exact_mod_cast (show i.val+1 ≤ j.val from ne)
    have h := mul_le_mul_of_nonneg_right le (show 0 ≤ 2*(L : ℝ)+1 by positivity)
    unfold p; linarith
  have distant (i j) (ne : i ≠ j) : 2*(L : ℝ) < |p i - p j| := by
    apply lt_abs.mpr
    rcases lt_or_gt_of_ne ne with h|h
    · right;linarith [gap h]
    · left;linarith [gap h]
  obtain ⟨g,_,many⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to (s := univ)
    (t := univ) (f := fun i ↦ value f (cap h (p i))) (n := 2*q+1)
    (fun _ _ ↦ mem_univ _) univ_nonempty (by
      rw [card_univ,card_univ,Fintype.card_fin]
      exact Nat.mul_le_mul_right _ card)
  let B := univ.filter fun i ↦ value f (cap h (p i)) = g
  change 2*q+1 ≤ B.card at many
  have same (i) (hi : i ∈ B) : value f (cap h (p i)) = g := (mem_filter.mp hi).2
  have mem := repeated (Y := fun i ↦ cap h (p i)) groups feas card
    (show Fintype.card G ≤ B.card by omega) (fun i _ ↦ threshold mono _)
    (fun i _ j _ ne ↦ distant i j ne) same
  let F := B.orderEmbOfFin rfl
  let mid : Fin B.card := ⟨q,by omega⟩
  let y := F mid
  refine ⟨p y,le_add_of_nonneg_right (by positivity),?_,?_⟩
  · unfold width p
    gcongr
    exact Nat.le_of_lt y.isLt
  have eq : value f (cap h (p y)) = g := same y (B.orderEmbOfFin_mem rfl mid)
  refine ⟨eq.symm ▸ mem,?_⟩
  intro a b U clip side
  rw [eq]
  let n := Fintype.card G - 1
  have pos := Fintype.card_pos (α := G)
  have len : n+1 = Fintype.card G := by unfold n; omega
  have give (s : Fin n → Fin B.card) (inj : Function.Injective s)
      (away : ∀ i, b+2*L < p (F (s i)) ∨ p (F (s i)) + 2*L < a) :
      value f U - g ∈ S :=
    subtract feas card mono clip len (fun i ↦ p (F (s i)))
      (fun i _ j _ ne ↦ distant _ _ ((F.injective.comp inj).ne ne)) away
      (fun i ↦ same _ (B.orderEmbOfFin_mem rfl (s i)))
  rcases side with low|high
  · let s : Fin n → Fin B.card := fun i ↦ ⟨q+1+i.val,by omega⟩
    refine give s (fun i j e ↦ Fin.ext (by have he := congrArg Fin.val e; simp [s] at he; exact he)) ?_
    intro i
    have ge : p y + 2*L < p (F (s i)) :=
      gap (F.strictMono (show mid < s i from Fin.mk_lt_mk.mpr (by omega)))
    left; linarith
  · let s : Fin n → Fin B.card := fun i ↦ ⟨i.val,by omega⟩
    refine give s (fun i j e ↦ Fin.ext (congrArg (Fin.val (n := B.card)) e)) ?_
    intro i
    have ge : p (F (s i)) + 2*L < p y :=
      gap (F.strictMono (show s i < mid from Fin.mk_lt_mk.mpr (by omega)))
    right; linarith

end GroupOptimization.GeneralDeltaIP.AstraPacking.Word.Strips
