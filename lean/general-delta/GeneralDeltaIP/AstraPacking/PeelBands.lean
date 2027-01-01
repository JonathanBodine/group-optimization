import GeneralDeltaIP.AstraPacking.Cost
import GeneralDeltaIP.AstraPacking.Safe

/-! # Sweeping strips from bottom to top

Start just below the lowest remaining essential height and stop at a safe
threshold at least one separation length above it. Discard the preceding
gap, which contributes only unmarked coefficients. Thus the number of
steps is itself controlled by the point-clip spacing estimate.
-/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraPacking.Word.Strips
open Finset Packing
open scoped Classical

variable {V G R : Type} [AddCommGroup G] [PartialOrder V] [Fintype V] [DecidableEq V]
  [Fintype G] [Fintype R] {f : V → G} {S : Set G} {H : AddSubgroup G}
  {X : R → Finset V} {w u : R → ℝ} {h : V → ℝ} {q L : ℕ}

def above (X : R → Finset V) (f : V → G) (H : AddSubgroup G) (h : V → ℝ)
    (a : ℝ) (i : R) := value f (X i ∩ cap h a) ∉ H

variable {z a b : ℝ}

omit [Fintype G] [Fintype R] in
theorem essentialAbove {i : R} (mark : above X f H h z i) :
    ∃ x, f x ∉ H ∧ z < h x := by
  by_contra! bad
  apply mark
  apply H.sum_mem
  intro x hx
  by_contra ne
  exact (bad x ne).not_gt (mem_cap.mp (mem_inter.mp hx).2)

omit [Fintype G] [Fintype R] in
theorem cover (za : z ≤ a) (ab : a ≤ b)
    (gap : ∀ x, f x ∉ H → z < h x → a < h x)
    (i : R) (mark : above X f H h z i) :
    value (fun x : band h a b ↦ f x) (trim _ (X i)) ∉ H ∨ above X f H h b i := by
  by_contra! bad
  apply mark
  rw [split za,split ab]
  have tail : value f (X i ∩ cap h b) ∈ H := not_not.mp bad.2
  refine H.add_mem (H.add_mem tail bad.1) (H.sum_mem ?_)
  intro x _
  obtain ⟨lo,hi⟩ := band_mem.mp x.property
  exact not_not.mp (fun ne ↦ hi.not_gt (gap x ne lo))

def length (q L : ℕ) := width q L + 1 + (2*(L : ℝ)+1) + width q L

theorem chooseStrip (groups : ContainsGroups S H) (card : Fintype.card G ≤ q)
    (mono : Monotone h) (feas : Feasible f h S q L)
    (start : Safe h f S H z) (ex : ∃ x, f x ∉ H ∧ z < h x) :
    ∃ x a b, f x ∉ H ∧ z < h x ∧ z ≤ a ∧ a < h x ∧ h x + 2*L < b ∧
      b-a ≤ length q L ∧ Safe h f S H a ∧ Safe h f S H b ∧
      ∀ y, f y ∉ H → z < h y → a < h y := by
  let F := univ.filter fun x ↦ f x ∉ H ∧ z < h x
  obtain ⟨v,hv⟩ := ex
  obtain ⟨x,hx,best⟩ := exists_min_image F h ⟨v,mem_filter.mpr ⟨mem_univ _,hv⟩⟩
  obtain ⟨ne,gt⟩ := (mem_filter.mp hx).2
  obtain ⟨a,la,ua,sa⟩ := enough feas groups card mono (h x - width q L - 1)
  obtain ⟨b,lb,ub,sb⟩ := enough feas groups card mono (h x + 2*L + 1)
  have lt : max z a < h x := max_lt gt (by linarith)
  have lower : Safe h f S H (max z a) := (max_choice z a).elim
    (fun e ↦ e.symm ▸ start) (fun e ↦ e.symm ▸ sa)
  refine ⟨x,max z a,b,ne,gt,le_max_left _ _,lt,by linarith,?_,lower,sb,?_⟩
  · unfold length; linarith [le_max_right z a]
  exact fun y hy up ↦ lt.trans_le (best y (mem_filter.mpr ⟨mem_univ _,hy,up⟩))

end GroupOptimization.GeneralDeltaIP.AstraPacking.Word.Strips
