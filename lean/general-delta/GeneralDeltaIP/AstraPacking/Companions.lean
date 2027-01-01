import GeneralDeltaIP.AstraPacking.Separated

/-! # Subtracting the label of a remote threshold by adding its companions -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraPacking.Word.Strips
open Finset Packing
open scoped Classical

variable {V G R : Type} [AddCommGroup G] [PartialOrder V] [Fintype V] [DecidableEq V]
  [Fintype G] [Fintype R] {f : V → G} {S : Set G} {H : AddSubgroup G}
  {X : R → Finset V} {w u : R → ℝ} {h : V → ℝ} {q L : ℕ}

def cap (h : V → ℝ) (a : ℝ) : Finset V := univ.filter fun x ↦ a < h x

@[simp] theorem mem_cap {x : V} {a : ℝ} : x ∈ cap h a ↔ a < h x := by simp [cap]

theorem threshold (mono : Monotone h) (a : ℝ) : Clip h a a (cap h a) :=
  ⟨fun _ hx _ le ↦ mem_cap.mpr ((mem_cap.mp hx).trans_le (mono le)),
    fun _ h ↦ (mem_cap.mp h).le,fun _ h ↦ le_of_not_gt (mt mem_cap.mpr h)⟩

def Safe (h : V → ℝ) (f : V → G) (S : Set G) (H : AddSubgroup G) (t : ℝ) : Prop :=
  value f (cap h t) ∈ H ∧ ∀ a b U, Clip h a b U → b ≤ t ∨ t ≤ a →
    value f U - value f (cap h t) ∈ S

variable {a b : ℝ} {U : Finset V}

theorem subtract (feas : Feasible f h S q L) (card : Fintype.card G ≤ q) (mono : Monotone h)
    (clip : Clip h a b U) {n : ℕ} (eq : n+1 = Fintype.card G)
    (p : Fin n → ℝ) (sep : Spaced univ p L)
    (away : ∀ i, b + 2*L < p i ∨ p i + 2*L < a) {g : G}
    (same : ∀ i, value f (cap h (p i)) = g) :
    value f U - g ∈ S := by
  let left := fun i : Option (Fin n) ↦ Option.elim i a p
  let right := fun i : Option (Fin n) ↦ Option.elim i b p
  let F := fun j : Option (Fin n) ↦ Option.elim j U (fun i ↦ cap h (p i))
  have size : Fintype.card (Option (Fin n)) ≤ q := by simpa [eq] using card
  have hs : Separate left right L := by
    rintro (_ | i) (_ | j) ne
    · exact (ne rfl).elim
    · exact away j
    · exact (away i).symm
    have h := lt_abs.mp (sep i (mem_univ _) j (mem_univ _) (mt (congrArg some) ne))
    change p i + _ < p j ∨ p j + _ < p i
    rcases h with h|h
    · right;linarith
    · left;linarith
  have good := feas size left right F (fun i ↦ by
    cases i with
    | none => exact clip
    | some i => exact threshold mono _) hs
  have kill : n • g = -g := by
    apply eq_neg_of_add_eq_zero_left
    rw [← succ_nsmul,eq,card_nsmul_eq_zero]
  rw [Fintype.sum_option] at good
  simpa [F,same,kill,sub_eq_add_neg] using good

end GroupOptimization.GeneralDeltaIP.AstraPacking.Word.Strips
