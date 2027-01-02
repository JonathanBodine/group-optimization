import TrimodularIP.Reduction.SmallMatrix
import GroupOptimization.Circuits.Bound

/-!
# A bounded sign-preserving vector in a column space

We apply the circuit decomposition of Paper II, retaining each summand
once and dropping its positive weight. This is an existence proof.
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.Short

open Matrix Circuits Finset
open scoped Classical

variable {ι κ : Type} {n r : ℕ}

def unweighted (l : List (Term ι)) : ι → ℤ := (l.map Term.dir).sum

theorem sum_sign {l : List (Term ι)} {z : ι → ℝ}
    (h : ∀ t ∈ l, Conforms (realVec t.dir) z) (i : ι) :
    (0 ≤ z i → 0 ≤ unweighted l i) ∧
    (z i < 0 → unweighted l i ≤ 0 ∧ (unweighted l i = 0 → total l i = 0)) := by
  induction l with
  | nil => simp [unweighted]
  | cons t l ih =>
    have hx := h t List.mem_cons_self i
    have ht := ih fun u hu ↦ h u (List.mem_cons_of_mem _ hu)
    have he : unweighted (t :: l) i = t.dir i + unweighted l i := by simp [unweighted]
    rw [he]
    constructor
    · intro hz
      have ha : 0 ≤ realVec t.dir i := by
        rcases hz.eq_or_lt with h₀|h₀
        · rw [hx.1 h₀.symm]
        exact nonneg_of_mul_nonneg_left hx.2 h₀
      exact add_nonneg (by exact_mod_cast (show 0 ≤ (t.dir i:ℝ) from ha)) (ht.1 hz)
    · intro hz
      have ha : realVec t.dir i ≤ 0 := nonpos_of_mul_nonneg_left hx.2 hz
      have ha' : t.dir i ≤ 0 := by exact_mod_cast (show (t.dir i:ℝ) ≤ 0 from ha)
      obtain ⟨hb,hc⟩ := ht.2 hz
      refine ⟨by omega,fun hp ↦ ?_⟩
      rw [total_cons,Pi.add_apply,hc (by omega)]
      have he' : t.dir i = 0 := by omega
      simp [Term.value,he']

variable [Fintype ι] {A : Matrix ι (Fin n) ℤ}

theorem sum_size (hf : Full A) {l : List (Term ι)}
    (h : ∀ t ∈ l, Circuit (columns A) t.dir) :
    realVec (unweighted l) ∈ columns A ∧
    ∀ i, (unweighted l i).natAbs ≤ l.length * height A := by
  induction l with
  | nil =>
    simp [unweighted]
  | cons t l ih =>
    have hx := h t List.mem_cons_self
    obtain ⟨hb,hc⟩ := ih fun u hu ↦ h u (List.mem_cons_of_mem _ hu)
    have he : unweighted (t :: l) = t.dir + unweighted l := by simp [unweighted]
    constructor
    · have e : realVec (unweighted (t :: l)) = realVec t.dir + realVec (unweighted l) := by
        ext i
        simp [he]
      rw [e]
      exact Submodule.add_mem _ hx.elementary.mem hb
    intro i
    rw [he,Pi.add_apply,List.length_cons,Nat.succ_mul]
    exact (Int.natAbs_add_le _ _).trans ((Nat.add_le_add (circuit_of_frame hf hx i)
      (hc i)).trans_eq (Nat.add_comm _ _))

theorem short_image (hf : Full A) (x : Fin n → ℤ) :
    ∃ y : ι → ℤ, realVec y ∈ columns A ∧
      (∀ i, (y i).natAbs ≤ n * height A) ∧
      ∀ i, 0 ≤ y i ↔ 0 ≤ (A *ᵥ x) i := by
  obtain ⟨l,h⟩ := decomposition (stable_columns A) (x := realVec (A *ᵥ x))
    (by rw [realVec_mulVec]; exact ⟨_,rfl⟩)
  obtain ⟨hy,hb⟩ := sum_size hf (l := l) (fun t ht ↦ (h.terms t ht).2.1)
  refine ⟨unweighted l,hy,fun i ↦ (hb i).trans (Nat.mul_le_mul_right _
    (h.bound.trans_eq hf.dim)),fun i ↦ ?_⟩
  have hs := sum_sign (l := l) (z := realVec (A *ᵥ x)) (fun t ht ↦ (h.terms t ht).2.2) i
  constructor
  · intro hh
    by_contra! hn
    have hn' : realVec (A *ᵥ x) i < 0 := by simpa using hn
    obtain ⟨hle,he⟩ := hs.2 hn'
    have hz := he (le_antisymm hle hh)
    rw [h.sum] at hz
    exact hn'.ne hz
  · intro hh
    exact hs.1 (by simpa using hh)

end GroupOptimization.TrimodularIP.Short
