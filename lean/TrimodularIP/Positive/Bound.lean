import TrimodularIP.Positive.Conflict

/-!
# An absolute bound for the cheap part of a gain-one packing
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.Positive

open Circuits Matrix Sites Representatives Marked Negative Finset Function
open scoped Classical

variable {ι κ τ : Type} {n : ℕ} {D : Matrix ι (Fin n) ℤ} {F : Matrix κ (Fin n) ℝ}
  {γ : Fin n → ℤ} {v y z : Fin n → ℝ} {j : κ} {L : (Fin n → ℝ) →ₗ[ℝ] ℝ}

variable {S : Set ι} {J A : Finset ι}

variable [Fintype ι] [Fintype κ] {I : Finset ι} {q : Fin n → ℤ} {m : κ → ℤ}

variable [Fintype τ] {r : τ → Fin n → ℤ} {w : τ → ℝ} {B C : Finset τ} {f : τ → ι}

variable {P : Set ι} {u : ι ⊕ κ → ℤ} {ℓ : ι → ℝ} {δ b M : ℝ} {d : ℤ} {p k l : ι}

variable {R m : ℕ}

def pairTail (R : ℕ) (b : ℝ) := 6 * (Batching.formBound R + 12/(b/4))
def tripleTail (M b : ℝ) := 2 * (M + 12/b)

omit [Fintype κ] in
theorem Family.mass_all (h : Family D F γ j r B S I f) (w : τ → ℝ) :
    mass w B f I = ∑ i ∈ B, w i := by
  have he : B = univ.filter (fun i ↦ i ∈ B ∧ f i ∈ I) := by
    ext i
    simp only [mem_filter,mem_univ,true_and]
    exact ⟨fun hi ↦ ⟨hi,h.site i hi⟩,And.left⟩
  rw [mass,← sum_filter,← he]

theorem Family.tails (h : Family D F γ j r B S I f)
    (hc : Context D F γ j S I L ℓ δ) (ha : Anchors)
    (hm : MassData D F γ L z) (hI : IntegralWeightBound D F γ R)
    (hM : Controls D F j L z M) (hp : Packing D z r w)
    (hb : 0 < b) (hb' : b < 1/12) (hd : 0 ≤ δ) (hδ : 48 * δ ≤ b) :
    Tails w B f I (PairPoint D F S I ℓ (b/4)) (TriplePoint D F S I ℓ b)
      (pairTail R b) (tripleTail M b) := by
  refine ⟨hp.nonneg,?_,?_,?_⟩
  · intro p
    have he : univ.filter (fun i ↦ i ∈ B ∧ f i ∈ ({p}:Finset ι)) =
        B.filter (fun i ↦ f i = p) := by ext; simp
    rw [mass,← sum_filter,he]
    exact h.site_cap hp hm.feasible p
  · intro p hi J hj hn hbad
    exact h.pair_tail hc ha hm hI hd (by positivity) (by linarith) (by linarith) hp hi hj hn hbad
  intro p hi k hk hne hf J hj hn hn' hbad
  exact h.triple_tail hc ha hm hM hd hb hb' (by linarith) hp hi hk hne hf hj hn hn' hbad

def cheapBound (R : ℕ) (M b : ℝ) (m : ℕ) :=
  max (M + 1) (budget (pairTail R b) (tripleTail M b) (m+1))


theorem Family.bound (h : Family D F γ j r B S I f)
    (ha : Anchors) (hf : FiniteAt m)
    (hm : MassData D F γ L z) (hI : IntegralWeightBound D F γ R)
    (hM : Controls D F j L z M) (hp : Packing D z r w)
    (hMn : 0 ≤ M) (hb : 0 < b) (hb' : b < 1/12) (hd : 0 ≤ δ) (hδ : 48 * δ ≤ b)
    (hcost : ((m:ℝ)+1)^2 * b + ((m:ℝ)+1)^3 * b + ((m:ℝ)+1)*δ < 1/12)
    (hcheap : ∀ i ∈ B, L (realVec (r i)) ≤ δ) :
    ∑ i ∈ B, w i ≤ cheapBound R M b m := by
  by_contra! hg
  obtain ⟨hh,hh'⟩ := max_lt_iff.mp hg
  obtain ⟨ℓ,hℓ,hℓ'⟩ := loss_row hm.rows hm.price
  have hc : Context D F γ j S I L ℓ δ := by
    refine ⟨h.data,⟨hℓ,hℓ'⟩,hm.excluded,h.expensive hp hm.feasible hM hh,?_⟩
    intro i hi
    obtain ⟨k,hk,rfl⟩ := h.listed _ hi
    exact ⟨_,h.unit k hk,hcheap k hk⟩
  have ht := h.tails hc ha hm hI hM hp hb hb' hd hδ
  have h₁ : 0 ≤ pairTail R b := by unfold pairTail Batching.formBound; positivity
  have h₂ : 0 ≤ tripleTail M b := by unfold tripleTail; positivity
  obtain ⟨U,hu,hs,ho⟩ := ht.select h₁ h₂ (m+1) (by rw [h.mass_all];exact hh')
  apply hc.conflict hf hu (by omega) hb _ ho
  rwa [hs,Nat.cast_add,Nat.cast_one]

theorem parameters (m : ℕ) :
    ∃ b δ : ℝ, 0 < b ∧ b < 1/12 ∧ 0 < δ ∧ 48 * δ ≤ b ∧
      ((m:ℝ)+1)^2 * b + ((m:ℝ)+1)^3 * b + ((m:ℝ)+1)*δ < 1/12 := by
  let α := ((m:ℝ)+1)^2 + ((m:ℝ)+1)^3 + ((m:ℝ)+1)
  let b := 1 / (24 * (α + 1))
  have h₀ : 0 < α := by unfold α; positivity
  have hb : 0 < b := by unfold b; positivity
  have he : b * (24 * (α + 1)) = 1 := one_div_mul_cancel (by positivity)
  refine ⟨b,b/48,hb,?_,by positivity,by linarith,?_⟩
  · nlinarith
  unfold α at he
  linarith [mul_nonneg (show (0:ℝ) ≤ m+1 by positivity) hb.le]

end GroupOptimization.TrimodularIP.Positive
