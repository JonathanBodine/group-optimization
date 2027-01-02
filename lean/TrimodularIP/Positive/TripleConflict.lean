import TrimodularIP.Positive.Conflict

/-!
# A single patch from all ordered triples (§10, Step 4)

For a proposed link, choose a third site and put the unit coefficient
on the first endpoint. This makes the hit inequality read 5/6 ≤ 1/3.
The same family of midpoints also excludes joint covers.
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.Positive

open Circuits Matrix Sites Representatives Marked Negative Finset Function
open scoped Classical

variable {ι κ : Type} {n : ℕ} {D : Matrix ι (Fin n) ℤ} {F : Matrix κ (Fin n) ℝ}
  {γ : Fin n → ℤ} {j : κ} {L : (Fin n → ℝ) →ₗ[ℝ] ℝ}
  {S P : Set ι} {I U : Finset ι} {ℓ : ι → ℝ} {δ b : ℝ}
  {p k l : ι} {x : Fin n → ℝ}

/-- The scalar link inequality is three times the hit inequality. -/
theorem Fiber.midpoint_no_link (h : Fiber D F P U (midpointAt p k l) x)
    (hp : p ∈ U) (hk : k ∈ U) (hl : l ∈ U)
    (hpk : p ≠ k) (hpl : p ≠ l) (hkl : k ≠ l) : ¬ Link D F P U p k := by
  intro link
  have he := link x h.onFace h.slab
  rw [h.mid_height hp hk hl,h.readings p hp,h.readings k hk] at he
  norm_num [midpointAt,single,hpk,hpk.symm,hpl,hkl] at he

variable [Fintype ι] [Fintype κ]

/-- A single patch containing the ordered triple witnesses and the listed
units violates the local obstruction as soon as its site set is large enough. -/
theorem Context.triple_conflict (h : Context D F γ j S I L ℓ δ)
    {m : ℕ} (hf : FiniteAt m) (hu : U ⊆ I) (hsize : m < U.card)
    (hthree : 3 ≤ U.card) (hb : 0 < b)
    (hc : (U.card:ℝ)^3 * b + U.card * δ < 1/12)
    (ht : ∀ p ∈ U, ∀ k ∈ U, ∀ l ∈ U, p ≠ k → p ≠ l → k ≠ l →
      TriplePoint D F S I ℓ b p k l) : False := by
  obtain ⟨Q,hw,hfee,hwit⟩ := triple_supports (D := D) (F := F) (S := S) (I := I)
    h.loss.nonneg hb.le U
  obtain ⟨P,hsub,_,_,hpatch⟩ := h.patch hu hw (by linarith)
  have mid (p) (hp : p ∈ U) (k) (hk : k ∈ U) (l) (hl : l ∈ U)
      (hpk : p ≠ k) (hpl : p ≠ l) (hkl : k ≠ l) :
      ∃ y, Fiber D F P U (midpointAt p k l) y := by
    obtain ⟨y,hy,ho⟩ := hwit p hp k hk l hl (ht p hp k hk l hl hpk hpl hkl)
    exact ⟨y,hy.down hu (ho.mono hsub)⟩
  rcases hf hpatch hsize with ⟨p,hp,k,hk,hpk,link⟩|⟨p,hp,k,hk,l,hl,hpk,hpl,hkl,joint⟩
  · obtain ⟨l,hl,hn⟩ := exists_mem_notMem_of_card_lt_card
      (show ({p,k} : Finset ι).card < U.card by simp [hpk]; omega)
    simp only [mem_insert,mem_singleton,not_or] at hn
    obtain ⟨y,hy⟩ := mid p hp k hk l hl hpk (Ne.symm hn.1) (Ne.symm hn.2)
    exact hy.midpoint_no_link hp hk hl hpk (Ne.symm hn.1) (Ne.symm hn.2) link
  obtain ⟨y,hy⟩ := mid p hp k hk l hl hpk hpl hkl
  exact hy.no_joint hp hk hl hpk hpl hkl rfl joint

end GroupOptimization.TrimodularIP.Positive
