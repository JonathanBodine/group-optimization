import GeneralDeltaIP.PortTree.Project
import GeneralDeltaIP.PortTree.Small

/-! # Feasible offers and reversible corrections at a node -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Packing.Hub

open Finset Matrix GroupConstrainedIP Gain Assembly
open scoped Classical

variable {N b k : ℕ} {S : SignedTree N b k} (H : Hub S)

variable {n : ℕ} (ρ : Coordinates N k ≃ Fin n)

def tag : Fin N ⊕ Fin k → Fin 3 → Fin n
  | .inl a, _ => ρ (.inl a)
  | .inr j, i => ρ (.inr (j,i))

def ports : Ports (Fin N ⊕ Fin k) (S.cols H.u) n where
  slot := H.slot
  tag := tag ρ
  allow r t := (∃ x, (H.slot r).trace x = t) ∧ ∃ w, H.Offer r w ∧ H.report r w = t

def exceptional := univ.filter H.Bad

def discard : Finset (Fin n) := H.exceptional.biUnion fun r ↦ univ.image (tag ρ r)

theorem allow_zero (r) : (H.ports ρ).allow r 0 :=
  ⟨⟨0, slot_zero _⟩, 0, Offer.zero _ _, H.report_zero _⟩

theorem allow_add (r) (s t : Transfer) (hs : (H.ports ρ).allow r s)
    (ht : (H.ports ρ).allow r t) : (H.ports ρ).allow r (s + t) := by
  obtain ⟨⟨x, hx⟩, w, hw, hs⟩ := hs
  obtain ⟨⟨y, hy⟩, v, hv, ht⟩ := ht
  exact ⟨⟨x+y, by rw [slot_add, hx, hy]⟩, w+v, hw.add hv, by rw [report_add, hs, ht]⟩

variable {H ρ} {h e K : ℕ} {T : Matrix (Fin h) (Fin N) ℤ}
  {E : Matrix (Fin e) (Fin n) ℤ}

theorem realization {z : Fin (S.cols H.u) → ℤ}
    (good : (H.ports ρ).Feasible (S.display H.u) z) :
    ∃ w, H.Compatible z w ∧ ∀ r, H.Offer r (w r) := by
  choose w hw eq using fun r ↦ (good.2.1 r).2
  exact ⟨w, ⟨good.1, fun r ↦ (hw r).1.1, eq⟩, hw⟩

theorem nontrivial (extn : TreeExtension T S E ρ H.J) (z)
    (good : (H.ports ρ).Feasible (S.display H.u) z) :
    ∃ r, (H.ports ρ).Paid r ((H.ports ρ).read z r) := by
  obtain ⟨w, c, hw⟩ := realization good
  by_contra! hpaid
  apply c.nonzero extn good.2.2
  funext a
  let r := H.owner a
  have rev : (H.ports ρ).allow r (- (H.ports ρ).read z r) := by
    by_contra hn
    exact hpaid r ⟨good.2.1 r, hn⟩
  obtain ⟨v, hv, he⟩ := rev.2
  exact (hw r).free hv (by rw [c.matchAt]; exact he) a

theorem corrected {m : ℕ} {z : Fin m → Fin (S.cols H.u) → ℤ}
    {w : Fin m → Family N k} (c : ∀ j, H.Compatible (z j) (w j))
    (hw : ∀ j r, H.Offer r (w j r)) {r} {t : Transfer}
    (free : (H.ports ρ).Free r t) (tiny : Tiny ((∑ j, (H.ports ρ).read (z j) r) + t))
    (a : Fin N) : ∑ j, w j r (.inl a) ≤ 1 := by
  obtain ⟨v, hv, he⟩ := free.1.2
  obtain ⟨v', hv', he'⟩ := free.2.2
  have zero := hv.free hv' (by rw [he, he']) a
  have offer := (Offer.sum univ (fun j ↦ w j r) (fun j ↦ hw j r)).add hv
  have small := offer.small (by
    rw [report_add, he, report_sum]
    simp_rw [fun j ↦ (c j).matchAt r]
    exact tiny) a
  simpa [sum_apply, zero] using small

theorem limit (tree : SignedModel T S) (extn : TreeExtension T S E ρ H.J)
    (lim : PackLimit T H.F K) (m : ℕ) (z : Fin m → Fin (S.cols H.u) → ℤ)
    (good : ∀ j, (H.ports ρ).Feasible (S.display H.u) (z j))
    (small : ∀ r, ∃ t, (H.ports ρ).Free r t ∧
      Tiny ((∑ j, (H.ports ρ).read (z j) r) + t)) : m ≤ K := by
  choose w c hw using fun j ↦ realization (good j)
  let f : Fin m → Fin N → ℤ := fun j ↦ H.join (w j) ∘ Sum.inl
  have load (a) : ∑ j, f j a ≤ 1 := by
    obtain ⟨t, free, tiny⟩ := small (H.owner a)
    exact corrected c hw free tiny a
  apply lim m f _ load
  intro j
  refine ⟨(c j).on, ?_, (c j).project tree, (c j).nonzero extn (good j).2.2⟩
  intro a
  have pos (j) : 0 ≤ f j a := (hw j (H.owner a)).1.2 a
  have le := (single_le_sum (f := fun j ↦ f j a) (fun i _ ↦ pos i) (mem_univ j)).trans (load a)
  have := pos j
  omega

end GroupOptimization.GeneralDeltaIP.Packing.Hub
