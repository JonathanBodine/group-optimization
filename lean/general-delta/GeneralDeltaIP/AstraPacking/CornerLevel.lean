import GeneralDeltaIP.AstraPacking.Corner
import GeneralDeltaIP.CornerReduction.Threshold
import GeneralDeltaIP.OrderPorts.Corners

/-! # Theorem 17.3. A threshold cut of label outside the subgroup -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.AstraPacking.Word
open Finset Matrix Packing Assembly Gain
open scoped Classical

open StarRefinement OrderPort

namespace BookCut

variable {G I V : Type} [AddCommGroup G] {a v q : ℕ}
    {P : Book I a G} {D : Graph v a} {S : Set G} {H : AddSubgroup G}

theorem vertex [Fintype I] (D : Graph v a) {z : Fin a → ℤ} {τ : I → G}
    (ok : ∀ i, (P.entry i).allow (P.read z i) (τ i)) (nz : ∑ i, τ i ∉ H) :
    Nonempty (Fin v) := by
  obtain ⟨i, _, hi⟩ := exists_ne_zero_of_sum_ne_zero
    (show ∑ i, τ i ≠ 0 from fun e ↦ nz (e.symm ▸ H.zero_mem))
  cases eq : P.slot i with
  | empty =>
    have h := ok i
    rw [Slots.read, eq] at h
    exact (hi ((P.entry i).trivial _ h)).elim
  | single e => exact ⟨D.tail e⟩
  | triple f => exact ⟨D.tail (f 0)⟩

/-- The ports used for the geometric identity only need to allow zero. -/
theorem reading (hs : P.Shape (.cographic v D)) (base : Fin v) (p : Fin v → ℤ) (i : I) :
    P.read (tension D p) i = Corner.delta (p ∘ corners D base (P.slot i)) := by
  let Q : Ports I a 1 := ⟨P.slot, fun _ _ ↦ 0, fun _ t ↦ t = 0⟩
  have impossible (x) (hx : Q.Feasible (.cographic v D) x) : False := by
    obtain ⟨j, ne⟩ := hx.2.2
    exact ne (hx.2.1 j)
  have valid : Q.Valid (.cographic v D) 0 (fun _ ↦ False) := by
    refine ⟨hs, P.distinct, P.apart, P.cover, fun _ ↦ rfl, ?_, ?_,
      fun _ h ↦ h.elim, fun x hx ↦ (impossible x hx).elim, ?_⟩
    · intro _ s t h g
      exact (congrArg₂ (· + ·) (show s = 0 from h) (show t = 0 from g)).trans (add_zero _)
    · intro j t h
      rw [show t = 0 from h]
      exact P.fits j _ _ (P.entry j).zero
    intro m x hx _
    by_contra! h
    exact impossible _ (hx ⟨0, h⟩)
  exact funext (read_tension valid base p i)

theorem rule [Fintype I] (hs : P.Shape (.cographic v D)) (base : Fin v)
    (hr : P.Rule (.cographic v D) q S) :
    CornerRule P.entry (fun i ↦ corners D base (P.slot i)) q S := by
  intro p b request
  refine hr (tension D p) b ⟨p, fun _ ↦ rfl⟩ (fun i ↦ ?_)
  rw [reading hs base]
  exact request i

open Packing.Corner
open private level from GeneralDeltaIP.CornerReduction.Threshold

variable [Fintype I] [Fintype V] [DecidableEq V]

theorem threshold (T : I → Page G) (c : I → Fin 3 → V) (p : V → ℤ) (a : I → G)
    (ok : ∀ i, (T i).allow (delta (p ∘ c i)) (a i)) (nz : ∑ i, a i ∉ H) :
    ∃ (S : Finset V) (b : I → G), (∀ i, (T i).allow (trace (c i) S) (b i)) ∧
      (∑ i, b i) ∉ H ∧ ∀ i, delta (p ∘ c i) ∈ (T i).high → trace (c i) S ∈ (T i).high := by
  choose t ht using fun i ↦ level p (c i) ((T i).small _ _ (ok i))
  have mem : ∀ i ∈ univ, t i ∈ univ.image t := fun i hi ↦ mem_image_of_mem _ hi
  rw [← sum_fiberwise_of_maps_to mem] at nz
  have hit : ∃ u ∈ univ.image t, (∑ i ∈ univ.filter (fun i ↦ t i = u), a i) ∉ H := by
    by_contra! h
    exact nz (H.sum_mem h)
  obtain ⟨u,_,hu⟩ := hit
  refine ⟨univ.filter (fun x ↦ u ≤ p x), fun i ↦ if t i = u then a i else 0, ?_, ?_, ?_⟩
  · intro i
    dsimp only
    rw [ht]
    split
    · exact ok i
    exact (T i).zero
  · simpa [sum_filter] using hu
  intro i hi
  rw [ht]
  split
  · exact hi
  exact (T i).free

end BookCut

end GroupOptimization.GeneralDeltaIP.AstraPacking.Word
