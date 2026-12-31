import GeneralDeltaIP.CliquePoleWires.Basic
import GeneralDeltaIP.CliqueArrange.Basic

/-! # Preserving the protected readings while setting the branch prices -/

namespace GroupOptimization.GeneralDeltaIP.Clique

open Relations Signed
open scoped Classical

namespace PoleWires

variable {E M : Type} {k m : ℕ} {X : Space E} {t : E → E}
    {f : Bits E →ₗ[ZMod 2] Bits M} {g : Bits E →ₗ[ZMod 2] Bits (Fin k)}
    {R Y D : Set M} {I : Set E} {S : Set (M ⊕ E)} {F : Set (Hub Y k)}
    {q : F → E} {r : Poles S F m → M} {L : Poles S F m → Set (M ⊕ E)}

theorem ordinary (h : Layout X t f g R Y D I S F q r L) (hm : 5 ≤ m)
    {j : Poles S F m} {x : M} (hx : Sum.inl x ∈ L j) :
    x ∈ R ∧ (x ∈ D → ∃ s : S, j = .inl s ∧ x = r (.inl s)) := by
  have other : ∃ i : Poles S F m, j ≠ i := by
    let i : Poles S F m := .inr (.inr ⟨0,by omega⟩)
    let l : Poles S F m := .inr (.inr ⟨1,by omega⟩)
    have ne : i ≠ l := by simp [i,l]
    by_cases eq : j = i
    · exact ⟨l,eq.symm ▸ ne⟩
    exact ⟨i,eq⟩
  obtain ⟨i,ne⟩ := other
  have int : I = Placing.interior (sees X t f R) (Sum.inr '' I) := by
    ext c
    refine ⟨fun hc ↦ .inl ⟨c,hc,rfl⟩,?_⟩
    rintro (⟨d,hd,eq⟩|empty)
    · exact Sum.inr.inj eq ▸ hd
    by_contra out
    exact empty (h.live c out)
  have full := h.full
  rw [int] at full
  have hit := Placing.incident full j i ne x hx
  rw [← int] at hit
  obtain ⟨c,hc,mem⟩ := hit
  refine ⟨mem.2,fun hd ↦ ?_⟩
  let s : S := ⟨Sum.inl x,h.border c hc x mem hd⟩
  have eq : x = r (.inl s) := Sum.inl.inj (h.boundary s)
  refine ⟨s,unique h.full hx ?_,eq⟩
  rw [eq]
  exact h.root _

end PoleWires

theorem setPrices : SetPrices := by
  intro E M _ _ k m X t f g R Y D I S F q r L vis h hm p u
  let p' : Bits M := fun x ↦ if hx : ∃ j, Sum.inl x ∈ L j then
    scores r p u hx.choose else p x
  have branch (j) (x) (hx : Sum.inl x ∈ L j) : p' x = scores r p u j := by
    have used : ∃ j, Sum.inl x ∈ L j := ⟨j,hx⟩
    unfold p'
    rw [dite_eq_left used,PoleWires.unique h.full used.choose_spec hx]
  have keep : Set.EqOn p p' Y := by
    intro x hy
    have unused : ¬ ∃ j, Sum.inl x ∈ L j := by
      rintro ⟨j,hx⟩
      exact Set.disjoint_left.mp vis.apart (PoleWires.ordinary h hm hx).1 hy
    unfold p'
    rw [dite_eq_right unused]
  refine ⟨p',keep,?_,?_,branch⟩
  · intro x hx
    by_cases used : ∃ j, Sum.inl x ∈ L j
    · obtain ⟨j,hj⟩ := used
      obtain ⟨s,rfl,eq⟩ := (PoleWires.ordinary h hm hj).2 hx.1
      rw [branch _ _ hj,eq]
      rfl
    unfold p'
    rw [dite_eq_right used]
  funext j
  rcases j with s|h'|i
  · exact branch _ _ (h.root (.inl s))
  · have eq : (fun y : Y ↦ p' y.val) = (fun y : Y ↦ p y.val) :=
      funext fun y ↦ (keep y.property).symm
    change price h'.val p' u = price h'.val p u
    unfold price
    rw [eq]
  exact branch _ _ (h.root (.inr (.inr i)))

end GroupOptimization.GeneralDeltaIP.Clique
