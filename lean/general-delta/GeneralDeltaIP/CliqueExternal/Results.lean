import GeneralDeltaIP.CliqueExternal.Endpoints

/-! # Free exterior coordinates with the interior and terminal scores fixed -/

namespace GroupOptimization.GeneralDeltaIP.Clique

open Relations Block Function Finset
open scoped Classical

variable {E M : Type} [Fintype E] [Fintype M] {k m : ℕ} {X : Space E} {t : E → E}
    {f : Bits E →ₗ[ZMod 2] Bits M} {g : Bits E →ₗ[ZMod 2] Bits (Fin k)}
    {R Y D : Set M} {I : Set E} {S : Set (M ⊕ E)} {F : Set (Hub Y k)}
    {j₀ : F → E} {r₀ : Poles S F m → M} {L₀ : Poles S F m → Set (M ⊕ E)}

namespace ExternalRead

omit [Fintype E] in
theorem same_scores {p q : Bits M} (u : Bits (Fin k))
    (agree : Set.EqOn p q (fixed r₀ D)) : scores r₀ q u = scores r₀ p u := by
  funext j
  rcases j with s | h | i
  · exact (agree (show r₀ (.inl s) ∈ fixed r₀ D from .inr ⟨.inl s,fun _ _ ↦ rfl⟩)).symm
  · have eq : (fun v : Y ↦ q v.val) = fun v ↦ p v.val :=
      funext fun v ↦ (agree (.inl (.inl v.property))).symm
    change price h.val q u = price h.val p u
    unfold price
    rw [eq]
  exact (agree (show r₀ (.inr (.inr i)) ∈ fixed r₀ D from
    .inr ⟨.inr (.inr i),fun _ _ ↦ rfl⟩)).symm

omit [Fintype E] in
theorem Good.read {a : Poles S F m ⊕ M} (ok : Good r₀ D a) {q v : Bits M}
    (eq : Set.EqOn v q (fixed r₀ D)ᶜ) (z : Bits (Poles S F m)) :
    Sum.elim z q a = Sum.elim z v a := by
  cases a with
  | inl => rfl
  | inr w => exact (eq (ok w rfl)).symm

end ExternalRead

theorem externalRead : ExternalRead := by
  intro E M _ _ k m X t f g R Y D I S F j₀ r₀ L₀ vis lay pos
  let J := t ⁻¹' I
  choose a c test using ExternalRead.endpoints vis lay pos
  refine ⟨a,c,?_,?_⟩
  · intro x p u tr y hy
    exact (tr y hy.1).trans ((test y hy).2.2 p u)
  intro p u v
  let q : Bits M := fun w ↦ if w ∈ ExternalRead.fixed r₀ D then p w else v w
  have agree : Set.EqOn p q (ExternalRead.fixed r₀ D) :=
    fun _ hw ↦ (ite_eq_left hw).symm
  have fresh : Set.EqOn v q (ExternalRead.fixed r₀ D)ᶜ :=
    fun _ hw ↦ (ite_eq_right hw).symm
  have same := ExternalRead.same_scores u agree
  refine ⟨q,same,fun _ ↦ vis.transfer lay.inside
    (fun _ h ↦ agree (.inl (.inl h))) (fun _ h ↦ agree (.inl (.inr h.1))),?_⟩
  have read (y) (hy : Pair.Elementary (center X J) y) :
      f y ⬝ᵥ q + g y ⬝ᵥ u = Sum.elim (scores r₀ p u) v (a y) +
        Sum.elim (scores r₀ p u) v (c y) := by
    obtain ⟨ga,gc,eq⟩ := test y hy
    rw [eq,same,ga.read fresh,gc.read fresh]
  intro x
  exact ⟨fun tr y hy ↦ (tr y hy.1).trans (read y hy),
    fun checks ↦ ExternalRead.of_elementary fun y hy ↦ (checks y hy).trans (read y hy).symm⟩

end GroupOptimization.GeneralDeltaIP.Clique
