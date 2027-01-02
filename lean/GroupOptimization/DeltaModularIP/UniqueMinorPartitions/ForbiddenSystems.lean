import GroupOptimization.DeltaModularIP.Shared.Signal.Route
import GroupOptimization.DeltaModularIP.UniqueMinorPartitions.Definitions

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Function Matrix Module
open scoped Classical
open UniqueMinor

section

open Shared

variable {R C S T : Type} [Fintype R] [Fintype C] [Fintype T] {m : ℕ}

private theorem forbiddenSystems_aux_sum {I : Type} [Fintype I] (D : Set I) [Fintype ↥D]
    (f : I → ZMod 2) (zero : ∀ i ∉ D, f i = 0) :
    (∑ i, f i) = ∑ i : D, f i := by
  symm
  rw [← Finset.sum_subtype (Finset.univ.filter (· ∈ D)) (by simp : ∀ i, i ∈
    Finset.univ.filter (· ∈ D) ↔ i ∈ D)]
  exact Finset.sum_subset (Finset.filter_subset _ _) (fun i hi hn ↦ zero i
    (fun h ↦ hn (Finset.mem_filter.mpr ⟨hi,h⟩)))

/-- Delete the pinned increments. A detecting rectangular array already has
a square restriction witnessing any failure of the response condition. -/
private theorem forbiddenSystems_aux_array (P : Data R C S T)
    (good : Timed.admissible (asTimed P))
    (V : R → Fin m → Prop) (H : C → Fin (m+1) → Prop)
    (free : ∃ i u, ¬V i u)
    (kernel : ∀ ξ : Increments m R, (∀ i u, V i u → ξ u i = 0) →
      (∀ c l, H c l → ρ P ξ 0 c l = 0) → ξ = 0)
    (silent : ∀ z, ∃ ξ : Increments m R, (∀ i u, V i u → ξ u i = 0) ∧
      (∀ c l, H c l → ρ P ξ z c l = 0) ∧ totals ξ ᵥ* P.YIn = 0) : False := by
  let I : Set (R × Fin m) := {a | ¬V a.1 a.2}
  let J : Set (C × Fin (m+1)) := {a | H a.1 a.2}
  let row (a : I) := a.val.1
  let col (a : J) := a.val.1
  let time (a : I) := -(a.val.2.val : ℤ) - 1
  let test (a : J) := -(a.val.2.val : ℤ)
  let A := Timed.table (asTimed P) row col time test
  let sub (ξ : Increments m R) := fun a : I ↦ ξ a.val.2 a.val.1
  have readEq (ξ : Increments m R) (pin : ∀ i u, V i u → ξ u i = 0)
      (z : T → ZMod 2) (j : J) :
      ρ P ξ z (col j) j.val.2 = (z ᵥ* P.YOut) (col j) + Border.evaluate A.entry (sub ξ) j := by
    let f (a : R × Fin m) := ξ a.2 a.1 *
      (if a.2.val < j.val.2.val then P.A₁ a.1 (col j) else P.A₀ a.1 (col j))
    have zero (a) (ha : a ∉ I) : f a = 0 := by
      simp [f, pin _ _ (not_not.mp ha)]
    unfold ρ
    congr 1
    trans ∑ a, f a
    · rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      by_cases e : u.val < j.val.2.val
      · simp [f, e, e.not_ge, mul_comm]
      · simp [f, e, not_lt.mp e, mul_comm]
    rw [forbiddenSystems_aux_sum I f zero]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have cmp : test j ≤ time a ↔ a.val.2.val < j.val.2.val := by unfold test time; omega
    simp [f, A, Timed.table, Timed.reading, cmp, asTimed, Data.A₁, row, sub]
  obtain ⟨i,u,miss⟩ := free
  have : Nonempty ↥I := ⟨⟨(i,u),miss⟩⟩
  apply Signal.noSilent A (good row col time test)
  · intro w hw
    let ξ : Increments m R := fun u i ↦ if h : (i,u) ∈ I then w ⟨(i,u),h⟩ else 0
    have pin (i u) (h : V i u) : ξ u i = 0 := by simp [ξ, I, h]
    have eq : sub ξ = w := by
      funext a
      exact dite_eq_left a.property
    have vanish : ξ = 0 := by
      apply kernel _ pin
      intro c l hc
      let j : J := ⟨(c,l),hc⟩
      change ρ P ξ 0 (col j) j.val.2 = 0
      rw [readEq ξ pin, eq, hw, zero_vecMul]
      simp
    rw [← eq, vanish]
    rfl
  intro t
  obtain ⟨ξ,pin,reads,out⟩ := silent (Pi.single t 1)
  refine ⟨sub ξ, ?_, ?_⟩
  · funext j
    have e := reads (col j) j.val.2 j.property
    rw [readEq ξ pin, single_vecMul, one_smul] at e
    exact add_left_cancel (e.trans (CharTwo.add_self_eq_zero _).symm)
  funext s
  have e := congrFun out s
  change (∑ i, totals ξ i * P.YIn i s) = 0 at e
  simp only [totals, Finset.sum_apply, Finset.sum_mul] at e
  rw [← Fintype.sum_prod_type (fun a : R × Fin m ↦ ξ a.2 a.1 * P.YIn a.1 s),
    forbiddenSystems_aux_sum I _ (fun a ha ↦ by rw [pin _ _ (not_not.mp ha), zero_mul])] at e
  exact e

end

/-- Lemma D.30 (Forbidden systems). A square system using a reading that has exactly
one solution for every parameter gives nonzero output for some parameter. -/
theorem forbiddenSystems {R C S T : Type} [Fintype S] [Fintype T]
    (P : Data R C S T) (hP : Admissible P) (R₀ : Finset R) (C₀ : Finset C)
    (m : ℕ) (_hm : 1 ≤ m) (𝒮 : Finset (Equation m R₀ C₀))
    (square : 𝒮.card = R₀.card * m) (reading : ∃ c l, Sum.inr (c, l) ∈ 𝒮)
    (unique : ∀ z, ∃! ξ, Solves (P.restrict R₀ C₀) 𝒮 z ξ) :
    ∃ z ξ, Solves (P.restrict R₀ C₀) 𝒮 z ξ ∧ totals ξ ᵥ* (P.restrict R₀ C₀).YIn ≠ 0 := by
  let Q := P.restrict R₀ C₀
  let V (i : R₀) (u : Fin m) := Sum.inl (i,u) ∈ 𝒮
  let H (c : C₀) (l : Fin (m+1)) := Sum.inr (c,l) ∈ 𝒮
  have free : ∃ i u, ¬V i u := by
    by_contra! all
    let emb : (↥R₀ × Fin m) ↪ Equation m R₀ C₀ := ⟨Sum.inl, Sum.inl_injective⟩
    have sub : Finset.univ.map emb ⊆ 𝒮 := by
      intro e he
      obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp he
      exact all a.1 a.2
    have eq := Finset.eq_of_subset_of_card_le sub (by simp [square])
    obtain ⟨c,l,mem⟩ := reading
    rw [← eq] at mem
    simp [emb] at mem
  have iff (z ξ) : Solves Q 𝒮 z ξ ↔ (∀ i u, V i u → ξ u i = 0) ∧
      ∀ c l, H c l → ρ Q ξ z c l = 0 := by
    constructor
    · exact fun h ↦ ⟨fun _ _ e ↦ h _ e, fun _ _ e ↦ h _ e⟩
    · rintro ⟨v,h⟩ (⟨i,u⟩ | ⟨c,l⟩) e
      · exact v i u e
      · exact h c l e
  by_contra! bad
  apply forbiddenSystems_aux_array Q
    (Shared.Timed.restrict (asTimed P) Subtype.val Subtype.val (admissibleTimed P hP)) V H free
  · intro ξ v h
    apply (unique 0).unique ((iff _ _).mpr ⟨v,h⟩)
    exact (iff _ _).mpr ⟨fun _ _ _ ↦ rfl, fun _ _ _ ↦ by simp [ρ]⟩
  intro z
  obtain ⟨ξ,sol,_⟩ := unique z
  exact ⟨ξ, ((iff z ξ).mp sol).1, ((iff z ξ).mp sol).2, bad z ξ sol⟩

end GroupOptimization.DeltaModularIP
end
