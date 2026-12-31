import GeneralDeltaIP.Cutting.Objective

/-! # Each violated inequality contributes a new gain

Only the cheapest relaxed word at a gain can be returned by pricing.
Once such a word is stored, every later restricted LP covers that gain.
-/

namespace GroupOptimization.GeneralDeltaIP.Gain.Oracles

open Matrix

variable {N h r S : ℕ} {G : Type} [AddCommGroup G] {P : Fiber N h r G}
  {I : Box N} {c : Fin N → ℤ} {V : ℤ} {O : Oracles N r}

/-- Every word retained is cheapest at its gain. -/
def Stored (P : Fiber N h r G) (I : Box N) (S : ℕ) (c : Fin N → ℤ)
    (xs : List (Fin N → ℤ)) : Prop :=
  (∀ x ∈ xs, P.Relaxed I S x ∧
    ∀ y, P.Relaxed I S y → P.W *ᵥ y = P.W *ᵥ x → c ⬝ᵥ x ≤ c ⬝ᵥ y) ∧
    (xs.map (P.W *ᵥ ·)).Nodup

variable {xs : List (Fin N → ℤ)}

theorem Stored.add (hs : Stored P I S c xs) {p : Price r} {x : Fin N → ℤ}
    (hx : P.Relaxed I S x)
    (hm : ∀ y, P.Relaxed I S y → p.objective P.W c ⬝ᵥ x ≤ p.objective P.W c ⬝ᵥ y)
    (hp : ∀ y ∈ xs, P.Cut c V y p.val)
    (hv : ¬ p.den * V - p.num ⬝ᵥ P.t ≤ p.objective P.W c ⬝ᵥ x) :
    Stored P I S c (x :: xs) := by
  constructor
  · intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨hx,fun z hz he ↦ (p.same_gain P c he.symm).mp (hm z hz)⟩
    · exact hs.1 y hy
  · rw [List.map_cons,List.nodup_cons]
    refine ⟨?_,hs.2⟩
    rintro hmem
    obtain ⟨y,hy,he⟩ := List.mem_map.mp hmem
    have hc := (hs.1 y hy).2 x hx he.symm
    exact hv (((p.cut_iff P c V y).mp (hp y hy)).trans ((p.same_gain P c he).mpr hc))

theorem progress (ht : P.ThresholdAt S) (ho : O.Valid P I S c V)
    (hs : Stored P I S c xs) :
    match O.step P c V xs with
    | .inl b => (b = true ↔ ∀ x, P.Exact I x → V ≤ c ⬝ᵥ x)
    | .inr x => Stored P I S c (x :: xs) := by
  have hp := ho.1 xs fun x hx ↦ (hs.1 x hx).1
  unfold step
  cases he : O.feasible xs with
  | none =>
    rw [he] at hp
    refine ⟨by simp,fun h ↦ ?_⟩
    obtain ⟨p,hp'⟩ := (ht I c V).mp h
    exact (hp ⟨p,fun x hx ↦ hp' x (hs.1 x hx).1⟩).elim
  | some p =>
    rw [he] at hp
    have hm := ho.2 (p.objective P.W c)
    dsimp only
    cases hm' : O.minimize (p.objective P.W c) with
    | none =>
      rw [hm'] at hm
      refine ⟨fun _ ↦ (ht I c V).mpr ⟨p.val,?_⟩,fun _ ↦ rfl⟩
      exact fun x hx ↦ (hm ⟨x,hx⟩).elim
    | some x =>
      rw [hm'] at hm
      dsimp only
      by_cases h : p.den * V - p.num ⬝ᵥ P.t ≤ p.objective P.W c ⬝ᵥ x
      · rw [ite_eq_left h]
        exact ⟨fun _ ↦ (ht I c V).mpr ⟨p.val,fun y hy ↦
          (p.cut_iff P c V y).mpr (h.trans (hm.2 y hy))⟩,fun _ ↦ rfl⟩
      · rw [ite_eq_right h]
        exact hs.add hm.1 hm.2 hp h

end GroupOptimization.GeneralDeltaIP.Gain.Oracles
