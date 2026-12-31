import GeneralDeltaIP.GraphPorts.Network

/-! # A balanced tiny transfer family gives a live set

Test balance against the indicator of the vertices reversibly joined
to the end of a paid transfer. Free transfers contribute zero. Unless
a paid transfer starts there, the total is strictly negative.
-/

namespace GroupOptimization.GeneralDeltaIP.Packing.GraphPorts

open Finset Assembly StarRefinement Signed
open scoped Classical

variable {I : Type} {a n v K : ℕ} {D : Ports I a n} {G : Graph v a}
  {P : (Fin n → ℝ) → Prop}

variable {V : Type} [Fintype I] {A : I → Fin 3 → V} {x : Fin a → ℤ}

private theorem next_paid (h : D.Valid (.graphic v G) K P)
    (allowed : ∀ i, D.allow i (D.read x i)) (small : ∀ i, Tiny (D.read x i))
    (bal : ∀ H, net A (D.read x) H = 0) {i : I} {p q : Fin 3}
    (eq : D.read x i = root p q) (paid : D.Paid i (root p q)) :
    ∃ j r s, r ≠ s ∧ D.read x j = root r s ∧ D.Paid j (root r s) ∧
      Joined D A (A i q) (A j r) := by
  by_contra no
  let H : V → ℤ := fun u ↦ if Joined D A (A i q) u then 1 else 0
  let val (j) := ∑ r, D.read x j r * H (A j r)
  have eval (j r s) (he : D.read x j = root r s) :
      val j = H (A j r) - H (A j s) := by
    simp [val, he, root, sub_mul, sum_sub_distrib]
  have start (j r s) (he : D.read x j = root r s) (hp : D.Paid j (root r s)) :
      H (A j r) = 0 := by
    have ne : r ≠ s := by
      rintro rfl
      have zero : root r r = 0 := by funext j; simp [root]
      exact hp.2 (by rw [zero, neg_zero]; exact h.zero j)
    exact ite_eq_right fun hj ↦ no ⟨j, r, s, ne, he, hp, hj⟩
  have nonpos (j) : val j ≤ 0 := by
    by_cases zero : D.read x j = 0
    · simp [val, zero]
    obtain ⟨r, s, _, he⟩ := tiny_root (small j) (trace_zero _ _) zero
    rw [eval j r s he]
    have pos : D.allow j (root r s) := he ▸ allowed j
    by_cases neg : D.allow j (-root r s)
    · have fr : Joined D A (A j r) (A j s) := join_root h ⟨pos, neg⟩
      have iff : Joined D A (A i q) (A j r) ↔ Joined D A (A i q) (A j s) :=
        ⟨fun u ↦ join_trans h u fr, fun u ↦ join_trans h u (join_symm fr)⟩
      simp [H, iff]
    rw [start j r s he ⟨pos, neg⟩]
    simp [H]
    split <;> decide
  have strict : val i < 0 := by
    rw [eval i p q eq, start i p q eq paid]
    simp [H, join_refl h]
  exact (sum_neg' (fun j _ ↦ nonpos j) ⟨i, mem_univ i, strict⟩).ne (bal H)

/-- Each active signed position in the live set is a nonzero trace entry. -/
theorem active_live (h : D.Valid (.graphic v G) K P)
    (hx : D.Feasible (.graphic v G) x) (small : ∀ i, Tiny (D.read x i))
    (bal : ∀ H, net A (D.read x) H = 0) :
    ∃ S, Live (graph D A) S ∧ ∀ u ∈ S, D.read x u.2.1 u.2.2 ≠ 0 := by
  let S := univ.filter fun u : Token I ↦ ∃ p q, p ≠ q ∧ D.read x u.2.1 = root p q ∧
    D.Paid u.2.1 (root p q) ∧ u.2.2 = if u.1 then p else q
  have mem (b : Bool) (i : I) (p q : Fin 3) (ne : p ≠ q)
      (eq : D.read x i = root p q) (paid : D.Paid i (root p q)) :
      (b, i, if b then p else q) ∈ S :=
    mem_filter.mpr ⟨mem_univ _, p, q, ne, eq, paid, rfl⟩
  refine ⟨S, ⟨?_, ?_⟩, ?_⟩
  · obtain ⟨i, paid⟩ := h.nontrivial _ hx
    have nz : D.read x i ≠ 0 := by
      intro he
      exact paid.2 (by rw [he, neg_zero]; exact h.zero _)
    obtain ⟨p, q, ne, eq⟩ := tiny_root (small i) (trace_zero _ _) nz
    rw [eq] at paid
    exact ⟨_, mem true i p q ne eq paid⟩
  · rintro ⟨b, i, j⟩ hj
    obtain ⟨p, q, ne, eq, paid, he⟩ := (mem_filter.mp hj).2
    change j = if b then p else q at he
    subst j
    cases b
    · obtain ⟨l, r, s, diff, el, pl, step⟩ := next_paid h hx.2.1 small bal eq paid
      exact ⟨_, mem true l r s diff el pl, Or.inr ⟨rfl, rfl, step⟩⟩
    exact ⟨_, mem false i p q ne eq paid, Or.inl ⟨rfl, rfl, rfl, paid⟩⟩
  intro u hu
  obtain ⟨p, q, ne, eq, _, he⟩ := (mem_filter.mp hu).2
  rw [eq, he]
  cases u.1 <;> simp [root, ne, Ne.symm ne]

end GroupOptimization.GeneralDeltaIP.Packing.GraphPorts
