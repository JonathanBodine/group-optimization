import GroupOptimization.RAM.Integer

/-!
# Programs with exact integer division

The proof environment is shared with the rational language. Executions
in this extension always have zero external calls, so the initial width
allowance suffices for the entire computation.
-/

namespace GroupOptimization.GroupSFM.Machine

variable {Ω : Type*} {E : Env Ω} {x y : Ω → Value}

def ISP (E : Env Ω) (x : Ω → Value) : Prop :=
  ∃ (p : WithLiterals.ICode) (a : Ω → Cost), (∀ u, WithLiterals.IExec p (E.src u) (a u) (x u)) ∧
    Time E.N (fun u ↦ (a u).time) ∧ Small E.N E.pre (fun u ↦ (a u).bits)

theorem Run.integer (h : SP E x) (hs : ∀ u, E.oracle u = silent) : ISP E x := by
  obtain ⟨p, a, he, hf, _⟩ := h
  have hq (u : Ω) : WithLiterals.Exec silent p (E.src u) (a u) (x u) := hs u ▸ he u
  exact ⟨.rational p, a, fun u ↦ .rational (hq u), hf.time, hf.bits.restrict fun u B hb ↦
    ⟨hb, (hq u).silent.2.le.trans (Nat.zero_le B)⟩⟩

namespace ISP

theorem congr (h : ISP E x) (he : ∀ u, x u = y u) : ISP E y := by
  rw [← funext he]
  exact h

theorem words (h : ISP E x) : Time E.N (fun u ↦ (x u).words) := by
  obtain ⟨_, _, he, ht, _⟩ := h
  exact ht.mono fun u ↦ (he u).sized.2.2.2.1

theorem width (h : ISP E x) : Small E.N E.pre (fun u ↦ (x u).width) := by
  obtain ⟨_, _, he, _, hw⟩ := h
  exact hw.mono fun u ↦ (he u).sized.2.2.2.2

theorem pair (h : ISP E x) (k : ISP E y) :
    ISP E (fun u ↦ .pair (x u) (y u)) := by
  obtain ⟨p, a, he, ht, hw⟩ := h
  obtain ⟨q, b, hf, ht', hw'⟩ := k
  exact ⟨.pair p q, fun u ↦ (a u).join (b u), fun u ↦ .pair (he u) (hf u),
    (ht.add ht').add (.const 1), hw.max hw'⟩

theorem bind (h : ISP E x)
    (body : ∀ D : Env Ω, D.oracle = E.oracle → D.N = E.N → D.src = x →
      (∀ u B, D.pre u B → E.pre u B) → ISP D y) : ISP E y := by
  let D : Env Ω := ⟨E.oracle, E.N, x, E.pre, h.words, h.width⟩
  obtain ⟨q, b, hf, ht', hw'⟩ := body D rfl rfl rfl (fun _ _ t ↦ t)
  obtain ⟨p, a, he, ht, hw⟩ := h
  exact ⟨.comp p q, fun u ↦ (a u).join (b u), fun u ↦ .comp (he u) (hf u),
    (ht.add ht').add (.const 1), hw.max hw'⟩

theorem post (h : ISP E x) (hs : ∀ u, E.oracle u = silent)
    (body : ∀ D : Env Ω, D.oracle = E.oracle → D.N = E.N → D.src = x →
      (∀ u B, D.pre u B → E.pre u B) → SP D y) : ISP E y := by
  refine h.bind fun D ho hn hx hp ↦ (body D ho hn hx hp).integer ?_
  exact fun u ↦ by rw [ho, hs]

end ISP

/-- The discarded quotient and retained remainder fit in the original
register widths in the canonical rational encoding. -/
theorem Value.division_width {a b : ℤ} (hb : 0 < b) :
    (integerPair (a / b) (a % b)).width ≤ (integerPair a b).width := by
  have hr : (a % b).natAbs ≤ b.natAbs := by
    have := Int.emod_lt_of_pos a hb
    have := Int.emod_nonneg a hb.ne'
    omega
  simp only [integerPair, width, RationalTape.ratSize, Rat.num_intCast, Rat.den_intCast]
  exact max_le_max (Nat.add_le_add_right
    (Nat.add_le_add_left (Nat.size_le_size (Int.natAbs_ediv_le_natAbs ..)) _) _)
    (Nat.add_le_add_right (Nat.add_le_add_left (Nat.size_le_size hr) _) _)

theorem ISP.divMod {a b : Ω → ℤ}
    (h : ISP E (fun u ↦ .integerPair (a u) (b u))) (hb : ∀ u, 0 < b u) :
    ISP E (fun u ↦ .integerPair (a u / b u) (a u % b u)) := by
  obtain ⟨p, t, he, ht, hw⟩ := h
  let z := fun u ↦ Value.integerPair (a u) (b u)
  let w := fun u ↦ Value.integerPair (a u / b u) (a u % b u)
  refine ⟨.comp p .divide, fun u ↦ (t u).join (.step (z u) (w u)),
    fun u ↦ .comp (he u) (.divide (hb u) rfl rfl), ?_, ?_⟩
  · exact ((ht.add (.const 49)).add (.const 1)).mono fun u ↦ by
      simp only [Cost.join, Cost.step, z, w, Value.integerPair, Value.words]
      omega
  · refine hw.max (hw.mono fun u ↦ ?_)
    exact max_le (he u).sized.2.2.2.2
      ((Value.division_width (hb u)).trans (he u).sized.2.2.2.2)

end GroupOptimization.GroupSFM.Machine
