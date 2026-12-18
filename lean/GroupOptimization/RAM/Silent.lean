import GroupOptimization.Minimization.Resources

/-!
# Calling a program that needs no oracle

A subroutine can first be verified on its full input domain with an
oracle that forbids every query. A caller can still use its own oracle
to assemble the input. The subroutine trace then replays unchanged.
-/

namespace GroupOptimization.GroupSFM.Machine

theorem WithLiterals.Exec.replay {p : WithLiterals.Code} {x y : Value} {a : Cost}
    (h : WithLiterals.Exec Machine.silent p x a y) (o : Oracle) : WithLiterals.Exec o p x a y := by
  induction h with
  | prim he => exact .prim he
  | ask h => exact False.elim h
  | pair _ _ h k => exact .pair h k
  | comp _ _ h k => exact .comp h k
  | branchT _ _ h k => exact .branchT h k
  | branchF _ _ h k => exact .branchF h k
  | tab _ _ h k => exact .tab h k
  | loop _ _ _ h k l => exact .loop h k l

variable {Ω Ω' : Type*} {N : Ω → ℕ} {x y : Ω → Value}

/-- A uniform standalone certificate, parameterized by a combinatorial
size and charging all data against the supplied input registers. -/
def SilentProgram (N : Ω → ℕ) (x y : Ω → Value) : Prop :=
  ∃ (p : WithLiterals.Code) (a : Ω → Cost), (∀ u, WithLiterals.Exec silent p (x u) (a u) (y u)) ∧
    Time N (fun u ↦ (a u).time) ∧
    Small N (fun u B ↦ (x u).width ≤ B) (fun u ↦ (a u).bits)

namespace SilentProgram

theorem of_run (hw : Time N (fun u ↦ (x u).words))
    (h : SP (⟨fun _ ↦ silent, N, x, fun u B ↦ (x u).width ≤ B, hw,
      Small.budget fun _ _ ht ↦ ht⟩ : Env Ω) y) : SilentProgram N x y := by
  obtain ⟨p, a, he, hf, _⟩ := h
  refine ⟨p, a, he, hf.time, hf.bits.restrict fun u B hb ↦ ⟨hb, ?_⟩⟩
  exact (he u).silent.2.le.trans (Nat.zero_le B)

/-- Compose with an arbitrary caller computing the input in polynomial
time. The caller may have used its own oracle in preparing those data. -/
theorem call {E : Env Ω'} (h : SilentProgram N x y) (π : Ω' → Ω)
    (hn : Time E.N (fun u ↦ N (π u))) (hx : SP E (fun u ↦ x (π u))) :
    SP E (fun u ↦ y (π u)) := by
  obtain ⟨p, a, he, ht, k, hb⟩ := h
  obtain ⟨d, hd⟩ := ht.bound
  obtain ⟨q, b, hq, hfit, _⟩ := hx
  have ha : Time E.N (fun u ↦ (a (π u)).time) :=
    ((hn.add (.const 2)).pow d).mono fun u ↦ hd _
  have hw : Small E.N (E.after b) (fun u ↦ (x (π u)).width) :=
    hfit.bits.mono fun u ↦ (hq u).sized.2.2.2.2
  have hy : Small E.N (E.after b) (fun u ↦ (a (π u)).bits) :=
    (((hn.of_time.add hw).add (.const 2)).pow k).mono fun u ↦ hb _ _ le_rfl
  refine ⟨.comp q p, fun u ↦ (b u).join (a (π u)),
    fun u ↦ .comp (hq u) ((he _).replay _), ⟨(hfit.time.add ha).add (.const 1), ?_⟩,
    fun _ _ _ ↦ trivial⟩
  exact (hfit.bits.max hy).restrict fun _ _ t ↦ ⟨t.1, (le_max_left _ _).trans t.2⟩

end SilentProgram

end GroupOptimization.GroupSFM.Machine
