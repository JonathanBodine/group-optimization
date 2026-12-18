import GroupOptimization.Minimization.Seed.Input

/-!
# Appendix D. Minimization over a restricted ring family
-/

noncomputable section
namespace GroupOptimization.CongruencySubmodular

open GroupSFM GroupSFM.Machine

/-- Lemma D.1 (Minimization over L[P,Q]). In strongly polynomial time return
a minimizer and its value, or report an empty restriction. The oracle accepts
only members of L[P,Q], even though f is submodular on all of L. -/
theorem minimizationOverRestriction :
    ∃ (p : Code) (c b : ℕ), ∀ (n : ℕ) (D : Description n) (f : Finset (Fin n) → ℚ),
      SubmodularOn D.family f → ∀ P Q : Finset (Fin n),
        let L := pin D.family P Q
        let oracle : Oracle := ⟨n, fun X ↦ X ∈ L, f⟩
        -- Encode the size by n+1 so a singleton reply is possible also when n = 0.
        let x := Value.pair (.idx (n + 1)) (.pair D.input (.pair (.mask P) (.mask Q)))
        ∃ (t : Cost) (a : Reply (Fin n) ℚ),
          Exec oracle p x t (.minimumReply a) ∧ Answer L f a ∧
          -- The masks use n bits each. No input field holds a rational register.
          let s := 2 + n + D.arcs.length
          t.time ≤ s ^ c ∧ t.bits ≤ (s + t.seen) ^ b := by
  obtain ⟨p, c, b, run⟩ := Seed.restriction
  refine ⟨p, c, b, fun n D f hf P Q ↦ ?_⟩
  let d : Presentation (Fin n) := ⟨false, D.required, D.excluded, D.arcs⟩
  have fam : d.family = D.family := by
    ext X
    simp [d, Presentation.Closed, Description.family]
  let I : Restricted := ⟨n, d, P, Q, f, by rw [fam]; exact hf.restrict P Q⟩
  obtain ⟨t, a, he, ha, ht, hb⟩ := run I rfl
  have heq : I.family = pin D.family P Q := congrArg (fun L ↦ pin L P Q) fam
  have ho : I.oracle = (⟨n, fun X ↦ X ∈ pin D.family P Q, f⟩ : Oracle) := by
    change Oracle.mk n (fun X ↦ X ∈ I.family) f = _
    rw [heq]
  rw [ho] at he
  rw [heq] at ha
  have hd : I.dim + 2 = 2 + n + D.arcs.length := by
    change n + D.arcs.length + 2 = _
    omega
  rw [hd] at ht
  rw [show I.dim + t.seen + 2 = 2 + n + D.arcs.length + t.seen from by omega] at hb
  exact ⟨t, a, he, ha, ht, hb⟩

end GroupOptimization.CongruencySubmodular
