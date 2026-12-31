import GeneralDeltaIP.TerminalNear.Basic
import GeneralDeltaIP.TerminalLines.Results

/-! # Drawing a translated star with one additional vertex -/

namespace GroupOptimization.GeneralDeltaIP.Terminal.Near

open Relations Function Module
open scoped Classical

variable {K : Type} [AddCommGroup K] [Module (ZMod 2) K] {M : Type}
    {S : Set K} {Q : Submodule (ZMod 2) K} {t : K →ₗ[ZMod 2] Bits M}

private theorem embed_pair (a b : M) :
    terminal M Unit (pair a b) = pair (.inl a) (.inl b) := by
  funext i
  rcases i with i | i <;> simp [terminal,pair,Pi.single_apply]

private theorem attach (a c : M) :
    terminal M Unit (pair a c) + pair (.inl c) (.inr ()) = pair (.inl a) (.inr ()) := by
  rw [embed_pair,pair,pair,pair]
  funext i
  simp only [Pi.add_apply]
  exact (by decide : ∀ x y z : ZMod 2, (x+y) + (y+z) = x+z) _ _ _

theorem draw [Fintype M] (pub : Public Q t) (tr : Traces S Q t)
    (χ : K →ₗ[ZMod 2] ZMod 2) (ker : ∀ x ∈ whole S Q, χ x = 0 ↔ x ∈ Q)
    (r : K →ₗ[ZMod 2] Bits M) (agree : ∀ x ∈ Q, r x = t x)
    (c : M) (outside : ∀ x ∈ S, x ∉ Q → ∃ b, r x = pair b c) :
    Drawing S Q t := by
  let h := (terminal M Unit).comp r + χ.smulRight (pair (.inl c) (.inr ()))
  have val (x) : h x = terminal M Unit (r x) + χ x • pair (.inl c) (.inr ()) := rfl
  have read (x) (hx : x ∈ Q) : h x = terminal M Unit (t x) := by
    have incl : Q ≤ whole S Q := le_sup_left
    rw [val,agree x hx,(ker x (incl hx)).mpr hx,zero_smul,add_zero]
  refine ⟨Unit,inferInstance,h,?_,read,?_⟩
  · have kill (x) (hx : x ∈ whole S Q) (zero : h x = 0) : x = 0 := by
      have qx : x ∈ Q := by
        apply (ker x hx).mp
        simpa [val,terminal,pair] using congrFun zero (.inr ())
      rw [read x qx] at zero
      apply pub.inj qx Q.zero_mem
      rw [map_zero]
      exact funext fun i ↦ congrFun zero (.inl i)
    intro x hx y hy eq
    exact sub_eq_zero.mp (kill _ ((whole S Q).sub_mem hx hy)
      (by rw [map_sub,eq,sub_self]))
  intro x hx
  by_cases inQ : x ∈ Q
  · rw [read x inQ]
    rcases tr.single pub hx inQ with zero|⟨a,b,eq⟩
    · exact .inl (by rw [zero,map_zero])
    exact .inr ⟨.inl a,.inl b,by rw [eq,embed_pair]⟩
  obtain ⟨b,eq⟩ := outside x hx inQ
  have bit := nz_one (mt (ker x (member hx)).mp inQ)
  exact .inr ⟨.inl b,.inr (),by rw [val,bit,one_smul,eq,attach]⟩

end GroupOptimization.GeneralDeltaIP.Terminal.Near
