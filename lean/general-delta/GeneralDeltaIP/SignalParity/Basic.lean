import GeneralDeltaChallenges.RelationSignals
import GeneralDeltaIP.PairGeneration.Results
import GeneralDeltaIP.GroupLiteral.Basic

/-! # Singleton lists on an isolated signal line

Dropping the sole copy of a list permits its signal to be freely chosen.
If its original signal is zero, pinning that free bit recovers the same
heavy line, contrary to generation by light words.
-/

namespace GroupOptimization.GeneralDeltaIP.Relations.SignalParity

open Function Block Wing
open scoped Classical

variable {K X D J : Type} {B : Space K} {q : Bits K →ₗ[ZMod 2] Bits X}
    {h : Bits K →ₗ[ZMod 2] Bits D} {p : D → J} {v : Bits K} {z : Bits J}

theorem line (test : Testbed B q h p) (iso : Isolated B q h p v z)
    {x : Bits K} (hx : x ∈ B) (sub : support (q x) ⊆ support (q v)) (t : Bits J)
    (read : ∀ d, h x d = t (p d)) : t = 0 ∨ t = z := by
  rcases iso.line x hx sub t read with zero | same
  · left
    funext j
    obtain ⟨d,rfl⟩ := test.onto j
    exact (read d).symm.trans (congrFun (test.zero x hx zero) d)
  right
  have equal : h x = h v := by
    apply sub_eq_zero.mp
    rw [← map_sub]
    exact test.zero _ (B.sub_mem hx iso.mem) (by rw [map_sub,same,sub_self])
  funext j
  obtain ⟨d,rfl⟩ := test.onto j
  exact (read d).symm.trans ((congrFun equal d).trans (iso.read d))

theorem singleton [Fintype J] (test : Testbed B q h p) (iso : Isolated B q h p v z)
    {d : D} (alone : ∀ e, p e = p d → e = d) : z (p d) ≠ 0 := by
  intro off
  let A := {e : D | e ≠ d}
  have fewer : A ≠ Set.univ := fun eq ↦
    (show d ∈ A from eq.symm ▸ Set.mem_univ d) rfl
  let U := center (signals B q h p (support (q v)) A) {p d}
  have gen : Generated U := pinOutputs _ _ (test.fewer _ _ fewer)
  have mem : z ∈ U := mem_center_iff.mpr
    ⟨⟨v,iso.mem,Set.Subset.rfl,fun e _ ↦ iso.read e⟩,by rintro _ rfl; exact off⟩
  have zero : Submodule.span (ZMod 2) (light U) ≤ ⊥ := by
    apply Submodule.span_le.mpr
    rintro t ⟨ht,wt'⟩
    obtain ⟨⟨x,hx,sub,read⟩,pin⟩ := mem_center_iff.mp ht
    let w : Bits J := update t (p d) (h x d)
    have all (e : D) : h x e = w (p e) := by
      by_cases eq : p e = p d
      · rw [alone e eq]
        simp [w]
      exact (read e (fun he ↦ eq (congrArg p he))).trans (update_of_ne eq _ _).symm
    have tw : t = w := by
      funext j
      by_cases eq : j = p d
      · rw [eq,pin _ rfl]
        rcases line test iso hx sub w all with eq | eq
        · rw [eq]; rfl
        rw [eq,off]
      exact (update_of_ne eq _ _).symm
    change t = 0
    rw [tw] at wt' ⊢
    exact (line test iso hx sub w all).resolve_right fun eq ↦
      (by decide : ¬ 3 ≤ (2 : ℕ)) (iso.heavy.trans (eq ▸ wt'))
  have eq : z = 0 := zero (gen mem)
  have large := iso.heavy
  simp [eq,wt] at large

end GroupOptimization.GeneralDeltaIP.Relations.SignalParity
