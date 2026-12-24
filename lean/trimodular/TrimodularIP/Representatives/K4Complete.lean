import TrimodularIP.Representatives.K4Lift
import TrimodularIP.Representatives.SixRows

/-! # Completing the opposite-edge minor by Heller's rank-three bound -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Representatives

open Matrix Function Sites Circuits Module

variable {ι : Type} {V : Submodule ℝ (ι → ℝ)} {a b : ι} {S : Set ι}
  {e : Fin 6 ↪ ι} {s : Fin 6 → ℤ} {P : Triple →ₗ[ℝ] (ι → ℝ)}

theorem copy_trans {i j : ι} {f : Triple → ℝ}
    (hi : SignedCopy P i (fun t ↦ P t j)) (hj : SignedCopy P j f) : SignedCopy P i f := by
  rcases hi with hi|hi <;> rcases hj with hj|hj
  · exact .inl fun t ↦ (hi t).trans (hj t)
  · exact .inr fun t ↦ (hi t).trans (hj t)
  · exact .inr fun t ↦ by simpa only [hj] using hi t
  · exact .inl fun t ↦ by simpa only [hj,neg_neg] using hi t

theorem copy_neg {i : ι} {f : Triple → ℝ}
    (h : SignedCopy P i (fun t ↦ -f t)) : SignedCopy P i f := by
  rcases h with h|h
  · exact .inr h
  exact .inl fun t ↦ by simpa only [neg_neg] using h t

theorem oriented_copy (hs : ∀ i, |s i| = 1)
    (he : ∀ t, signedProjection e s (P t) = k4Pattern t) (k : Fin 6) :
    SignedCopy P (e k) (fun t ↦ k4Pattern t k) := by
  have h (t : Triple) : (s k:ℝ) * P t (e k) = k4Pattern t k := congrFun (he t) k
  rcases (abs_eq (by decide : (0:ℤ) ≤ 1)).mp (hs k) with hh|hh
  · exact .inl fun t ↦ by simpa [hh] using h t
  exact .inr fun t ↦ by simpa [hh] using congrArg Neg.neg (h t)

variable [Fintype ι]

/-- Recover the entire restriction from the six normalized edges.
The Heller bound applies to the parametrization of the restriction,
including every contracted coordinate. -/
theorem squareOfMinor (hv : UnitSpace V) (h₀ : s 0 = 1) (h₁ : s 1 = 1)
    (hs : ∀ i, |s i| = 1) (hc : inside V (S \ Set.range e) = ⊥)
    (hm : (inside V S).map (signedProjection e s) = null k4Equations) :
    ∃ P, SquareChart (inside V S) (e 0) (e 1) P := by
  obtain ⟨P,hi,ho,he⟩ := k4Lift hs hc hm
  have h (k : Fin 6) (t : Triple) : (s k:ℝ) * P t (e k) = k4Pattern t k := congrFun (he t) k
  have left (t) : P t (e 0) = t 0 := by simpa [h₀,k4Pattern] using h 0 t
  have right (t) : P t (e 1) = t 1 := by simpa [h₁,k4Pattern] using h 1 t
  have c0 : SignedCopy P (e 2) (fun t ↦ t 2) := oriented_copy hs he 2
  have c1 : SignedCopy P (e 3) (fun t ↦ t 2 + t 0) :=
    copy_neg (f := fun t ↦ t 2 + t 0) (oriented_copy hs he 3)
  have c2 : SignedCopy P (e 4) (fun t ↦ t 2 + t 1) := oriented_copy hs he 4
  have c3 : SignedCopy P (e 5) (fun t ↦ t 2 + t 0 + t 1) :=
    copy_neg (f := fun t ↦ t 2 + t 0 + t 1) (oriented_copy hs he 5)
  refine ⟨P,hi,ho,left,right,?_,⟨_,c0⟩,⟨_,c1⟩,⟨_,c2⟩,⟨_,c3⟩⟩
  let u : Triple := ![1,2,4]
  let d : Fin 6 → ℕ := ![1,2,4,5,6,7]
  have hd (k : Fin 6) : |P u (e k)| = (d k : ℝ) := by
    have hh := congrArg abs (h k u)
    rw [abs_mul,← Int.cast_abs,hs,Int.cast_one,one_mul] at hh
    rw [hh]
    fin_cases k <;> norm_num [u,k4Pattern,d]
  have hne (k : Fin 6) : P u (e k) ≠ 0 := by
    intro hzero
    exact (by decide : ∀ l, d l ≠ 0) k (by simpa [hzero] using (hd k).symm)
  have hin : Injective fun k ↦ |P u (e k)| := by
    intro k l hx
    apply (by decide : ∀ i j, d i = d j → i = j) k l
    exact_mod_cast (show (d k : ℝ) = d l by rw [← hd,← hd];exact hx)
  intro j
  rcases six_complete (unit_inside hv _) hi ho e u hne hin j with hz|⟨k,hk⟩
  · exact .inl hz
  right
  fin_cases k
  · exact .inl (copy_trans hk (.inl left))
  · exact .inr (.inl (copy_trans hk (.inl right)))
  · exact .inr (.inr (.inl (copy_trans hk c0)))
  · exact .inr (.inr (.inr (.inl (copy_trans hk c1))))
  · exact .inr (.inr (.inr (.inr (.inl (copy_trans hk c2)))))
  · exact .inr (.inr (.inr (.inr (.inr (copy_trans hk c3)))))

/-- Lemma 4.4 via an opposite-edge minor and Heller's bound. -/
theorem squareRestrictionByMinor {q r : ι → ℤ} (hV : UnitSpace V)
    (hq : Circuit V q) (hr : Circuit V r)
    (hp : q a * q b = 1) (hn : r a * r b = -1) :
    ∃ S : Set ι, a ∈ S ∧ b ∈ S ∧ finrank ℝ (inside V S) = 3 ∧
      ∃ P, SquareChart (inside V S) a b P := by
  obtain ⟨S,e,s,rfl,rfl,he,h₀,h₁,hs,hc,hm⟩ := oppositeEdgeMinorOfUnit hV hq hr hp hn
  obtain ⟨P,hP⟩ := squareOfMinor hV h₀ h₁ hs hc hm
  exact ⟨S,he ⟨0,rfl⟩,he ⟨1,rfl⟩,hP.dimension,P,hP⟩

end GroupOptimization.TrimodularIP.Representatives
