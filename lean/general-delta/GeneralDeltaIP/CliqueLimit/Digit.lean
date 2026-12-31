import GeneralDeltaChallenges.CliqueStars

/-! # Reduction at two of rationals with odd denominators -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Clique

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

variable {x y : ℚ} {a b : ZMod 2}

theorem digit.zero : digit 0 0 := ⟨0,1,by simp,by simp,by simp⟩

theorem digit.one : digit 1 1 := ⟨1,1,by simp,by simp,by simp⟩

theorem digit.unique (u : digit x a) (v : digit x b) : a = b := by
  obtain ⟨n,d,hd,hn,eq⟩ := u
  obtain ⟨m,e,he,hm,eq'⟩ := v
  have h : (n : ℚ) * e = m * (d : ℚ) := by rw [eq,eq']; ring
  have h' : n * e = m * d := by exact_mod_cast h
  have h₂ := congrArg (Int.castRingHom (ZMod 2)) h'
  simpa [hn,he,hm,hd] using h₂

theorem digit.mul (u : digit x a) (v : digit y b) : digit (x*y) (a*b) := by
  obtain ⟨n,d,hd,hn,eq⟩ := u
  obtain ⟨m,e,he,hm,eq'⟩ := v
  exact ⟨n*m,d*e,by simp [hd,he],by simp [hn,hm],by push_cast; rw [eq,eq']; ring⟩

theorem digit.sub (u : digit x a) (v : digit y b) : digit (x-y) (a-b) := by
  obtain ⟨n,d,hd,hn,eq⟩ := u
  obtain ⟨m,e,he,hm,eq'⟩ := v
  exact ⟨n*e-m*d,d*e,by simp [hd,he],by simp [hn,he,hm,hd],
    by push_cast; rw [eq,eq']; ring⟩

theorem digit.unequal (u : digit x 1) (v : digit y 0) : x ≠ y := by
  rintro rfl
  exact one_ne_zero (u.unique v)

theorem digit.nonunit (u : digit x 0) : |x| ≠ 1 := by
  intro eq
  rcases (abs_eq (by norm_num : (0 : ℚ) ≤ 1)).mp eq with rfl|rfl
  · exact digit.one.unequal u rfl
  have v : digit (-1) 1 := by
    simpa only [zero_sub,show -(1 : ZMod 2) = 1 by decide] using digit.zero.sub digit.one
  exact v.unequal u rfl

end GroupOptimization.GeneralDeltaIP.Clique
