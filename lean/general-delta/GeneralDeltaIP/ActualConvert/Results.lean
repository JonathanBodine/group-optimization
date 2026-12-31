import GeneralDeltaChallenges.ActualSearch
import GeneralDeltaIP.StarSpan.Results

/-! # Integral signed incidence rows and their two column spans -/

namespace GroupOptimization.GeneralDeltaIP.Actual

open Gain.Reading StarRepair Subdivision
open Stable.Box (act)
open scoped Classical

private theorem sparse {m : ℕ} (w : Fin m → ℤ) (u v : Fin m)
    (sign : ∀ i, w i ≠ 0 → ∃ b, w i = act b 1)
    (ends : ∀ i, w i ≠ 0 → u ≠ v ∧ (u = i ∨ v = i)) : Simple w := by
  have off (i) (hu : i ≠ u) (hv : i ≠ v) : w i = 0 := by
    by_contra nz
    exact hv ((ends i nz).2.resolve_left (Ne.symm hu)).symm
  by_cases hu : w u = 0
  · by_cases hv : w v = 0
    · refine Or.inl (funext fun i ↦ ?_)
      by_cases h : i = u
      · exact h.symm ▸ hu
      by_cases k : i = v
      · exact k.symm ▸ hv
      exact off i h k
    obtain ⟨b,hb⟩ := sign v hv
    refine Or.inr (Or.inl ⟨(v,b),?_⟩)
    funext i
    by_cases k : i = v
    · simp [unit,k,hb]
    by_cases h : i = u
    · subst i
      simp [unit,hu,k]
    simp [unit,k,off i h k]
  obtain ⟨a,ha⟩ := sign u hu
  have ne := (ends u hu).1
  by_cases hv : w v = 0
  · refine Or.inr (Or.inl ⟨(u,a),?_⟩)
    funext i
    by_cases h : i = u
    · simp [unit,h,ha]
    by_cases k : i = v
    · subst i
      simp [unit,hv,h]
    simp [unit,h,off i h k]
  obtain ⟨b,hb⟩ := sign v hv
  refine Or.inr (Or.inr ⟨(u,a),(v,b),ne,?_⟩)
  funext i
  by_cases h : i = u
  · simp [unit,h,ha,ne]
  by_cases k : i = v
  · simp [unit,k,hb,ne.symm]
  simp [unit,h,k,off i h k]

private theorem bit {N m : ℕ} (a z : Fin N → Fin m) (i : Fin m) (e : Fin N) :
    diff (ZMod 2) a z (Pi.single i 1) e = if e ∈ star a z i then 1 else 0 := by
  change (Pi.single i 1 : Fin m → ZMod 2) (z e) - (Pi.single i 1 : Fin m → ZMod 2) (a e) = _
  by_cases loop : a e = z e
  · simp [StarRepair.star,loop]
  by_cases ha : a e = i
  · have hz : z e ≠ i := fun h ↦ loop (ha.trans h.symm)
    simp [StarRepair.star,ha,hz,hz.symm,CharTwo.neg_eq]
  by_cases hz : z e = i <;> simp [StarRepair.star,loop,hz,ha]

theorem realize : Realize := by
  intro N m a z S M marked
  have entry (e i) : ∃ c : ℤ, (c : ℚ) = M i e ∧
      (c ≠ 0 ↔ i ∉ S ∧ e ∈ star a z i) ∧
      (c ≠ 0 → ∃ b, c = act b 1) ∧
      (c : ZMod 2) = if i ∉ S ∧ e ∈ star a z i then 1 else 0 := by
    have h := marked i e
    split at h
    next hit =>
      rcases h with h|h
      · exact ⟨1,by simp [h],by simp [hit],fun _ ↦ ⟨true,rfl⟩,by simp [hit]⟩
      exact ⟨-1,by simp [h],by simp [hit],fun _ ↦ ⟨false,rfl⟩,by simp [hit,CharTwo.neg_eq]⟩
    next off => exact ⟨0,by simp [h],by simp [off],by simp,by simp [off]⟩
  choose c rational nz sign binary using entry
  let A := Matrix.of c
  refine ⟨A,fun e ↦ sparse (A e) (a e) (z e) (sign e)
    (fun i h ↦ ((nz e i).mp h).2),nz,?_,?_,funext fun i ↦ funext fun e ↦ rational e i⟩
  · have eq : (A.map (Int.castRingHom ℚ)).col = M :=
      funext fun i ↦ funext fun e ↦ rational e i
    rw [readings,eq,generated]
  have eq : (A.map (Int.castRingHom (ZMod 2))).col =
      fun i ↦ if i ∈ S then 0 else diff (ZMod 2) a z (Pi.single i 1) := by
    funext i e
    change (c e i : ZMod 2) = _
    rw [binary]
    by_cases h : i ∈ S <;> simp [h,bit]
  rw [readings,eq]
  have bound := StarRepair.parity a z S
  have dec : (fun x y : Fin m ↦ Classical.propDecidable (x = y)) =
      (inferInstance : DecidableEq (Fin m)) := Subsingleton.elim _ _
  rw [dec] at bound
  exact bound

theorem convert : Convert := by
  intro N m a z S M marked
  obtain ⟨A,simple,hit,space,near,_⟩ := realize a z S M marked
  exact ⟨A,simple,hit,space,near⟩

end GroupOptimization.GeneralDeltaIP.Actual
