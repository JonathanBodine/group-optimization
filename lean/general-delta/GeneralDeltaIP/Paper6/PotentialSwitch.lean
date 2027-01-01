import GeneralDeltaIP.Paper6.PotentialDefaults

/-! # A sparse set of deviations for every bounded-degree label -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Potential

open Finset Matrix Stable Stable.Box
open Stable.Clause (Literal)
open GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

variable {H V : Type} [DecidableEq V] [Fintype V] [AddCommGroup H] {d t : ℕ}

theorem sparseLabel (hit : PolyHit.HitAt H d t) {f : Finset V → H} (hf : PolyHit.Degree d f) :
    ∃ S : Finset V, S.card ≤ t ∧ f S = f univ := by
  obtain ⟨S,mem,small⟩ := (univ.filter fun X ↦ f X = f univ).exists_min_image card
    ⟨univ,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  have label := (mem_filter.mp mem).2
  have deg : PolyHit.Degree d (fun U ↦ f (S \ U)) := by
    apply PolyHit.substitution hf
    intro v
    exact ⟨{v},by simp,fun X Y eq ↦ by simp [eq v (mem_singleton_self _)]⟩
  have reward : PolyHit.Reward S.powerset (fun U ↦ (U.card : ℚ)) := by
    refine ⟨by simp,fun X Y x y ↦ mem_powerset.mpr (union_subset
      (mem_powerset.mp x) (mem_powerset.mp y)),fun X Y x _ ↦
      mem_powerset.mpr (inter_subset_left.trans (mem_powerset.mp x)),by simp,?_⟩
    intro X Y _ _
    exact_mod_cast (card_inter_add_card_union X Y).symm.le
  have zero (U) (m : U ∈ S.powerset) (e : f (S \ U) = f (S \ ∅)) : (U.card:ℚ) ≤ 0 := by
    have k := small (S \ U) (mem_filter.mpr ⟨mem_univ _,e.trans (by simpa using label)⟩)
    have a := card_sdiff_add_card_eq_card (mem_powerset.mp m)
    exact_mod_cast (show U.card ≤ 0 by omega)
  obtain ⟨P,b,a⟩ := hit reward deg zero
  have sub : S ⊆ P := by
    intro v m
    by_contra no
    have bad := a {v} (mem_powerset.mpr (singleton_subset_iff.mpr m)) (by simpa)
    norm_num at bad
  exact ⟨S,(card_le_card sub).trans b,label⟩

def vary {s : ℕ} {T : Fin s → Type} (x y : ∀ i, T i) (S : Finset (Fin s)) (i : Fin s) :=
  if i ∈ S then y i else x i

theorem switchRows {J : Component} (x : Fin J.n → ℤ) (a b : J.Stamp)
    {f : J.Point → H} (hf : J.Labels d f) (hit : PolyHit.HitAt H (d+1) t) :
    ∃ S : Finset (Fin J.s), S.card ≤ t ∧ f (x,vary a b S) = f (x,b) := by
  have deg : PolyHit.Degree (d+1) (fun S ↦ f (x,vary a b S)) := by
    obtain ⟨u,c,m,g,h,e⟩ := hf
    simp only [e]
    refine (PolyHit.localDegree ∅ (fun _ ↦ u x + c) (by simp) (fun _ _ _ ↦ rfl)).add ?_
    refine PolyHit.Degree.sum (f := fun i S ↦ g i (x,vary a b S)) ?_
    intro i _
    obtain ⟨R,k,w⟩ := h i
    refine PolyHit.localDegree R _ (by omega) fun S T p ↦ w _ _ fun j m ↦ ?_
    simp [vary,p j m]
  obtain ⟨S,k,e⟩ := sparseLabel hit deg
  have e' : vary a b univ = b := by funext i; simp [vary]
  exact ⟨S,k,by simpa only [e'] using e⟩

end GroupOptimization.GeneralDeltaIP.Paper.S6.Potential
