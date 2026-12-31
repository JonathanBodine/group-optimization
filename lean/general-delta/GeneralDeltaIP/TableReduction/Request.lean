import GeneralDeltaIP.TableReduction.Entry

/-! # Realizing requests and reading unreserved tags -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Packing.QuotientTable

open Finset Matrix Gain GroupConstrainedIP
open scoped Classical

variable {G : Type} [AddCommGroup G] {A : Arm G} {m J : ℕ}
  (M : Motion A m J) (H : AddSubgroup G) (exc : Prop)
variable [Fintype G] (quiet : A.Quiet) (ordinary : ¬exc → A.privateGroup ≤ H)

theorem request {t a} (h : (table M H exc quiet ordinary).Request J t a) :
    ∃ x, A.Attains t x a.2 ∧ QuotientAddGroup.mk' H x = a.1 ∧
      (exc → t ∈ M.space ∧ Box (J+1) t ∧ a.2 = (M.price t).2) := by
  obtain ⟨s,u,b,choice,mem,box,rfl,rfl⟩ := h
  change Choice M H exc s b at choice
  change u ∈ M.space at mem
  by_cases e : exc
  · obtain ⟨hs,rfl⟩ := choice.2.2 e
    have le : Box (J+1) (s+u) := by
      intro i
      have hu := box i
      have hi := choice.1 i
      exact (abs_add_le _ _).trans (by omega)
    have total := M.space.add_mem hs mem
    change ∃ x, A.Attains (s+u) x (quote M H s + quote M H u).2 ∧ _
    simp only [show (table M H exc quiet ordinary).price = quote M H by rfl, ← map_add]
    exact ⟨_, M.linear _ total (fun i ↦ (le i).trans (by omega)), rfl, fun _ ↦ ⟨total, le, rfl⟩⟩
  obtain ⟨x,hx,px⟩ := choice.2.1
  obtain ⟨y,hy,hh⟩ := M.mixed _ _ _ choice.1 hx _ mem box
  refine ⟨y,hy,?_,fun e' ↦ (e e').elim⟩
  have key := private_zero H (ordinary e hh)
  rw [map_sub, map_add, px] at key
  exact sub_eq_zero.mp key

theorem retain {t a v} (tag : A.Attains t a v) (tiny : Tiny t)
    (keep : exc → t ∈ M.space) :
    ∃ b, (table M H exc quiet ordinary).allow t b ∧ b.2 = v := by
  by_cases e : exc
  · obtain ⟨u, hu, tr, lab, val⟩ := tag
    exact ⟨_, pure_choice M H exc (keep e) tiny,
      (M.forced_value quiet (keep e) (fun i ↦ (tiny i).trans (by omega)) hu tr).symm.trans val⟩
  exact ⟨(QuotientAddGroup.mk' H a, v), ⟨tiny, ⟨a,tag,rfl⟩, fun h ↦ (e h).elim⟩, rfl⟩

end GroupOptimization.GeneralDeltaIP.Packing.QuotientTable
