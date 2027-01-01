import GeneralDeltaIP.AstraPlanar.Degrees

/-! # Continuation to the two sides of the mesh -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Planar

open Finset FlowScalar
open scoped Classical
namespace Mesh
variable {p m : ℕ} {x : Arc p m → ℤ}

variable {u v w : Node} {L K : List (Arc p m)}

theorem Goes.append (h : Goes x u v L) (g : Goes x v w K) : Goes x u w (L ++ K) := by
  induction L generalizing u with
  | nil => cases (show u = v from h); exact g
  | cons e L ih =>
    rw [Goes] at h
    exact ⟨h.1,h.2.1,ih h.2.2⟩

theorem Goes.active (h : Goes x u v L) {e} (g : e ∈ L) : x e = 1 := by
  induction L generalizing u with
  | nil => simp at g
  | cons f L ih =>
    rw [Goes] at h
    rcases List.mem_cons.mp g with rfl|g
    · exact h.2.1
    · exact ih h.2.2 g

theorem Goes.mono (h : Goes x u v L) :
    (∀ w ∈ visits u L, level p m u ≤ level p m w) ∧ (visits u L).Nodup := by
  induction L generalizing u with
  | nil => simp [visits]
  | cons e L ih =>
    rw [Goes] at h
    obtain ⟨hf,hg⟩ := ih h.2.2
    have lt := (increasing e).1
    rw [h.1] at lt
    change (∀ w ∈ u :: visits (head e) L, _) ∧ List.Nodup (u :: visits (head e) L)
    constructor
    · intro w hw
      rcases List.mem_cons.mp hw with rfl|hw
      · exact le_rfl
      · exact lt.le.trans (hf w hw)
    · exact List.nodup_cons.mpr ⟨fun hu ↦ (not_le.mpr lt) (hf _ hu),hg⟩

theorem begin_at (hx : Binary x) (e) (he : x e = 1) :
    ∃ i L, i < p ∧ Goes x (.inl i) (tail e) L := by
  cases h : tail e with
  | inl i => exact ⟨i,[],left h,rfl⟩
  | inr z =>
    rcases z with ⟨b,r,a⟩
    have hpos : 0 < (incident x head (.inr (b,r,a))).card := by
      rw [balance hx]
      exact card_pos.mpr ⟨e,mem_incident.mpr ⟨he,h⟩⟩
    obtain ⟨f,hf⟩ := card_pos.mp hpos
    obtain ⟨hf,eq⟩ := mem_incident.mp hf
    have dec := (increasing f).1
    obtain ⟨i,L,hi,hL⟩ := begin_at hx f hf
    exact ⟨i,L ++ [f],hi,hL.append (show Goes x (tail f) _ [f] from ⟨rfl,hf,eq⟩)⟩
termination_by level p m (tail e)
decreasing_by rw [h,← eq]; exact dec

theorem end_at (hx : Binary x) (e) (he : x e = 1) :
    ∃ j L, j < m ∧ Goes x (head e) (.inl (p+j)) L := by
  cases h : head e with
  | inl i =>
    obtain ⟨hi,hm⟩ := right h
    refine ⟨i-p,[],by omega,?_⟩
    simp [Goes, Nat.add_sub_of_le hi]
  | inr z =>
    rcases z with ⟨b,r,a⟩
    have hpos : 0 < (incident x tail (.inr (b,r,a))).card := by
      rw [← balance hx]
      exact card_pos.mpr ⟨e,mem_incident.mpr ⟨he,h⟩⟩
    obtain ⟨f,hf⟩ := card_pos.mp hpos
    obtain ⟨hf,eq⟩ := mem_incident.mp hf
    obtain ⟨dec,le⟩ := increasing f
    obtain ⟨j,L,hj,hL⟩ := end_at hx f hf
    exact ⟨j,f::L,hj,eq,hf,hL⟩
termination_by 2*(p+m)+4 - level p m (head e)
decreasing_by rw [h,← eq]; omega

end Mesh

end GroupOptimization.GeneralDeltaIP.Astra.Planar
