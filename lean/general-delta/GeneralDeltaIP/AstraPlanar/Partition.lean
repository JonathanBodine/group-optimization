import GeneralDeltaIP.AstraPlanar.Routes

/-! # Disjointness and realization of all boundary lists -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Planar

open Finset FlowScalar
open scoped Classical
namespace Mesh
variable {p m : ℕ} {x : Arc p m → ℤ}

private inductive Starts (x : Arc p m → ℤ) (i : ℕ) : Node → Prop
  | here : i < p → Starts x i (.inl i)
  | next (e) : x e = 1 → Starts x i (tail e) → Starts x i (head e)

private theorem origin (hx : Binary x) {i j u} (h : Starts x i u) (g : Starts x j u) :
    i = j := by
  induction h with
  | here hi =>
    generalize hu : (Sum.inl i : Node) = u at g
    cases g with
    | here hj => exact Sum.inl.inj hu
    | next f _ _ => exact absurd hi (not_lt.mpr (right hu.symm).1)
  | next e he _ ih =>
    generalize hu : head e = v at g
    cases g with
    | here hj => exact absurd hj (not_lt.mpr (right hu).1)
    | next f hf h =>
      have eg := card_le_one.mp (bounds hx (head f)).1
        e (mem_incident.mpr ⟨he,hu⟩) f (mem_incident.mpr ⟨hf,rfl⟩)
      subst f
      exact ih h

private theorem starts_of_mem {u v w i L} (h : Goes x u v L) (g : Starts x i u)
    (m : w ∈ visits u L) : Starts x i w := by
  induction L generalizing u with
  | nil => simp [visits] at m; exact m ▸ g
  | cons e L ih =>
    rw [Goes] at h
    rcases List.mem_cons.mp m with rfl|m
    · exact g
    · exact ih h.2.2 (.next e h.2.1 (h.1.symm ▸ g)) m

private theorem follows (hx : Binary x) {u j j' L K}
    (h : Goes x u (.inl (p+j)) L) (g : Goes x u (.inl (p+j')) K) : L = K := by
  induction L generalizing u K with
  | nil =>
    cases K with
    | nil => rfl
    | cons f K =>
      rw [Goes] at h
      rw [Goes] at g
      have := left (g.1.trans h)
      omega
  | cons e L ih =>
    rw [Goes] at h
    cases K with
    | nil =>
      rw [Goes] at g
      have := left (h.1.trans g)
      omega
    | cons f K =>
      rw [Goes] at g
      have eg := card_le_one.mp (bounds hx u).2
        e (mem_incident.mpr ⟨h.2.1,h.1⟩) f (mem_incident.mpr ⟨g.2.1,g.1⟩)
      subst f
      exact congrArg (e :: ·) (ih h.2.2 g.2.2)

theorem partition (hx : Binary x) : Partition x := by
  constructor
  · intro e
    constructor
    · intro he
      obtain ⟨i,L,hi,hL⟩ := begin_at hx e he
      obtain ⟨j,K,hj,hK⟩ := end_at hx e he
      have h := hL.append (show Goes x (tail e) _ (e::K) from ⟨rfl,he,hK⟩)
      exact ⟨i,j,L ++ e::K,⟨hi,hj,h,h.mono.2⟩,by simp⟩
    · rintro ⟨i,j,L,h,g⟩
      exact h.2.2.1.active g
  · rintro i j L i' j' L' ⟨hi,_,h,_⟩ ⟨hi',_,h',_⟩ ne w hw hw'
    have eq := origin hx (starts_of_mem h (.here hi) hw) (starts_of_mem h' (.here hi') hw')
    subst i'
    exact ne (follows hx h h')

theorem read_selected {S} (s : Slots p m S) (h : net tail head x = demand p S) :
    selected x = S := by
  ext k
  simp only [selected,mem_filter,h,demand,sub_add_cancel]
  by_cases hk : k ∈ S
  · simp [hk,s.1 hk]
  · simp [hk]

theorem boundary (hx : Binary x) : Slots p m (selected x) ∧ net tail head x = demand p (selected x) := by
  obtain ⟨S,s,h⟩ := read_slots hx.1 hx.2
  rw [read_selected s h]
  exact ⟨s,h⟩

theorem wire_binary {S H} (s : Slots p m S) (h : Admissible p m S H) :
    Binary (wire H : Arc p m → ℤ) ∧ selected (wire H : Arc p m → ℤ) = S := by
  obtain ⟨a,b⟩ := (gridFlows _ s).mpr ⟨H,h,rfl⟩
  exact ⟨⟨a,by intros; rw [b]; rfl⟩,read_selected s b⟩

theorem flowSets : FlowSets := by
  intro p m
  exact ⟨fun x h ↦ ⟨(boundary h).1,partition h,(boundary h).2⟩,
    fun S s ↦ ⟨_,wire_binary s (canonical_admissible s)⟩⟩

end Mesh

end GroupOptimization.GeneralDeltaIP.Astra.Planar
