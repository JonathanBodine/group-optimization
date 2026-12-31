import GeneralDeltaChallenges.MarkPool
import GeneralDeltaIP.MarkThin.Results
import GeneralDeltaIP.MarkNetwork.Boundary

/-! # Whole marked edge sets and their vertex boundaries -/

namespace GroupOptimization.GeneralDeltaIP.Mark.Selection

open Finset Thinning
open scoped Classical

variable {ι C V : Type} [Fintype C] {G : Ends ι V}
  {e : C → Fin 3 → ι} {Y S : Set ι} {a : C → Fin 3 → V} {cog : Bool}

noncomputable abbrev marks (e : C → Fin 3 → ι) (S : Set ι) := side e univ S

theorem mono (e : C → Fin 3 → ι) (sub : Y ⊆ S) : marks e Y ⊆ marks e S := by
  intro c hc
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  rcases (mem_filter.mp hc).2 with h|h|h
  · exact .inl ⟨sub h.1,sub h.2⟩
  · exact .inr (.inl ⟨sub h.1,sub h.2⟩)
  exact .inr (.inr ⟨sub h.1,sub h.2⟩)

theorem down (h : minority e S) (sub : Y ⊆ S) : minority e Y :=
  (Nat.mul_le_mul_left 2 (card_le_card (mono e sub))).trans h

theorem count [Fintype ι] (net : Network G cog e a) (h : minority e S) :
    2 * (marks e S).card ≤ width G S := by
  have part := partition e univ S
  rw [card_univ] at part
  unfold minority at h
  have low := net.lower S
  rw [min_eq_left (by omega)] at low
  exact low.trans (Nat.sub_le _ _)

theorem clean_inter (h : Clean e univ Y) (g : Clean e univ S) : Clean e univ (Y ∩ S) := by
  simpa only [Set.compl_union,compl_compl] using
    clean_compl (clean_union (clean_compl h) (clean_compl g)).1

theorem clean_diff (h : Clean e univ Y) (g : Clean e univ S) :
    Clean e univ (Y \ S) ∧ marks e (Y \ S) = marks e Y \ marks e S := by
  refine ⟨clean_inter h (clean_compl g),?_⟩
  ext c
  have eq := votes_iff (v := e c) (S := Y \ S) (q := votes (e c) Y ∧ ¬ votes (e c) S)
    (fun i ↦ by rw [Set.mem_sdiff,h c (mem_univ _) i,g c (mem_univ _) i])
  simp [marks,side,eq]

theorem mark_range (sep : Separated e univ) (c : C) :
    Clean e univ (Set.range (e c)) ∧ marks e (Set.range (e c)) = {c} := by
  have h (d : C) (i) : e d i ∈ Set.range (e c) ↔ d = c := by
    constructor
    · rintro ⟨j,hj⟩
      exact by_contra fun ne ↦ sep d (mem_univ _) c (mem_univ _) ne i j hj.symm
    rintro rfl
    exact ⟨_,rfl⟩
  refine ⟨fun d _ i ↦ (h d i).trans (votes_iff (h d)).symm,?_⟩
  ext d
  simp [marks,side,votes_iff (h d)]

theorem empty (G : Ends ι V) : width G ∅ = 0 := by
  simp [width,border,touches]

theorem incident_pair {i : ι} {u v w : V} (meet : Meets G i u v) (h : Incident G i w) :
    w = u ∨ w = v := by
  unfold Meets at meet
  unfold Incident at h
  grind

theorem boundary {r : Fin 3 → ι} {t : Fin 3 → V} (form : Form G cog r t) :
    border G (Set.range r) ⊆ Set.range t := by
    rintro w ⟨⟨_,⟨j,rfl⟩,hw⟩,i,hi,inc⟩
    unfold Form at form
    split at form
    · obtain ⟨u,_,_,meet,only⟩ := form
      rcases incident_pair (meet j) hw with rfl | eq
      · exact (hi (only i inc)).elim
      exact ⟨j,eq.symm⟩
    obtain ⟨_,p,q,r'⟩ := form
    have mem {v z} (h : w = t v ∨ w = t z) : w ∈ Set.range t :=
      h.elim (fun e ↦ ⟨v,e.symm⟩) (fun e ↦ ⟨z,e.symm⟩)
    fin_cases j
    · exact mem (incident_pair p hw)
    · exact mem (incident_pair q hw)
    exact mem (incident_pair r' hw)

theorem triple [Fintype V] {r : Fin 3 → ι} {t : Fin 3 → V} (form : Form G cog r t) :
    width G (Set.range r) ≤ 3 := by
  have sub := boundary form
  have inj : Function.Injective t := by
    unfold Form at form
    split at form
    · obtain ⟨_,h⟩ := form
      exact h.1
    exact form.1
  exact (Set.ncard_le_ncard sub).trans (by rw [Set.ncard_range_of_injective inj,Nat.card_fin])

end GroupOptimization.GeneralDeltaIP.Mark.Selection
