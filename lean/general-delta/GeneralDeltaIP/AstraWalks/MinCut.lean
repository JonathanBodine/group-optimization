import GeneralDeltaChallenges.AstraWalksNetwork

/-! # The least minimum source side -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Network
open Finset
open scoped Classical

variable {V E : Type} [Fintype V] [Fintype E]
variable {D : Net V E} {S T R F : Finset V} {O U Z : Finset E} {k b n : ℕ}
  {u v : V} {e : E}

omit [Fintype V] [Fintype E] in
theorem Access.shrink (h : Access D O u) (l : U ⊆ O) : Access D U u := by
  induction h with
  | start => exact .start
  | step _ e ih => exact .step ih fun m ↦ e (l m)

def reached (D : Net V E) (Z : Finset E) := univ.filter (Access D Z)

omit [Fintype E] in
@[simp] theorem seen : u ∈ reached D Z ↔ Access D Z u := by simp [reached]

omit [Fintype V] in
@[simp] theorem exit_iff : e ∈ boundary D R ↔ D.tail e ∈ R ∧ D.head e ∉ R := by simp [boundary]

theorem closed : boundary D (reached D Z) ⊆ Z := by
  intro e h
  obtain ⟨u,v⟩ := exit_iff.mp h
  exact Classical.byContradiction fun no ↦ v (seen.mpr (.step (seen.mp u) no))

theorem source (h : cuts D T Z) : Side D T (reached D Z) :=
  ⟨seen.mpr .start,disjoint_left.mpr fun v m n ↦ h.2 v n (seen.mp m),closed.trans h.1⟩

omit [Fintype V] in
theorem inside (root : D.root ∈ R) (sub : boundary D R ⊆ Z) (h : Access D Z u) : u ∈ R := by
  induction h with
  | start => exact root
  | step _ e ih => exact Classical.byContradiction fun n ↦ e (sub (exit_iff.mpr ⟨ih,n⟩))

omit [Fintype V] in
private theorem submod (D : Net V E) (R F : Finset V) :
    boundary D (R ∪ F) ∪ boundary D (R ∩ F) ⊆ boundary D R ∪ boundary D F ∧
    (boundary D (R ∪ F)).card + (boundary D (R ∩ F)).card ≤
      (boundary D R).card + (boundary D F).card := by
  have a : boundary D (R ∪ F) ∪ boundary D (R ∩ F) ⊆ boundary D R ∪ boundary D F := by
    intro e
    simp only [mem_union,exit_iff,mem_inter]
    tauto
  have b : boundary D (R ∪ F) ∩ boundary D (R ∩ F) ⊆ boundary D R ∩ boundary D F := by
    intro e
    simp only [mem_inter,exit_iff,mem_union]
    tauto
  exact ⟨a,by simpa only [card_union_add_card_inter] using Nat.add_le_add (card_le_card a) (card_le_card b)⟩

theorem least (h : Lower D T k) (w : ∃ R, Side D T R ∧ (boundary D R).card = k) :
    ∃ R, Side D T R ∧ (boundary D R).card = k ∧
      ∀ F, Side D T F → (boundary D F).card = k → R ⊆ F := by
  let A := univ.filter fun R ↦ Side D T R ∧ (boundary D R).card = k
  have ne : A.Nonempty := by
    obtain ⟨R,e⟩ := w
    exact ⟨R,mem_filter.mpr ⟨mem_univ _,e⟩⟩
  obtain ⟨R,m,r⟩ := exists_min_image A Finset.card ne
  obtain ⟨a,b⟩ := (mem_filter.mp m).2
  refine ⟨R,a,b,?_⟩
  intro F c d
  obtain ⟨u,z⟩ := submod D R F
  have sub := u.trans (union_subset a.2.2 c.2.2)
  have U : Side D T (R ∪ F) := ⟨mem_union_left _ a.1,disjoint_union_left.mpr ⟨a.2.1,c.2.1⟩,
    subset_union_left.trans sub⟩
  have I : Side D T (R ∩ F) := ⟨mem_inter.mpr ⟨a.1,c.1⟩,a.2.1.mono_left inter_subset_left,
    subset_union_right.trans sub⟩
  have l := h _ U
  have q := h _ I
  have v := r (R ∩ F) (mem_filter.mpr ⟨mem_univ _,I,by omega⟩)
  exact inter_eq_left.mp (eq_of_subset_of_card_le inter_subset_left v)

end GroupOptimization.GeneralDeltaIP.AstraWalks.Network
