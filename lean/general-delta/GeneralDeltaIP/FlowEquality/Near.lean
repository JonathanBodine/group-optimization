import GeneralDeltaIP.FlowEquality.Frontier

/-! # Covering every essential cut with at most one unit of slack -/

namespace GroupOptimization.GeneralDeltaIP.Flow.Equality

open Finset DirectedPaths
open scoped Classical

namespace Cut

variable {U : Type} [DecidableEq U] [Fintype U]
  {D : Digraph U} {S T X R : Finset U} {k : ℕ}

private theorem escapes (avoid : Disjoint R T) (cut : Essential D S T X)
    {x : U} (hx : x ∈ X) (mem : x ∈ R) :
    ∃ b ∈ rim D S R, b ∉ front D S (seen D S X) := by
  by_contra! no
  have stays (v) (h : Access D S (X.erase x) v) : v ∈ R ∨ Access D S X v := by
    have tr {u} (f : u ∈ front D S R) (out : u ∉ X.erase x) : u ∈ R ∨ Access D S X u := by
      by_cases m : u ∈ R
      · exact Or.inl m
      right
      have free : u ∉ X := fun h ↦ out (mem_erase.mpr ⟨fun eq ↦ m (eq ▸ mem),h⟩)
      rcases front_mem.mp (no _ (mem_sdiff.mpr ⟨f,m⟩)) with start|⟨y,hy,e⟩
      · exact .start start free
      exact .step (seen_mem.mp hy) e free
    induction h with
    | start s out => exact tr (front_mem.mpr (Or.inl s)) out
    | @step u v _ e out ih =>
      rcases ih with r|a
      · exact tr (front_mem.mpr (Or.inr ⟨_,r,e⟩)) out
      by_cases eq : v = x
      · exact Or.inl (eq ▸ mem)
      exact Or.inr (.step a e fun h ↦ out (mem_erase.mpr ⟨eq,h⟩))
  exact cut.2 x hx fun t ht a ↦ (stays t a).elim
    (fun r ↦ disjoint_left.mp avoid r ht) (cut.1 t ht)

private theorem addTarget
    (small : Smallest D S T R k) (b : U) (hb : b ∈ rim D S R) :
    ∃ Y : Finset U, Y.card ≤ k+1 ∧ ∀ X, Cuts D S T X → X.card ≤ k+1 →
      b ∉ front D S (seen D S X) → ∀ x ∈ X, ¬Access D S Y x := by
  by_cases start : b ∈ S
  · exact ⟨∅,by simp,fun _ _ _ no ↦ (no (front_mem.mpr (Or.inl start))).elim⟩
  obtain ⟨r,hr,adj⟩ := (front_mem.mp (mem_sdiff.mp hb).1).resolve_left start
  have ext (X) (cut : Cuts D S (insert r T) X) : Cuts D S T X :=
    fun x hx ↦ cut _ (mem_insert_of_mem hx)
  have more (X) (cut : Cuts D S (insert r T) X) : k+1 ≤ X.card := by
    apply Nat.succ_le_of_lt
    by_contra! le
    have inc := small.2.2 _ (disjoint (ext X cut)) ((card_le_card rim_subset).trans le)
    exact cut r (mem_insert_self ..) (seen_mem.mp (inc hr))
  obtain ⟨Y,le,ok⟩ := shields more
  refine ⟨Y,le,fun X cut size no ↦ ok X ?_ size⟩
  intro y hy
  rcases mem_insert.mp hy with rfl|m
  · exact fun a ↦ no (front_mem.mpr (Or.inr ⟨_,seen_mem.mpr a,adj⟩))
  exact cut _ m

end Cut

open Cut


theorem nearCuts : NearCuts := by
  intro U _ _ D S T k lower
  by_cases h : ∃ X, Cuts D S T X ∧ X.card ≤ k
  · obtain ⟨R,min⟩ := smallest lower h
    choose! Y size shields using addTarget min
    refine ⟨rim D S R ∪ (rim D S R).biUnion Y,?_,?_⟩
    · apply (card_union_le _ _).trans
      have count := card_biUnion_le (s := rim D S R) (t := Y)
      have lim := count.trans (sum_le_sum size)
      simp [min.2.1] at lim ⊢
      omega
    intro X cut le x hx a
    obtain ⟨b,hb,no⟩ := escapes min.1 cut hx (stopped (a.shrink subset_union_left))
    exact shields b hb X cut.1 le no x hx
      (a.shrink ((subset_biUnion_of_mem Y hb).trans subset_union_right))
  obtain ⟨Y,size,ok⟩ := shields (D := D) (S := S) (T := T) (k := k+1)
    (fun X cut ↦ Nat.succ_le_of_lt (lt_of_not_ge (fun le ↦ h ⟨X,cut,le⟩)))
  exact ⟨Y,by omega,fun X cut ↦ ok X cut.1⟩

end GroupOptimization.GeneralDeltaIP.Flow.Equality
