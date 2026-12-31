import GeneralDeltaChallenges.ClauseBonus

/-! # Assignments and complete independent selections -/

namespace GroupOptimization.GeneralDeltaIP.Stable.Clause

open Finset
open scoped Classical

variable {V : Type} [Fintype V] {S : Finset (Point V)}

private theorem chosen (b : V → Bool) (x : Point V) :
    x ∈ select b ↔ b (literal x).1 = (literal x).2 := by simp [select]

theorem read_select (b : V → Bool) : read (select b) = b := by
  funext i
  simp [read, chosen, literal]

def Exclusive (S : Finset (Point V)) : Prop :=
  ∀ i, Sum.inl i ∈ S → ∀ y, Sum.inr (i,y) ∉ S

omit [Fintype V] in
theorem exclusive {C : System V} (ind : Independent (graph C) S) : Exclusive S :=
  fun _ hi _ hy ↦ ind hi hy (.inl rfl)

theorem exclusive_select (b : V → Bool) : Exclusive (select b) := by
  intro i hi y
  simp only [chosen, literal] at hi ⊢
  simp [hi]

theorem complete_select (b : V → Bool) : Complete (select b) := by
  intro i y
  cases h : b i <;> simp [chosen, literal, h]

theorem Exclusive.recover (single : Exclusive S) (full : Complete S) : S = select (read S) := by
  ext u
  rcases u with i | ⟨i,y⟩
  · rw [chosen]
    change Sum.inl i ∈ S ↔ read S i = true
    simp [read]
  rw [chosen]
  change Sum.inr (i,y) ∈ S ↔ read S i = false
  simp only [read, decide_eq_false_iff_not]
  exact ⟨fun hy hi ↦ single i hi y hy, fun hi ↦ (full i y).resolve_left hi⟩

omit [Fintype V] in
private theorem lit_ref (x y : Literal V) : literal (ref x y) = x := by
  rcases x with ⟨i, b⟩
  cases b <;> rfl

private theorem mem_ref (b : V → Bool) (x y : Literal V) :
    ref x y ∈ select b ↔ b x.1 = x.2 := by
  simp [select, lit_ref]

theorem equivalence : Equivalence := by
  intro V _ C b
  constructor
  · rintro ⟨ok, valid⟩
    constructor
    · intro u hu
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      have eq := (mem_filter.mp hu).2
      simpa only [eq, Prod.mk.eta] using ok (literal u).1
    intro u hu v hv edge
    rcases edge with link | ⟨x,y,ban,rfl,rfl⟩
    · rcases u with i | ⟨i,x⟩ <;> rcases v with j | ⟨j,y⟩
      · exact link
      · change i = j at link
        subst j
        exact exclusive_select b i hu y hv
      · change j = i at link
        subst i
        exact exclusive_select b j hv x hu
      exact link
    apply valid x.1 y.1
    rwa [(mem_ref b x y).mp hu, (mem_ref b y x).mp hv, Prod.mk.eta, Prod.mk.eta]
  rintro ⟨allowed, ind⟩
  have mem (i j : V) : ref (i,b i) (j,b j) ∈ select b := (mem_ref _ _ _).mpr rfl
  constructor
  · intro i
    have ok := (mem_filter.mp (allowed (mem i i))).2
    rwa [lit_ref] at ok
  intro i j bad
  exact ind (mem i j) (mem j i) (.inr ⟨_, _, bad, rfl, rfl⟩)

end GroupOptimization.GeneralDeltaIP.Stable.Clause
