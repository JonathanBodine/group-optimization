import GeneralDeltaIP.Paper5.ColoredPaths

/-! # A missing same-side passage permits the consistently colored case -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S5

open Matrix Finset GainGraphs GroupOptimization.GeneralDeltaIP.Flow Flow.Equality Flow.Wick
open scoped Classical

variable {V I G : Type} [AddCommGroup G] {w : ℕ}
    {f : I → Dart V} {γ : I → G} {τ : Terminals V w}
variable {X Y : Finset V} {d a : Bool} {g : G}

theorem firstOnly [Fintype I] [Fintype V] [Fintype G] {p h : ℕ}
    (size : Fintype.card G = h) (pack : (lift (Set.range f)).Pack univ p)
    (sep : Separated τ) (leaves : Leaves f τ) (missing : ∃ g, ¬OpenWord f γ τ (h-1) g)
    (no : ∀ g, ¬Passage f γ τ X d d g) :
    ∃ Y : Finset V, Y.card ≤ portBound p h ∧ detected f γ τ (X ∪ Y) ≠ ⊤ := by
  obtain ⟨b,rev,fixed,colors⟩ := paint sep leaves no
  let P := fun i ↦ b (f i).tail = b (f i).head
  let f' : Subtype P → Dart V := fun i ↦ f i
  let γ' : Subtype P → G := fun i ↦ γ i
  have sub : Set.range f' ⊆ Set.range f := by
    rintro _ ⟨j,rfl⟩
    exact ⟨j.val,rfl⟩
  have ends : Leaves f' τ := by
    rintro z x y ⟨i,h⟩
    exact leaves z x y ⟨i.val,h⟩
  obtain ⟨u,m⟩ := missing
  obtain ⟨Y,lim,proper⟩ := testPorts (γ := γ') size (lift_pack_mono sub pack) sep ends
    ⟨u,keepMissing m⟩ (Or.inr ⟨b,rev,fun j ↦ j.property,fixed⟩)
  refine ⟨Y,lim,fun eq ↦ proper (top_unique ?_)⟩
  rw [← eq,detected,AddSubgroup.closure_le]
  rintro g (pass | ⟨i,j,ii,jj,_⟩)
  · apply AddSubgroup.subset_closure
    apply Or.inl
    cases d
    · exact reversePassage (passFrom b rev colors (reversePassage pass))
    exact passFrom b rev colors pass
  have smaller {c : Bool} {v : G} (h : Passage f γ τ (X ∪ Y) c c v) :
      Passage f γ τ X c c v := by
    obtain ⟨l,r,W,s,t,a,e⟩ := h
    exact ⟨l,r,W,s,t,fun x hx u ↦ a x hx (in_both.mpr (mem_union_left _ (in_both.mp u))),e⟩
  cases d
  · exact (no j (smaller jj)).elim
  exact (no i (smaller ii)).elim

theorem anyPorts [Fintype I] [Fintype V] [Fintype G] {p h : ℕ}
    (size : Fintype.card G = h) (pack : (lift (Set.range f)).Pack univ p)
    (sep : Separated τ) (leaves : Leaves f τ) (missing : ∃ g, ¬OpenWord f γ τ (h-1) g) :
    ∃ X : Finset V, X.card ≤ 2 * portBound p h ∧ detected f γ τ X ≠ ⊤ := by
  by_cases many : ∀ X : Finset V, X.card ≤ portBound p h →
       ∀ d : Bool, ∃ g, Passage f γ τ X d d g
  · obtain ⟨X,lim,n⟩ := testPorts size pack sep leaves missing (Or.inl many)
    exact ⟨X,by omega,n⟩
  push Not at many
  obtain ⟨X,small,d,no⟩ := many
  obtain ⟨Y,lim,n⟩ := firstOnly size pack sep leaves missing no
  exact ⟨_,(card_union_le X Y).trans (by omega),n⟩

end GroupOptimization.GeneralDeltaIP.Paper.S5
