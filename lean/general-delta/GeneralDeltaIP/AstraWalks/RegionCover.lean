import GeneralDeltaIP.AstraWalks.BranchCount

/-! # A maximal family of regions with distinct terminal contacts -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Ports
open GeneralDeltaIP.Flow Signs DirectedPaths Finset Relation
open scoped Classical

variable {V I P : Type} {f : I → Dart V} {p : P → State V}
  {x y z : Node I P} {s : State V} {a b : Place V I P}
  {L : List (Node I P)} {W : List (Place V I P)} {i j : P}

open Equality Wick Pairings Matrix
variable {G : Type} [AddCommGroup G] {γ : Node I P → G} {χ : AddChar G ℂ}
open Trails
variable {side : P → Bool} {O R : Finset (I ⊕ P)} {ω : ℂ} {X : Finset V}
  {q c b₀ : ℕ} {K : Type} [Field K]
variable {S Z D : Finset (Place V I P)} {w u v : Place V I P}
  {ξ : ℕ} {e : Link f p} {A B : Finset (Place V I P)}

def occupied (f : I → Dart V) (p : P → State V) (S Z D : Finset (Place V I P))
    (x : Node I P) (e : Link f p) :=
  Sum.inl x ∈ topDom (walkGraph f p) S Z D ∧
    region f p S Z (.inl x) (origin f p e) ∧ region f p S Z (.inl x) (target f p e)

abbrev Job (f : I → Dart V) (p : P → State V) := Node I P × Link f p

def compatible (f : I → Dart V) (p : P → State V) (a b : Job f p) :=
  a.1 ≠ b.1 ∧ Disjoint (extra f p a.2) (extra f p b.2)

def selection (f : I → Dart V) (p : P → State V) (S Z D : Finset (Place V I P))
    (J : Finset (Job f p)) :=
  (∀ a ∈ J, occupied f p S Z D a.1 a.2) ∧
    ∀ a ∈ J, ∀ b ∈ J, a ≠ b → compatible f p a b

variable [Fintype V] [Fintype I]

theorem selection_size {J : Finset (Job f p)} (h : selection f p S Z D J)
    (pack : FewCycles f q) (stable : ∀ u, Signs.flip u ∈ Z → u ∈ Z) :
    J.card ≤ 7*q := by
  choose L a using fun i : J ↦ branch D stable (h.1 _ i.property).2.1
  choose R b using fun i : J ↦ branch D stable (h.1 _ i.property).2.2
  rw [← Fintype.card_coe]
  refine branch_count pack (fun i : J ↦ i.val.1) (fun i ↦ i.val.2) L R ?_ ?_
    (fun i ↦ (h.1 _ i.property).1) a b
  · intro i j e
    by_contra ne
    exact (h.2 _ i.property _ j.property (fun t ↦ ne (Subtype.ext t))).1 e
  intro i j ne
  exact (h.2 _ i.property _ j.property (fun t ↦ ne (Subtype.ext t))).2

variable [Fintype P]

theorem region_cover (pack : FewCycles f q) (p : P → State V)
    (S Z D : Finset (Place V I P)) (stable : ∀ u, Signs.flip u ∈ Z → u ∈ Z) :
    ∃ (H : Finset (Node I P)) (X : Finset V), H.card ≤ 7*q ∧ X.card ≤ 7*q ∧
      ∀ x e, occupied f p S Z D x e → x ∈ H ∨ ¬Disjoint (extra f p e) X := by
  let F := univ.filter (selection f p S Z D)
  have m : F.Nonempty := ⟨∅,mem_filter.mpr ⟨mem_univ _,by simp [selection]⟩⟩
  obtain ⟨J,t,max⟩ := exists_max_image F card m
  have a := (mem_filter.mp t).2
  have k := selection_size a pack stable
  let H := J.image Prod.fst
  let X := J.biUnion fun i ↦ extra f p i.2
  have b : X.card ≤ J.card * 1 := by
    apply card_biUnion_le_card_mul
    intro i _
    cases e : i.2 <;> simp [extra]
  refine ⟨H,X,card_image_le.trans k,by omega,?_⟩
  intro x e h
  by_cases r : x ∈ H
  · exact .inl r
  right
  intro dis
  let u : Job f p := (x,e)
  have fresh : u ∉ J := fun n ↦ r (mem_image_of_mem _ n)
  have sep (i) (n : i ∈ J) : compatible f p u i := by
    refine ⟨fun l ↦ r (mem_image.mpr ⟨i,n,l.symm⟩),?_⟩
    exact Disjoint.mono_right (fun _ m ↦ mem_biUnion.mpr ⟨_,n,m⟩) dis
  have ok : selection f p S Z D (insert u J) := by
    constructor
    · intro i n
      rcases mem_insert.mp n with rfl|v
      · exact h
      exact a.1 i v
    intro i n j m ne
    rcases mem_insert.mp n with l|v
    · subst i; exact sep _ ((mem_insert.mp m).resolve_left ne.symm)
    rcases mem_insert.mp m with l|w
    · subst j; exact ⟨(sep _ v).1.symm,(sep _ v).2.symm⟩
    exact a.2 i v j w ne
  have t := max _ (mem_filter.mpr ⟨mem_univ _,ok⟩)
  rw [card_insert_of_notMem fresh] at t
  omega

end GroupOptimization.GeneralDeltaIP.AstraWalks.Ports