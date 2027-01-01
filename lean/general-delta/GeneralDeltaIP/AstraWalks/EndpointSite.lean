import GeneralDeltaIP.AstraWalks.RegionArm

/-! # A pair of arms yields a physical unbalanced cycle -/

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

def extra (f : I → Dart V) (p : P → State V) : Link f p → Finset V
  | .inr _ => ∅
  | .inl e => {e.property.2.choose}

def origin (f : I → Dart V) (p : P → State V) (e : Link f p) : Place V I P :=
  .inl (leftEnd (dirs f p) e)

def target (f : I → Dart V) (p : P → State V) (e : Link f p) : Place V I P :=
  .inl (rightEnd (dirs f p) e)

theorem terminal (e : Link f p) :
    target f p e = flip (origin f p e) ∨
    ∃ v ∈ extra f p e, (walkGraph f p).Adj (origin f p e) (.inr (v,false)) ∧
      (walkGraph f p).Adj (target f p e) (.inr (v,true)) := by
  cases e with
  | inr => exact .inl rfl
  | inl e =>
    obtain ⟨l,r⟩ := e.property.2.choose_spec
    right
    refine ⟨_,mem_singleton_self _,l,?_⟩
    simp only [target,rightEnd,dirs,mate_twice]
    exact r

theorem end_reached (t : s.1 ∈ extra f p e) :
    (walkGraph f p).Adj (origin f p e) (.inr s) ∨
      (walkGraph f p).Adj (target f p e) (.inr s) := by
  cases e with
  | inr => exact (notMem_empty _ t).elim
  | inl e =>
    obtain ⟨l,r⟩ := e.property.2.choose_spec
    rcases s with ⟨v,b⟩
    obtain rfl : v = e.property.2.choose := mem_singleton.mp t
    cases b
    · exact .inl l
    right
    simp only [target,rightEnd,dirs,mate_twice]
    exact r

open private same_tone from GeneralDeltaIP.AstraWalks.Switching

theorem endpoint_tone {σ : V → Bool}
    (pot : ∀ i, Inside f X i → recolor σ (f i).tail = recolor σ (f i).head)
    (sub : extra f p e ⊆ X) :
    tone f p X σ (origin f p e) ≠ tone f p X σ (target f p e) := by
  intro eq
  rcases terminal e with a|⟨v,t,m,n⟩
  · rw [a] at eq
    exact tone_flip _ _ eq.symm
  have a := same_tone pot (a := origin f p e) (b := .inr (v,false)) trivial (sub t) m
  have b := same_tone pot (a := target f p e) (b := .inr (v,true)) trivial (sub t) n
  exact tone_flip (f := f) (p := p) (X := X) σ (.inr (v,false)) (b.symm.trans (eq.symm.trans a))

variable [Fintype V]

def ground (A : Finset (Place V I P)) : Finset V :=
  univ.filter fun v ↦ ∃ b, Sum.inr (v,b) ∈ A

theorem ground_sub (u : Place V I P) (m : u ∈ A) (h : ground A ⊆ X) :
    Signs.allowed X u := by
  cases u with
  | inl => exact trivial
  | inr y => exact h (mem_filter.mpr ⟨mem_univ _,y.2,m⟩)

variable [Fintype I]

def within (f : I → Dart V) (X : Finset V) := univ.filter (Inside f X)

omit [Fintype V] in
theorem within_sub : vertices f (within f X) ⊆ X := by
  intro v t
  obtain ⟨i,a,b⟩ := mem_biUnion.mp t
  rcases mem_insert.mp b with rfl|h
  · exact (mem_filter.mp a).2.1
  rw [mem_singleton.mp h]
  exact (mem_filter.mp a).2.2

theorem arm_negative (l : Branch f p S Z D w (origin f p e) A)
    (r : Branch f p S Z D w (target f p e) B) :
    Trails.Negative f (within f (ground (A ∪ B) ∪ extra f p e)) := by
  rintro ⟨σ,h⟩
  let X := ground (A ∪ B) ∪ extra f p e
  have pot : ∀ i, Inside f X i → recolor σ (f i).tail = recolor σ (f i).head :=
    fun i a ↦ h i (mem_filter.mpr ⟨mem_univ _,a⟩)
  exact endpoint_tone (e := e) pot subset_union_right
    ((l.tone_eq X σ pot (fun z m ↦ ground_sub z (mem_union_left _ m) subset_union_left)).trans
      (r.tone_eq X σ pot (fun z m ↦ ground_sub z (mem_union_right _ m) subset_union_left)).symm)

end GroupOptimization.GeneralDeltaIP.AstraWalks.Ports