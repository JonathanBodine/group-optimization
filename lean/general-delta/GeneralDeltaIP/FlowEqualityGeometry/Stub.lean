import GeneralDeltaIP.FlowEqualityGeometry.Trip

/-! # Converting internal linkage sites into fresh leaves -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Equality.Geometry

open Finset GainGraphs DirectedPaths
open scoped Classical

variable {V I G : Type} [AddCommGroup G] {f : I → Dart V} {γ : I → G}
    {R X : Finset V} {x y z : State V} {a b : G} {A B : Set V} {E F : Set I}
    {w h p l t n : ℕ}

abbrev Port (w : ℕ) := Bool × Fin w

def outside (R : Finset V) (A : Set V) (X : Finset V) : Set V := ↑(R \ X) \ A

def Out (f : I → Dart V) (γ : I → G) (R : Finset V) (A : Set V) (u : Terminals V w)
    (X : Finset V) (d e : Bool) (g : G) : Prop :=
  ∃ i j, Trip f γ (outside R A X) Set.univ (u (d,i)) (mate (u (e,j))) g

def Pass (f : I → Dart V) (γ : I → G) (R : Finset V) (A : Set V) (u : Terminals V w)
    (h : ℕ) (H : AddSubgroup G) : Prop :=
  ∀ X : Finset V, X.card ≤ h →
    (∀ d, ∃ a, Out f γ R A u X d d a) ∧
    ∀ D : AddSubgroup G, (∀ a, Out f γ R A u X true false a → a ∈ D) →
      (∀ a b, Out f γ R A u X true true a → Out f γ R A u X false false b → a+b ∈ D) →
        H ≤ D

def Protected (f : I → Dart V) (γ : I → G) (R : Finset V) (A : Set V)
    (u : Terminals V w) (h : ℕ) : Prop :=
  ∀ P : Finset (Port w), (P.filter fun i ↦ i.1).card = (P.filter fun i ↦ !i.1).card →
    P.card ≤ 4*h → ∃ T : Finset I, (∑ i ∈ T, Values f i) = -(∑ j ∈ P, atom (u j)) ∧
      (∑ i ∈ T, γ i) = 0 ∧
      ∀ i ∈ T, (f i).tail.1 ∈ R ∧ (f i).head.1 ∈ R ∧ ((f i).tail.1 ∈ A ∨ (f i).head.1 ∈ A)

def Goal (f : I → Dart V) (γ : I → G) (R : Finset V) (H : AddSubgroup G) (p h b : ℕ) : Prop :=
  ∃ (V' I' : Type) (_ : Fintype V') (_ : Fintype I') (w : ℕ)
      (f' : I' → Dart V') (γ' : I' → G) (τ : Terminals V' w),
      (lift (Set.range f')).Pack univ p ∧ Separated τ ∧ Leaves f' τ ∧ Detects f' γ' τ b H ∧
      ∀ g, OpenWord f' γ' τ h g → Realized f γ R g

namespace Stub

variable (f R A) (u : Terminals V w)

abbrev Site (V : Type) (w : ℕ) := V ⊕ Port w
abbrev Main := {i : I // (f i).tail.1 ∈ R ∧ (f i).head.1 ∈ R ∧
    (f i).tail.1 ∉ A ∧ (f i).head.1 ∉ A}
abbrev Edge (w : ℕ) := Main f R A ⊕ Port w

def old (x : State V) : State (Site V w) := (.inl x.1,x.2)
def leaves (V : Type) (w : ℕ) : Terminals (Site V w) w := fun i ↦ (.inr i,true)

def arc : Edge f R A w → Dart (Site V w)
  | .inl i => ⟨old (f i).tail,old (f i).head,fun eq ↦ (f i).diff (Sum.inl.inj eq)⟩
  | .inr j => ⟨leaves V w j,old (u j),by simp [leaves,old]⟩

def label (γ : I → G) : Edge f R A w → G
  | .inl i => γ i
  | .inr _ => 0

theorem law : Leaves (arc f R A u) (leaves V w) := by
  rintro z x y ⟨i,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ <;> cases i <;> simp [arc,leaves,mate,old]

def retract : State (Site V w) → State V
  | (.inl i,d) => (i,d)
  | (.inr j,d) => if d then u j else mate (u j)

theorem flip (x : State (Site V w)) : retract u (mate x) = mate (retract u x) := by
  rcases x with ⟨i|j,_|_⟩ <;> simp [retract,mate]

variable {f R A u} [Fintype V]

def base (S : Finset (State (Site V w))) := univ.filter fun x : State V ↦ old x ∈ S

private theorem projection {S : Finset (State (Site V w))}
    {x y : State (Site V w)} (hx : x ∈ S) (hy : y ∈ S)
    (edge : (lift (Set.range (arc f R A u))).adj x y) :
    retract u x ∈ base S ∧ retract u y ∈ base S ∧
    (retract u x = retract u y ∨ (lift (Set.range f)).adj (retract u x) (retract u y)) := by
  have mem {x : State V} (h : old x ∈ S) : x ∈ base S := mem_filter.mpr ⟨mem_univ _,h⟩
  obtain ⟨e,⟨i,rfl⟩,go⟩ := edge
  cases i with
  | inl i =>
    rcases go with (⟨rfl,rfl⟩|⟨rfl,rfl⟩)|(⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact ⟨mem hx,mem hy,.inr ⟨_,⟨i,rfl⟩,.inl (.inl ⟨rfl,rfl⟩)⟩⟩
    · exact ⟨mem hx,mem hy,.inr ⟨_,⟨i,rfl⟩,.inl (.inr ⟨rfl,rfl⟩)⟩⟩
    · exact ⟨mem hx,mem hy,.inr ⟨_,⟨i,rfl⟩,.inr (.inl ⟨rfl,rfl⟩)⟩⟩
    exact ⟨mem hx,mem hy,.inr ⟨_,⟨i,rfl⟩,.inr (.inr ⟨rfl,rfl⟩)⟩⟩
  | inr j =>
    rcases go with (⟨rfl,rfl⟩|⟨rfl,rfl⟩)|(⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact ⟨mem hy,mem hy,.inl rfl⟩
    · exact ⟨mem hx,mem hx,.inl rfl⟩
    · exact ⟨mem hx,mem hx,.inl rfl⟩
    exact ⟨mem hy,mem hy,.inl rfl⟩

private theorem negative {S : Finset (State (Site V w))}
    (_stable : (lift (Set.range (arc f R A u))).Stable S)
    (bad : (lift (Set.range (arc f R A u))).Bad S) :
    (lift (Set.range f)).Bad (base S) := by
  obtain ⟨_,x,ne,k,_,path⟩ := bad
  have aux {x y n} (p : (lift (Set.range (arc f R A u))).Walk S n x y) :
      x = y ∨ ∃ m, (lift (Set.range f)).Walk (base S) m (retract u x) (retract u y) := by
    induction p with
    | here => exact Or.inl rfl
    | step hx edge path ih =>
      obtain ⟨a,b,c⟩ := projection hx path.left edge
      right
      rcases ih with rfl | ⟨m,path⟩
      · rcases c with eq|edge
        · rw [eq]; exact ⟨_,.here b⟩
        exact ⟨_,.step a edge (.here b)⟩
      rcases c with eq|edge
      · rw [eq]; exact ⟨_,path⟩
      exact ⟨_,.step a edge path⟩
  obtain ⟨m,p⟩ := (aux path).resolve_left (Ne.symm ne)
  change (lift (Set.range f)).Walk _ _ _ (retract u (mate x)) at p
  rw [flip] at p
  exact ⟨m,_,mate_distinct _,m,le_rfl,p⟩

theorem packing (u : Terminals V w) (R : Finset V) (A : Set V)
    (pack : (lift (Set.range f)).Pack univ p) :
    (lift (Set.range (arc f R A u))).Pack univ p := by
  intro T good sep
  have valid (s) (hs : s ∈ T) := negative (good s hs).2.1 (good s hs).2.2
  have apart {s z} (hs : s ∈ T) (hz : z ∈ T) (ne : s ≠ z) : Disjoint (base s) (base z) :=
    disjoint_left.mpr fun _ ha hb ↦ disjoint_left.mp (sep s hs z hz ne)
      (mem_filter.mp ha).2 (mem_filter.mp hb).2
  have inj : Set.InjOn (base (V := V) (w := w)) (↑T) := by
    intro s hs z hz eq
    by_contra ne
    obtain ⟨_,_,_,_,_,path⟩ := valid s hs
    exact disjoint_left.mp (apart hs hz ne) path.left (eq ▸ path.left)
  rw [← card_image_of_injOn inj]
  apply pack
  · intro s hs
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hs
    exact ⟨subset_univ _,fun _ h ↦ mem_filter.mpr ⟨mem_univ _,
      (good _ hz).2.1 _ (mem_filter.mp h).2⟩,valid _ hz⟩
  intro s hs z hz ne
  obtain ⟨s,hs₁,rfl⟩ := mem_image.mp hs
  obtain ⟨z,hz₁,rfl⟩ := mem_image.mp hz
  exact apart hs₁ hz₁ (fun eq ↦ ne (congrArg _ eq))

end Stub

end GroupOptimization.GeneralDeltaIP.Flow.Equality.Geometry
