import GroupOptimization.DeltaModularIP.Shared.Jump.Recover

/-! # Separations for the track graph -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.TrackNet

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border Track Packet Jump

variable {I J K L R C S T E F P Q V W : Type} {A : Chart R C S T}
    {a b k m n r s t h d l : ℕ}

def link (G : V → V → Prop) (D : Set V) (x y : V) :=
  x ∈ D ∧ y ∈ D ∧ G x y

def connects (G : V → V → Prop) (D : Set V) (x y : V) :=
  x ∈ D ∧ y ∈ D ∧ Relation.ReflTransGen (link G D) x y

def joins (G : V → V → Prop) (D X Y : Set V) :=
  ∃ x ∈ X, ∃ y ∈ Y, connects G D x y

def pack (G : V → V → Prop) (X Y : Set V) (D : I → Set V) :=
  Pairwise (fun i j ↦ Disjoint (D i) (D j)) ∧ ∀ i, joins G (D i) X Y

def capacity (G : V → V → Prop) (X Y : Set V) (b : ℕ) :=
  ∀ {k : ℕ} (D : Fin k → Set V), pack G X Y D → k ≤ b

structure Split (G : V → V → Prop) (X Y A B : Set V) : Prop where
  cover : A ∪ B = Set.univ
  first : X ⊆ A
  last : Y ⊆ B
  forbid : ∀ u v, u ∉ B → v ∉ A → ¬G u v

end GroupOptimization.DeltaModularIP.Shared.TrackNet

end

/-! # Minimum separations and nested first sides -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.TrackNet

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border Track Packet Jump

variable {I J K L R C S T E F P Q V W : Type} {A : Chart R C S T}
    {a b k m n r s t h d l : ℕ}

structure Least (G : V → V → Prop) (X Y A B : Set V) : Prop extends Split G X Y A B where
  best : ∀ C D, Split G X Y C D → (A ∩ B).ncard ≤ (C ∩ D).ncard
  small : ∀ C D, Split G X Y C D → (C ∩ D).ncard ≤ (A ∩ B).ncard → A.ncard ≤ C.ncard

end GroupOptimization.DeltaModularIP.Shared.TrackNet

end

/-! # Nested least separations in the track graph -/

namespace GroupOptimization.DeltaModularIP.Shared.TrackNet

open scoped Classical

theorem minimum :
    open Finset Matrix Module Binary Function Cap Saturation in
    open Relations Border Track Packet Jump in
    ∀ {V : Type} [Fintype V] (G : V → V → Prop) (X Y : Set V), ∃ A B, Least G X Y A B := by
  intro V _ G X Y
  have existsOrder : ∃ n : ℕ, ∃ A B, Split G X Y A B ∧ (A ∩ B).ncard = n :=
    ⟨_,Set.univ,Set.univ,⟨by simp,Set.subset_univ _,Set.subset_univ _,
      fun u _ hu ↦ (hu (Set.mem_univ u)).elim⟩,rfl⟩
  have existsSize : ∃ m : ℕ, ∃ A B, Split G X Y A B ∧
      (A ∩ B).ncard = Nat.find existsOrder ∧ A.ncard = m := by
    obtain ⟨A,B,h,eq⟩ := Nat.find_spec existsOrder
    exact ⟨_,A,B,h,eq,rfl⟩
  obtain ⟨A,B,h,eq,size⟩ := Nat.find_spec existsSize
  have least (C D : Set V) (ok : Split G X Y C D) : (A ∩ B).ncard ≤ (C ∩ D).ncard :=
    eq.trans_le (Nat.find_min' existsOrder ⟨C,D,ok,rfl⟩)
  refine ⟨A,B,h,least,?_⟩
  intro C D ok le
  exact size.trans_le (Nat.find_min' existsSize
    ⟨C,D,ok,(le_antisymm le (least C D ok)).trans eq,rfl⟩)

private theorem counts {V : Type} [Fintype V] {A B : Set V} (h : A ∪ B = Set.univ) :
    (Set.univ : Set V).ncard + (A ∩ B).ncard = A.ncard + B.ncard := by
  simpa only [h] using Set.ncard_union_add_ncard_inter A B

theorem uncross :
    open Finset Matrix Module Binary Function Cap Saturation in
    open Relations Border Track Packet Jump in
    ∀ {V : Type} [Fintype V] (G : V → V → Prop) (X Y U W A B C D : Set V),
      X ⊆ U → W ⊆ Y → Split G X Y A B → Split G U W C D →
        Split G X Y (A ∩ C) (B ∪ D) ∧ Split G U W (A ∪ C) (B ∩ D) ∧
        ((A ∩ C) ∩ (B ∪ D)).ncard + ((A ∪ C) ∩ (B ∩ D)).ncard =
          (A ∩ B).ncard + (C ∩ D).ncard := by
  intro V _ G X Y U W A B C D xu wy ab cd
  have both (i : V) : (i ∈ A ∨ i ∈ B) ∧ (i ∈ C ∨ i ∈ D) :=
    ⟨show i ∈ A ∪ B by rw [ab.cover]; trivial,
      show i ∈ C ∪ D by rw [cd.cover]; trivial⟩
  have low : Split G X Y (A ∩ C) (B ∪ D) := by
    refine ⟨?_,Set.subset_inter ab.first (xu.trans cd.first),
      ab.last.trans Set.subset_union_left,?_⟩
    · ext i
      specialize both i
      simp only [Set.mem_union,Set.mem_inter_iff,Set.mem_univ]
      tauto
    intro u v hu hv edge
    exact hv ⟨Classical.byContradiction fun va ↦ ab.forbid u v (fun h ↦ hu (.inl h)) va edge,
      Classical.byContradiction fun vc ↦ cd.forbid u v (fun h ↦ hu (.inr h)) vc edge⟩
  have high : Split G U W (A ∪ C) (B ∩ D) := by
    refine ⟨?_,cd.first.trans Set.subset_union_right,
      Set.subset_inter (wy.trans ab.last) cd.last,?_⟩
    · ext i
      specialize both i
      simp only [Set.mem_union,Set.mem_inter_iff,Set.mem_univ]
      tauto
    intro u v hu hv edge
    exact hu ⟨Classical.byContradiction fun ub ↦ ab.forbid u v ub (fun h ↦ hv (.inl h)) edge,
      Classical.byContradiction fun ud ↦ cd.forbid u v ud (fun h ↦ hv (.inr h)) edge⟩
  refine ⟨low,high,?_⟩
  have h₁ := counts ab.cover
  have h₂ := counts cd.cover
  have h₃ := counts low.cover
  have h₄ := counts high.cover
  have h₅ := Set.ncard_union_add_ncard_inter A C
  have h₆ := Set.ncard_union_add_ncard_inter B D
  omega

theorem nested :
    open Finset Matrix Module Binary Function Cap Saturation in
    open Relations Border Track Packet Jump in
    ∀ {V : Type} [Fintype V] (G : V → V → Prop) (X Y U W A B C D : Set V),
      X ⊆ U → W ⊆ Y → Least G X Y A B → Least G U W C D → A ⊆ C ∧ D ⊆ B := by
  intro V _ G X Y U W A B C D xu wy ab cd
  obtain ⟨low,high,eq⟩ := uncross G X Y U W A B C D xu wy ab.toSplit cd.toSplit
  have le := cd.best _ _ high
  have cost : ((A ∩ C) ∩ (B ∪ D)).ncard ≤ (A ∩ B).ncard := by omega
  have first : A ∩ C = A :=
    Set.eq_of_subset_of_ncard_le Set.inter_subset_left (ab.small _ _ low cost)
  have h₁ := counts ab.cover
  have h₂ := counts low.cover
  rw [first] at h₂ cost
  have last : B ∪ D = B :=
    (Set.eq_of_subset_of_ncard_le Set.subset_union_left (by omega)).symm
  exact ⟨fun i hi ↦ (show i ∈ A ∩ C by rwa [first]).2,
    fun i hi ↦ last ▸ (show i ∈ B ∪ D from .inr hi)⟩

end GroupOptimization.DeltaModularIP.Shared.TrackNet

/-! # Ordering successive differences of nested separations -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.TrackNet

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border Track Packet Jump

variable {I J K L R C S T E F P Q V W : Type} {A : Chart R C S T}
    {a b k m n r s t h d l : ℕ}

def covers (G : V → V → Prop) (X H : Set V) :=
  ∀ u ∈ X, ∀ v ∉ X, G u v → u ∈ H ∨ v ∈ H

def layout (G : V → V → Prop) (b : ℕ) (f : V → ℕ) :=
  Injective f ∧ ∀ i : ℕ, ∃ H : Set V, H.ncard ≤ b ∧ covers G {x | f x < i} H

def early (p : Fin (n+1) → V) (i : ℕ) := {x | ∃ a, p a = x ∧ a.val < i}

def late (p : Fin (n+1) → V) (i : ℕ) := {x | ∃ a, p a = x ∧ i ≤ a.val}

structure Ladder (G : V → V → Prop) (p : Fin (n+1) → V) (b : ℕ)
    (A B : ℕ → Set V) : Prop where
  cut : ∀ i, Split G (early p i) (late p i) (A i) (B i)
  bound : ∀ i, (A i ∩ B i).ncard ≤ b
  increasing : Monotone A
  empty : A 0 = ∅
  full : A (n+1) = Set.univ

def layers (A : ℕ → Set V) (z : V → ℕ) :=
  ∀ i x, x ∈ A i ↔ z x < i

def refineSet (z f : V → ℕ) (i j : ℕ) :=
  {v | z v < i ∨ z v = i ∧ f v < j}

def extendsOff (G G' : V → V → Prop) (p : Fin (n+1) → V) :=
  ∀ u v, u ∉ Set.range p → v ∉ Set.range p → G u v → G' u v

end GroupOptimization.DeltaModularIP.Shared.TrackNet

end

namespace GroupOptimization.DeltaModularIP.Shared.TrackNet

open Finset Function
open scoped Classical

theorem makeLayers :
    open Matrix Module Binary Cap Saturation in
    open Relations Border Track Packet Jump in
    ∀ {V : Type} {n b : ℕ} (G : V → V → Prop) (p : Fin (n+1) → V)
      (A B : ℕ → Set V), Ladder G p b A B → ∃ z, layers A z := by
  intro V n b G p A B ladder
  have hit (v : V) : ∃ j : ℕ, v ∈ A (j+1) :=
    ⟨n, by rw [ladder.full]; exact Set.mem_univ _⟩
  refine ⟨fun v ↦ Nat.find (hit v), ?_⟩
  intro i v
  constructor
  · intro hv
    cases i with
    | zero => rw [ladder.empty] at hv; exact (Set.notMem_empty _ hv).elim
    | succ j => exact Nat.lt_succ_of_le (Nat.find_min' (hit v) hv)
  · intro lt
    exact ladder.increasing (Nat.succ_le_of_lt lt) (Nat.find_spec (hit v))

private theorem block_lt {M u v a b : ℕ} (ha : a < M) (hb : b < M) :
    M*u + a < M*v + b ↔ u < v ∨ u = v ∧ a < b := by
  have step {x y i j : ℕ} (hi : i < M) (lt : x < y) : M*x+i < M*y+j := by
    have bound := Nat.mul_le_mul_left M (Nat.succ_le_of_lt lt)
    rw [Nat.mul_succ] at bound
    omega
  rcases lt_trichotomy u v with lt|rfl|gt
  · exact iff_of_true (step ha lt) (.inl lt)
  · simp
  exact iff_of_false (step hb gt).not_gt (by omega)

theorem tieBreak :
    open Matrix Module Binary Cap Saturation in
    open Relations Border Track Packet Jump in
    ∀ {V : Type} [Fintype V] (z f : V → ℕ), Injective f → ∃ g : V → ℕ, Injective g ∧
      ∀ t, ∃ i j, {x | g x < t} = refineSet z f i j := by
  intro V _ z f inj
  let M := univ.sup f + 1
  have small (v : V) : f v < M := Nat.lt_succ_of_le (Finset.le_sup (f := f) (mem_univ v))
  refine ⟨fun x ↦ M*z x + f x, ?_, ?_⟩
  · intro x y eq
    apply inj
    have xy := (block_lt (u := z x) (v := z y) (small x) (small y)).not.mp eq.not_lt
    have yx := (block_lt (u := z y) (v := z x) (small y) (small x)).not.mp eq.not_gt
    omega
  · intro t
    refine ⟨t/M, t%M, ?_⟩
    ext x
    have h := block_lt (u := z x) (v := t/M) (small x) (Nat.mod_lt t (Nat.succ_pos _))
    rw [Nat.div_add_mod] at h
    exact h

end GroupOptimization.DeltaModularIP.Shared.TrackNet

namespace GroupOptimization.DeltaModularIP.Shared.TrackNet

open DirectedPaths Finset
open scoped Classical

private theorem travel {V : Type} {G : V → V → Prop} {D : Set V} {l : List V}
    (ne : l ≠ []) (steps : l.IsChain G) (sub : ∀ x ∈ l, x ∈ D) :
    Relation.ReflTransGen (link G D) (l.head ne) (l.getLast ne) := by
  induction l with
  | nil => exact (ne rfl).elim
  | cons x l ih =>
    cases l with
    | nil => exact .refl
    | cons y l =>
      obtain ⟨edge, rest⟩ := List.isChain_cons_cons.mp steps
      have tail (v) (hv : v ∈ y :: l) := sub v (List.mem_cons_of_mem _ hv)
      have first : link G D x y :=
        ⟨sub x List.mem_cons_self, tail y List.mem_cons_self, edge⟩
      exact .head first (ih (by simp) rest tail)

theorem menger :
    open Matrix Module Binary Function Cap Saturation in
    open Relations Border Track Packet Jump in
    ∀ {V : Type} [Fintype V] (G : V → V → Prop) (X Y : Set V) (b : ℕ),
      capacity G X Y b → ∃ A B, Split G X Y A B ∧ (A ∩ B).ncard ≤ b := by
  intro V _ G X Y b cap
  let N : Digraph V := ⟨G⟩
  rcases linkage_or_barrier N X.toFinset Y.toFinset (b+1) with
    ⟨L, start, stop⟩ | ⟨P, C, start, stop, sub, step, small⟩
  · let D (i : Fin (b+1)) := {x | x ∈ (L.paths i).verts}
    exfalso
    apply (Nat.not_succ_le_self b)
    apply cap D
    refine ⟨fun i j ne ↦ Set.disjoint_left.mpr fun _ hi hj ↦ L.disjoint ne hi hj, ?_⟩
    intro i
    have first : (L.paths i).start ∈ X :=
      Set.mem_toFinset.mp (start (mem_image_of_mem _ (mem_univ i)))
    have last : (L.paths i).finish ∈ Y :=
      Set.mem_toFinset.mp (stop (mem_image_of_mem _ (mem_univ i)))
    exact ⟨_, first, _, last, List.head_mem _, List.getLast_mem _,
      travel _ (L.paths i).chain (fun _ h ↦ h)⟩
  refine ⟨C, (P : Set V)ᶜ, ⟨?_, fun x hx ↦ start (Set.mem_toFinset.mpr hx),
    fun y hy py ↦ disjoint_left.mp stop py (Set.mem_toFinset.mpr hy), ?_⟩, ?_⟩
  · apply Set.eq_univ_of_forall
    intro x
    exact (em (x ∈ P)).imp (fun h ↦ sub h) id
  · intro u v hu hv edge
    exact hv (step u (by_contra hu) v edge)
  · have eq : (C : Set V) ∩ (P : Set V)ᶜ = (↑(C \ P) : Set V) := by
      ext x
      exact mem_sdiff.symm
    rw [eq, Set.ncard_coe_finset]
    exact Nat.le_of_lt_succ small

end GroupOptimization.DeltaModularIP.Shared.TrackNet

/-! # A bounded vertex cover at every prefix -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.TrackNet

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border Track Packet Jump

variable {I J K L R C S T E F P Q V W : Type} {A : Chart R C S T}
    {a b k m n r s t h d l : ℕ}

abbrev Node (K C : Type) (n : ℕ) := (K × Fin (n+1)) ⊕ C

def point (a : K) (i : Fin (n+1)) : Node K C n := .inl (a,i)

def node (L : Plan A K n) : R ⊕ C → Node K C n
  | .inl x => point (L.place x) (L.pos x)
  | .inr c => .inr c

def leg (L : Plan A K n) (U : Set K) (a : K) (i : Fin (n+1)) (c : C) :=
  a ∈ U ∧ contacts L a c ∧ i = L.gap a c

def net (L : Plan A K n) (U : Set K) : Node K C n → Node K C n → Prop
  | .inl (a,i), .inl (b,j) => a ∈ U ∧ a = b ∧ (i.val+1 = j.val ∨ j.val+1 = i.val)
  | .inl (a,i), .inr c => leg L U a i c
  | .inr c, .inl (a,i) => leg L U a i c
  | .inr _, .inr _ => False

def constrained (L : Plan A K n) (b : ℕ) :=
  ∀ (U : Set K) (a : K), a ∈ U → ∀ i,
    capacity (net L U) (early (point a) i) (late (point a) i) b

end GroupOptimization.DeltaModularIP.Shared.TrackNet

end

/-! # Endpoint choices for a nested ladder of minimum separations -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.TrackNet

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border Track Packet Jump

variable {I J K L R C S T E F P Q V W : Type} {A : Chart R C S T}
    {a b k m n r s t h d l : ℕ}

theorem ladders :
    ∀ {V : Type} [Fintype V] {n b : ℕ} (G : V → V → Prop) (p : Fin (n+1) → V),
      (∀ i, capacity G (early p i) (late p i) b) → ∃ A B, Ladder G p b A B := by
  intro V _ n b G p bound
  have find (i : ℕ) : ∃ A B, Split G (early p i) (late p i) A B ∧ (A ∩ B).ncard ≤ b ∧
      (i = 0 → A = ∅) ∧ (n < i → A = Set.univ) ∧
      (0 < i → i ≤ n → Least G (early p i) (late p i) A B) := by
    by_cases z : i = 0
    · subst i
      refine ⟨∅,Set.univ,⟨by simp,?_,Set.subset_univ _,?_⟩,by simp,fun _ ↦ rfl,?_,?_⟩
      · rintro _ ⟨x,_,lt⟩
        exact (Nat.not_lt_zero _ lt).elim
      · exact fun u _ hu ↦ (hu (Set.mem_univ u)).elim
      · omega
      · omega
    by_cases top : n < i
    · refine ⟨Set.univ,∅,⟨by simp,Set.subset_univ _,?_,?_⟩,by simp,?_,fun _ ↦ rfl,?_⟩
      · rintro _ ⟨x,_,le⟩
        omega
      · exact fun _ v _ hv ↦ (hv (Set.mem_univ v)).elim
      · exact fun eq ↦ (z eq).elim
      · omega
    obtain ⟨A,B,best⟩ := minimum G (early p i) (late p i)
    obtain ⟨C,D,cut,size⟩ := menger G _ _ b (bound i)
    exact ⟨A,B,best.toSplit,(best.best _ _ cut).trans size,fun eq ↦ (z eq).elim,
      fun lt ↦ (top lt).elim,fun _ _ ↦ best⟩
  choose A B cut size first last best using find
  refine ⟨A,B,cut,size,?_,first 0 rfl,last (n+1) (Nat.lt_succ_self _)⟩
  intro i j le
  by_cases z : i = 0
  · rw [first i z]
    exact Set.empty_subset _
  by_cases top : n < j
  · rw [last j top]
    exact Set.subset_univ _
  have up : early p i ⊆ early p j := by
    rintro x ⟨v,e,lt⟩
    exact ⟨v,e,lt.trans_le le⟩
  have down : late p j ⊆ late p i := by
    rintro x ⟨v,e,l⟩
    exact ⟨v,e,le.trans l⟩
  exact (nested G _ _ _ _ _ _ _ _ up down (best i (by omega) (by omega))
    (best j (by omega) (by omega))).1

end GroupOptimization.DeltaModularIP.Shared.TrackNet

end

namespace GroupOptimization.DeltaModularIP.Shared.TrackNet

theorem layerCover :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Border Track Packet Jump in
    ∀ {V : Type} [Fintype V] {n b k : ℕ} (G G' : V → V → Prop) (p : Fin (n+1) → V)
      (A B : ℕ → Set V) (z f : V → ℕ), Ladder G p b A B → layers A z → layout G' k f →
      extendsOff G G' p → ∀ i j, ∃ H : Set V, H.ncard ≤ k + (2*b+1) ∧
        covers G (refineSet z f i j) H := by
  intro V _ n b k G G' p A B z f ladder level order ext i j
  obtain ⟨H, size, cover⟩ := order.2 j
  let a : Fin (n+1) := ⟨min i n, Nat.lt_succ_of_le (min_le_right _ _)⟩
  let S := (A i ∩ B i) ∪ (A (i+1) ∩ B (i+1))
  let D := H ∪ (S ∪ {p a})
  refine ⟨D, ?_, ?_⟩
  · have small : S.ncard ≤ 2*b := by
      rw [two_mul]
      exact (Set.ncard_union_le _ _).trans (Nat.add_le_add (ladder.bound i) (ladder.bound (i+1)))
    exact (Set.ncard_union_le _ _).trans (Nat.add_le_add size
      ((Set.ncard_union_le _ _).trans (Nat.add_le_add small (by simp))))
  have outside (x) (avoid : x ∉ D) (low : x ∉ A i) (high : x ∈ A (i+1)) :
      x ∉ Set.range p := by
    rintro ⟨r, rfl⟩
    have left : i ≤ r.val := le_of_not_gt fun lt ↦ low ((ladder.cut i).first ⟨r, rfl, lt⟩)
    have right : r.val < i+1 := lt_of_not_ge fun le ↦
      avoid (.inr (.inl (.inr ⟨high, (ladder.cut (i+1)).last ⟨r, rfl, le⟩⟩)))
    have eq : r = a := Fin.ext (by dsimp [a]; omega)
    exact avoid (.inr (.inr (Set.mem_singleton_iff.mpr (congrArg p eq))))
  intro u hu v hv edge
  by_contra! miss
  have upper : u ∈ A (i+1) := (level _ _).mpr
    (hu.elim (fun lt ↦ Nat.lt_succ_of_lt lt) (fun h ↦ Nat.lt_succ_of_le h.1.le))
  have lower : v ∉ A i := fun h ↦ hv (.inl ((level _ _).mp h))
  have lo : u ∉ A i := by
    intro mem
    have notB : u ∉ B i := fun h ↦ miss.1 (.inr (.inl (.inl ⟨mem, h⟩)))
    exact (ladder.cut i).forbid u v notB lower edge
  have hi : v ∈ A (i+1) := by
    have notB : u ∉ B (i+1) := fun h ↦ miss.1 (.inr (.inl (.inr ⟨upper, h⟩)))
    exact by_contra fun h ↦ (ladder.cut (i+1)).forbid u v notB h edge
  have fu : f u < j := (hu.resolve_left (fun lt ↦ lo ((level _ _).mpr lt))).2
  have fv : ¬ f v < j := fun lt ↦ hv (.inr ⟨by
    have := (level _ _).mp hi
    have := mt (level i v).mpr lower
    omega, lt⟩)
  have edge' := ext u v (outside u miss.1 lo upper) (outside v miss.2 lower hi) edge
  exact (cover u fu v fv edge').elim (fun h ↦ miss.1 (.inl h)) (fun h ↦ miss.2 (.inl h))

end GroupOptimization.DeltaModularIP.Shared.TrackNet

/-! # Width from the number of opposite row patterns -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.TrackNet

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border Track Packet Jump

variable {I J K L R C S T E F P Q V W : Type} {A : Chart R C S T}
    {a b k m n r s t h d l : ℕ}

def patterns (A : Chart R C S T) (X : Set (R ⊕ C)) (z : R → I) :=
  ∀ r s, z r = z s → Sum.inl r ∉ X → Sum.inl s ∉ X →
    ∀ c, Sum.inr c ∈ X → A.entry r c = A.entry s c

def unit (A : Chart R C S T) (r : R) : Bits (R ⊕ C) :=
  Sum.elim (fun i ↦ if i = r then 1 else 0) (A.entry r)

end GroupOptimization.DeltaModularIP.Shared.TrackNet

end

/-! # Bounding cuts by opposite row patterns -/

namespace GroupOptimization.DeltaModularIP.Shared.TrackNet

open Function Relations Border Matrix Module Binary
open scoped Classical

theorem units :
    open Finset Cap Saturation in
    open Track Packet Jump in
    ∀ {R C S T : Type} [Fintype R] [Fintype C] (A : Chart R C S T),
      normalized A = Submodule.span (ZMod 2) (Set.range (unit A)) ∧
        finrank (ZMod 2) (normalized A) = Fintype.card R := by
  intro R C S T _ _ A
  let M := fromCols (1 : Matrix R R (ZMod 2)) (Matrix.of A.entry)
  let f := Mᵀ.mulVecLin
  have row : M.row = unit A := by
    funext r i
    cases i with
    | inl i => simp [M,unit,Matrix.one_apply,eq_comm]
    | inr c => rfl
  have value (x : Bits R) : f x = Sum.elim x (Exterior.rowMap A.entry x) := by
    rw [show f x = Mᵀ *ᵥ x from rfl, mulVec_transpose]
    unfold M
    rw [vecMul_fromCols, vecMul_one]
    rfl
  have inj : Injective f := by
    intro x y eq
    rw [value, value] at eq
    exact funext fun i ↦ congrFun eq (.inl i)
  have range : normalized A = LinearMap.range f := by
    have spec := (PairRepair.displaySpec ⊤ (Exterior.rowMap A.entry)).2.2.2
    apply le_antisymm
    · intro x hx
      refine ⟨phys R C x,?_⟩
      rw [value, ← ((spec x).mp hx).2]
      funext i
      cases i <;> rfl
    rintro _ ⟨x,rfl⟩
    rw [value]
    exact (spec _).mpr ⟨trivial,rfl⟩
  rw [range, LinearMap.finrank_range_of_inj inj, finrank_pi]
  refine ⟨?_,rfl⟩
  unfold f
  rw [range_mulVecLin, col_transpose, row]

private theorem outside {R C S T I : Type} [Fintype R] [Fintype I]
    (A : Chart R C S T) (X : Set (R ⊕ C)) (z : R → I) (h : patterns A X z) :
    ((restrictCoords (ZMod 2) X ∘ unit A) '' (Sum.inl ⁻¹' X)ᶜ).ncard ≤ Fintype.card I := by
  let Y := (Sum.inl ⁻¹' X)ᶜ
  let f := restrictCoords (ZMod 2) X ∘ unit A
  choose rep mem eq using fun v : ↥(f '' Y) ↦
    (show ∃ r ∈ Y, f r = v.val from v.property)
  have inj : Injective (z ∘ rep) := by
    intro v w same
    apply Subtype.ext
    rw [← eq v, ← eq w]
    funext i
    rcases i with ⟨i|c,hi⟩
    · have hv : i ≠ rep v := fun e ↦ mem v (e ▸ hi)
      have hw : i ≠ rep w := fun e ↦ mem w (e ▸ hi)
      simp [f,restrictCoords,unit,hv,hw]
    exact h _ _ same (mem v) (mem w) c hi
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  exact Fintype.card_le_of_injective _ inj

theorem patternRank :
    open Finset Cap Saturation in
    open Track Packet Jump in
    ∀ {R C S T I : Type} [Fintype R] [Fintype C] [Fintype I] (A : Chart R C S T)
      (X : Set (R ⊕ C)) (z : R → I), patterns A X z →
      finrank (ZMod 2) (Binary.project (normalized A) X) ≤
        (Sum.inl ⁻¹' X).ncard + Fintype.card I := by
  intro R C S T I _ _ _ A X z h
  rw [project,(units A).1,Submodule.map_span,← Set.range_comp]
  refine (finrank_span_le_ncard _ (Set.toFinite _)).trans ?_
  let f := restrictCoords (ZMod 2) X ∘ unit A
  let Y := Sum.inl ⁻¹' X
  have span : Set.range f = f '' Y ∪ f '' Yᶜ := by
    rw [← Set.image_union,Set.union_compl_self,Set.image_univ]
  rw [span]
  exact (Set.ncard_union_le _ _).trans (Nat.add_le_add Set.ncard_image_le (outside A X z h))

theorem patternCut :
    open Finset Cap Saturation in
    open Track Packet Jump in
    ∀ {R C S T I : Type} [Fintype R] [Fintype C] [Fintype I] (A : Chart R C S T)
      (X : Set (R ⊕ C)) (z : R → I), patterns A X z → patterns A Xᶜ z →
      cutOrder (normalized A) X ≤ 2 * Fintype.card I := by
  intro R C S T I _ _ _ A X z h g
  have p := patternRank A X z h
  have q := patternRank A Xᶜ z g
  have total := Set.ncard_add_ncard_compl (Sum.inl ⁻¹' X)
  rw [Nat.card_eq_fintype_card] at total
  rw [Set.preimage_compl] at q
  have eq := cutOrder_add_finrank (normalized A) X
  rw [(units A).2] at eq
  omega

end GroupOptimization.DeltaModularIP.Shared.TrackNet

/-! # Charging row patterns to a vertex cover -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.TrackNet

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border Track Packet Jump

variable {I J K L R C S T E F P Q V W : Type} {A : Chart R C S T}
    {a b k m n r s t h d l : ℕ}

def alike (L : Plan A K n) (H : Set (Node K C n)) (x y : R) :=
  L.place x = L.place y ∧
  (∀ i, point (L.place x) i ∈ H →
      (i ≤ L.pos x ↔ i ≤ L.pos y) ∧ (L.pos x ≤ i ↔ L.pos y ≤ i)) ∧
    ∀ c, Sum.inr c ∈ H → A.entry x c = A.entry y c

end GroupOptimization.DeltaModularIP.Shared.TrackNet

end

/-! # Inserting one track into a layout -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.TrackNet

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

theorem addTrack :
    open Relations Border Track Packet Jump in
    ∀ {V : Type} [Fintype V] {n b k : ℕ} (G G' : V → V → Prop) (p : Fin (n+1) → V)
      (f : V → ℕ), layout G' k f → extendsOff G G' p →
      (∀ i, capacity G (early p i) (late p i) b) → ∃ g, layout G (k + (2*b+1)) g := by
  intro V _ n b k G G' p f old off bound
  obtain ⟨A,B,stair⟩ := ladders G p bound
  obtain ⟨z,hz⟩ := makeLayers G p A B stair
  obtain ⟨g,hg,cuts⟩ := tieBreak z f old.1
  refine ⟨g,hg,fun t ↦ ?_⟩
  obtain ⟨i,j,cut⟩ := cuts t
  rw [cut]
  exact layerCover G G' p A B z f stair hz old off i j

end GroupOptimization.DeltaModularIP.Shared.TrackNet

end

/-! # Reducing jump-path extraction to a packing bound on the track graph -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.TrackNet

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border Track Packet Jump

variable {I J K L R C S T E F P Q V W : Type} {A : Chart R C S T}
    {a b k m n r s t h d l : ℕ}

def limited (L : Plan A K n) (f : ℕ → ℕ) :=
  ∀ {m k : ℕ} (p : Fin (m+2) → K) (x : Fin k → Fin (m+1) → C),
    simple p → Family L p x true → (∀ u, Injective (x u)) → k ≤ f m

def Packing : Prop :=
  ∀ (f : ℕ → ℕ) (s : ℕ), ∃ b : ℕ, ∀ {R C S T K : Type} [Fintype K] [Fintype C]
    {n : ℕ} {A : Chart R C S T} (L : Plan A K n),
    Fintype.card K ≤ s → limited L f → constrained L b

end GroupOptimization.DeltaModularIP.Shared.TrackNet

end

/-! # Ordering the network by adding one track at a time -/

namespace GroupOptimization.DeltaModularIP.Shared.TrackNet

open Function
open scoped Classical

theorem order :
    open Finset Matrix Module Binary Cap Saturation in
    open Relations Border Track Packet Jump in
    ∀ {V K : Type} [Fintype V] [Fintype K] {n b : ℕ}
      (G : Set K → V → V → Prop) (p : K → Fin (n+1) → V),
      (∀ u v, ¬G ∅ u v) →
      (∀ (U : Set K) (a : K), a ∉ U → extendsOff (G (insert a U)) (G U) (p a)) →
      (∀ (U : Set K) (a : K), a ∈ U → ∀ i, capacity (G U) (early (p a) i) (late (p a) i) b) →
      ∃ g, layout (G Set.univ) (Fintype.card K * (2*b+1)) g := by
  intro V K _ _ n b G p empty extend cap
  have build (U : Set K) : ∃ g, layout (G U) (U.ncard * (2*b+1)) g := by
    induction U, U.toFinite using Set.Finite.induction_on with
    | empty =>
      refine ⟨fun v ↦ ((Fintype.equivFin V) v).val,
        Fin.val_injective.comp (Fintype.equivFin V).injective, fun _ ↦ ⟨∅, by simp, ?_⟩⟩
      exact fun u _ v _ edge ↦ (empty u v edge).elim
    | @insert a U ha _ ih =>
      obtain ⟨f,old⟩ := ih
      rw [Set.ncard_insert_of_notMem ha, Nat.succ_mul]
      exact addTrack _ _ (p a) f old (extend U a ha) (cap _ a (Set.mem_insert a U))
  simpa only [Set.ncard_univ, Nat.card_eq_fintype_card] using build Set.univ

theorem basic :
    open Finset Matrix Module Binary Cap Saturation in
    open Relations Border Track Packet Jump in
    ∀ {R C S T K : Type} {n : ℕ} {A : Chart R C S T} (L : Plan A K n),
      Injective (node L) ∧ (∀ u v, ¬net L ∅ u v) ∧
      (∀ U u v, net L U u v → net L U v u) ∧
      ∀ (U : Set K) (a : K), a ∉ U → extendsOff (net L (insert a U)) (net L U) (point a) := by
  intro R C S T K n A L
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro (x | c) (y | d) eq <;> simp only [node, point, Sum.inl.injEq, Sum.inr.injEq,
      Prod.mk.injEq, reduceCtorEq] at eq ⊢
    · exact L.distinct _ _ eq.1 eq.2
    · exact eq
  · rintro (⟨a,i⟩ | c) (⟨b,j⟩ | d) <;> simp [net, leg]
  · rintro U (⟨a,i⟩ | c) (⟨b,j⟩ | d) edge
    · obtain ⟨ha,rfl,step⟩ := edge
      exact ⟨ha,rfl,step.symm⟩
    · exact edge
    · exact edge
    · exact edge
  · intro U a _
    have keep {b : K} {i : Fin (n+1)} (off : point (C := C) b i ∉ Set.range (point a))
        (mem : b ∈ insert a U) : b ∈ U := by
      rcases mem with rfl | h
      · exact (off ⟨i,rfl⟩).elim
      exact h
    rintro (⟨b,i⟩ | c) (⟨d,j⟩ | e) left right edge
    · exact ⟨keep left edge.1, edge.2⟩
    · exact ⟨keep left edge.1, edge.2⟩
    · exact ⟨keep right edge.1, edge.2⟩
    · exact edge

theorem networkLayout :
    open Finset Matrix Module Binary Cap Saturation in
    open Relations Border Track Packet Jump in
    ∀ {R C S T K : Type} [Fintype K] [Fintype C] {n b : ℕ} {A : Chart R C S T}
      (L : Plan A K n), constrained L b →
        ∃ g, layout (net L Set.univ) (Fintype.card K * (2*b+1)) g := by
  intro R C S T K _ _ n b A L cap
  obtain ⟨_,empty,_,off⟩ := basic L
  exact order (net L) point empty off cap

end GroupOptimization.DeltaModularIP.Shared.TrackNet

/-! # Removing the end tracks from a path -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.TrackNet

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border Track Packet Jump

variable {I J K L R C S T E F P Q V W : Type} {A : Chart R C S T}
    {a b k m n r s t h d l : ℕ}

def cluster (G : V → V → Prop) (D : Set V) :=
  ∀ x ∈ D, ∀ y ∈ D, connects G D x y

structure Detour (L : Plan A K n) (U : Set K) (a : K) (i : ℕ)
    (D : Set (Node K C n)) (x y : C) : Prop where
  enter : contacts L a x
  leave : contacts L a y
  low : (L.gap a x).val < i
  high : i ≤ (L.gap a y).val
  first : Sum.inr x ∈ D
  last : Sum.inr y ∈ D
  tied : cluster (net L U) D

def around (L : Plan A K n) (U : Set K) (a : K) (i : ℕ) (D : Set (Node K C n)) :=
  ∃ x y, ∃ F ⊆ D, Detour L U a i F x y ∧
    point a (L.gap a x) ∈ D ∧ point a (L.gap a y) ∈ D

def detours (L : Plan A K n) (U : Set K) (a : K) (i : ℕ) (D : I → Set (Node K C n)) :=
  Pairwise (fun r s ↦ Disjoint (D r) (D s)) ∧ ∀ u, around L U a i (D u)

end GroupOptimization.DeltaModularIP.Shared.TrackNet

end

/-! # Shortcutting repeated visits to an intermediate list -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.TrackNet

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border Track Packet Jump

variable {I J K L R C S T E F P Q V W : Type} {A : Chart R C S T}
    {a b k m n r s t h d l : ℕ}

def stepRole (L : Plan A K n) (U : Set K) (D : Set (Node K C n)) (x y : C) :
    Bool ⊕ K → C → Prop
  | .inl false, c => c = x
  | .inl true, c => c = y
  | .inr a, c => a ∈ U ∧ contacts L a c ∧ Sum.inr c ∈ D ∧ point a (L.gap a c) ∈ D

def traceAt (L : Plan A K n) (U : Set K) (D : Set (Node K C n)) (a : K) (c : C) :=
  a ∈ U ∧ point a (L.gap a c) ∈ D

structure Route (L : Plan A K n) (U : Set K) (a : K) (i : ℕ) (D : Set (Node K C n))
    (p : Fin (m+2) → K) (q : Fin (m+1) → C) : Prop where
  first : p 0 = a
  loop : simple p
  columns : Injective q
  inside : ∀ j, Sum.inr (q j) ∈ D
  visit : ∀ j, q j ∈ shared L (p j.castSucc) (p j.succ)
  low : (L.gap a (q 0)).val < i
  high : i ≤ (L.gap a (q (Fin.last m))).val
  used : ∀ j : Fin m, traceAt L U D (p j.succ.castSucc) (q j.castSucc) ∧
    traceAt L U D (p j.succ.castSucc) (q j.succ)

def owned (L : Plan A K n) (U : Set K) (a : K) (i : ℕ) (D : Set (Node K C n))
    (p : Fin (m+2) → K) (q : Fin (m+1) → C) :=
  (∃ F ⊆ D, cluster (net L U) F ∧ Route L U a i F p q) ∧
    point a (L.gap a (q 0)) ∈ D ∧ point a (L.gap a (q (Fin.last m))) ∈ D

end GroupOptimization.DeltaModularIP.Shared.TrackNet

end

/-! # From a connected detour to its sequence of track roles -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.TrackNet

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border Track Packet Jump

variable {I J K L R C S T E F P Q V W : Type} {A : Chart R C S T}
    {a b k m n r s t h d l : ℕ}

theorem steps :
    ∀ {R C S T K : Type} {n : ℕ} {A : Chart R C S T} (L : Plan A K n) (U : Set K)
      (D : Set (Node K C n)) (x y : C),
      connects (net L U) D (.inr x) (.inr y) →
      Relation.ReflTransGen (touch (stepRole L U D x y)) (.inl false) (.inl true) := by
  intro R C S T K n A L U D x y h
  let w := stepRole L U D x y
  let good := Relation.ReflTransGen (touch w) (.inl false)
  let seen : Node K C n → Prop := Sum.elim (fun z ↦ good (.inr z.1))
    (fun c ↦ ∃ u, good u ∧ w u c)
  have start : seen (.inr x) := ⟨.inl false, Relation.ReflTransGen.refl, rfl⟩
  have next : ∀ u v, link (net L U) D u v → seen u → seen v := by
    rintro (⟨a,i⟩ | c) (⟨b,j⟩ | d) ⟨hu,hv,e⟩ got
    · change good (.inr a) at got
      change good (.inr b)
      exact (show a = b from e.2.1) ▸ got
    · obtain ⟨use,contact,eq⟩ := (show leg L U a i d from e)
      exact ⟨.inr a,got,use,contact,hv,eq ▸ (show point a i ∈ D from hu)⟩
    · obtain ⟨use,contact,eq⟩ := (show leg L U b j c from e)
      obtain ⟨u,arrives,edge⟩ := (show ∃ u, good u ∧ w u c from got)
      have leg' : w (.inr b) c := ⟨use,contact,hu,eq ▸ (show point b j ∈ D from hv)⟩
      exact Relation.ReflTransGen.tail arrives ⟨c,edge,leg'⟩
    · exact False.elim e
  have visit (u) (path : Relation.ReflTransGen (link (net L U) D) (.inr x) u) : seen u := by
    induction path with
    | refl => exact start
    | tail _ e ih => exact next _ _ e ih
  obtain ⟨u,done,edge⟩ := (show ∃ u, good u ∧ w u y from visit _ h.2.2)
  exact Relation.ReflTransGen.tail done ⟨y,edge,rfl⟩

end GroupOptimization.DeltaModularIP.Shared.TrackNet

end

namespace GroupOptimization.DeltaModularIP.Shared.TrackNet

open Track
open scoped Classical

private theorem keepCluster {V : Type} {G G' : V → V → Prop} {F : Set V}
    (cl : cluster G F) (keep : ∀ x ∈ F, ∀ y ∈ F, G x y → G' x y) :
    cluster G' F := by
  intro x hx y hy
  refine ⟨hx, hy, ?_⟩
  have reach := (cl x hx y hy).2.2
  clear hy
  induction reach with
  | refl => exact .refl
  | tail _ edge ih =>
    exact .tail ih ⟨edge.1, edge.2.1, keep _ edge.1 _ edge.2.1 edge.2.2⟩

theorem removeTrack_of_trim (trim : (
    open Finset Matrix Module Binary Function Cap Saturation in
    open Relations Border Packet Jump in
    ∀ {V : Type} (G : V → V → Prop) (D X Y : Set V), Disjoint X Y → joins G D X Y →
      ∃ x ∈ X ∩ D, ∃ y ∈ Y ∩ D, G x y ∨
        ∃ u v, G x u ∧ G v y ∧ connects G (D \ (X ∪ Y)) u v)) (iso : (
    open Finset Matrix Module Binary Function Cap Saturation in
    open Relations Border Packet Jump in
    ∀ {V : Type} (G : V → V → Prop) (D : Set V) (x y : V),
      (∀ u v, G u v → G v u) → connects G D x y →
      ∃ F ⊆ D, x ∈ F ∧ y ∈ F ∧ cluster G F)) :
    open Finset Matrix Module Binary Function Cap Saturation in
    open Relations Border Packet Jump in
    ∀ {R C S T K : Type} {n : ℕ} {A : Chart R C S T} (L : Plan A K n) (U : Set K)
      (a : K) (i : ℕ) (D : Set (Node K C n)), a ∉ U →
      joins (net L (insert a U)) D (early (point a) i) (late (point a) i) →
      (∃ v : Fin (n+1), v.val = i ∧ point a v ∈ D) ∨ (∃ F ⊆ D, around L U a i F) := by
  intro R C S T K n A L U a i D ha path
  let Z : Fin (n+1) → Node K C n := point a
  have dis : Disjoint (early Z i) (late Z i) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨r, rfl, lt⟩ ⟨s, eq, le⟩
    have same : s = r := (Prod.mk.inj (Sum.inl.inj eq)).2
    exact lt.not_ge (same ▸ le)
  obtain ⟨_, ⟨⟨r, rfl, low⟩, beginAt⟩, _, ⟨⟨s, rfl, high⟩, last⟩, direct | detour⟩ :=
    trim _ _ _ _ dis path
  · have adj : r.val + 1 = s.val ∨ s.val + 1 = r.val := direct.2.2
    exact .inl ⟨s, by omega, last⟩
  right
  obtain ⟨u, v, first, final, reach⟩ := detour
  obtain ⟨_, _, symm, extend⟩ := basic L
  have col (j : Fin (n+1)) (w) (edge : net L (insert a U) (Z j) w)
      (away : w ∉ early Z i ∪ late Z i) :
      ∃ c, w = Sum.inr c ∧ contacts L a c ∧ j = L.gap a c := by
    rcases w with ⟨b, t⟩ | c
    · have eq : a = b := edge.2.1
      subst b
      exact (away ((lt_or_ge t.val i).imp (fun lt ↦ ⟨t, rfl, lt⟩)
        (fun le ↦ ⟨t, rfl, le⟩))).elim
    · exact ⟨c, rfl, edge.2⟩
  obtain ⟨x, rfl, enter, startGap⟩ := col r u first reach.1.2
  obtain ⟨y, rfl, leave, endGap⟩ := col s v (symm _ _ _ final) reach.2.1.2
  obtain ⟨F, sub, fx, fy, cl⟩ := iso _ _ _ _ (symm _) reach
  have off (w) (hw : w ∈ F) : w ∉ Set.range Z := by
    rintro ⟨j, rfl⟩
    exact (sub hw).2 ((lt_or_ge j.val i).imp (fun lt ↦ ⟨j, rfl, lt⟩)
      (fun le ↦ ⟨j, rfl, le⟩))
  refine ⟨D, Set.Subset.rfl, x, y, F, fun _ h ↦ (sub h).1,
    ⟨enter, leave, startGap ▸ low, endGap ▸ high, fx, fy, keepCluster cl ?_⟩,
    startGap ▸ (show point a r ∈ D from beginAt), endGap ▸ (show point a s ∈ D from last)⟩
  exact fun u hu v hv ↦ extend U a ha u v (off u hu) (off v hv)

theorem omitDirect_of_remove (rm : (
    open Finset Matrix Module Binary Function Cap Saturation in
    open Relations Border Packet Jump in
    ∀ {R C S T K : Type} {n : ℕ} {A : Chart R C S T} (L : Plan A K n) (U : Set K)
      (a : K) (i : ℕ) (D : Set (Node K C n)), a ∉ U →
      joins (net L (insert a U)) D (early (point a) i) (late (point a) i) →
      (∃ v : Fin (n+1), v.val = i ∧ point a v ∈ D) ∨ (∃ F ⊆ D, around L U a i F))) :
    open Finset Matrix Module Binary Function Cap Saturation in
    open Relations Border Packet Jump in
    ∀ {R C S T K : Type} {n b : ℕ} {A : Chart R C S T} (L : Plan A K n) (U : Set K)
      (a : K) (i : ℕ), a ∉ U →
      (∀ {k : ℕ} (D : Fin k → Set (Node K C n)), detours L U a i D → k ≤ b) →
      capacity (net L (insert a U)) (early (point a) i) (late (point a) i) (b+1) := by
  intro R C S T K n b A L U a i ha bound k D paths
  let E := {j | ∃ F ⊆ D j, around L U a i F}
  have small : Eᶜ.ncard ≤ 1 := by
    apply Set.ncard_le_one_iff_subsingleton.mpr
    intro j hj l hl
    obtain ⟨s, hs, mem⟩ := (rm L U a i _ ha (paths.2 j)).resolve_right hj
    obtain ⟨t, ht, hit⟩ := (rm L U a i _ ha (paths.2 l)).resolve_right hl
    have same := Fin.ext (hs.trans ht.symm)
    exact by_contra fun ne ↦ Set.disjoint_left.mp (paths.1 ne) mem (same.symm ▸ hit)
  have rest : E.ncard ≤ b := by
    let e := (Fintype.equivFin E).symm
    choose F sub good using fun j ↦ show ∃ F ⊆ D (e j).val, around L U a i F from (e j).property
    have apart : Pairwise (fun j l ↦ Disjoint (F j) (F l)) := fun j l ne ↦
      (paths.1 ((Subtype.val_injective.comp e.injective).ne ne)).mono (sub j) (sub l)
    simpa only [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq] using bound F ⟨apart, good⟩
  have total := Set.ncard_add_ncard_compl E
  rw [Nat.card_fin] at total
  exact total ▸ Nat.add_le_add rest small

end GroupOptimization.DeltaModularIP.Shared.TrackNet

/-! # Separating the internal visits of a family of routes -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.TrackNet

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border Track Packet Jump

variable {I J K L R C S T E F P Q V W : Type} {A : Chart R C S T}
    {a b k m n r s t h d l : ℕ}

def cohort (L : Plan A K n) (U : Set K) (a : K) (i : ℕ) (D : Fin k → Set (Node K C n))
    (p : Fin (m+2) → K) (x : Fin k → Fin (m+1) → C) :=
  Pairwise (fun u v ↦ Disjoint (D u) (D v)) ∧ ∀ u, owned L U a i (D u) p (x u)

def prevGap (L : Plan A K n) (p : Fin (m+2) → K) (x : Fin k → Fin (m+1) → C)
    (j : Fin m) (u : Fin k) := L.gap (p j.succ.castSucc) (x u j.castSucc)

def nextGap (L : Plan A K n) (p : Fin (m+2) → K) (x : Fin k → Fin (m+1) → C)
    (j : Fin m) (u : Fin k) := L.gap (p j.succ.castSucc) (x u j.succ)

def smallOn (L : Plan A K n) (U : Set K) (b : ℕ) :=
  ∀ a ∈ U, ∀ i, capacity (net L U) (early (point a) i) (late (point a) i) b

end GroupOptimization.DeltaModularIP.Shared.TrackNet

end

/-! # Disjoint detours on a common route -/

namespace GroupOptimization.DeltaModularIP.Shared.TrackNet

open Packet

theorem parallel :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Border Track Jump in
    ∀ {R C S T K : Type} {n m k : ℕ} {A : Chart R C S T} (L : Plan A K n) (U : Set K)
      (a : K) (i : ℕ) (D : Fin k → Set (Node K C n))
      (p : Fin (m+2) → K) (x : Fin k → Fin (m+1) → C),
      cohort L U a i D p x → (∀ j, spaced (prevGap L p x j) (nextGap L p x j)) →
      0 < k → simple p ∧ Family L p x true ∧ ∀ u, Injective (x u) := by
  intro R C S T K n m k A L U a i D p x co spans pos
  choose F sub _ path using fun u ↦ (co.2 u).1
  have loop := (path ⟨0,pos⟩).loop
  have first := (path ⟨0,pos⟩).first
  have last : p (Fin.last (m+1)) = a := loop.1.symm.trans first
  refine ⟨loop, ⟨fun j u ↦ (path u).visit j, ?_, ?_, ?_, ?_, spans⟩, fun u ↦ (path u).columns⟩
  · intro u v ne s t eq
    have h := sub u ((path u).inside s)
    rw [eq] at h
    exact Set.disjoint_left.mp (co.1 ne) h (sub v ((path v).inside t))
  · intro u v eq
    simp only [start, first] at eq
    by_contra ne
    have h := (co.2 u).2.1
    rw [eq] at h
    exact Set.disjoint_left.mp (co.1 ne) h (co.2 v).2.1
  · intro u v eq
    simp only [finish, last] at eq
    by_contra ne
    have h := (co.2 u).2.2
    rw [eq] at h
    exact Set.disjoint_left.mp (co.1 ne) h (co.2 v).2.2
  · intro u v
    change start L p x u < finish L p x v
    rw [start, finish, first, last]
    exact Fin.lt_def.mpr ((path u).low.trans_le (path v).high)

theorem crowded_of_across (bound : (
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Border Track Jump in
    ∀ {R C S T K : Type} {n k b : ℕ} {A : Chart R C S T} (L : Plan A K n)
      (U : Set K) (a : K) (D : Fin k → Set (Node K C n)) (v : Fin (n+1))
      (x y : Fin k → Fin (n+1)),
      capacity (net L U) (early (point a) v.val) (late (point a) v.val) b →
      Pairwise (fun i j ↦ Disjoint (D i) (D j)) →
      (∀ u, cluster (net L U) (D u)) →
      (∀ u, point a (x u) ∈ D u ∧ point a (y u) ∈ D u) →
      (∀ u, min (x u) (y u) ≤ v ∧ v ≤ max (x u) (y u)) → k ≤ b+1)) :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Border Track Jump in
    ∀ {R C S T K : Type} {n m k b : ℕ} {A : Chart R C S T} (L : Plan A K n) (U : Set K)
      (a : K) (i : ℕ) (D : Fin k → Set (Node K C n))
      (p : Fin (m+2) → K) (x : Fin k → Fin (m+1) → C),
      cohort L U a i D p x → smallOn L U b → ∀ j v,
      (∀ u, min (prevGap L p x j u) (nextGap L p x j u) ≤ v ∧
        v ≤ max (prevGap L p x j u) (nextGap L p x j u)) → k ≤ b+1 := by
  intro R C S T K n m k b A L U a i D p x co small j v crowded
  by_cases pos : 0 < k
  · choose F sub cl path using fun u ↦ (co.2 u).1
    have active := ((path ⟨0,pos⟩).used j).1.1
    exact bound L U _ F v (prevGap L p x j) (nextGap L p x j) (small _ active _)
      (fun u w ne ↦ (co.1 ne).mono (sub u) (sub w)) cl
      (fun u ↦ ⟨((path u).used j).1.2, ((path u).used j).2.2⟩) crowded
  omega

theorem sameRoute_of_spans (thin' : (
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Border Track Jump in
    ∀ m t : ℕ, 0 < t → ∃ r : ℕ, ∀ {P : Type} [LinearOrder P] {k : ℕ}
      (x y : Fin m → Fin k → P), r ≤ k →
      ∃ e : Fin t ↪ Fin k, (∀ j, spaced (x j ∘ e) (y j ∘ e)) ∨
        ∃ (j : Fin m) (v : P), ∀ u, min (x j (e u)) (y j (e u)) ≤ v ∧
          v ≤ max (x j (e u)) (y j (e u)))) (crowd : (
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Border Track Jump in
    ∀ {R C S T K : Type} {n m k b : ℕ} {A : Chart R C S T} (L : Plan A K n) (U : Set K)
      (a : K) (i : ℕ) (D : Fin k → Set (Node K C n))
      (p : Fin (m+2) → K) (x : Fin k → Fin (m+1) → C),
      cohort L U a i D p x → smallOn L U b → ∀ j v,
      (∀ u, min (prevGap L p x j u) (nextGap L p x j u) ≤ v ∧
        v ≤ max (prevGap L p x j u) (nextGap L p x j u)) → k ≤ b+1)) :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Border Track Jump in
    ∀ (f : ℕ → ℕ) (m b : ℕ), ∃ r : ℕ,
      ∀ {R C S T K : Type} {n k : ℕ} {A : Chart R C S T} (L : Plan A K n) (U : Set K)
        (a : K) (i : ℕ) (D : Fin k → Set (Node K C n))
        (p : Fin (m+2) → K) (x : Fin k → Fin (m+1) → C),
        limited L f → smallOn L U b → cohort L U a i D p x → k ≤ r := by
  intro f m b
  let t := f m + b + 2
  have pos : 0 < t := by unfold t; omega
  obtain ⟨r, thin⟩ := thin' m t pos
  refine ⟨r, ?_⟩
  intro R C S T K n k A L U a i D p x lim small co
  by_contra! large
  obtain ⟨e, cases⟩ := thin (prevGap L p x) (nextGap L p x) large.le
  have sub : cohort L U a i (D ∘ e) p (x ∘ e) :=
    ⟨fun _ _ ne ↦ co.1 (e.injective.ne ne), fun u ↦ co.2 (e u)⟩
  rcases cases with spaced | ⟨j, v, span⟩
  · obtain ⟨loop, family, columns⟩ := parallel L U a i _ p _ sub spaced pos
    have h := lim p _ loop family columns
    unfold t at h
    omega
  · have h := crowd L U a i _ p _ sub small j v span
    unfold t at h
    omega

end GroupOptimization.DeltaModularIP.Shared.TrackNet

/-! # Decoding a shortest incidence path into a return route -/

namespace GroupOptimization.DeltaModularIP.Shared.TrackNet

open Function Track Jump
open scoped Classical

theorem decode :
    open Finset Matrix Module Binary Cap Saturation in
    open Relations Border Packet in
    ∀ {R C S T K : Type} {n m : ℕ} {A : Chart R C S T} (L : Plan A K n) (U : Set K)
      (a : K) (i : ℕ) (D : Set (Node K C n)) (x y : C),
      a ∉ U → Detour L U a i D x y →
      ∀ (p : Fin (m+2) → Bool ⊕ K) (q : Fin (m+1) → C),
      p 0 = .inl false → p (Fin.last (m+1)) = .inl true →
      straight (stepRole L U D x y) p q →
      Route L U a i D (Sum.elim (fun _ ↦ a) id ∘ p) q := by
  intro R C S T K n m A L U a i D x y out det p q first last path
  let track : Bool ⊕ K → K := Sum.elim (fun _ ↦ a) id
  have left (j : Fin (m+1)) : stepRole L U D x y (p j.castSucc) (q j) :=
    (path.2.2 _ _).mpr (.inl rfl)
  have right (j : Fin (m+1)) : stepRole L U D x y (p j.succ) (q j) :=
    (path.2.2 _ _).mpr (.inr rfl)
  have read {r : Bool ⊕ K} {c : C} (h : stepRole L U D x y r c) :
      contacts L (track r) c ∧ Sum.inr c ∈ D := by
    rcases r with (_ | _) | b
    · change c = x at h
      exact h.symm ▸ ⟨det.enter, det.first⟩
    · change c = y at h
      exact h.symm ▸ ⟨det.leave, det.last⟩
    · exact ⟨h.2.1,h.2.2.1⟩
  have notLast (j : Fin (m+1)) : p j.castSucc ≠ .inl true := by
    intro h
    have eq := path.1 (h.trans last.symm)
    exact (Fin.castSucc_lt_last j).ne eq
  let recover (b : K) : Bool ⊕ K := if b = a then .inl false else .inr b
  have recover_left (j : Fin (m+1)) : recover (track (p j.castSucc)) = p j.castSucc := by
    have h := left j
    have ne := notLast j
    rcases he : p j.castSucc with (_ | _) | b
    · simp [recover,track]
    · exact (ne he).elim
    · rw [he] at h
      have nb : b ≠ a := fun eq ↦ out (eq ▸ h.1)
      simp [recover,track,nb]
  refine ⟨by rw [comp_apply, first]; rfl, ⟨?_,?_⟩, path.2.1,
    fun j ↦ (read (left j)).2, fun j ↦ ⟨(read (left j)).1, (read (right j)).1⟩,
    ?_, ?_, ?_⟩
  · rw [comp_apply, comp_apply, first, last]; rfl
  · intro u v h
    change track (p u.castSucc) = track (p v.castSucc) at h
    exact Fin.castSucc_injective _ (path.1 ((recover_left u).symm.trans
      ((congrArg recover h).trans (recover_left v))))
  · have h := left 0
    rw [Fin.castSucc_zero, first] at h
    change q 0 = x at h
    rw [h]
    exact det.low
  · have h := right (Fin.last m)
    rw [Fin.succ_last, last] at h
    change q (Fin.last m) = y at h
    rw [h]
    exact det.high
  · intro j
    have enter := right j.castSucc
    have leave := left j.succ
    rw [Fin.succ_castSucc] at enter
    simp only [comp_apply]
    rcases he : p j.succ.castSucc with (_ | _) | b
    · have eq := path.1 (he.trans first.symm)
      simp at eq
    · exact (notLast _ he).elim
    · rw [he] at enter leave
      exact ⟨⟨enter.1,enter.2.2.2⟩,⟨leave.1,leave.2.2.2⟩⟩

end GroupOptimization.DeltaModularIP.Shared.TrackNet

/-! # Trimming a connection and isolating its component -/

namespace GroupOptimization.DeltaModularIP.Shared.TrackNet

theorem truncate :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Border Track Packet Jump in
    ∀ {V : Type} (G : V → V → Prop) (D X Y : Set V), Disjoint X Y → joins G D X Y →
      ∃ x ∈ X ∩ D, ∃ y ∈ Y ∩ D, G x y ∨
        ∃ u v, G x u ∧ G v y ∧ connects G (D \ (X ∪ Y)) u v := by
  rintro V G D X Y dis ⟨x,hx,y,hy,_,_,path⟩
  by_contra bad
  let O := D \ (X ∪ Y)
  have step (v : V) (p : Relation.ReflTransGen (link G D) x v) :
      v ∈ X ∨ ∃ a ∈ X ∩ D, ∃ u, G a u ∧ connects G O u v := by
    induction p with
    | refl => exact .inl hx
    | @tail v w _ e ih =>
      by_cases hw : w ∈ X
      · exact .inl hw
      right
      rcases ih with hv | ⟨a,ha,u,enter,walk⟩
      · have notY : w ∉ Y :=
          fun h ↦ bad ⟨v,⟨hv,e.1⟩,w,⟨h,e.2.1⟩,.inl e.2.2⟩
        have wo : w ∈ O := ⟨e.2.1,fun hit ↦ hit.elim hw notY⟩
        exact ⟨v,⟨hv,e.1⟩,w,e.2.2,wo,wo,.refl⟩
      have notY : w ∉ Y :=
        fun h ↦ bad ⟨a,ha,w,⟨h,e.2.1⟩,.inr ⟨u,v,enter,e.2.2,walk⟩⟩
      have wo : w ∈ O := ⟨e.2.1,fun hit ↦ hit.elim hw notY⟩
      exact ⟨a,ha,u,enter,walk.1,wo,walk.2.2.tail ⟨walk.2.1,wo,e.2.2⟩⟩
  rcases step y path with hit | ⟨_,_,_,_,walk⟩
  · exact Set.disjoint_left.mp dis hit hy
  exact walk.2.1.2 (.inr hy)

theorem isolate :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Border Track Packet Jump in
    ∀ {V : Type} (G : V → V → Prop) (D : Set V) (x y : V),
      (∀ u v, G u v → G v u) → connects G D x y →
      ∃ F ⊆ D, x ∈ F ∧ y ∈ F ∧ cluster G F := by
  rintro V G D x y sym conn
  let F := {v | connects G D x v}
  have lift (v : V) (p : Relation.ReflTransGen (link G D) x v) :
      Relation.ReflTransGen (link G F) x v := by
    induction p with
    | refl => exact .refl
    | tail prev e ih =>
      exact ih.tail ⟨⟨conn.1,e.1,prev⟩,⟨conn.1,e.2.1,prev.tail e⟩,e.2.2⟩
  have back (v : V) (p : Relation.ReflTransGen (link G F) x v) :
      Relation.ReflTransGen (link G F) v x := by
    induction p with
    | refl => exact .refl
    | tail _ e ih => exact ih.head ⟨e.2.1,e.1,sym _ _ e.2.2⟩
  refine ⟨F,fun _ h ↦ h.2.1,⟨conn.1,conn.1,.refl⟩,conn,?_⟩
  intro u hu v hv
  exact ⟨hu,hv,(back u (lift u hu.2.2)).trans (lift v hv.2.2)⟩

end GroupOptimization.DeltaModularIP.Shared.TrackNet

/-! # Recording the comparisons visible at the vertices of a cover -/

namespace GroupOptimization.DeltaModularIP.Shared.TrackNet

open Binary Function Finset
open scoped Classical

theorem record :
    open Matrix Module Cap Saturation in
    open Relations Border Track Packet Jump in
    ∀ {R C S T K : Type} [Fintype K] [Fintype C] {n b : ℕ} {A : Chart R C S T}
      (L : Plan A K n) (H : Set (Node K C n)), H.ncard ≤ b →
      ∃ (I : Type) (_ : Fintype I) (z : R → I), Fintype.card I ≤ Fintype.card K * 8^b ∧
        ∀ x y, z x = z y → alike L H x y := by
  intro R C S T K _ _ n b A L H small
  let code (x : R) : Node K C n → Bool × Bool × ZMod 2 :=
    Sum.elim (fun p ↦ (decide (p.2 ≤ L.pos x), decide (L.pos x ≤ p.2), 0))
      (fun c ↦ (false, false, A.entry x c))
  let z (x : R) : K × (↥H → Bool × Bool × ZMod 2) :=
    (L.place x, fun h ↦ code x h)
  refine ⟨_, inferInstance, z, ?_, ?_⟩
  · rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_prod, Fintype.card_prod,
      Fintype.card_bool, ZMod.card, ← Nat.card_eq_fintype_card (α := ↥H), Nat.card_coe_set_eq]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 8) small)
  intro x y eq
  have same (u : Node K C n) (hu : u ∈ H) : code x u = code y u :=
    congrFun (congrArg Prod.snd eq) ⟨u,hu⟩
  refine ⟨congrArg Prod.fst eq, ?_, ?_⟩
  · intro i hi
    simpa [code, point] using same _ hi
  · intro c hc
    simpa [code] using same _ hc

theorem coverCut_of_patterns (read : (
    open Matrix Module Cap Saturation in
    open Relations Border Track Packet Jump in
    ∀ {R C S T K I : Type} {n : ℕ} {A : Chart R C S T} (L : Plan A K n)
      (X H : Set (Node K C n)) (z : R → I), covers (net L Set.univ) X H →
      (∀ x y, z x = z y → alike L H x y) → patterns A (node L ⁻¹' X) z)) (cuts : (
    open Matrix Module Cap Saturation in
    open Relations Border Track Packet Jump in
    ∀ {R C S T I : Type} [Fintype R] [Fintype C] [Fintype I] (A : Chart R C S T)
      (X : Set (R ⊕ C)) (z : R → I), patterns A X z → patterns A Xᶜ z →
      cutOrder (normalized A) X ≤ 2 * Fintype.card I)) :
    open Matrix Module Cap Saturation in
    open Relations Border Track Packet Jump in
    ∀ {R C S T K : Type} [Fintype R] [Fintype C] [Fintype K] {n b : ℕ} {A : Chart R C S T}
      (L : Plan A K n) (X H : Set (Node K C n)), covers (net L Set.univ) X H → H.ncard ≤ b →
      cutOrder (normalized A) (node L ⁻¹' X) ≤ 2 * (Fintype.card K * 8^b) := by
  intro R C S T K _ _ _ n b A L X H cover small
  obtain ⟨I, _, z, bound, alike⟩ := record L H small
  have other : covers (net L Set.univ) Xᶜ H := by
    intro u hu v hv edge
    exact (cover v (not_not.mp hv) u hu ((basic L).2.2.1 _ _ _ edge)).symm
  exact (cuts A _ z (read L X H z cover alike) (read L Xᶜ H z other alike)).trans
    (Nat.mul_le_mul_left 2 bound)

theorem layoutWidth_of_cut (cut : (
    open Matrix Module Cap Saturation in
    open Relations Border Track Packet Jump in
    ∀ {R C S T K : Type} [Fintype R] [Fintype C] [Fintype K] {n b : ℕ} {A : Chart R C S T}
      (L : Plan A K n) (X H : Set (Node K C n)), covers (net L Set.univ) X H → H.ncard ≤ b →
      cutOrder (normalized A) (node L ⁻¹' X) ≤ 2 * (Fintype.card K * 8^b))) :
    open Matrix Module Cap Saturation in
    open Relations Border Track Packet Jump in
    ∀ {R C S T K : Type} [Fintype R] [Fintype C] [Fintype K] {n b : ℕ} {A : Chart R C S T}
      (L : Plan A K n) (g : Node K C n → ℕ), layout (net L Set.univ) b g →
      linearWidth (normalized A) ≤ 2 * (Fintype.card K * 8^b) := by
  intro R C S T K _ _ _ n b A L g layout
  let f (x : R ⊕ C) : Fin (univ.sup g + 1) :=
    ⟨g (node L x), Nat.lt_succ_of_le (le_sup (f := g) (mem_univ _))⟩
  have inj : Injective f := by
    intro x y eq
    exact (basic L).1 (layout.1 (congrArg Fin.val eq))
  obtain ⟨e, ordered⟩ := exists_prefix_order f inj
  refine (linearWidth_le_iff _).mpr ⟨e, fun k ↦ ?_⟩
  obtain ⟨t, ht⟩ := ordered k
  obtain ⟨H, small, cover⟩ := layout.2 t
  rw [show {x | (e x).val < k} = node L ⁻¹' {u | g u < t} from Set.ext ht]
  exact cut L _ H cover small

end GroupOptimization.DeltaModularIP.Shared.TrackNet

namespace GroupOptimization.DeltaModularIP.Shared.TrackNet

open Finset Track Packet
open scoped Classical

theorem thinSpans :
    open Matrix Module Binary Function Cap Saturation in
    open Relations Border Jump in
    ∀ m t : ℕ, 0 < t → ∃ r : ℕ, ∀ {P : Type} [LinearOrder P] {k : ℕ}
      (x y : Fin m → Fin k → P), r ≤ k →
      ∃ e : Fin t ↪ Fin k, (∀ j, spaced (x j ∘ e) (y j ∘ e)) ∨
        ∃ (j : Fin m) (v : P), ∀ u, min (x j (e u)) (y j (e u)) ≤ v ∧
          v ≤ max (x j (e u)) (y j (e u)) := by
  intro m t pos
  obtain ⟨r, select⟩ := thin t (Fintype.card (Fin m → Bool))
  refine ⟨r, ?_⟩
  intro P _ k x y big
  let lo (j i) := min (x j i) (y j i)
  let hi (j i) := max (x j i) (y j i)
  let sep (j i l) := hi j i < lo j l ∨ hi j l < lo j i
  let color (i l : Fin k) (j : Fin m) := decide (sep j i l)
  obtain ⟨e, same⟩ := select big (le_refl (Fintype.card (Fin m → Bool))) color
  refine ⟨e.toEmbedding, ?_⟩
  by_cases all : ∀ j i l, i < l → sep j (e i) (e l)
  · left
    intro j i l ne
    exact (lt_or_gt_of_ne ne).elim (all j i l) (fun gt ↦ (all j l i gt).symm)
  right
  push Not at all
  obtain ⟨j, i, l, il, overlap⟩ := all
  have meet (a b) (ab : a < b) : ¬ sep j (e a) (e b) := by
    have eq : decide (sep j (e a) (e b)) = decide (sep j (e i) (e l)) :=
      congrFun (same a b i l ab il) j
    exact of_decide_eq_false (eq.trans (decide_eq_false overlap))
  obtain ⟨u, _, greatest⟩ := univ.exists_max_image (fun a ↦ lo j (e a))
    ⟨⟨0, pos⟩, mem_univ _⟩
  refine ⟨j, lo j (e u), fun a ↦ ⟨greatest a (mem_univ _), ?_⟩⟩
  change lo j (e u) ≤ hi j (e a)
  rcases lt_trichotomy u a with lt | rfl | gt
  · exact le_of_not_gt fun bad ↦ meet u a lt (.inr bad)
  · exact (min_le_left _ _).trans (le_max_left _ _)
  · exact le_of_not_gt fun bad ↦ meet a u gt (.inl bad)

theorem across :
    open Matrix Module Binary Function Cap Saturation in
    open Relations Border Jump in
    ∀ {R C S T K : Type} {n k b : ℕ} {A : Chart R C S T} (L : Plan A K n)
      (U : Set K) (a : K) (D : Fin k → Set (Node K C n)) (v : Fin (n+1))
      (x y : Fin k → Fin (n+1)),
      capacity (net L U) (early (point a) v.val) (late (point a) v.val) b →
      Pairwise (fun i j ↦ Disjoint (D i) (D j)) →
      (∀ u, cluster (net L U) (D u)) →
      (∀ u, point a (x u) ∈ D u ∧ point a (y u) ∈ D u) →
      (∀ u, min (x u) (y u) ≤ v ∧ v ≤ max (x u) (y u)) → k ≤ b+1 := by
  intro R C S T K n k b A L U a D v x y cap apart cl points span
  let E := {j | point a v ∉ D j}
  have small : Eᶜ.ncard ≤ 1 := by
    apply Set.ncard_le_one_iff_subsingleton.mpr
    intro i hi j hj
    exact by_contra fun ne ↦ Set.disjoint_left.mp (apart ne) (by_contra hi) (by_contra hj)
  have join (j) (hj : j ∈ E) :
      joins (net L U) (D j) (early (point a) v.val) (late (point a) v.val) := by
    have low : point a (min (x j) (y j)) ∈ D j := by
      rcases min_choice (x j) (y j) with eq | eq
      · rw [eq]; exact (points j).1
      · rw [eq]; exact (points j).2
    have high : point a (max (x j) (y j)) ∈ D j := by
      rcases max_choice (x j) (y j) with eq | eq
      · rw [eq]; exact (points j).1
      · rw [eq]; exact (points j).2
    have lt := lt_of_le_of_ne (span j).1 (fun eq ↦ hj (eq ▸ low))
    exact ⟨_, ⟨_, rfl, lt⟩, _, ⟨_, rfl, (span j).2⟩, cl j _ low _ high⟩
  have rest : E.ncard ≤ b := by
    let e := (Fintype.equivFin E).symm
    have packing : pack (net L U) (early (point a) v.val) (late (point a) v.val)
        (fun j ↦ D (e j).val) :=
      ⟨fun _ _ ne ↦ apart ((Subtype.val_injective.comp e.injective).ne ne),
        fun j ↦ join _ (e j).property⟩
    simpa only [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq] using cap _ packing
  have total := Set.ncard_add_ncard_compl E
  rw [Nat.card_fin] at total
  exact total ▸ Nat.add_le_add rest small

end GroupOptimization.DeltaModularIP.Shared.TrackNet

namespace GroupOptimization.DeltaModularIP.Shared.TrackNet

open Track

theorem constantSide :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Border Packet Jump in
    ∀ {R C S T K : Type} {n : ℕ} {A : Chart R C S T}
      (L : Plan A K n) (X H : Set (Node K C n)), covers (net L Set.univ) X H →
      ∀ a i j, i ≤ j → point a i ∉ X → (∀ v, i ≤ v → v ≤ j → point a v ∉ H) →
        point a j ∉ X := by
  intro R C S T K n A L X H cover a i j
  induction j using Fin.induction with
  | zero =>
    intro le out _
    rwa [← le_antisymm le (Fin.zero_le i)]
  | succ j ih =>
    intro le out clear
    rcases le.eq_or_lt with eq | lt
    · rwa [← eq]
    have prev : i ≤ j.castSucc := Nat.le_of_lt_succ lt
    have step : j.castSucc ≤ j.succ := Fin.castSucc_lt_succ.le
    have left := ih prev out (fun v lo hi ↦ clear v lo (hi.trans step))
    intro right
    have edge : net L Set.univ (point a j.succ) (point a j.castSucc) :=
      ⟨Set.mem_univ _, rfl, Or.inr rfl⟩
    exact (cover _ right _ left edge).elim (clear _ le le_rfl) (clear _ prev step)

private theorem binary : ∀ x y u : ZMod 2, x ≠ u → y ≠ u → x = y := by decide

theorem readPatterns :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Border Packet Jump in
    ∀ {R C S T K I : Type} {n : ℕ} {A : Chart R C S T} (L : Plan A K n)
      (X H : Set (Node K C n)) (z : R → I), covers (net L Set.univ) X H →
      (∀ x y, z x = z y → alike L H x y) → patterns A (node L ⁻¹' X) z := by
  intro R C S T K I n A L X H z cover record r s eq hr hs c hc
  have ordered (x y : R) (same : z x = z y) (le : L.pos x ≤ L.pos y)
      (out : point (L.place x) (L.pos x) ∉ X) : A.entry x c = A.entry y c := by
    obtain ⟨place, compare, hit⟩ := record x y same
    by_cases mem : Sum.inr c ∈ H
    · exact hit c mem
    have left := L.read (L.place x) x c rfl
    have right := L.read (L.place x) y c place.symm
    by_cases low : L.pos x < L.gap (L.place x) c
    · by_cases high : L.pos y < L.gap (L.place x) c
      · exact (left.mpr low).trans (right.mpr high).symm
      have up := le_of_not_gt high
      have clear (v) (lo : L.pos x ≤ v) (hi : v ≤ L.gap (L.place x) c) :
          point (L.place x) v ∉ H := by
        intro h
        have cmp := compare v h
        exact low.not_ge (up.trans ((cmp.2.mp lo).trans (cmp.1.mpr (hi.trans up))))
      have gap := constantSide L X H cover _ _ _ low.le out clear
      have meet : contacts L (L.place x) c := ⟨⟨x, rfl, low⟩, y, place.symm, up⟩
      have edge : net L Set.univ (Sum.inr c) (point (L.place x) (L.gap (L.place x) c)) :=
        ⟨Set.mem_univ _, meet, rfl⟩
      exact ((cover _ hc _ gap edge).elim mem (clear _ low.le le_rfl)).elim
    · exact binary _ _ _ (mt left.mp low) (fun h ↦ low (le.trans_lt (right.mp h)))
  rcases le_total (L.pos r) (L.pos s) with le | le
  · exact ordered r s eq le hr
  · exact (ordered s r eq.symm le hs).symm

end GroupOptimization.DeltaModularIP.Shared.TrackNet

/-! # Every detour yields a simple itinerary -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.TrackNet

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

theorem chooseRoute :
    open Relations Border Track Packet Jump in
    ∀ {R C S T K : Type} [Fintype K] {n : ℕ} {A : Chart R C S T} (L : Plan A K n)
      (U : Set K) (a : K) (i : ℕ) (D : Set (Node K C n)),
      a ∉ U → around L U a i D →
      ∃ m < Fintype.card K, ∃ (p : Fin (m+2) → K) (q : Fin (m+1) → C), owned L U a i D p q := by
  intro R C S T K _ n A L U a i D out detour
  obtain ⟨x,y,F,sub,h,ex,ey⟩ := detour
  have walk := steps L U F x y (h.tied _ h.first _ h.last)
  obtain ⟨l,p,q,hp,hq,line⟩ := Jump.shortest _ _ _ walk
  cases l with
  | zero =>
    have eq : (Sum.inl false : Bool ⊕ K) = .inl true := hp.symm.trans hq
    exact (Bool.false_ne_true (Sum.inl.inj eq)).elim
  | succ m =>
    have use := decode L U a i F x y out h p q hp hq line
    have bound := Fintype.card_le_of_injective _ use.loop.2
    rw [Fintype.card_fin] at bound
    have hx := (line.2.2 0 0).mpr (.inl rfl)
    have hy := (line.2.2 (Fin.last (m+1)) (Fin.last m)).mpr (.inr rfl)
    rw [hp] at hx
    rw [hq] at hy
    exact ⟨m,bound,_,q,⟨F,sub,h.tied,use⟩,
      (show q 0 = x from hx).symm ▸ ex,(show q (Fin.last m) = y from hy).symm ▸ ey⟩

end GroupOptimization.DeltaModularIP.Shared.TrackNet

end

/-! # At most one of the disjoint paths needs the direct edge -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.TrackNet

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

theorem removeTrack :
    open Relations Border Track Packet Jump in
    ∀ {R C S T K : Type} {n : ℕ} {A : Chart R C S T} (L : Plan A K n) (U : Set K)
      (a : K) (i : ℕ) (D : Set (Node K C n)), a ∉ U →
      joins (net L (insert a U)) D (early (point a) i) (late (point a) i) →
      (∃ v : Fin (n+1), v.val = i ∧ point a v ∈ D) ∨ (∃ F ⊆ D, around L U a i F) := removeTrack_of_trim truncate isolate

theorem omitDirect :
    open Relations Border Track Packet Jump in
    ∀ {R C S T K : Type} {n b : ℕ} {A : Chart R C S T} (L : Plan A K n) (U : Set K)
      (a : K) (i : ℕ), a ∉ U →
      (∀ {k : ℕ} (D : Fin k → Set (Node K C n)), detours L U a i D → k ≤ b) →
      capacity (net L (insert a U)) (early (point a) i) (late (point a) i) (b+1) := omitDirect_of_remove removeTrack

end GroupOptimization.DeltaModularIP.Shared.TrackNet

end

/-! # Packing in all subcollections of tracks -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.TrackNet

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border Track Packet Jump

variable {I J K L R C S T E F P Q V W : Type} {A : Chart R C S T}
    {a b k m n r s t h d l : ℕ}

theorem inSubsets_of_gather (collect : (
    ∀ (f : ℕ → ℕ) (s b : ℕ), ∃ r : ℕ, ∀ {R C S T K : Type} [Fintype K]
      {n k : ℕ} {A : Chart R C S T} (L : Plan A K n) (U : Set K) (a : K) (i : ℕ)
      (D : Fin k → Set (Node K C n)), Fintype.card K ≤ s → a ∉ U →
      limited L f → smallOn L U b → detours L U a i D → k ≤ r)) :
    ∀ (f : ℕ → ℕ) (s t : ℕ), ∃ b : ℕ, ∀ {R C S T K : Type} [Fintype K]
      {n : ℕ} {A : Chart R C S T} (L : Plan A K n) (U : Set K),
      Fintype.card K ≤ s → U.ncard ≤ t → limited L f → smallOn L U b := by
  intro f s t
  induction t with
  | zero =>
    refine ⟨0,?_⟩
    intro R C S T K _ n A L U _ size _ a inside
    have le := (Set.ncard_le_ncard (Set.singleton_subset_iff.mpr inside)).trans size
    rw [Set.ncard_singleton] at le
    omega
  | succ t ih =>
    obtain ⟨b,prev⟩ := ih
    obtain ⟨r,detBound⟩ := collect f s b
    refine ⟨r+1,?_⟩
    intro R C S T K _ n A L U small size lim a inside i
    let W := U \ {a}
    have away : a ∉ W := fun h ↦ h.2 rfl
    have eq : insert a W = U := by ext x; simp [W]; grind
    have drop : W.ncard ≤ t := by
      have le := size
      rw [← eq,Set.ncard_insert_of_notMem away] at le
      omega
    have cap := prev L W small drop lim
    rw [← eq]
    intro k D hd
    exact omitDirect L W a i away (fun P hp ↦ detBound L W a i P small away lim cap hp) D hd

theorem packing_of_subsets (bound : (
    ∀ (f : ℕ → ℕ) (s t : ℕ), ∃ b : ℕ, ∀ {R C S T K : Type} [Fintype K]
      {n : ℕ} {A : Chart R C S T} (L : Plan A K n) (U : Set K),
      Fintype.card K ≤ s → U.ncard ≤ t → limited L f → smallOn L U b)) : Packing := by
  intro f s
  obtain ⟨b,cap⟩ := bound f s s
  refine ⟨b,?_⟩
  intro R C S T K _ _ n A L size lim U
  exact cap L U size ((Set.ncard_le_card U).trans (by rwa [Nat.card_eq_fintype_card])) lim

end GroupOptimization.DeltaModularIP.Shared.TrackNet

end

/-! # Counting detours by length and itinerary -/

namespace GroupOptimization.DeltaModularIP.Shared.TrackNet

open Border Track Finset
open scoped Classical

private theorem by_length {I J : Type} [Fintype I] [Fintype J] (F : I → Set J)
    (b : ℕ) (small : ∀ i, (F i).ncard ≤ b) :
    (⋃ i, F i).ncard ≤ Fintype.card I * b := by
  simpa only [Set.biUnion_univ,Set.ncard_univ,Nat.card_eq_fintype_card] using
    Interpolation.unionBound Set.univ F b (fun i _ ↦ small i)

theorem gather_of_same (same : (
    open Matrix Module Binary Function Cap Saturation in
    open Relations Packet Jump in
    ∀ (f : ℕ → ℕ) (m b : ℕ), ∃ r : ℕ,
      ∀ {R C S T K : Type} {n k : ℕ} {A : Chart R C S T} (L : Plan A K n) (U : Set K)
        (a : K) (i : ℕ) (D : Fin k → Set (Node K C n))
        (p : Fin (m+2) → K) (x : Fin k → Fin (m+1) → C),
        limited L f → smallOn L U b → cohort L U a i D p x → k ≤ r)) :
    open Matrix Module Binary Function Cap Saturation in
    open Relations Packet Jump in
    ∀ (f : ℕ → ℕ) (s b : ℕ), ∃ r : ℕ, ∀ {R C S T K : Type} [Fintype K]
      {n k : ℕ} {A : Chart R C S T} (L : Plan A K n) (U : Set K) (a : K) (i : ℕ)
      (D : Fin k → Set (Node K C n)), Fintype.card K ≤ s → a ∉ U →
      limited L f → smallOn L U b → detours L U a i D → k ≤ r := by
  intro f s b
  choose r bound using fun m ↦ same f m b
  let size (m : Fin s) := s^(m.val+2) * r m.val
  refine ⟨s * univ.sup size,?_⟩
  intro R C S T K _ n k A L U a i D card out lim small pack
  let group (m : Fin s) (p : Fin (m.val+2) → K) :=
    {j : Fin k | ∃ q, owned L U a i (D j) p q}
  have few (m : Fin s) (p : Fin (m.val+2) → K) : (group m p).ncard ≤ r m.val := by
    let e := (Fintype.equivFin ↥(group m p)).symm
    choose q own using fun j ↦
      (show ∃ q, owned L U a i (D (e j).val) p q from (e j).property)
    rw [← Nat.card_coe_set_eq,Nat.card_eq_fintype_card]
    apply bound m.val L U a i (fun j ↦ D (e j).val) p q lim small
    exact ⟨fun j l ne ↦ pack.1 (fun eq ↦ ne (e.injective (Subtype.ext eq))),own⟩
  let routes (m : Fin s) := ⋃ p, group m p
  have count (m : Fin s) : (routes m).ncard ≤ univ.sup size := by
    refine (by_length (group m) _ (few m)).trans (le_trans ?_ (le_sup (f := size) (mem_univ m)))
    rw [Fintype.card_fun,Fintype.card_fin]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left card _)
  have cover : (Set.univ : Set (Fin k)) ⊆ ⋃ m, routes m := by
    intro j _
    obtain ⟨m,lt,p,q,own⟩ := chooseRoute L U a i (D j) out (pack.2 j)
    exact Set.mem_iUnion.mpr ⟨⟨m,lt.trans_le card⟩,Set.mem_iUnion.mpr ⟨p,q,own⟩⟩
  simpa only [Set.ncard_univ,Nat.card_fin,Fintype.card_fin] using
    (Set.ncard_le_ncard cover).trans (by_length routes _ count)

end GroupOptimization.DeltaModularIP.Shared.TrackNet

/-! # A cover layout bounds the linear width of the normalized chart -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.TrackNet

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

theorem coverCut :
    open Relations Border Track Packet Jump in
    ∀ {R C S T K : Type} [Fintype R] [Fintype C] [Fintype K] {n b : ℕ} {A : Chart R C S T}
      (L : Plan A K n) (X H : Set (Node K C n)), covers (net L Set.univ) X H → H.ncard ≤ b →
      cutOrder (normalized A) (node L ⁻¹' X) ≤ 2 * (Fintype.card K * 8^b) := coverCut_of_patterns readPatterns patternCut

theorem layoutWidth :
    open Relations Border Track Packet Jump in
    ∀ {R C S T K : Type} [Fintype R] [Fintype C] [Fintype K] {n b : ℕ} {A : Chart R C S T}
      (L : Plan A K n) (g : Node K C n → ℕ), layout (net L Set.univ) b g →
      linearWidth (normalized A) ≤ 2 * (Fintype.card K * 8^b) := layoutWidth_of_cut coverCut

end GroupOptimization.DeltaModularIP.Shared.TrackNet

end

/-! # A uniform bound on disjoint detours with a common itinerary -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.TrackNet

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

theorem crowded :
    open Relations Border Track Packet Jump in
    ∀ {R C S T K : Type} {n m k b : ℕ} {A : Chart R C S T} (L : Plan A K n) (U : Set K)
      (a : K) (i : ℕ) (D : Fin k → Set (Node K C n))
      (p : Fin (m+2) → K) (x : Fin k → Fin (m+1) → C),
      cohort L U a i D p x → smallOn L U b → ∀ j v,
      (∀ u, min (prevGap L p x j u) (nextGap L p x j u) ≤ v ∧
        v ≤ max (prevGap L p x j u) (nextGap L p x j u)) → k ≤ b+1 := crowded_of_across across

theorem sameRoute :
    open Relations Border Track Packet Jump in
    ∀ (f : ℕ → ℕ) (m b : ℕ), ∃ r : ℕ,
      ∀ {R C S T K : Type} {n k : ℕ} {A : Chart R C S T} (L : Plan A K n) (U : Set K)
        (a : K) (i : ℕ) (D : Fin k → Set (Node K C n))
        (p : Fin (m+2) → K) (x : Fin k → Fin (m+1) → C),
        limited L f → smallOn L U b → cohort L U a i D p x → k ≤ r := sameRoute_of_spans thinSpans crowded

end GroupOptimization.DeltaModularIP.Shared.TrackNet

end

/-! # Packing across all cuts of all track collections -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.TrackNet

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

theorem gather :
    open Relations Border Track Packet Jump in
    ∀ (f : ℕ → ℕ) (s b : ℕ), ∃ r : ℕ, ∀ {R C S T K : Type} [Fintype K]
      {n k : ℕ} {A : Chart R C S T} (L : Plan A K n) (U : Set K) (a : K) (i : ℕ)
      (D : Fin k → Set (Node K C n)), Fintype.card K ≤ s → a ∉ U →
      limited L f → smallOn L U b → detours L U a i D → k ≤ r := gather_of_same sameRoute

theorem inSubsets :
    open Relations Border Track Packet Jump in
    ∀ (f : ℕ → ℕ) (s t : ℕ), ∃ b : ℕ, ∀ {R C S T K : Type} [Fintype K]
      {n : ℕ} {A : Chart R C S T} (L : Plan A K n) (U : Set K),
      Fintype.card K ≤ s → U.ncard ≤ t → limited L f → smallOn L U b := inSubsets_of_gather gather

theorem packing : Packing := packing_of_subsets inSubsets

end GroupOptimization.DeltaModularIP.Shared.TrackNet

end
