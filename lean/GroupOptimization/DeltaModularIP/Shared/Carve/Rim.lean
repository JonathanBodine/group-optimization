import GroupOptimization.DeltaModularIP.Shared.Faces.Extra

/-! # Simple cycles and the two classes of dual faces -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Carve

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph Angular PairRepair Faces

variable {E V F I J : Type} {m n k h : ℕ} {a b : E → V} {H L : Set E}
  {c d : E → F} {p : Fin m → V} {q : Fin m → F} {y : Fin (n+1) → V}
  {e : Fin (n+1) → E} {t : Bits F} {u : ZMod 2}

structure Loop (a b : E → V) (H : Set E) (y : Fin (n+1) → V)
    (e : Fin (n+1) → E) : Prop where
  points : Injective y
  labels : Injective e
  sub : Set.range e ⊆ H
  join : ∀ i, Interior.join a b (e i) (y i) (y (finRotate _ i))

structure Color (c d : E → F) (H : Set E) (q : Fin m → F)
    (e : Fin (n+1) → E) (t : Bits F) : Prop where
  base : t ∘ q = 0
  cross : ∀ i ∈ H, t (c i) ≠ t (d i) ↔ i ∈ Set.range e

def side (c d : E → F) (H : Set E) (t : Bits F) (u : ZMod 2) :=
  {i ∈ H | t (c i) = u ∧ t (d i) = u}

def lip (c d : E → F) (t : Bits F) (e : Fin (n+1) → E) (u : ZMod 2) (i : Fin (n+1)) :=
  if t (c (e i)) = u then c (e i) else d (e i)

def flag (t : Bits F) (u : ZMod 2) (f : Bits F) : Bits F :=
  fun j ↦ if t j = u then f j else 0

end GroupOptimization.DeltaModularIP.Shared.Carve

end

/-! # Parity and incidence after cutting a disk along a cycle -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Carve

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph Angular PairRepair Faces

variable {E V F I J : Type} {m n k h : ℕ} {a b : E → V} {H L : Set E}
  {c d : E → F} {p : Fin m → V} {q : Fin m → F} {y : Fin (n+1) → V}
  {e : Fin (n+1) → E} {t : Bits F} {u : ZMod 2}

def test [Fintype E] (a b : E → V) (K : Set E) (p : Fin m → V) (y : Fin (n+1) → V)
    (z : Bits E) (s : Bits (Fin m)) (r : Bits (Fin (n+1))) :=
  ∀ x : Bits V, Surface.word a b K x ⬝ᵥ z + (rim p x s + rim y x r) = 0

structure Weak [Fintype E] (a b : E → V) (H : Set E) (p : Fin m → V)
    (c d : E → F) (q : Fin m → F) : Prop where
  law : ∀ z s, Faces.cycle a b H p z s → sides c d H q z s
  around : adjacent a b H p c d q

end GroupOptimization.DeltaModularIP.Shared.Carve

end

/-! # Restoring the edges along the new boundary -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Carve

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph Angular PairRepair Faces

variable {E V F I J : Type} {m n k h : ℕ} {a b : E → V} {H L : Set E}
  {c d : E → F} {p : Fin m → V} {q : Fin m → F} {y : Fin (n+1) → V}
  {e : Fin (n+1) → E} {t : Bits F} {u : ZMod 2}

def complete (a b : E → V) (H : Set E) (A : Set V) :=
  {i ∈ H | a i ∈ A ∧ b i ∈ A}

def fringe (a b : E → V) (H : Set E) (A : Set V) :=
  {i ∈ H | a i ∈ A ∨ b i ∈ A}

structure Region (a b : E → V) (H : Set E) (y : Fin (n+1) → V)
    (c d : E → F) (t : Bits F) (u : ZMod 2) (A : Set V) : Prop where
  dis : Disjoint A (Set.range y)
  inc : ∀ v ∉ Set.range y, ∀ i ∈ H, incident a b v i →
    (v ∈ A ↔ t (c i) = u) ∧ t (c i) = t (d i)

def closed (y : Fin (n+1) → V) (A : Set V) := A ∪ Set.range y

end GroupOptimization.DeltaModularIP.Shared.Carve

end

/-! # Choosing the interior and comparing nested cycles -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Carve

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph Angular PairRepair Faces

variable {E V F I J : Type} {m n k h : ℕ} {a b : E → V} {H L : Set E}
  {c d : E → F} {p : Fin m → V} {q : Fin m → F} {y : Fin (n+1) → V}
  {e : Fin (n+1) → E} {t : Bits F} {u : ZMod 2}

structure Page (a b : E → V) (H : Set E) (p : Fin m → V) (c d : E → F)
    (q : Fin m → F) (y : Fin (n+1) → V) (e : Fin (n+1) → E)
    (t : Bits F) (A : Set V) : Prop where
  row : Loop a b H y e
  sep : Disjoint (Set.range p) (Set.range y)
  col : Color c d H q e t
  reg : Region a b H y c d t 1 A
  base : Disjoint (Set.range p) A

end GroupOptimization.DeltaModularIP.Shared.Carve

end

/-! # The face potential whose changes are exactly the edges of a loop -/

namespace GroupOptimization.DeltaModularIP.Shared.Carve

open Relations Faces PairRepair
open scoped Classical

theorem rotate :
    open Finset Matrix Module Binary Function Cap Saturation in
    open WallGraph Angular in
    ∀ n, after n = finRotate (n+1) := by
  intro n
  funext i
  cases i using Fin.lastCases <;> simp [after]

theorem labelSum :
    open Finset Matrix Module Binary Function Cap Saturation in
    open WallGraph Angular in
    ∀ {E V : Type} [Fintype E] {n : ℕ} {a b : E → V} {H : Set E}
      {y : Fin (n+1) → V} {e : Fin (n+1) → E}, Loop a b H y e → ∀ (x : Bits V) (z : Bits E),
      Surface.word a b (Set.range e) x ⬝ᵥ z = rim y x (z ∘ e) := by
  intro E V _ n a b H y e loop x z
  have eq (S : Set E) (h : S = Set.range e) : S.toFinset = Finset.univ.image e := by
    ext i
    simp [h]
  rw [sum_word,eq _ rfl,Finset.sum_image loop.labels.injOn,rim]
  apply Finset.sum_congr rfl
  intro i _
  rcases loop.join i with ⟨l,r⟩|⟨l,r⟩
  · rw [l,r]; rfl
  rw [l,r,add_comm]; rfl

theorem paint :
    open Finset Matrix Module Binary Function Cap Saturation in
    open WallGraph Angular in
    ∀ {E V F : Type} [Fintype E] {m n : ℕ} {a b : E → V} {H : Set E}
      {p : Fin m → V} {c d : E → F} {q : Fin m → F} {y : Fin (n+1) → V} {e : Fin (n+1) → E},
      Witness a b H p c d q → Loop a b H y e → ∃ t, Color c d H q e t := by
  intro E V F _ m n a b H p c d q y e wit loop
  let z : Bits E := (Set.range e).indicator 1
  have balanced : cycle a b H p z 0 := by
    intro x
    have restrict : Surface.word a b H x ⬝ᵥ z =
        Surface.word a b (Set.range e) x ⬝ᵥ (1 : Bits E) := by
      apply Finset.sum_congr rfl
      intro i _
      change H.indicator (Clique.cuts a b x) i * z i =
        (Set.range e).indicator (Clique.cuts a b x) i * (1 : Bits E) i
      by_cases hi : i ∈ Set.range e
      · simp [z,hi,loop.sub hi]
      simp [z,hi]
    rw [restrict,labelSum loop]
    simp only [rim,Function.comp_apply,Pi.one_apply,Pi.zero_apply,mul_one,mul_zero,
      Finset.sum_const_zero,add_zero,Finset.sum_add_distrib]
    rw [Equiv.sum_comp (finRotate (n+1)) (fun i ↦ x (y i)),CharTwo.add_self_eq_zero]
  obtain ⟨t,eq,base⟩ := (wit.law z 0).mp balanced
  refine ⟨t,base,?_⟩
  intro i hi
  rw [(by decide : ∀ a b : ZMod 2, a ≠ b ↔ a+b = 1) _ _,eq i hi]
  by_cases h : i ∈ Set.range e <;> simp [z,h]

end GroupOptimization.DeltaModularIP.Shared.Carve

/-! # Restrict the binary parity equation to one class of faces -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Carve

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph Angular PairRepair Faces

variable {E V F I J : Type} {m n k h : ℕ} {a b : E → V} {H L : Set E}
  {c d : E → F} {p : Fin m → V} {q : Fin m → F} {y : Fin (n+1) → V}
  {e : Fin (n+1) → E} {t : Bits F} {u : ZMod 2}

theorem off (col : Color c d H q e t) {i : E} (hi : i ∈ H) (he : i ∉ Set.range e) :
    t (c i) = t (d i) := by
  by_contra bad
  exact he ((col.cross i hi).mp bad)

theorem away (col : Color c d H q e t) (u : ZMod 2) :
    Disjoint (side c d H t u) (Set.range e) := by
  refine Set.disjoint_left.mpr fun i hi he ↦ ?_
  exact (col.cross i hi.1).mpr he (hi.2.1.trans hi.2.2.symm)

theorem cover_word [Fintype E] (row : Loop a b H y e) (col : Color c d H q e t)
    (u : ZMod 2) (w z : Bits E) (inK : ∀ i ∈ side c d H t u, w i = z i)
    (zero : ∀ i ∈ H, i ∉ Set.range e → i ∉ side c d H t u → w i = 0)
    (x : Bits V) :
    Surface.word a b H x ⬝ᵥ w = Surface.word a b (side c d H t u) x ⬝ᵥ z +
      rim y x (w ∘ e) := by
  rw [← labelSum row, dotProduct, dotProduct, dotProduct, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro i _
  change H.indicator (Clique.cuts a b x) i * _ =
    (side c d H t u).indicator (Clique.cuts a b x) i * _ +
      (Set.range e).indicator (Clique.cuts a b x) i * _
  by_cases he : i ∈ Set.range e
  · have no := Set.disjoint_right.mp (away col u) he
    simp [he,no,row.sub he]
  by_cases hs : i ∈ side c d H t u
  · simp [he,hs,hs.1,inK i hs]
  by_cases hi : i ∈ H
  · simp [he,hs,zero i hi he hs]
  simp [he,hs,hi]

theorem front (row : Loop a b H y e) (col : Color c d H q e t)
    (u : ZMod 2) (f : Bits F) :
    Clique.cuts c d (flag t u f) ∘ e = f ∘ lip c d t e u := by
  funext i
  have ne := (col.cross _ (row.sub (Set.mem_range_self i))).mpr (Set.mem_range_self i)
  change flag t u f (c (e i)) + flag t u f (d (e i)) = f (lip c d t e u i)
  by_cases h : t (c (e i)) = u
  · simp [flag,lip,h,show t (d (e i)) ≠ u from ne.symm.trans_eq h]
  have hr := (by decide : ∀ x y u : ZMod 2, x ≠ y → x ≠ u → y = u) _ _ _ ne h
  simp [flag,lip,h,hr]

theorem part :
    ∀ {E V F : Type} [Fintype E] {m n : ℕ} {a b : E → V} {H : Set E}
      {p : Fin m → V} {c d : E → F} {q : Fin m → F} {y : Fin (n+1) → V}
      {e : Fin (n+1) → E} {t : Bits F},
      Witness a b H p c d q → Loop a b H y e → Color c d H q e t →
      ∀ u (f : Bits F), test a b (side c d H t u) p y
        (Clique.cuts c d f) (flag t u f ∘ q) (f ∘ lip c d t e u) := by
  intro E V F _ m n a b H p c d q y e t wit row col u f x
  let w := Clique.cuts c d (flag t u f)
  have eq : Faces.cycle a b H p w (flag t u f ∘ q) :=
    (wit.law _ _).mpr ⟨_,fun _ _ ↦ rfl,rfl⟩
  have hit (i) (hi : i ∈ side c d H t u) : w i = Clique.cuts c d f i := by
    change flag t u f (c i) + flag t u f (d i) = f (c i) + f (d i)
    simp [flag,hi.2.1,hi.2.2]
  have rest (i) (hi : i ∈ H) (he : i ∉ Set.range e) (hs : i ∉ side c d H t u) : w i = 0 := by
    have same := off col hi he
    have h : t (c i) ≠ u := fun h ↦ hs ⟨hi,h,same.symm.trans h⟩
    change flag t u f (c i) + flag t u f (d i) = 0
    simp [flag,← same,h]
  have h := eq x
  rw [cover_word row col u w _ hit rest,show w ∘ e = _ from front row col u f,
    add_assoc,add_comm (rim y _ _)] at h
  exact h

end GroupOptimization.DeltaModularIP.Shared.Carve

end

/-! # Incident faces on either side of a separating loop -/

namespace GroupOptimization.DeltaModularIP.Shared.Carve

open Relations Angular Faces
open scoped Classical

variable {E V F : Type} {m n : ℕ} {a b : E → V} {H K : Set E}
    {c d : E → F} {p : Fin m → V} {q : Fin m → F} {y : Fin (n+1) → V}
    {e : Fin (n+1) → E} {t : Bits F}

private theorem prev (inj : Function.Injective y) (i : Fin (n+1)) (r : Bits (Fin (n+1)))
    (zero : rim y (Pi.single (y i) 1) r = 0) :
    r i = r ((finRotate (n+1)).symm i) := by
  have reindex (x : Bits V) :
      rim y x r = (∑ j, x (y j) * r j) + ∑ j, x (y j) * r ((finRotate _).symm j) := by
    simp only [rim,add_mul,Finset.sum_add_distrib]
    congr 1
    rw [← Equiv.sum_comp (finRotate (n+1)) (fun j ↦ x (y j) * r ((finRotate _).symm j))]
    simp only [Equiv.symm_apply_apply]
  rw [reindex] at zero
  simp [Pi.single_apply,inj.eq_iff,ite_mul] at zero ⊢
  exact add_right_cancel (zero.trans (CharTwo.add_self_eq_zero _).symm)

private theorem lipValue [Fintype E] (inj : Function.Injective y)
    (dis : Disjoint (Set.range p) (Set.range y))
    (s : Bits (Fin m)) (r : Bits (Fin (n+1))) (f : Bits F)
    (law : test a b K p y (Clique.cuts c d f) s r) (v : V)
    (flat : ∀ i ∈ K, incident a b v i → f (c i) = f (d i)) :
    ∃ w, ∀ j, y j = v ∨ y (finRotate _ j) = v → r j = w := by
  by_cases onLoop : v ∈ Set.range y
  · obtain ⟨i,rfl⟩ := onLoop
    let x : Bits V := Pi.single (y i) 1
    have val (z) (ne : z ≠ y i) : x z = 0 := by simp [x,ne]
    have dot : Surface.word a b K x ⬝ᵥ Clique.cuts c d f = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      change K.indicator (Clique.cuts a b x) j * (f (c j) + f (d j)) = 0
      by_cases hj : j ∈ K
      · by_cases hit : incident a b (y i) j
        · rw [flat j hj hit,CharTwo.add_self_eq_zero,mul_zero]
        rw [Set.indicator_of_mem hj]
        change (x (a j) + x (b j)) * _ = 0
        rw [val _ (fun eq ↦ hit (.inl eq)),val _ (fun eq ↦ hit (.inr eq)),zero_add,zero_mul]
      rw [Set.indicator_of_notMem hj,zero_mul]
    have away (j) : x (p j) = 0 := val _ fun eq ↦
      Set.disjoint_left.mp dis (Set.mem_range_self j) ⟨i,eq.symm⟩
    have old : rim p x s = 0 := by simp [rim,away]
    have eq := law x
    rw [dot,old,zero_add,zero_add] at eq
    refine ⟨r i,?_⟩
    rintro j (h | h)
    · exact congrArg r (inj h)
    rw [← (finRotate _).symm_apply_eq.mpr (inj h).symm]
    exact (prev inj i r eq).symm
  refine ⟨0,?_⟩
  rintro j (h | h) <;> exact (onLoop ⟨_,h⟩).elim

theorem local_of_part : (
    open Finset Matrix Module Binary Function Cap Saturation in
    open WallGraph PairRepair in
    ∀ {E V F : Type} [Fintype E] {m n : ℕ} {a b : E → V} {H : Set E}
      {p : Fin m → V} {c d : E → F} {q : Fin m → F} {y : Fin (n+1) → V}
      {e : Fin (n+1) → E} {t : Bits F},
      Witness a b H p c d q → Loop a b H y e → Color c d H q e t →
      ∀ u (f : Bits F), test a b (side c d H t u) p y
        (Clique.cuts c d f) (flag t u f ∘ q) (f ∘ lip c d t e u)) → (
    open Finset Matrix Module Binary Function Cap Saturation in
    open WallGraph PairRepair in
    ∀ {E V F : Type} [Fintype E] {m n : ℕ} {a b : E → V} {H : Set E}
      {p : Fin m → V} {c d : E → F} {q : Fin m → F} {y : Fin (n+1) → V}
      {e : Fin (n+1) → E} {t : Bits F},
      Witness a b H p c d q → Loop a b H y e → Color c d H q e t →
      Disjoint (Set.range p) (Set.range y) →
      (∀ u, adjacent a b (side c d H t u) y c d (lip c d t e u)) ∧
        Surface.star a b (side c d H t 0) c d p q) := by
  intro part E V F _ m n a b H p c d q y e t data loop color dis
  have localValues (u : ZMod 2) (v : V) (f : Bits F)
      (flat : ∀ i ∈ side c d H t u, incident a b v i → f (c i) = f (d i)) :
      ∃ z, (∀ i ∈ side c d H t u, incident a b v i → f (c i) = z ∧ f (d i) = z) ∧
        (∀ j, y j = v ∨ y (finRotate _ j) = v → f (lip c d t e u j) = z) ∧
        (u = 0 → ∀ i, p i = v → f (q i) = z) := by
    obtain ⟨w,read⟩ := lipValue loop.points dis _ _ f (part data loop color u f) v flat
    let g : Bits F := fun j ↦ if t j = u then f j else w
    have touch (j) : incident a b v (e j) ↔ y j = v ∨ y (finRotate _ j) = v := by
      rcases loop.join j with ⟨l,r⟩ | ⟨l,r⟩ <;> simp only [incident,l,r,or_comm]
    have crossing (j) (hit : incident a b v (e j)) :
        g (c (e j)) = w ∧ g (d (e j)) = w := by
      have ne := (color.cross _ (loop.sub (Set.mem_range_self j))).mpr (Set.mem_range_self j)
      have val : f (lip c d t e u j) = w := read j ((touch j).mp hit)
      by_cases h : t (c (e j)) = u
      · have other : t (d (e j)) ≠ u := fun eq ↦ ne (h.trans eq.symm)
        simp [lip,h] at val
        simp [g,h,other,val]
      simp [lip,h] at val
      simp [g,h,val]
    have same (i) (hi : i ∈ H) (hit : incident a b v i) : g (c i) = g (d i) := by
      by_cases eq : t (c i) = t (d i)
      · by_cases h : t (d i) = u
        · simp [g,eq,h,flat i ⟨hi,eq.trans h,h⟩ hit]
        simp [g,eq,h]
      obtain ⟨j,rfl⟩ := (color.cross i hi).mp eq
      exact (crossing j hit).1.trans (crossing j hit).2.symm
    obtain ⟨z,edges,root⟩ := data.around v g same
    refine ⟨z,?_,?_,?_⟩
    · intro i hi hit
      simpa only [g,hi.2.1,hi.2.2,ite_true] using edges i hi.1 hit
    · intro j hj
      have hit := (touch j).mpr hj
      exact (read j hj).trans ((crossing j hit).1.symm.trans
        (edges _ (loop.sub (Set.mem_range_self j)) hit).1)
    rintro rfl i hi
    have h : t (q i) = 0 := congrFun color.base i
    simpa only [g,h,ite_true] using root i (.inl hi)
  constructor
  · intro u v f flat
    obtain ⟨z,edges,loopEq,_⟩ := localValues u v f flat
    exact ⟨z,edges,loopEq⟩
  intro v f flat
  obtain ⟨z,edges,_,root⟩ := localValues 0 v f flat
  exact ⟨z,edges,root rfl⟩

end GroupOptimization.DeltaModularIP.Shared.Carve

/-! # A disk, a weak disk, and the annular map along a separating loop -/

namespace GroupOptimization.DeltaModularIP.Shared.Carve

open Faces Relations PairRepair
open scoped Classical

private theorem rim_dot {V : Type} {n : ℕ} (p : Fin (n+1) → V) (x : Bits V)
    (s : Bits (Fin (n+1))) : cyclic n (x ∘ p) ⬝ᵥ s = rim p x s := by
  rw [cyclic,rotate]
  rfl

private theorem rim_shift {V : Type} {n : ℕ} (p : Fin n → V) (x : Bits V)
    (s r : Bits (Fin n)) (u : ZMod 2) (add : ∀ i, s i + u = r i) :
    rim p x r = rim p x s := by
  simp only [rim,← add,mul_add,Finset.sum_add_distrib]
  have shift : ∑ i, (x (p i) + x (p (finRotate n i))) * u = 0 := by
    simp only [add_mul,Finset.sum_add_distrib]
    rw [Equiv.sum_comp (finRotate n) (fun i ↦ x (p i) * u),CharTwo.add_self_eq_zero]
  rw [shift,add_zero]

private theorem word_congr {E V : Type} [Fintype E] {a b : E → V} {L : Set E}
    {z w : Bits E} (eq : ∀ i ∈ L, z i = w i) (x : Bits V) :
    Surface.word a b L x ⬝ᵥ z = Surface.word a b L x ⬝ᵥ w := by
  rw [sum_word,sum_word]
  apply Finset.sum_congr rfl
  intro i hi
  rw [eq i (Set.mem_toFinset.mp hi)]

theorem cut_of_laws : (
    open Finset Matrix Module Binary Function Cap Saturation in
    open WallGraph Angular in
    ∀ {E V F : Type} [Fintype E] {m n : ℕ} {a b : E → V} {H : Set E}
      {p : Fin m → V} {c d : E → F} {q : Fin m → F} {y : Fin (n+1) → V}
      {e : Fin (n+1) → E} {t : Bits F},
      Witness a b H p c d q → Loop a b H y e → Color c d H q e t →
      ∀ u (f : Bits F), test a b (side c d H t u) p y
        (Clique.cuts c d f) (flag t u f ∘ q) (f ∘ lip c d t e u)) → (
    open Finset Matrix Module Binary Function Cap Saturation in
    open WallGraph Angular in
    ∀ {E V F : Type} [Fintype E] {m n : ℕ} {a b : E → V} {H : Set E}
      {p : Fin m → V} {c d : E → F} {q : Fin m → F} {y : Fin (n+1) → V}
      {e : Fin (n+1) → E} {t : Bits F},
      Witness a b H p c d q → Loop a b H y e → Color c d H q e t →
      ∀ u z s r, test a b (side c d H t u) p y z s r → (u ≠ 0 → s = 0) →
        ∃ (f : Bits F) (w : ZMod 2), (∀ i ∈ side c d H t u, Clique.cuts c d f i = z i) ∧
          f ∘ q = s ∧ ∀ i, f (lip c d t e u i) + w = r i) → (
    open Finset Matrix Module Binary Function Cap Saturation in
    open WallGraph Angular in
    ∀ {E V F : Type} [Fintype E] {m n : ℕ} {a b : E → V} {H : Set E}
      {p : Fin m → V} {c d : E → F} {q : Fin m → F} {y : Fin (n+1) → V}
      {e : Fin (n+1) → E} {t : Bits F},
      Witness a b H p c d q → Loop a b H y e → Color c d H q e t →
      Disjoint (Set.range p) (Set.range y) →
      (∀ u, adjacent a b (side c d H t u) y c d (lip c d t e u)) ∧
        Surface.star a b (side c d H t 0) c d p q) → (
    open Finset Matrix Module Binary Function Cap Saturation in
    open WallGraph Angular in
    ∀ {E V F : Type} [Fintype E] {m n : ℕ} {a b : E → V} {H : Set E}
      {p : Fin (m+1) → V} {c d : E → F} {q : Fin (m+1) → F} {y : Fin (n+1) → V}
      {e : Fin (n+1) → E} {t : Bits F},
      Witness a b H p c d q → Loop a b H y e → Color c d H q e t →
      Disjoint (Set.range p) (Set.range y) →
      Witness a b (side c d H t 1) y c d (lip c d t e 1) ∧
      Weak a b (side c d H t 0) y c d (lip c d t e 0) ∧
      Surface.MapData a b (side c d H t 0) p y c d q (lip c d t e 0)) := by
  intro part extend loc E V F _ m n a b H p c d q y e t wit loop col apart
  obtain ⟨adj,star⟩ := loc wit loop col apart
  have weak (u : ZMod 2) : Weak a b (side c d H t u) y c d (lip c d t e u) := by
    refine ⟨?_,adj u⟩
    intro z r bal
    have check : test a b (side c d H t u) p y z 0 r := by
      intro x
      rw [show rim p x 0 = 0 by simp [rim],zero_add]
      exact bal x
    obtain ⟨f,w,edges,_,tips⟩ := extend wit loop col u z 0 r check (fun _ ↦ rfl)
    refine ⟨fun i ↦ f i + w,?_,funext tips⟩
    intro i hi
    change f (c i) + w + (f (d i) + w) = z i
    rw [add_add_add_comm,CharTwo.add_self_eq_zero,add_zero]
    exact edges i hi
  have base (i) : t (q i) = 0 := congrFun col.base i
  refine ⟨⟨?_,adj 1⟩,weak 0,⟨?_,star⟩⟩
  · intro z r
    refine ⟨(weak 1).law z r,?_⟩
    rintro ⟨f,eq,rfl⟩ x
    have zero : flag t 1 f ∘ q = 0 := by
      funext i
      simp [flag,base]
    have h := part wit loop col 1 f x
    rw [zero,show rim p x 0 = 0 by simp [rim],zero_add] at h
    rw [← word_congr (z := Clique.cuts c d f) eq x]
    exact h
  intro z s r
  simp only [Surface.balanced,rim_dot]
  constructor
  · intro bal
    obtain ⟨f,w,edges,gaps,tips⟩ := extend wit loop col 0 z s r bal (fun ne ↦ (ne rfl).elim)
    exact ⟨f,0,w,edges,fun i ↦ (add_zero _).trans (congrFun gaps i),tips⟩
  rintro ⟨f,u,v,edges,left,right⟩ x
  have clear : flag t 0 f ∘ q = f ∘ q := by
    funext i
    simp [flag,base]
  have h := part wit loop col 0 f x
  rw [clear] at h
  rw [← word_congr edges x,rim_shift p x (f ∘ q) s u left,
    rim_shift y x (f ∘ lip c d t e 0) r v right]
  exact h

end GroupOptimization.DeltaModularIP.Shared.Carve

/-! # Recover face values from the parity equations on either side -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Carve

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Angular PairRepair Faces

variable {E V F I J : Type} {m n k h : ℕ} {a b : E → V} {H L : Set E}
  {c d : E → F} {p : Fin m → V} {q : Fin m → F} {y : Fin (n+1) → V}
  {e : Fin (n+1) → E} {t : Bits F} {u : ZMod 2}

private theorem constant_rim (inj : Injective y) (s : Bits (Fin (n+1)))
    (vanish : ∀ x : Bits V, rim y x s = 0) : ∃ w, ∀ i, s i = w := by
  refine ⟨s 0,?_⟩
  intro i
  induction i using Fin.induction with
  | zero => rfl
  | succ i ih =>
    let x : Bits V := Pi.single (y i.succ) 1
    have eq := vanish x
    simp only [rim,add_mul,Finset.sum_add_distrib] at eq
    have same (j) : finRotate (n+1) j = i.succ ↔ j = i.castSucc := by
      rw [← (finRotate (n+1)).injective.eq_iff (a := j) (b := i.castSucc)]
      simp
    simp only [x,Pi.single_apply,inj.eq_iff,ite_mul,same] at eq
    simp at eq
    exact (add_right_cancel (eq.trans (CharTwo.add_self_eq_zero _).symm)).trans ih

private theorem inactive [Fintype E] (wit : Witness a b H p c d q) (row : Loop a b H y e)
    (col : Color c d H q e t) (f : Bits F) (blank : flag t u f ∘ q = 0)
    (flat : ∀ i ∈ side c d H t u, Clique.cuts c d f i = 0) :
    ∃ w, ∀ i, f (lip c d t e u i) = w := by
  apply constant_rim row.points (f ∘ lip c d t e u)
  intro x
  have h := part wit row col u f x
  have empty : Surface.word a b (side c d H t u) x ⬝ᵥ Clique.cuts c d f = 0 := by
    rw [sum_word]
    exact Finset.sum_eq_zero fun i hi ↦ by rw [flat i (Set.mem_toFinset.mp hi),mul_zero]
  rw [empty,blank] at h
  simpa [rim] using h

theorem complement {e : Fin (n+1) → E} {t : Bits F} {c d : E → F}
    (u : ZMod 2) (f : Bits F) (i : Fin (n+1)) :
    f (lip c d t e u i) + f (lip c d t e (u+1) i) = f (c (e i)) + f (d (e i)) := by
  by_cases h : t (c (e i)) = u
  · simp [lip,h]
  have eq := (by decide : ∀ x u : ZMod 2, x ≠ u → x = u+1) _ _ h
  rw [lip,lip,ite_eq_right h,ite_eq_left eq, add_comm]

theorem extend :
    open WallGraph in
    ∀ {E V F : Type} [Fintype E] {m n : ℕ} {a b : E → V} {H : Set E}
      {p : Fin m → V} {c d : E → F} {q : Fin m → F} {y : Fin (n+1) → V}
      {e : Fin (n+1) → E} {t : Bits F},
      Witness a b H p c d q → Loop a b H y e → Color c d H q e t →
      ∀ u z s r, test a b (side c d H t u) p y z s r → (u ≠ 0 → s = 0) →
        ∃ (f : Bits F) (w : ZMod 2), (∀ i ∈ side c d H t u, Clique.cuts c d f i = z i) ∧
          f ∘ q = s ∧ ∀ i, f (lip c d t e u i) + w = r i := by
  intro E V F _ m n a b H p c d q y e t wit row col u z s r eq hq
  let K := side c d H t u
  let w : Bits E := fun j ↦ if j ∈ Set.range e then r (invFun e j)
    else if j ∈ K then z j else 0
  have keep (j) (hj : j ∈ K) : w j = z j := by
    simp only [w,ite_eq_right (Set.disjoint_left.mp (away col u) hj),ite_eq_left hj]
  have drop (j) (_ : j ∈ H) (he : j ∉ Set.range e) (hk : j ∉ K) : w j = 0 := by
    simp only [w,ite_eq_right he,ite_eq_right hk]
  have le : w ∘ e = r := by
    funext i
    simp only [w,Function.comp_apply,ite_eq_left (Set.mem_range_self i),leftInverse_invFun row.labels i]
  have h : Faces.cycle a b H p w s := by
    intro x
    rw [cover_word row col u w z keep drop,le,add_assoc,add_comm (rim y _ _)]
    exact eq x
  obtain ⟨f,grad,base⟩ := (wit.law _ _).mp h
  have blank : flag t (u+1) f ∘ q = 0 := by
    funext i
    have hi : t (q i) = 0 := congrFun col.base i
    by_cases hu : u = 0
    · simp [flag,hi,hu]
    have hz : f (q i) = 0 := congrFun (base.trans (hq hu)) i
    simp [flag,hz]
  have flat (i) (hi : i ∈ side c d H t (u+1)) : Clique.cuts c d f i = 0 := by
    have diff : i ∉ K := fun h ↦ (by decide : ∀ u : ZMod 2, u+1 ≠ u) u (hi.2.1.symm.trans h.2.1)
    exact (grad i hi.1).trans (drop i hi.1 (Set.disjoint_left.mp (away col _) hi) diff)
  obtain ⟨v,hv⟩ := inactive wit row col f blank flat
  refine ⟨f,v,fun i hi ↦ (grad i hi.1).trans (keep i hi),base,?_⟩
  intro i
  rw [← hv i,complement,grad _ (row.sub (Set.mem_range_self i))]
  exact congrFun le i

end GroupOptimization.DeltaModularIP.Shared.Carve

end

/-! # A weak disk witness forbids alternating disjoint connected sets -/

namespace GroupOptimization.DeltaModularIP.Shared.Carve

open Relations WallGraph Angular Faces
open scoped Classical

variable {E V F : Type} {m : ℕ} {a b : E → V} {H : Set E}
  {c d : E → F} {p : Fin m → V} {q : Fin m → F} {S T : Set V}

private theorem interval (p : Fin m → V) (x : Bits V) (i k : Fin m) (le : i ≤ k) :
    rim p x (fun r ↦ if i ≤ r ∧ r < k then 1 else 0) = x (p i) + x (p k) := by
  cases m with
  | zero => exact Fin.elim0 i
  | succ n =>
    induction k using Fin.induction with
    | zero =>
      rw [le_antisymm le (Fin.zero_le _)]
      simp [Faces.rim,CharTwo.add_self_eq_zero]
    | succ k ih =>
      by_cases eq : i = k.succ
      · subst i
        have off (r) : ¬ (k.succ ≤ r ∧ r < k.succ) := fun h ↦ h.2.not_ge h.1
        simp [Faces.rim,off,CharTwo.add_self_eq_zero]
      have one : k.succ.val = k.castSucc.val + 1 := rfl
      have lt : i ≤ k.castSucc := by omega
      have step : (fun r ↦ if i ≤ r ∧ r < k.succ then 1 else 0 : Bits (Fin (n+1))) =
          (fun r ↦ if i ≤ r ∧ r < k.castSucc then 1 else 0 : Bits (Fin (n+1))) +
            Pi.single k.castSucc 1 := by
        funext r
        rw [Pi.add_apply]
        by_cases h : r = k.castSucc
        · subst r
          simp [lt]
        simp only [Pi.single_eq_of_ne h,add_zero,show r < k.succ ↔ r < k.castSucc by omega]
      let g : Bits (Fin (n+1)) := fun r ↦ x (p r) + x (p (finRotate _ r))
      rw [step]
      change g ⬝ᵥ (_ + _) = _
      rw [dotProduct_add,dotProduct_single,mul_one]
      have prev : g ⬝ᵥ (fun r ↦ if i ≤ r ∧ r < k.castSucc then 1 else 0) =
          x (p i) + x (p k.castSucc) := ih lt
      rw [prev]
      simp only [g,show finRotate _ k.castSucc = k.succ by simp,add_assoc]
      rw [← add_assoc (x (p k.castSucc)),CharTwo.add_self_eq_zero,zero_add]

private theorem path [Fintype E] (tied : Tied a b H S) (u v : V) (hu : u ∈ S) (hv : v ∈ S) :
    ∃ z, (∀ x : Bits V, Surface.word a b H x ⬝ᵥ z = x u + x v) ∧ Inside a b z S := by
  let l : H → V := fun e ↦ a e
  let r : H → V := fun e ↦ b e
  have whole : Tied l r Set.univ S := by
    intro w flat
    apply tied w
    rintro i hi j hj ⟨e,he,join⟩
    exact flat i hi j hj ⟨⟨e,he⟩,trivial,join⟩
  obtain ⟨y,charge,inside⟩ := send l r S whole u hu v hv
  let z : Bits E := fun e ↦ if h : e ∈ H then y ⟨e,h⟩ else 0
  refine ⟨z,?_,?_⟩
  · intro x
    rw [← charge x]
    symm
    change Clique.cuts l r x ⬝ᵥ y = H.indicator (Clique.cuts a b x) ⬝ᵥ z
    refine Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _ ?_ ?_
    · intro e out
      rw [Set.indicator_of_notMem (show e ∉ H from fun h ↦ out ⟨⟨e,h⟩,rfl⟩),zero_mul]
    intro e
    rw [Set.indicator_of_mem e.property]
    simp only [z,dite_eq_left e.property]
    rfl
  intro e hit
  by_cases h : e ∈ H
  · exact inside ⟨e,h⟩ (by simpa only [z,dite_eq_left h] using hit)
  simp [z,h] at hit

private theorem same (around : adjacent a b H p c d q) (tied : Tied a b H T)
    (f : Bits F) (flat : ∀ v ∈ T, ∀ e ∈ H, incident a b v e → f (c e) = f (d e))
    (j l : Fin m) (hj : p j ∈ T) (hl : p l ∈ T) : f (q j) = f (q l) := by
  choose! w edges gaps using fun v hv ↦ around v f (flat v hv)
  have line : ∀ u ∈ T, ∀ v ∈ T, Adj a b H u v → w u = w v := by
    rintro u hu v hv ⟨e,he,⟨a1,b1⟩|⟨a1,b1⟩⟩
    · exact (edges u hu e he (.inl a1)).1.symm.trans (edges v hv e he (.inr b1)).1
    exact (edges u hu e he (.inr b1)).1.symm.trans (edges v hv e he (.inl a1)).1
  exact (gaps _ hj j (.inl rfl)).trans ((tied w line _ hj _ hl).trans (gaps _ hl l (.inl rfl)).symm)

theorem avoid :
    open Finset Matrix Module Binary Function Cap Saturation in
    open PairRepair in
    ∀ {E V F : Type} [Fintype E] {m : ℕ} {a b : E → V} {H : Set E}
      {p : Fin m → V} {c d : E → F} {q : Fin m → F}, Weak a b H p c d q →
      Torso.Uncrossed a b H Set.univ p := by
  intro E V F _ m a b H p c d q witness S _ T _ hs ht dis i j k l ij jk kl hi hj hk hl
  obtain ⟨z,charge,inside⟩ := path hs _ _ hi hk
  let s : Bits (Fin m) := fun r ↦ if i ≤ r ∧ r < k then 1 else 0
  have bal : Faces.cycle a b H p z s := by
    intro x
    rw [charge,interval p x i k (ij.trans jk).le,CharTwo.add_self_eq_zero]
  obtain ⟨f,edges,gaps⟩ := witness.law z s bal
  have flat : ∀ v ∈ T, ∀ e ∈ H, incident a b v e → f (c e) = f (d e) := by
    intro v hv e he touch
    have zero : z e = 0 := by
      by_contra hit
      apply Set.disjoint_left.mp dis _ hv
      rcases touch with rfl|rfl
      · exact (inside e hit).1
      exact (inside e hit).2
    exact add_right_cancel (((edges e he).trans zero).trans (CharTwo.add_self_eq_zero _).symm)
  have eq : s j = s l := by
    rw [← gaps]
    exact same witness.around ht f flat j l hj hl
  simp [s,ij.le,jk,not_lt.mpr kl.le] at eq

end GroupOptimization.DeltaModularIP.Shared.Carve

/-! # The two disks and the intervening annulus -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Carve

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph Angular PairRepair Faces

variable {E V F I J : Type} {m n k h : ℕ} {a b : E → V} {H L : Set E}
  {c d : E → F} {p : Fin m → V} {q : Fin m → F} {y : Fin (n+1) → V}
  {e : Fin (n+1) → E} {t : Bits F} {u : ZMod 2}

theorem localFaces :
    ∀ {E V F : Type} [Fintype E] {m n : ℕ} {a b : E → V} {H : Set E}
      {p : Fin m → V} {c d : E → F} {q : Fin m → F} {y : Fin (n+1) → V}
      {e : Fin (n+1) → E} {t : Bits F},
      Witness a b H p c d q → Loop a b H y e → Color c d H q e t →
      Disjoint (Set.range p) (Set.range y) →
      (∀ u, adjacent a b (side c d H t u) y c d (lip c d t e u)) ∧
        Surface.star a b (side c d H t 0) c d p q := local_of_part part

theorem cut :
    ∀ {E V F : Type} [Fintype E] {m n : ℕ} {a b : E → V} {H : Set E}
      {p : Fin (m+1) → V} {c d : E → F} {q : Fin (m+1) → F} {y : Fin (n+1) → V}
      {e : Fin (n+1) → E} {t : Bits F},
      Witness a b H p c d q → Loop a b H y e → Color c d H q e t →
      Disjoint (Set.range p) (Set.range y) →
      Witness a b (side c d H t 1) y c d (lip c d t e 1) ∧
      Weak a b (side c d H t 0) y c d (lip c d t e 0) ∧
      Surface.MapData a b (side c d H t 0) p y c d q (lip c d t e 0) := cut_of_laws part extend localFaces

end GroupOptimization.DeltaModularIP.Shared.Carve

end

/-! # Restoring the rim edges with a separate new face for each gap -/

namespace GroupOptimization.DeltaModularIP.Shared.Carve

open Relations Faces Angular Function
open scoped Classical

private theorem removeRim {E V : Type} [Fintype E] {n : ℕ} {a b : E → V} {K H : Set E}
    {y : Fin (n+1) → V} {e : Fin (n+1) → E} (loop : Loop a b H y e)
    (dis : Disjoint K (Set.range e)) {z : Bits E} {s : Bits (Fin (n+1))}
    (bal : Faces.cycle a b (K ∪ Set.range e) y z s) :
    Faces.cycle a b K y z (z ∘ e + s) := by
  intro x
  have sum : Surface.word a b (K ∪ Set.range e) x =
      Surface.word a b K x + Surface.word a b (Set.range e) x := by
    funext i
    change (K ∪ Set.range e).indicator (Clique.cuts a b x) i =
      K.indicator (Clique.cuts a b x) i + (Set.range e).indicator (Clique.cuts a b x) i
    by_cases hi : i ∈ K
    · simp [hi,Set.disjoint_left.mp dis hi]
    simp [Set.indicator,hi]
  have eq := bal x
  rw [sum,add_dotProduct,labelSum loop,add_assoc] at eq
  simpa only [rim,Pi.add_apply,mul_add,Finset.sum_add_distrib] using eq

theorem addRim :
    open Finset Matrix Module Binary Cap Saturation in
    open WallGraph PairRepair in
    ∀ {E V F : Type} [Fintype E] {n : ℕ} {a b : E → V} {K H : Set E}
      {c d : E → F} {q : Fin (n+1) → F} {y : Fin (n+1) → V} {e : Fin (n+1) → E},
      Loop a b H y e → Weak a b K y c d q → Disjoint K (Set.range e) →
      ∃ l r : E → F ⊕ Fin (n+1), Weak a b (K ∪ Set.range e) y l r Sum.inr := by
  intro E V F _ n a b K H c d q y e loop weak dis
  let l : E → F ⊕ Fin (n+1) := fun j ↦
    if j ∈ K then .inl (c j) else .inl (q (invFun e j))
  let r : E → F ⊕ Fin (n+1) := fun j ↦
    if j ∈ K then .inl (d j) else .inr (invFun e j)
  have fresh (i) : l (e i) = .inl (q i) ∧ r (e i) = .inr i := by
    have off := Set.disjoint_right.mp dis (Set.mem_range_self i)
    simp [l,r,off,leftInverse_invFun loop.labels i]
  refine ⟨l,r,?_,?_⟩
  · intro z s bal
    obtain ⟨f,edges,slots⟩ := weak.law _ _ (removeRim loop dis bal)
    refine ⟨Sum.elim f s,?_,rfl⟩
    rintro j (hj | ⟨i,rfl⟩)
    · simpa [l,r,hj] using edges j hj
    rw [(fresh i).1,(fresh i).2]
    change f (q i) + s i = z (e i)
    have h : f (q i) = z (e i) + s i := congrFun slots i
    rw [h,add_assoc,CharTwo.add_self_eq_zero,add_zero]
  intro v f flat
  have old (j) (hj : j ∈ K) (hit : incident a b v j) : f (.inl (c j)) = f (.inl (d j)) := by
    simpa only [l,r,ite_eq_left hj] using flat j (Or.inl hj) hit
  obtain ⟨w,edges,slots⟩ := weak.around v (f ∘ Sum.inl) old
  have touch (i) : incident a b v (e i) ↔ y i = v ∨ y (finRotate _ i) = v := by
    rcases loop.join i with ⟨u,h⟩ | ⟨u,h⟩ <;> simp only [incident,u,h,or_comm]
  have both (i) (hit : incident a b v (e i)) : f (l (e i)) = w ∧ f (r (e i)) = w := by
    have eq : f (l (e i)) = w := by
      rw [(fresh i).1]
      exact slots i ((touch i).mp hit)
    exact ⟨eq,(flat _ (Or.inr (Set.mem_range_self i)) hit).symm.trans eq⟩
  refine ⟨w,?_,?_⟩
  · rintro j (hj | ⟨i,rfl⟩) hit
    · simpa only [l,r,ite_eq_left hj,comp_apply] using edges j hj hit
    exact both i hit
  intro i hit
  rw [← (fresh i).2]
  exact (both i ((touch i).mpr hit)).2

theorem order :
    open Finset Matrix Module Binary Cap Saturation in
    open WallGraph PairRepair in
    ∀ {E V F : Type} [Fintype E] {m n : ℕ} {a b : E → V} {H : Set E}
      {p : Fin (m+1) → V} {c d : E → F} {q : Fin (m+1) → F} {y : Fin (n+1) → V}
      {e : Fin (n+1) → E} {t : Bits F},
      Witness a b H p c d q → Loop a b H y e → Color c d H q e t →
      Disjoint (Set.range p) (Set.range y) →
      ∀ u, DiskOrder a b (side c d H t u ∪ Set.range e) y := by
  intro E V F _ m n a b H p c d q y e t wit loop col dis u
  obtain ⟨one,zero,_⟩ := cut wit loop col dis
  have weak : Weak a b (side c d H t u) y c d (lip c d t e u) := by
    rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) u with rfl | rfl
    · exact zero
    exact ⟨fun z s ↦ (one.law z s).mp,one.around⟩
  obtain ⟨l,r,full⟩ := addRim loop weak (away col u)
  constructor
  · intro i
    rw [rotate]
    exact ⟨e i,Or.inr (Set.mem_range_self i),loop.join i⟩
  intro A B
  exact avoid full A (Set.subset_univ _) B (Set.subset_univ _)

end GroupOptimization.DeltaModularIP.Shared.Carve

/-! # Incidence and connectivity along a carved rim -/

namespace GroupOptimization.DeltaModularIP.Shared.Carve

open WallGraph Angular

theorem attach :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations PairRepair Faces in
    ∀ {E V F : Type} {m n : ℕ} {a b : E → V} {H : Set E}
      {c d : E → F} {q : Fin m → F} {y : Fin (n+1) → V} {e : Fin (n+1) → E}
      {t : Bits F} {u : ZMod 2} {A : Set V}, Loop a b H y e → Color c d H q e t →
      Region a b H y c d t u A →
      fringe a b H A ⊆ side c d H t u ∧ side c d H t u ⊆ complete a b H (closed y A) ∧
      (∀ S, Tied a b H S → Disjoint S (Set.range y) → (S ∩ A).Nonempty → S ⊆ A) ∧
      Tied a b H (Set.range y) := by
  intro E V F m n a b H c d q y e t u A loop _ reg
  have edge {v : V} (hv : v ∈ A) {i : E} (hi : i ∈ H) (hit : incident a b v i) :
      i ∈ side c d H t u := by
    obtain ⟨incl,eq⟩ := reg.inc v (Set.disjoint_left.mp reg.dis hv) i hi hit
    exact ⟨hi,incl.mp hv,eq.symm.trans (incl.mp hv)⟩
  have ends {i : E} (hi : i ∈ side c d H t u) (v : V) (hit : incident a b v i) :
      v ∈ closed y A := by
    by_cases onRim : v ∈ Set.range y
    · exact Or.inr onRim
    exact Or.inl ((reg.inc v onRim i hi.1 hit).1.mpr hi.2.1)
  refine ⟨?_,?_,?_,?_⟩
  · rintro i ⟨hi,h|h⟩
    · exact edge h hi (Or.inl rfl)
    exact edge h hi (Or.inr rfl)
  · intro i hi
    exact ⟨hi.1,ends hi _ (Or.inl rfl),ends hi _ (Or.inr rfl)⟩
  · rintro S tied dis ⟨v,hv,inside⟩
    apply tied.closed A hv inside
    rintro x _ hx z hz ⟨i,hi,⟨l,r⟩|⟨l,r⟩⟩
    · exact (ends (edge hx hi (.inl l)) z (.inr r)).resolve_right (Set.disjoint_left.mp dis hz)
    exact (ends (edge hx hi (.inr r)) z (.inl l)).resolve_right (Set.disjoint_left.mp dis hz)
  intro w flat
  have along (i : Fin (n+1)) : w (y 0) = w (y i) := by
    induction i using Fin.induction with
    | zero => rfl
    | succ j ih =>
      apply ih.trans
      apply flat _ (Set.mem_range_self _) _ (Set.mem_range_self _)
      refine ⟨e j.castSucc,loop.sub (Set.mem_range_self _),?_⟩
      simpa only [show finRotate _ j.castSucc = j.succ by simp] using loop.join j.castSucc
  rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
  exact (along i).symm.trans (along j)

end GroupOptimization.DeltaModularIP.Shared.Carve

/-! # The vertex color away from a separating loop -/

namespace GroupOptimization.DeltaModularIP.Shared.Carve

open Angular

theorem cover :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations WallGraph PairRepair Faces in
    ∀ {E V F : Type} {m n : ℕ} {a b : E → V} {H : Set E}
      {p : Fin m → V} {c d : E → F} {q : Fin m → F} {y : Fin (n+1) → V}
      {e : Fin (n+1) → E} {t : Bits F},
      adjacent a b H p c d q → Loop a b H y e → Color c d H q e t →
      ∃ f : V → ZMod 2, (∀ v ∈ Set.range p, v ∉ Set.range y → f v = 0) ∧
        (∀ v ∉ Set.range y, ∀ i ∈ H, incident a b v i → t (c i) = f v ∧ t (d i) = f v) ∧
        ∀ S, Tied a b H S → Disjoint S (Set.range y) →
          ∀ v ∈ S, ∀ w ∈ S, f v = f w := by
  intro E V F m n a b H p c d q y e t around loop color
  have same (v) (off : v ∉ Set.range y) (i) (hi : i ∈ H) (touch : incident a b v i) :
      t (c i) = t (d i) := by
    by_contra ne
    obtain ⟨j,rfl⟩ := (color.cross i hi).mp ne
    apply off
    rcases loop.join j with ⟨l,r⟩ | ⟨l,r⟩ <;>
      exact touch.elim (fun h ↦ ⟨_,l.symm.trans h⟩) (fun h ↦ ⟨_,r.symm.trans h⟩)
  choose! f edges rim using fun v hv ↦ around v t (same v hv)
  refine ⟨f,?_,edges,?_⟩
  · rintro _ ⟨i,rfl⟩ off
    exact (rim _ off i (Or.inl rfl)).symm.trans (congrFun color.base i)
  intro S tied dis
  apply tied f
  rintro v hv w hw ⟨i,hi,join⟩
  have touch : incident a b v i ∧ incident a b w i := by
    rcases join with ⟨l,r⟩ | ⟨l,r⟩
    · exact ⟨Or.inl l,Or.inr r⟩
    exact ⟨Or.inr r,Or.inl l⟩
  exact (edges v (Set.disjoint_left.mp dis hv) i hi touch.1).1.symm.trans
    (edges w (Set.disjoint_left.mp dis hw) i hi touch.2).1

end GroupOptimization.DeltaModularIP.Shared.Carve

/-! # Choosing interiors and separating nested loops -/

namespace GroupOptimization.DeltaModularIP.Shared.Carve

open Relations WallGraph Angular

theorem choose :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open PairRepair Faces in
    ∀ {E V F : Type} [Fintype E] {m n : ℕ} {a b : E → V} {H : Set E}
      {p : Fin m → V} {c d : E → F} {q : Fin m → F} {y : Fin (n+1) → V}
      {e : Fin (n+1) → E} {Z : Set V}, Witness a b H p c d q → vertices a b H ⊆ Z →
      Loop a b H y e → Disjoint (Set.range p) (Set.range y) →
      ∃ t A, Page a b H p c d q y e t A ∧ A ⊆ Z := by
  intro E V F _ m n a b H p c d q y e Z wit inside loop sep
  obtain ⟨t,col⟩ := paint wit loop
  obtain ⟨f,zero,edge,_⟩ := cover wit.around loop col
  let A := {v ∈ Z | v ∉ Set.range y ∧ f v = 1}
  refine ⟨t,A,⟨loop,sep,col,⟨?_,?_⟩,?_⟩,fun _ h ↦ h.1⟩
  · exact Set.disjoint_left.mpr fun _ h ↦ h.2.1
  · intro v hv i hi hit
    have vz : v ∈ Z := by
      apply inside
      rcases hit with rfl|rfl
      · exact .inl ⟨i,hi,rfl⟩
      exact .inr ⟨i,hi,rfl⟩
    obtain ⟨l,r⟩ := edge v hv i hi hit
    exact ⟨⟨fun h ↦ l.trans h.2.2,fun h ↦ ⟨vz,hv,l.symm.trans h⟩⟩,l.trans r.symm⟩
  exact Set.disjoint_left.mpr fun v hp ha ↦ zero_ne_one
    ((zero v hp ha.2.1).symm.trans ha.2.2)

theorem nested :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open PairRepair Faces in
    ∀ {E V F : Type} {m n k : ℕ} {a b : E → V} {H : Set E}
      {p : Fin m → V} {c d : E → F} {q : Fin m → F} {y : Fin (n+1) → V}
      {e : Fin (n+1) → E} {t : Bits F} {A B : Set V} {v : Fin (k+1) → V}
      {g : Fin (k+1) → E} {s : Bits F}, Page a b H p c d q y e t A →
      Page a b H p c d q v g s B → Tied a b H (closed v B) →
      Set.range v ⊆ A → Disjoint (Set.range y) B →
      closed v B ⊆ A ∧ Surface.Seam c d (side c d H s 0) q (lip c d s g 0) (Set.range e) := by
  intro E V F m n k a b H p c d q y e t A B v g s outer inner tied sub off
  obtain ⟨fr,_,retain,_⟩ := attach outer.row outer.col outer.reg
  have dis : Disjoint (closed v B) (Set.range y) :=
    Set.disjoint_union_left.mpr ⟨off.symm,outer.reg.dis.mono_left sub⟩
  have inc := retain _ tied dis ⟨v 0,.inr (Set.mem_range_self _),sub (Set.mem_range_self _)⟩
  refine ⟨inc,fun i ↦ t i + 1,?_,?_,?_⟩
  · funext i
    change t (q i) + 1 = 1
    rw [show t (q i) = 0 from congrFun outer.col.base i,zero_add]
  · funext i
    have hit : g i ∈ fringe a b H A := by
      refine ⟨inner.row.sub (Set.mem_range_self i),?_⟩
      rcases inner.row.join i with ⟨eq,_⟩|⟨_,eq⟩
      · exact .inl (eq.symm ▸ sub (Set.mem_range_self i))
      exact .inr (eq.symm ▸ sub (Set.mem_range_self i))
    obtain ⟨_,l,r⟩ := fr hit
    change t (lip c d s g 0 i) + 1 = 0
    unfold lip
    split
    · rw [l,CharTwo.add_self_eq_zero]
    rw [r,CharTwo.add_self_eq_zero]
  intro i hi miss
  have same : t (c i) = t (d i) := by
    by_contra ne
    exact miss ((outer.col.cross i hi.1).mp ne)
  exact congrArg (fun z ↦ z+1) same

end GroupOptimization.DeltaModularIP.Shared.Carve

/-! # A page is connected to its own rim -/

namespace GroupOptimization.DeltaModularIP.Shared.Carve

open Relations WallGraph
open scoped Classical

theorem connected :
    open Finset Matrix Module Binary Function Cap Saturation in
    open Angular PairRepair Faces in
    ∀ {E V F : Type} {m n : ℕ} {a b : E → V} {H : Set E}
      {p : Fin m → V} {c d : E → F} {q : Fin m → F} {y : Fin (n+1) → V}
      {e : Fin (n+1) → E} {t : Bits F} {A Z : Set V}, Page a b H p c d q y e t A →
      A ⊆ Z → Rural.Feeds a b H Z (Set.range p) → Tied a b H (closed y A) := by
  intro E V F m n a b H p c d q y e t A Z page sub feeds w flat
  obtain ⟨atEdge,ends,_,rim⟩ := attach page.row page.col page.reg
  have onRim (x) (hx : x ∈ Set.range y) : w x = w (y 0) :=
    rim w (fun i hi j hj ↦ flat i (Or.inr hi) j (Or.inr hj)) _ hx _ (Set.mem_range_self _)
  let f : Bits V := fun x ↦ if x ∈ A then w x else w (y 0)
  have agrees (x) (hx : x ∈ closed y A) : f x = w x := by
    by_cases hi : x ∈ A
    · exact ite_eq_left hi
    exact (ite_eq_right hi).trans (onRim x (hx.resolve_left hi)).symm
  have edge (i : E) (hi : i ∈ H) : f (a i) = f (b i) := by
    by_cases touch : a i ∈ A ∨ b i ∈ A
    · have h := ends (atEdge (show i ∈ fringe a b H A from ⟨hi,touch⟩))
      rw [agrees _ h.2.1,agrees _ h.2.2]
      exact flat _ h.2.1 _ h.2.2 ⟨i,hi,Or.inl ⟨rfl,rfl⟩⟩
    rw [not_or] at touch
    exact (ite_eq_right touch.1).trans (ite_eq_right touch.2).symm
  have same (x) (hx : x ∈ closed y A) : w x = w (y 0) := by
    rw [← agrees _ hx]
    by_cases hi : x ∈ A
    · obtain ⟨S,_,tied,start,z,last,base⟩ := feeds x (sub hi)
      refine (tied f ?_ _ start _ last).trans (ite_eq_right (Set.disjoint_left.mp page.base base))
      rintro _ _ _ _ ⟨i,he,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
      · exact edge i he
      exact (edge i he).symm
    exact ite_eq_right hi
  exact fun x hx z hz ↦ (same x hx).trans (same z hz).symm

end GroupOptimization.DeltaModularIP.Shared.Carve

/-! # Absorbing the exterior of a region into the private readings -/

namespace GroupOptimization.DeltaModularIP.Shared.Carve

open Relations Scenery Binary
open scoped Classical

theorem hide :
    open Finset Matrix Module Function Cap Saturation in
    open WallGraph Angular PairRepair Faces in
    ∀ {I V : Type} (G : Scenery.Scene I V) (A B : Set V), Disjoint A G.rim →
      Disjoint A B → B.Nonempty →
      fringe G.a G.b G.graph A ⊆ complete G.a G.b G.graph (A ∪ B) →
      ∃ K : Scenery.Scene I V, Scenery.total K = Scenery.total G ∧ K.rim = B ∧
        K.a = G.a ∧ K.b = G.b ∧ K.graph = fringe G.a G.b G.graph A := by
  rintro I V G A B dis _ ⟨o,ho⟩ ends
  let H := fringe G.a G.b G.graph A
  let r : V → V := fun v ↦ if v ∈ A ∪ B then v else o
  let extend : Bits V →ₗ[ZMod 2] Bits V :=
    ⟨⟨fun x ↦ x ∘ r,fun _ _ ↦ rfl⟩,fun _ _ ↦ rfl⟩
  let read := (Surface.word G.a G.b G.graph + G.extra).comp extend
  have val (x : Bits V) : read x = wave G G.graph (x ∘ r) 0 := by
    funext e
    change G.graph.indicator (Clique.cuts G.a G.b (x ∘ r)) e + G.extra (x ∘ r) e = _
    by_cases h : e ∈ G.graph
    · rw [Set.indicator_of_mem h,G.quiet _ e h,add_zero,wave,ite_eq_left h]
      rfl
    simp [wave,h]
  have member (x : Bits V) : read x ∈ total G :=
    (totalSpec G _).mpr ⟨x ∘ r,0,G.hidden.zero_mem,(val x).symm⟩
  have retained (x : Bits V) (e) (he : e ∈ H) :
      read x e = x (G.a e) + x (G.b e) := by
    obtain ⟨hg,ha,hb⟩ := ends he
    rw [val,wave,ite_eq_left hg]
    simp only [Function.comp_apply,r,ite_eq_left ha,ite_eq_left hb]
  let extra := (Device.keep Hᶜ).comp read
  have outside (x : Bits V) (c : ZMod 2) (hx : ∀ v ∈ B, x v = c) : extra x = 0 := by
    have const (v) (hv : v ∉ A) : (x ∘ r) v = c := by
      by_cases vb : v ∈ B
      · simp [r,vb,hx v vb]
      simp [r,hv,vb,hx o ho]
    have quiet := G.outside (x ∘ r) c (fun v hv ↦ const v (Set.disjoint_right.mp dis hv))
    funext e
    change Hᶜ.indicator (read x) e = 0
    by_cases he : e ∈ H
    · exact Set.indicator_of_notMem (show e ∉ Hᶜ from fun h ↦ h he) _
    rw [Set.indicator_of_mem (show e ∈ Hᶜ from he),val,wave]
    by_cases hg : e ∈ G.graph
    · rw [ite_eq_left hg,const _ (fun h ↦ he ⟨hg,Or.inl h⟩),
        const _ (fun h ↦ he ⟨hg,Or.inr h⟩),CharTwo.add_self_eq_zero]
    simp [hg,quiet]
  let privateSpace := total G ⊓ LinearMap.ker (restrictCoords (ZMod 2) H)
  have vanish (z) (hz : z ∈ privateSpace) (e) (he : e ∈ H) : z e = 0 :=
    congrFun (LinearMap.mem_ker.mp hz.2) ⟨e,he⟩
  let K : Scene I V := {
    a := G.a
    b := G.b
    graph := H
    rim := B
    extra := extra
    hidden := privateSpace
    quiet := fun x e he ↦ Set.indicator_of_notMem (show e ∉ Hᶜ from fun h ↦ h he) (read x)
    privateZero := vanish
    outside := outside }
  have decomp (x z) (hz : z ∈ privateSpace) : wave K K.graph x z = read x + z := by
    funext e
    change (if e ∈ H then x (G.a e) + x (G.b e) else Hᶜ.indicator (read x) e + z e) =
      read x e + z e
    by_cases he : e ∈ H
    · rw [ite_eq_left he,retained x e he,vanish z hz e he,add_zero]
    rw [ite_eq_right he,Set.indicator_of_mem (show e ∈ Hᶜ from he)]
  refine ⟨K,?_,rfl,rfl,rfl,rfl⟩
  ext u
  rw [totalSpec]
  constructor
  · rintro ⟨x,z,hz,rfl⟩
    rw [decomp x z hz]
    exact (total G).add_mem (member x) (show z ∈ privateSpace from hz).1
  intro hu
  obtain ⟨x,z,_,eq⟩ := (totalSpec G u).mp hu
  have diff : u - read x ∈ privateSpace := by
    refine ⟨(total G).sub_mem hu (member x),LinearMap.mem_ker.mpr ?_⟩
    funext e
    change u e.val - read x e.val = 0
    rw [← eq,wave,ite_eq_left e.property.1,retained x _ e.property,sub_self]
  exact ⟨x,_,diff,(decomp x _ diff).trans (add_sub_cancel ..)⟩

end GroupOptimization.DeltaModularIP.Shared.Carve

/-! # Replacing physical labels by loops and parallel copies -/

namespace GroupOptimization.DeltaModularIP.Shared.Carve

open Relations WallGraph Faces Function
open scoped Classical

variable {E V I F : Type} [Fintype E] [Fintype I] {m : ℕ}

private theorem reindex (a b : I → V) (H : Set E) (p : Fin m → V)
    (i : E → I) (inj : Injective i) (c d : I → F) (q : Fin m → F) :
    Witness a b (i '' H) p c d q ↔
    Witness (a ∘ i) (b ∘ i) H p (c ∘ i) (d ∘ i) q := by
  have dot (x : Bits V) (z : Bits I) :
      Surface.word (a ∘ i) (b ∘ i) H x ⬝ᵥ (z ∘ i) =
        Surface.word a b (i '' H) x ⬝ᵥ z := by
    change H.indicator (Clique.cuts (a ∘ i) (b ∘ i) x) ⬝ᵥ (z ∘ i) =
      (i '' H).indicator (Clique.cuts a b x) ⬝ᵥ z
    refine Fintype.sum_of_injective i inj _ _ ?_ ?_
    · intro j out
      rw [Set.indicator_of_notMem (show j ∉ i '' H from fun h ↦ out (Set.image_subset_range _ _ h)),
        zero_mul]
    intro j
    by_cases h : j ∈ H
    · rw [Set.indicator_of_mem h,Set.indicator_of_mem (Set.mem_image_of_mem i h)]
      rfl
    have absent : i j ∉ i '' H := by
      rintro ⟨k,hk,eq⟩
      exact h (inj eq ▸ hk)
    rw [Set.indicator_of_notMem h,Set.indicator_of_notMem absent]
    rfl
  have law (z : Bits I) (s : Bits (Fin m)) :
      (Faces.cycle a b (i '' H) p z s ↔ sides c d (i '' H) q z s) ↔
      (Faces.cycle (a ∘ i) (b ∘ i) H p (z ∘ i) s ↔ sides (c ∘ i) (d ∘ i) H q (z ∘ i) s) := by
    simp only [Faces.cycle,dot,sides,Set.forall_mem_image,comp_apply]
  have around : adjacent a b (i '' H) p c d q ↔
      adjacent (a ∘ i) (b ∘ i) H p (c ∘ i) (d ∘ i) q := by
    simp only [adjacent,Set.forall_mem_image,Angular.incident,comp_apply]
  constructor
  · intro h
    refine ⟨fun z s ↦ ?_,around.mp h.around⟩
    have eq : Function.extend i z 0 ∘ i = z := funext (inj.extend_apply z 0)
    simpa only [eq] using (law (Function.extend i z 0) s).mp (h.law _ _)
  intro h
  exact ⟨fun z s ↦ (law z s).mpr (h.law _ _),around.mpr h.around⟩

private theorem disk_image (a b : I → V) (H : Set E) (p : Fin m → V)
    (i : E → I) (inj : Injective i) :
    Disk a b (i '' H) p ↔ Disk (a ∘ i) (b ∘ i) H p := by
  constructor
  · rintro ⟨F,fin,live,c,d,q,h⟩
    exact ⟨F,fin,live,_,_,q,(reindex a b H p i inj c d q).mp h⟩
  rintro ⟨F,fin,live,c,d,q,h⟩
  let k : I → F := fun _ ↦ Classical.choice live
  refine ⟨F,fin,live,Function.extend i c k,Function.extend i d k,q,(reindex a b H p i inj _ _ q).mpr ?_⟩
  rw [show Function.extend i c k ∘ i = c from funext (inj.extend_apply c k),
    show Function.extend i d k ∘ i = d from funext (inj.extend_apply d k)]
  exact h

theorem relabel_of_forget : (
    open Finset Matrix Module Binary Cap Saturation in
    open Angular PairRepair in
    ∀ {E V : Type} [Fintype E] {m : ℕ} {a b : E → V} {H L : Set E}
      {p : Fin m → V}, Faces.Disk a b H p → L ⊆ H → Faces.Disk a b L p) → (
    open Finset Matrix Module Binary Cap Saturation in
    open Angular PairRepair in
    ∀ {E V I : Type} [Fintype E] [Fintype I] {m : ℕ} {a b : E → V} {H : Set E}
      {p : Fin m → V} {l r : I → V} {L : Set I}, Faces.Disk a b H p →
      (∀ i ∈ L, l i = r i ∨ Adj a b H (l i) (r i)) → Faces.Disk l r L p) := by
  intro forget E V I _ _ m a b H p l r L disk valid
  let x := Sum.elim a l
  let y := Sum.elim b r
  let K : Set (E ⊕ I) := Sum.inl '' H
  have old : Disk x y K p := (disk_image x y H p Sum.inl Sum.inl_injective).mpr disk
  have enlarged : Disk x y (K ∪ Sum.inr '' L) p := by
    induction L, L.toFinite using Set.Finite.induction_on with
    | empty => simpa using old
    | @insert j L fresh _ ih =>
      have prev := ih (fun i hi ↦ valid i (Set.mem_insert_of_mem j hi))
      rw [Set.image_insert_eq,Set.union_insert]
      refine extra x y p _ _ ?_ ?_ prev
      · simp [K,fresh]
      rcases valid j (Set.mem_insert _ _) with eq | ⟨e,he,edge⟩
      · exact Or.inl eq
      exact Or.inr ⟨Sum.inl e,Or.inl (Set.mem_image_of_mem Sum.inl he),edge⟩
  exact (disk_image x y L p Sum.inr Sum.inr_injective).mp (forget enlarged Set.subset_union_right)

end GroupOptimization.DeltaModularIP.Shared.Carve

/-! # Transfer the strict interior of a disk to a different multigraph -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Carve

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph Angular PairRepair Faces

variable {E V F I J : Type} {m n k h : ℕ} {a b : E → V} {H L : Set E}
  {c d : E → F} {p : Fin m → V} {q : Fin m → F} {y : Fin (n+1) → V}
  {e : Fin (n+1) → E} {t : Bits F} {u : ZMod 2}

theorem restrict_of (change : (
    ∀ {E V I : Type} [Fintype E] [Fintype I] {m : ℕ} {a b : E → V} {H : Set E}
      {p : Fin m → V} {l r : I → V} {L : Set I}, Faces.Disk a b H p →
      (∀ i ∈ L, l i = r i ∨ Adj a b H (l i) (r i)) → Faces.Disk l r L p)) (project : (
    ∀ {I V : Type} (G : Scenery.Scene I V) (A B : Set V), Disjoint A G.rim →
      Disjoint A B → B.Nonempty →
      fringe G.a G.b G.graph A ⊆ complete G.a G.b G.graph (A ∪ B) →
      ∃ K : Scenery.Scene I V, Scenery.total K = Scenery.total G ∧ K.rim = B ∧
        K.a = G.a ∧ K.b = G.b ∧ K.graph = fringe G.a G.b G.graph A)) :
    ∀ {E V F I : Type} [Fintype E] [Fintype I] [Fintype F] [Nonempty F] {m n : ℕ}
      {a b : E → V} {H : Set E} {p : Fin (m+1) → V} {c d : E → F} {q : Fin (m+1) → F}
      {y : Fin (n+1) → V} {e : Fin (n+1) → E} {t : Bits F} {A U : Set V},
      Witness a b H p c d q → Loop a b H y e → Color c d H q e t →
      Disjoint (Set.range p) (Set.range y) → Region a b H y c d t 1 A → A ⊆ U →
      ∀ G : Scenery.Scene I V, Disjoint U G.rim → Torso.Agrees G.a G.b G.graph U a b H →
      ∃ K : Scenery.Scene I V, Scenery.total K = Scenery.total G ∧ K.rim = Set.range y ∧
        K.a = G.a ∧ K.b = G.b ∧ K.graph = fringe G.a G.b G.graph A ∧
        Faces.Disk K.a K.b K.graph y := by
  intro E V F I _ _ _ _ m n a b H p c d q y e t A U wit row col sep reg sub G dis same
  let K := side c d H t 1
  have disk : Faces.Disk a b K y := ⟨F,inferInstance,inferInstance,c,d,_,(cut wit row col sep).1⟩
  obtain ⟨enter,ends,_⟩ := attach row col reg
  have edge (i) (hi : i ∈ fringe G.a G.b G.graph A) :
      G.a i = G.b i ∨ Adj a b K (G.a i) (G.b i) := by
    by_cases eq : G.a i = G.b i
    · exact Or.inl eq
    have old : Adj a b H (G.a i) (G.b i) := by
      rcases hi.2 with hx|hy
      · exact (same _ (sub hx) _ eq).mp ⟨i,hi.1,Or.inl ⟨rfl,rfl⟩⟩
      obtain ⟨j,hj,h⟩ := (same _ (sub hy) _ (Ne.symm eq)).mp ⟨i,hi.1,Or.inr ⟨rfl,rfl⟩⟩
      exact ⟨j,hj,h.symm⟩
    obtain ⟨j,hj,h⟩ := old
    refine Or.inr ⟨j,enter ⟨hj,?_⟩,h⟩
    rcases h with ⟨l,r⟩|⟨l,r⟩
    · rw [l,r]
      exact hi.2
    rw [l,r]
    exact hi.2.symm
  have stay : fringe G.a G.b G.graph A ⊆ complete G.a G.b G.graph (A ∪ Set.range y) := by
    intro i hi
    refine ⟨hi.1,?_⟩
    rcases edge i hi with eq | ⟨j,hj,h⟩
    · have hv : G.a i ∈ A := hi.2.elim id (fun h ↦ eq.symm ▸ h)
      rw [← eq]
      exact ⟨Or.inl hv,Or.inl hv⟩
    have hh := (ends hj).2
    rcases h with ⟨l,r⟩|⟨l,r⟩ <;> rw [l,r] at hh
    · exact hh
    exact hh.symm
  obtain ⟨M,tot,rim',l,r,hg⟩ := project G A (Set.range y) (dis.mono_left sub) reg.dis
    (Set.range_nonempty y) stay
  refine ⟨M,tot,rim',l,r,hg,?_⟩
  rw [l,r,hg]
  exact change disk edge

end GroupOptimization.DeltaModularIP.Shared.Carve

end

/-! # Merging the dual faces across omitted edges -/

namespace GroupOptimization.DeltaModularIP.Shared.Carve

open Relations Faces

theorem forget :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open WallGraph Angular PairRepair in
    ∀ {E V : Type} [Fintype E] {m : ℕ} {a b : E → V} {H L : Set E}
      {p : Fin m → V}, Faces.Disk a b H p → L ⊆ H → Faces.Disk a b L p := by
  rintro E V _ m a b H L p ⟨F,fin,live,c,d,q,wit⟩ sub
  obtain ⟨g,idn⟩ := Surface.representatives c d (H \ L)
  refine ⟨F,fin,live,g ∘ c,g ∘ d,g ∘ q,⟨?_,?_⟩⟩
  · intro z s
    have dot (x : Bits V) : Surface.word a b L x ⬝ᵥ z =
        Surface.word a b H x ⬝ᵥ L.indicator z := by
      apply Finset.sum_congr rfl
      intro e _
      change L.indicator (Clique.cuts a b x) e * z e =
        H.indicator (Clique.cuts a b x) e * L.indicator z e
      by_cases he : e ∈ L
      · simp [he,sub he]
      simp [he]
    have eq : cycle a b L p z s ↔ cycle a b H p (L.indicator z) s := by
      simp only [cycle,dot]
    rw [eq,wit.law]
    constructor
    · rintro ⟨f,edges,rfl⟩
      have fixed : f ∘ g = f := by
        apply idn.preserve
        intro e he
        have h := edges e he.1
        rw [Set.indicator_of_notMem he.2] at h
        exact add_right_cancel (h.trans (CharTwo.add_self_eq_zero (f (d e))).symm)
      refine ⟨f,?_,congrArg (fun u ↦ u ∘ q) fixed⟩
      intro e he
      change f (g (c e)) + f (g (d e)) = z e
      rw [show f (g (c e)) = f (c e) from congrFun fixed _,
        show f (g (d e)) = f (d e) from congrFun fixed _,edges e (sub he),
        Set.indicator_of_mem he]
    rintro ⟨f,edges,rfl⟩
    refine ⟨f ∘ g,?_,rfl⟩
    intro e he
    by_cases hl : e ∈ L
    · rw [Set.indicator_of_mem hl]
      exact edges e hl
    rw [Set.indicator_of_notMem hl,Function.comp_apply,Function.comp_apply,
      idn.pin e ⟨he,hl⟩,CharTwo.add_self_eq_zero]
  intro v f flat
  have same : ∀ e ∈ H, Angular.incident a b v e → (f ∘ g) (c e) = (f ∘ g) (d e) := by
    intro e he touch
    by_cases hl : e ∈ L
    · exact flat e hl touch
    exact congrArg f (idn.pin e ⟨he,hl⟩)
  obtain ⟨z,edges,gaps⟩ := wit.around v (f ∘ g) same
  exact ⟨z,fun e he ↦ edges e (sub he),gaps⟩

end GroupOptimization.DeltaModularIP.Shared.Carve

/-! # Preserving the disk on a different label type -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Carve

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph Angular PairRepair Faces

variable {E V F I J : Type} {m n k h : ℕ} {a b : E → V} {H L : Set E}
  {c d : E → F} {p : Fin m → V} {q : Fin m → F} {y : Fin (n+1) → V}
  {e : Fin (n+1) → E} {t : Bits F} {u : ZMod 2}

theorem relabel :
    ∀ {E V I : Type} [Fintype E] [Fintype I] {m : ℕ} {a b : E → V} {H : Set E}
      {p : Fin m → V} {l r : I → V} {L : Set I}, Faces.Disk a b H p →
      (∀ i ∈ L, l i = r i ∨ Adj a b H (l i) (r i)) → Faces.Disk l r L p := relabel_of_forget forget

theorem restrict :
    ∀ {E V F I : Type} [Fintype E] [Fintype I] [Fintype F] [Nonempty F] {m n : ℕ}
      {a b : E → V} {H : Set E} {p : Fin (m+1) → V} {c d : E → F} {q : Fin (m+1) → F}
      {y : Fin (n+1) → V} {e : Fin (n+1) → E} {t : Bits F} {A U : Set V},
      Witness a b H p c d q → Loop a b H y e → Color c d H q e t →
      Disjoint (Set.range p) (Set.range y) → Region a b H y c d t 1 A → A ⊆ U →
      ∀ G : Scenery.Scene I V, Disjoint U G.rim → Torso.Agrees G.a G.b G.graph U a b H →
      ∃ K : Scenery.Scene I V, Scenery.total K = Scenery.total G ∧ K.rim = Set.range y ∧
        K.a = G.a ∧ K.b = G.b ∧ K.graph = fringe G.a G.b G.graph A ∧
        Faces.Disk K.a K.b K.graph y := restrict_of relabel hide

end GroupOptimization.DeltaModularIP.Shared.Carve

end
