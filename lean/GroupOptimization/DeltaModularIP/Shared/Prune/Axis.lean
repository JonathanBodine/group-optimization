import GroupOptimization.DeltaModularIP.Shared.Grid.Pack
import GroupOptimization.DeltaModularIP.Shared.Relations.GroupChoice
import Mathlib.Combinatorics.Pigeonhole

/-! # An active functional and a shorter triangular lift on a projection -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Prune

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Triangular

variable {E M I J : Type} {r k n m : ℕ}
    {U : Space E} {V : Space M} {W D S P : Set E}
    {A : Matrix (Fin r) E ℤ} {x y : Bits E} {t : Bits (Fin r)}

def Identify (U : Space E) (D : Set E) := ∀ z : Bits E, ∃ y ∈ U, Set.EqOn y z D

def Pivot [Fintype E] (A : Matrix (Fin r) E ℤ) (W D : Set E) (x : Bits E)
    (t : Bits (Fin r)) :=
  x ∈ dual (Binary.rowSpace A) ∧ support x ⊆ W ∧ Apart x (cocycle A t) ∧ pairing A x t ≠ 0 ∧
    D ⊆ W ∧ Identify (Binary.rowSpace A) D ∧ Set.EqOn (cocycle A t) 0 D ∧
    ∀ u, Set.EqOn (cocycle A u) 0 D → pairing A x u = 0 → Set.EqOn (cocycle A u) 0 W

end GroupOptimization.DeltaModularIP.Shared.Prune

end

/-! # Retaining a large minor after eliminating the gain of a word -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Prune

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Triangular Block

variable {E M I J : Type} {r k n m : ℕ}
    {U : Space E} {V : Space M} {W D S P : Set E}
    {A : Matrix (Fin r) E ℤ} {x y : Bits E} {t : Bits (Fin r)}

def triples (V : Space M) : Space (Fin 3 × M) where
  carrier := {x | ∀ i, (fun j ↦ x (i,j)) ∈ V}
  add_mem' := by intro x y h g i; exact V.add_mem (h i) (g i)
  zero_mem' := fun _ ↦ V.zero_mem
  smul_mem' := fun a _ h i ↦ V.smul_mem a (h i)

def Thin (U : Space E) (V : Space M) :=
  ∀ z : Bits E, ∃ T : Set E, (∃ y ∈ U, Set.EqOn y z T) ∧ HasMinor (project U T) V

def Retain (F : ℕ → Type) [∀ n, Fintype (F n)] (R : ∀ n, Space (F n)) :=
  ∀ k m : ℕ, ∃ n : ℕ, ∀ {E : Type} [Fintype E] (U : Space E),
    tau U ≤ k → HasMinor U (R n) →
    ∃ S : Set E, Regular (project U S) ∧ HasMinor (project U S) (R m)

end GroupOptimization.DeltaModularIP.Shared.Prune

end

/-! # A grid and a cone on the same grid -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Prune

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Triangular Block

variable {E M I J : Type} {r k n m : ℕ}
    {U : Space E} {V : Space M} {W D S P : Set E}
    {A : Matrix (Fin r) E ℤ} {x y : Bits E} {t : Bits (Fin r)}

open Grid

abbrev Cone (n : ℕ) := Edge n ⊕ Vertex n

def rays (n : ℕ) : Bits (Vertex n) →ₗ[ZMod 2] Bits (Cone n) where
  toFun z := Sum.elim (difference n z) z
  map_add' x y := by funext i; cases i <;> simp
  map_smul' a x := by funext i; cases i <;> simp

def cone (n : ℕ) := LinearMap.range (rays n)

structure Axis (r : Fin (m+1) ↪o Fin (n+1)) (a : Fin m → Fin n)
    (p : Fin (n+1) → Fin (m+1)) : Prop where
  inj : Injective a
  back : ∀ i, p (r i) = i
  left : ∀ i, p (a i).castSucc = i.castSucc
  right : ∀ i, p (a i).succ = i.succ
  flat : ∀ i ∉ Set.range a, p i.castSucc = p i.succ
  force : ∀ u : Bits (Fin (n+1)), (∀ i ∉ Set.range a, u i.castSucc = u i.succ) →
    ∀ i, u (a i).castSucc = u (r i.castSucc) ∧ u (a i).succ = u (r i.succ)

def lines (r s : Fin (m+1) ↪o Fin (n+1)) : Set (Edge n) :=
  {e | Sum.elim (fun i ↦ i.2 ∈ Set.range s) (fun j ↦ j.1 ∈ Set.range r) e}

def panel (r s : Fin (m+1) ↪o Fin (n+1)) : Set (Cone n) :=
  {e | Sum.elim (fun i ↦ i ∈ lines r s)
    (fun j ↦ j.1 ∈ Set.range r ∧ j.2 ∈ Set.range s) e}

end GroupOptimization.DeltaModularIP.Shared.Prune

end

/-! # Representing the half-cycle pairing on a vanishing shore -/

namespace GroupOptimization.DeltaModularIP.Shared.Prune

open Binary Relations Triangular Matrix

theorem halfCosts :
    open Finset Module Function Cap Saturation in
    open scoped Classical in
    ∀ {E : Type} [Fintype E] {r : ℕ} (A : Matrix (Fin r) E ℤ) (t : Bits (Fin r))
      (S : Set E), Set.EqOn (cocycle A t) 0 S →
      ∃ z : Bits E, ∀ y ∈ dual (Binary.rowSpace A), support y ⊆ S → pairing A y t = y ⬝ᵥ z := by
  classical
  intro E _ r A t S zero
  let P := Pair.onSet (dual (rowSpace A)) S
  have apart (y : P) : Apart y.val (cocycle A t) :=
    fun _ nz ↦ zero ((Pair.mem_onSet.mp y.property).2 nz)
  let q : P →ₗ[ZMod 2] ZMod 2 := {
    toFun := fun y ↦ pairing A y.val t
    map_add' := fun x y ↦ pairing_add_left (Pair.mem_onSet.mp x.property).1
      (Pair.mem_onSet.mp y.property).1 (apart x) (apart y)
    map_smul' := by
      intro a y
      rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) a with rfl|rfl
      · simp [pairing,halfCycle]
      simp }
  obtain ⟨g,extn⟩ := q.exists_extend
  refine ⟨fun e ↦ g (Pi.single e 1),?_⟩
  intro y hy sub
  have value : g y = pairing A y t :=
    DFunLike.congr_fun extn (⟨y,Pair.mem_onSet.mpr ⟨hy,sub⟩⟩ : P)
  have expand : (∑ e, y e • (Pi.single e 1 : Bits E)) = y := by
    funext i
    rw [Finset.sum_apply,Fintype.sum_eq_single i]
    · simp
    intro j ne
    rw [Pi.smul_apply,Pi.single_eq_of_ne ne.symm,smul_zero]
  rw [← value,← expand] -- Expand the linear form on the coordinate basis.
  rw [map_sum,expand]
  simp only [map_smul,smul_eq_mul,dotProduct]

end GroupOptimization.DeltaModularIP.Shared.Prune

/-! # A monochromatic sample of rows and columns -/

namespace GroupOptimization.DeltaModularIP.Shared.Prune

open Finset
open scoped Classical

private theorem select {B : Type} [Fintype B] [Nonempty B] {n m : ℕ} (f : Fin n → B)
    (size : Fintype.card B * m ≤ n) :
    ∃ r : Fin m ↪o Fin n, ∃ b : B, ∀ i, f (r i) = b := by
  have count : (univ : Finset B).card * m ≤ (univ : Finset (Fin n)).card := by
    simpa using size
  obtain ⟨b,_,large⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to
    (f := f) (fun _ _ ↦ mem_univ _) univ_nonempty count
  obtain ⟨S,sub,card⟩ := exists_subset_card_eq large
  exact ⟨S.orderEmbOfFin card,b,fun i ↦ (mem_filter.mp (sub (S.orderEmbOfFin_mem card i))).2⟩

theorem sample :
    open Matrix Module Binary Function Cap Saturation in
    open Relations Triangular Block in
    open Grid in
    ∀ (B : Type) [Fintype B] (m : ℕ), ∃ n : ℕ, ∀ z : Vertex n → B,
      ∃ (r s : Fin (m+1) ↪o Fin (n+1)) (b : B), ∀ i j, z (r i,s j) = b := by
  intro B _ m
  let k := Fintype.card B * (m+1)
  let n := k + Fintype.card (Fin k → B) * (m+1)
  refine ⟨n,?_⟩
  intro z
  let _ : Nonempty B := ⟨z (0,0)⟩
  have le : k ≤ n+1 := (Nat.le_add_right _ _).trans (Nat.le_succ _)
  let first : Fin k ↪o Fin (n+1) := OrderEmbedding.ofStrictMono (Fin.castLE le)
    (fun _ _ h ↦ h)
  let rows (i : Fin (n+1)) (j : Fin k) := z (i,first j)
  obtain ⟨r,v,same⟩ := select (m := m+1) rows
    ((Nat.le_add_left _ k).trans (Nat.le_succ n))
  obtain ⟨s,b,flat⟩ := select (m := m+1) v le_rfl
  exact ⟨r,s.trans first,b,fun i j ↦ (congrFun (same i) (s j)).trans (flat j)⟩

end GroupOptimization.DeltaModularIP.Shared.Prune

/-! # Collapsing the gaps between sampled grid coordinates -/

namespace GroupOptimization.DeltaModularIP.Shared.Prune

open Finset Function Relations

variable {m n : ℕ}

/-- Consecutive equalities propagate along any closed interval. -/
private theorem interval (u : Bits (Fin (n+1))) (a b : Fin (n+1)) (le : a ≤ b)
    (step : ∀ j : Fin n, a ≤ j.castSucc → j.succ ≤ b → u j.castSucc = u j.succ) :
    u a = u b := by
  induction b using Fin.induction with
  | zero => rw [le_antisymm le (Fin.zero_le _)]
  | succ j ih =>
    rcases le.eq_or_lt with eq | lt
    · rw [eq]
    have h : a ≤ j.castSucc := Nat.le_of_lt_succ lt
    exact (ih h (fun k hk kj ↦ step k hk (kj.trans Fin.castSucc_lt_succ.le))).trans
      (step j h le_rfl)

theorem makeAxis :
    open Matrix Module Binary Cap Saturation in
    open scoped Classical in
    open Triangular Block in
    open Grid in
    ∀ {n m : ℕ} (r : Fin (m+1) ↪o Fin (n+1)), ∃ a p, Axis r a p := by
  intro n m r
  have rise (i : Fin m) : r i.castSucc < r i.succ := r.strictMono Fin.castSucc_lt_succ
  let a (i : Fin m) : Fin n :=
    ⟨(r i.castSucc).val,Nat.lt_of_lt_of_le (rise i) (Nat.le_of_lt_succ (r i.succ).isLt)⟩
  have left (i) : (a i).castSucc = r i.castSucc := rfl
  have gap (i) : (a i).succ ≤ r i.succ := rise i
  -- Round up to the next sampled coordinate, saturating at the last one.
  let T (j : Fin (n+1)) := univ.filter fun k ↦ j ≤ r k ∨ k = Fin.last m
  have ne (j) : (T j).Nonempty :=
    ⟨Fin.last m,mem_filter.mpr ⟨mem_univ _,.inr rfl⟩⟩
  let p (j) := (T j).min' (ne j)
  have spec (j) : j ≤ r (p j) ∨ p j = Fin.last m :=
    (mem_filter.mp (min'_mem (T j) (ne j))).2
  have least (j k) (h : j ≤ r k) : p j ≤ k :=
    min'_le _ _ (mem_filter.mpr ⟨mem_univ _,.inl h⟩)
  have mono : Monotone p := by
    intro j k le
    rcases spec k with h|h
    · exact least _ _ (le.trans h)
    rw [h]
    exact Fin.le_last _
  have back (i) : p (r i) = i := by
    apply le_antisymm (least _ _ le_rfl)
    rcases spec (r i) with h|h
    · exact r.le_iff_le.mp h
    rw [h]
    exact Fin.le_last _
  have right (i) : p (a i).succ = i.succ := by
    apply le_antisymm (least _ _ (gap i))
    rcases spec (a i).succ with h|h
    · have lt : r i.castSucc < r (p (a i).succ) := h
      exact r.lt_iff_lt.mp lt
    rw [h]
    exact Fin.le_last _
  refine ⟨a,p,?_,back,fun i ↦ back i.castSucc,right,?_,?_⟩
  · intro i j eq
    have h : r i.castSucc = r j.castSucc := congrArg Fin.castSucc eq
    exact Fin.castSucc_injective _ (r.injective h)
  · intro j out
    apply le_antisymm (mono Fin.castSucc_lt_succ.le)
    rcases spec j.castSucc with h|h
    · rcases h.eq_or_lt with eq|lt
      · generalize p j.castSucc = k at eq ⊢
        cases k using Fin.lastCases with
        | last => exact Fin.le_last _
        | cast k => exact (out ⟨k,Fin.castSucc_injective _ ((left k).trans eq.symm)⟩).elim
      exact least _ _ (show j.succ ≤ r (p j.castSucc) from lt)
    rw [h]
    exact Fin.le_last _
  intro u flat i
  refine ⟨rfl,interval u _ _ (gap i) ?_⟩
  intro j lo hi
  apply flat j
  rintro ⟨k,rfl⟩
  have l := mono lo
  have h := mono hi
  rw [right,left,back] at l
  rw [right,back] at h
  exact Fin.castSucc_lt_succ.not_ge (h.trans l)

end GroupOptimization.DeltaModularIP.Shared.Prune

/-! # Patching line potentials at a monochromatic sample -/

namespace GroupOptimization.DeltaModularIP.Shared.Prune

open Grid Relations
open scoped Classical

private theorem integrate {n : ℕ} (z : Bits (Fin n)) :
    ∃ u : Bits (Fin (n+1)), ∀ i : Fin n, u i.castSucc - u i.succ = z i := by
  let u := Fin.induction (motive := fun _ : Fin (n+1) ↦ ZMod 2) 0 (fun i a ↦ a - z i)
  refine ⟨u,fun i ↦ ?_⟩
  unfold u
  rw [Fin.induction_succ,sub_sub_cancel]

theorem colourLines :
    open Finset Matrix Module Binary Function Cap Saturation in
    open Triangular Block in
    ∀ m, ∃ n, ∀ z : Bits (Cone n), ∃ (r s : Fin (m+1) ↪o Fin (n+1)) (u : Bits (Vertex n)),
      Set.EqOn (rays n u) z (panel r s) := by
  intro m
  obtain ⟨n,pick⟩ := sample (ZMod 2 × ZMod 2 × ZMod 2) m
  refine ⟨n,?_⟩
  intro z
  choose x dx using fun j : Fin (n+1) ↦ integrate (fun i : Fin n ↦ z (.inl (.inl (i,j))))
  choose y dy using fun i : Fin (n+1) ↦ integrate (fun j : Fin n ↦ z (.inl (.inr (i,j))))
  obtain ⟨r,s,⟨a,b,c⟩,sampled⟩ := pick (fun p ↦ (x p.2 p.1,y p.1 p.2,z (.inr p)))
  simp only [Prod.mk.injEq] at sampled
  let u : Bits (Vertex n) := fun p ↦
    if p.2 ∈ Set.range s then x p.2 p.1 - a + c else y p.1 p.2 - b + c
  have col (i j) (hj : j ∈ Set.range s) : u (i,j) = x j i - a + c :=
    ite_eq_left hj
  have row (i j) (hi : i ∈ Set.range r) : u (i,j) = y i j - b + c := by
    by_cases hj : j ∈ Set.range s
    · rw [col _ _ hj]
      obtain ⟨p,rfl⟩ := hi
      obtain ⟨q,rfl⟩ := hj
      rw [(sampled p q).1,(sampled p q).2.1,sub_self,sub_self]
    exact ite_eq_right hj
  refine ⟨r,s,u,?_⟩
  rintro ((⟨i,j⟩|⟨i,j⟩)|⟨i,j⟩) hit
  · change u (i.castSucc,j) - u (i.succ,j) = _
    rw [col _ _ hit,col _ _ hit,add_sub_add_right_eq_sub,sub_sub_sub_cancel_right]
    exact dx j i
  · change u (i,j.castSucc) - u (i,j.succ) = _
    rw [row _ _ hit,row _ _ hit,add_sub_add_right_eq_sub,sub_sub_sub_cancel_right]
    exact dy i j
  change i ∈ Set.range r ∧ j ∈ Set.range s at hit
  obtain ⟨⟨p,rfl⟩,⟨q,rfl⟩⟩ := hit
  change u (r p,s q) = z (.inr (r p,s q))
  rw [col _ _ (Set.mem_range_self q),(sampled p q).1,sub_self,zero_add,(sampled p q).2.2]

end GroupOptimization.DeltaModularIP.Shared.Prune
