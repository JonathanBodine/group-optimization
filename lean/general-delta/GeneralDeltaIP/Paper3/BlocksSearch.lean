import GeneralDeltaChallenges.Paper3BlocksSearch
import GeneralDeltaIP.Paper3.BlocksPaths

/-!
# Finite scans and breadth-first search
-/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

open Function TableCluster
open Module (finrank)
open scoped Classical

namespace Test


namespace Code

variable {I E K W J : Type}

section Scan

variable {A : Type} [Fintype A] {P : A → Prop} {x : A} {score : A → ℕ}

theorem first_some (h : first P = some x) : P x := by
  let := LinearOrder.lift' (Fintype.equivFin A) (Fintype.equivFin A).injective
  unfold first at h
  dsimp only at h
  split at h
  · next hn =>
      obtain rfl := Option.some.inj h
      exact (Finset.mem_filter.mp (Finset.min'_mem _ hn)).2
  contradiction

theorem first_none (h : first P = none) (x : A) : ¬ P x := by
  let := LinearOrder.lift' (Fintype.equivFin A) (Fintype.equivFin A).injective
  unfold first at h
  dsimp only at h
  split at h
  · contradiction
  next hn => exact fun hx ↦ hn ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩⟩

theorem best_some (h : best P score = some x) :
    P x ∧ ∀ y, P y → score x ≤ score y :=
  first_some (P := fun i ↦ P i ∧ ∀ j, P j → score i ≤ score j) h

theorem best_none (h : best P score = none) (x : A) : ¬ P x := by
  intro good
  let S := Finset.univ.filter P
  have hx : x ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,good⟩
  obtain ⟨i,hi,lo⟩ := Finset.exists_min_image S score ⟨x,hx⟩
  exact first_none h i ⟨(Finset.mem_filter.mp hi).2,fun y hy ↦
    lo y (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hy⟩)⟩

end Scan

variable [Field K] [Fintype E] {P H X : Set E} {a b : E → E → K}
  {v : E → Option (Chain E)} {n : ℕ}

structure Layer (P H X : Set E) (a b : E → E → K) (n : ℕ)
    (v : E → Option (Chain E)) : Prop where
  sound : ∀ x w, v x = some w → Walk P H X a b w.n w.p w.c ∧ w.p w.n = x ∧ w.n ≤ n
  covers : ∀ m, m ≤ n → ∀ p c, Walk P H X a b m p c →
    ∃ w, v (p m) = some w ∧ w.n ≤ m

theorem seed_layer (P H X : Set E) (a b : E → E → K) :
    Layer P H X a b 0 (seed H X a) := by
  constructor
  · intro x w h
    obtain ⟨u,hf,rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨hx,hu,hit⟩ := first_some hf
    exact ⟨⟨hu,fun _ _ ↦ hx,by simp [Chain.start],fun _ _ ↦ hit,by simp [Chain.start]⟩,
      rfl,le_rfl⟩
  intro m hm p c h
  obtain rfl : m = 0 := by omega
  unfold seed
  cases eq : first (fun u ↦ p 0 ∈ H ∧ u ∈ X ∧ a (p 0) u ≠ 0) with
  | some u => exact ⟨_,rfl,le_rfl⟩
  | none => exact (first_none eq (c 0) ⟨h.pins 0 le_rfl,h.start,h.left 0 le_rfl⟩).elim

omit [Fintype E] in
theorem extended {w : Chain E} {x r u : E} (h : Walk P H X a b w.n w.p w.c)
    (eq : w.p w.n = r) (hx : x ∈ H) (hu : u ∈ P) (hb : b r u ≠ 0) (ha : a x u ≠ 0) :
    Walk P H X a b (w.extend x u).n (w.extend x u).p (w.extend x u).c := by
  subst r
  unfold Chain.extend
  dsimp only
  refine ⟨by simpa using h.start,?_,?_,?_,?_⟩
  · intro i hi
    split <;> first | exact h.pins i (by omega) | exact hx
  · intro i hi
    split <;> first | exact h.middle i (by omega) | exact hu
  · intro i hi
    split <;> first | exact h.left i (by omega) | exact ha
  intro i hi
  by_cases lt : i < w.n
  · simpa [lt.le,show i+1 ≤ w.n by omega] using h.right i lt
  obtain rfl : i = w.n := by omega
  simpa using hb

theorem grow_sound (h : Layer P H X a b n v) (x : E) (w : Chain E)
    (hw : grow P H a b v x = some w) :
    Walk P H X a b w.n w.p w.c ∧ w.p w.n = x ∧ w.n ≤ n+1 := by
  unfold grow at hw
  cases old : v x with
  | some u =>
    rw [old] at hw
    obtain rfl := Option.some.inj hw
    obtain ⟨walk,endp,dist⟩ := h.sound x _ old
    exact ⟨walk,endp,Nat.le_succ_of_le dist⟩
  | none =>
    rw [old] at hw
    cases pick : first (follows P H a b v x) with
    | none => rw [pick] at hw; contradiction
    | some z =>
      obtain ⟨r,u⟩ := z
      rw [pick] at hw
      obtain ⟨w',prev,rfl⟩ := Option.map_eq_some_iff.mp hw
      obtain ⟨hx,_,hu,hb,ha⟩ := first_some pick
      obtain ⟨walk,endp,dist⟩ := h.sound r _ prev
      exact ⟨extended (w := w') walk endp hx hu hb ha,by simp [Chain.extend],
        Nat.succ_le_succ dist⟩


theorem grow_layer (h : Layer P H X a b n v) :
    Layer P H X a b (n+1) (grow P H a b v) := by
  refine ⟨grow_sound h,?_⟩
  intro m hm p c w
  by_cases early : m ≤ n
  · obtain ⟨u,hit,lim⟩ := h.covers _ early _ _ w
    exact ⟨u,by simp [grow,hit],lim⟩
  obtain rfl : m = n+1 := by omega
  suffices (grow P H a b v (p (n+1))).isSome by
    cases eq : grow P H a b v (p (n+1)) with
    | none => simp [eq] at this
    | some u => exact ⟨u,rfl,(grow_sound h _ _ eq).2.2⟩
  have prev : Walk P H X a b n p c :=
    ⟨w.start,fun i hi ↦ w.pins i (by omega),fun i hi ↦ w.middle i (by omega),
      fun i hi ↦ w.left i (by omega),fun i hi ↦ w.right i (by omega)⟩
  obtain ⟨u,hit,_⟩ := h.covers _ le_rfl _ _ prev
  unfold grow
  cases eq : v (p (n+1)) with
  | some w' => rfl
  | none =>
    cases pick : first (follows P H a b v (p (n+1))) with
    | none =>
      exact (first_none pick (p n,c (n+1)) ⟨w.pins _ le_rfl,by simp [hit],
        w.middle n (by omega),w.right n (by omega),w.left _ le_rfl⟩).elim
    | some z =>
      obtain ⟨r,z⟩ := z
      simpa using (first_some pick).2.1

theorem table (P H X : Set E) (a b : E → E → K) (n : ℕ) :
    Layer P H X a b n (levels P H X a b n).out := by
  induction n with
  | zero => exact seed_layer _ _ _ _ _
  | succ _ ih => exact grow_layer ih

omit [Fintype E] in
theorem finalize {w : Chain E} (h : Walk P H X a b w.n w.p w.c) (y : E) :
    Walk P H X a b (w.finish y).n (w.finish y).p (w.finish y).c := by
  unfold Chain.finish
  dsimp only
  refine ⟨by simpa using h.start,h.pins,?_,?_,?_⟩
  · intro i hi
    simpa [show i+1 ≤ w.n from hi] using h.middle i hi
  · intro i hi
    simpa [hi] using h.left i hi
  intro i hi
  simpa [show i+1 ≤ w.n from hi] using h.right i hi

end Code

end Test

end GroupOptimization.GeneralDeltaIP.Paper.S3
