import GeneralDeltaIP.AstraRegular.Lower
import GeneralDeltaIP.AstraRegular.Components
import GeneralDeltaIP.RepairRows.Results

/-! # Putting prescribed minors into a common flag chart -/

noncomputable section
set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Astra.Regular.Pack

open Binary Relations Function Replication PairRepair GroupOptimization.GeneralDeltaIP.Flag Grid
open scoped Classical

variable {E I : Type} [Fintype E] [Fintype I] {U : Space E} {W : Space I}
  {D : Set E} {B : Set I} {F : ℕ → Set E} {k : ℕ}

omit [Fintype E] in
theorem detect (U : Space E) : sees U Set.univ :=
  fun _ _ hz ↦ funext fun i ↦ hz _ (Set.mem_univ i)

theorem basisPins (U : Space E) (P : Set E) :
    ∃ Q ⊆ P, onto U Q ∧ ∀ z ∈ U, zeroOn Q z → zeroOn P z := by
  obtain ⟨T,_,h,_⟩ := chartOn (project U P) _ (detect _)
  refine ⟨Subtype.val '' T,Set.image_subset_iff.mpr (fun j _ ↦ j.property),?_,?_⟩
  · intro y
    obtain ⟨x,hx,eq⟩ := h.2 (y ∘ Subtype.val)
    obtain ⟨z,hz,rfl⟩ := mem_project.mp hx
    refine ⟨z,hz,?_⟩
    rintro _ ⟨j,hj,rfl⟩
    exact eq j hj
  intro z hz off i hi
  have zero := h.1 _ (mem_project.mpr ⟨z,hz,rfl⟩ : restrictCoords _ P z ∈ project U P)
    (fun j hj ↦ off _ ⟨j,hj,rfl⟩)
  exact congrFun zero ⟨i,hi⟩

def Marked (Y : Space E) (W : Space I) (B : Set I) (D : Set E) :=
  ∃ f : I → E, Injective f ∧ (∀ i, f i ∈ D ↔ i ∈ B) ∧
    ∀ z ∈ Y, zeroOn (D \ (f '' B)) z → z ∘ f ∈ W

omit [Fintype I] in
theorem adapt (m : HasMinor U W) (basis : chart W B) :
    ∃ D : Set E, chart U D ∧ Marked U W B D := by
  obtain ⟨P,f,inj,off,eq⟩ := (readMinor _ _).mp m
  obtain ⟨Q,sub,free,pins⟩ := basisPins U P
  have ontoBoth : onto U (Q ∪ f '' B) := by
    intro y
    obtain ⟨x,hx,read⟩ := free y
    obtain ⟨w,hw,hit⟩ := basis.2 ((y-x) ∘ f)
    rw [← eq] at hw
    obtain ⟨v,hv,zero,rfl⟩ := mem_pinRead.mp hw
    refine ⟨x+v,U.add_mem hx hv,?_⟩
    rintro i (h|⟨j,hj,rfl⟩)
    · rw [Pi.add_apply,zero i (sub h),add_zero,read i h]
    have : v (f j) = y (f j) - x (f j) := hit j hj
    rw [Pi.add_apply,this,add_sub_cancel]
  obtain ⟨T,_,_,c⟩ := thinList U _ Set.univ ontoBoth (by rw [Set.union_univ]; exact detect _)
  let D := Q ∪ f '' B ∪ T
  have lift (z) (hz : z ∈ U) (zero : zeroOn Q z) : z ∘ f ∈ W := by
    rw [← eq]
    exact mem_pinRead.mpr ⟨z,hz,pins z hz zero,rfl⟩
  refine ⟨D,c,f,inj,fun i ↦ ⟨fun mem ↦ ?_,fun hi ↦ .inl (.inr ⟨i,hi,rfl⟩)⟩,?_⟩
  · by_contra notin
    obtain ⟨x,hx,read⟩ := (onUnits _ _).mp c.2 _ mem
    have zero : zeroOn Q x := by
      intro j hj
      have ne : j ≠ f i := fun e ↦ off i (e ▸ sub hj)
      rw [read _ (.inl (.inl hj)),ite_eq_right ne]
    have van := basis.1 _ (lift x hx zero) (by
      intro j hj
      have ne : f j ≠ f i := fun e ↦ notin (inj e ▸ hj)
      exact (read _ (.inl (.inr ⟨j,hj,rfl⟩))).trans (ite_eq_right ne))
    have falseEq : x (f i) = 0 := congrFun van i
    simp [read _ mem] at falseEq
  intro z hz zero
  apply lift z hz
  intro i hi
  apply zero i
  refine ⟨.inl (.inl hi),?_⟩
  rintro ⟨j,_,rfl⟩
  exact off j (sub hi)

abbrev Layer (F : ℕ → Set E) (i : ℕ) := ↥(F (i+1) \ F i)

def gradeAt (U : Space E) (F : ℕ → Set E) (j : ℕ) :=
  grade U (F j) (F (j+1))

def slots (F : ℕ → Set E) (L : ∀ j, Set (Layer F j)) (k : ℕ) :=
  {e : E | ∃ j < k, ∃ i ∈ L j, i.val = e}

variable {L : ∀ i, Set (Layer F i)}

omit [Fintype E] in
theorem order (mono : Monotone F) {i j : ℕ} (a : Layer F i) (b : Layer F j)
    (lt : i < j) : a.val ≠ b.val := fun eq ↦ b.property.2 (eq ▸ mono lt a.property.1)

omit [Fintype E] in
theorem same (mono : Monotone F) {i j : ℕ} (a : Layer F i) (b : Layer F j)
    (eq : a.val = b.val) : i = j := by
  rcases lt_trichotomy i j with lt|h|gt
  · exact (order mono a b lt eq).elim
  · exact h
  exact (order mono b a gt eq.symm).elim

omit [Fintype E] in
theorem slot_iff (mono : Monotone F) {j : ℕ} (lt : j < k) (a : Layer F j) :
    a.val ∈ slots F L k ↔ a ∈ L j := by
  refine ⟨?_,fun h ↦ ⟨j,lt,a,h,rfl⟩⟩
  rintro ⟨i,_,b,hb,eq⟩
  obtain rfl := same mono b a eq
  exact Subtype.ext eq ▸ hb

omit [Fintype E] in
theorem prior (start : F 0 = ∅)
    (charts : ∀ j, chart (gradeAt U F j) (L j)) (j : ℕ)
    (x : Bits E) (hx : x ∈ U) (zero : zeroOn (slots F L j) x) : zeroOn (F j) x := by
  induction j with
  | zero => simp [start,zeroOn]
  | succ j ih =>
    have early : zeroOn (F j) x := ih (by
      rintro _ ⟨i,lt,a,ha,rfl⟩
      exact zero _ ⟨i,by omega,a,ha,rfl⟩)
    have vanish := (charts j).1 (x ∘ Subtype.val) (mem_grade.mpr ⟨x,hx,early,fun _ ↦ rfl⟩)
      (fun i hi ↦ zero _ ⟨j,by omega,i,hi,rfl⟩)
    intro e he
    by_cases mem : e ∈ F j
    · exact early _ mem
    exact congrFun vanish ⟨e,he,mem⟩

omit [Fintype E] in
theorem globalChart (mono : Monotone F) (start : F 0 = ∅) (stop : F k = Set.univ)
    (charts : ∀ j, chart (gradeAt U F j) (L j)) : chart U (slots F L k) := by
  constructor
  · intro x hx z
    exact funext fun i ↦ prior start charts k x hx z i (by rw [stop]; trivial)
  clear stop
  intro y
  induction k with
  | zero => exact ⟨0,U.zero_mem,fun _ h ↦ (Nat.not_lt_zero _ h.choose_spec.1).elim⟩
  | succ j ih =>
    obtain ⟨x,hx,read⟩ := ih
    obtain ⟨v,hv,vals⟩ := (charts j).2 ((y-x) ∘ Subtype.val)
    obtain ⟨z,hz,early,copy⟩ := mem_grade.mp hv
    refine ⟨x+z,U.add_mem hx hz,?_⟩
    rintro _ ⟨i,lt,a,ha,rfl⟩
    by_cases eq : i = j
    · subst i
      have val : z a.val = y a.val - x a.val := (copy a).trans (vals a ha)
      rw [Pi.add_apply,val,add_sub_cancel]
    have low : i < j := by omega
    rw [Pi.add_apply,early _ (mono low a.property.1),add_zero,read _ ⟨i,low,a,ha,rfl⟩]

end GroupOptimization.GeneralDeltaIP.Astra.Regular.Pack
