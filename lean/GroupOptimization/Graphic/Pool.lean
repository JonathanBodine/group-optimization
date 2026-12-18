import GroupOptimization.Graphic.Pick

/-!
# Independent priced choices with a total label

An array of choices at each table suffices. Ineligible entries may
be used for padding. Each plan assigns at most one row to each table.
In a prefix every processed table has a legal assignment and every
unprocessed table has none.
-/

namespace GroupOptimization.Graphic

open Finset

structure Pool (G : Type*) (k r : ℕ) where
  allowed : Fin k → Fin r → Bool
  label : Fin k → Fin r → G
  price : Fin k → Fin r → ℚ

abbrev Plan (k r : ℕ) := Fin k → Option (Fin r)
abbrev Records (G : Type*) (k r : ℕ) := G → Option (Plan k r)

namespace Plan

variable {k r : ℕ}

def blank : Plan k r := fun _ ↦ none

def put (X : Plan k r) (j : Fin k) (i : Fin r) : Plan k r := Function.update X j (some i)
def erase (X : Plan k r) (j : Fin k) : Plan k r := Function.update X j none

@[simp] theorem put_here (X : Plan k r) (j : Fin k) (i : Fin r) : put X j i j = some i := by
  simp [put]

@[simp] theorem erase_here (X : Plan k r) (j : Fin k) : erase X j j = none := by
  simp [erase]

theorem put_erase {X : Plan k r} {j : Fin k} {i : Fin r} (h : X j = some i) :
    put (erase X j) j i = X := by rw [put,erase,Function.update_idem,← h,Function.update_eq_self]

variable {A : Type*} [AddCommMonoid A]

def sum (c : Fin k → Fin r → A) (X : Plan k r) :=
  ∑ j, ((X j).map (c j)).getD 0

theorem sum_put (c : Fin k → Fin r → A) (X : Plan k r) (j : Fin k) (i : Fin r)
    (hx : X j = none) : sum c (put X j i) = sum c X + c j i := by
  unfold sum
  rw [← add_sum_erase _ _ (mem_univ j),← add_sum_erase _ (fun a ↦ ((X a).map (c a)).getD 0)
    (mem_univ j)]
  simp only [put_here,hx,Option.map_some,Option.getD_some,Option.map_none,Option.getD_none,
    zero_add]
  rw [add_comm]
  refine congrArg (· + c j i) (sum_congr rfl ?_)
  intro a ha
  simp [put,(mem_erase.mp ha).1]

end Plan

namespace Pool

open Plan

variable {G : Type*} {k r : ℕ} (M : Pool G k r)

structure Prefix (t : ℕ) (X : Plan k r) : Prop where
  used : ∀ j, j.val < t → ∃ i, X j = some i ∧ M.allowed j i
  later : ∀ j, t ≤ j.val → X j = none

variable {M} {X : Plan k r} {j : Fin k} {i : Fin r}

theorem Prefix.put (h : M.Prefix j.val X) (hi : M.allowed j i) :
    M.Prefix (j.val + 1) (Plan.put X j i) where
  used a ha := by
    by_cases he : a = j
    · exact ⟨i,by rw [he,put_here],he.symm ▸ hi⟩
    · have : a.val ≠ j.val := fun h ↦ he (Fin.ext h)
      simpa [Plan.put,he] using h.used a (by omega)
  later a ha := by
    have he : a ≠ j := by intro e; subst a; omega
    simpa [Plan.put,he] using h.later a (by omega)

theorem Prefix.erase (h : M.Prefix (j.val + 1) X) :
    M.Prefix j.val (Plan.erase X j) where
  used a ha := by
    have he : a ≠ j := by intro e; subst a; omega
    simpa [Plan.erase,he] using h.used a (by omega)
  later a ha := by
    by_cases he : a = j
    · rw [he,erase_here]
    · have : a.val ≠ j.val := fun h ↦ he (Fin.ext h)
      simpa [Plan.erase,he] using h.later a (by omega)

theorem Prefix.zero (h : M.Prefix 0 X) : X = blank := funext fun a ↦ h.later a (Nat.zero_le _)

theorem Prefix.full_iff : M.Prefix k X ↔ ∀ j, ∃ i, X j = some i ∧ M.allowed j i :=
  ⟨fun h j ↦ h.used j j.isLt,fun h ↦ ⟨fun j _ ↦ h j,fun j hj ↦ (j.isLt.not_ge hj).elim⟩⟩

variable (M) [AddCommGroup G]

def feasible (t : ℕ) (g : G) (X : Plan k r) :=
  M.Prefix t X ∧ Plan.sum M.label X = g

def Best (t : ℕ) (g : G) : Option (Plan k r) → Prop
  | none => ∀ X, ¬ M.feasible t g X
  | some X => M.feasible t g X ∧ ∀ Y, M.feasible t g Y → Plan.sum M.price X ≤ Plan.sum M.price Y

def eligible (D : Records G k r) (j : Fin k) (g : G) (i : Fin r) :=
  M.allowed j i = true ∧ (D (g - M.label j i)).isSome

instance (D : Records G k r) (j : Fin k) (g : G) : DecidablePred (M.eligible D j g) :=
  fun _ ↦ by unfold eligible; infer_instance

def proposal (D : Records G k r) (j : Fin k) (g : G) (i : Fin r) : Plan k r :=
  Plan.put ((D (g - M.label j i)).getD blank) j i

noncomputable def chosen (D : Records G k r) (j : Fin k) (g : G) :=
  cheapest (M.eligible D j g) fun i ↦ Plan.sum M.price (M.proposal D j g i)

noncomputable def step (D : Records G k r) (j : Fin k) : Records G k r :=
  fun g ↦ (M.chosen D j g).map (M.proposal D j g)

variable [DecidableEq G]

noncomputable def records : ℕ → Records G k r
  | 0 => fun g ↦ if g = 0 then some blank else none
  | t+1 => if h : t < k then M.step (records t) ⟨t,h⟩ else records t

theorem records_step (j : Fin k) :
    M.records (j.val+1) = M.step (M.records j.val) j := by rw [records,dite_eq_left j.isLt]

end Pool
end GroupOptimization.Graphic
