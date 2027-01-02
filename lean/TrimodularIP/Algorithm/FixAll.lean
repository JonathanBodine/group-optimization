import TrimodularIP.Algorithm.FixRow

/-!
# Successive bit fixing, Theorem 3.6 Step 3
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.UnitBox

open Matrix Circuits Finset
open scoped Classical

variable {ι : Type} {n : ℕ} {X : UnitBox ι n}
  {ℓ : Fin n → ℤ} {t : ℤ} {T : ℕ}

variable {test : UnitBox ι n → ℤ → ℕ → Bool} {R : ℕ} {Y Z : UnitBox ι n}

/-- Properties shared by one and several steps, even during a failed trial. -/
structure Fixing (ℓ : Fin n → ℤ) (t : ℤ) (T : ℕ) (X Y : UnitBox ι n) : Prop where
  valid : Admissible Y
  prev : X.fixed ⊆ Y.fixed
  back : ∀ x, Y.Qualifies ℓ t x → X.Qualifies ℓ t x
  exactTrial : ∀ R, WeightBoundAt R → (R ≤ T ∨ Nat.card ι ≤ T) →
    (∃ x, X.Qualifies ℓ t x) → ∃ x, Y.Qualifies ℓ t x

theorem Fixing.refl (h : Admissible X) : Fixing ℓ t T X X :=
  ⟨h,Set.Subset.rfl,fun _ ↦ id,fun _ _ _ ↦ id⟩

theorem Fixing.trans (h : Fixing ℓ t T X Y) (g : Fixing ℓ t T Y Z) :
    Fixing ℓ t T X Z :=
  ⟨g.valid,h.prev.trans g.prev,fun x hx ↦ h.back x (g.back x hx),
   fun R hr ht hx ↦ g.exactTrial R hr ht (h.exactTrial R hr ht hx)⟩

def fixNext (test : UnitBox ι n → ℤ → ℕ → Bool) (t : ℤ) (T : ℕ)
    (X : UnitBox ι n) (i : ι) : UnitBox ι n :=
  if i ∈ X.fixed then X
  else X.fixRow i (!(test (X.fixRow i false) t T))

theorem fixNext_spec (h : X.Admissible) (hq : GoodTest ℓ test) (i : ι) :
    Fixing ℓ t T X (fixNext test t T X i) ∧ i ∈ (fixNext test t T X i).fixed := by
  unfold fixNext
  split
  · rename_i hi
    exact ⟨.refl h,hi⟩
  rename_i hi
  refine ⟨⟨fixRow_admissible h _ _,fun _ hj ↦ Or.inr hj,?_,?_⟩,Or.inl rfl⟩
  · intro x hx
    exact ⟨((fixRow_iff hi _ _).mp hx.1).1,hx.2⟩
  intro R hr ht hx
  have he := hq _ (fixRow_admissible h i false) t T
  by_cases ha : test (X.fixRow i false) t T = true
  · rw [ha]
    exact he.2 R hr ht ha
  rw [Bool.eq_false_iff.mpr ha]
  obtain ⟨x,hx,hc⟩ := hx
  rcases integer_bit hx i with hb|hb
  · exact (ha (he.1 ⟨x,(fixRow_iff hi false _).mpr ⟨hx,by simp [slack_bits,hb]⟩,hc⟩)).elim
  · exact ⟨x,(fixRow_iff hi true _).mpr ⟨hx,by simp [slack_bits,hb]⟩,hc⟩

def fixList (test : UnitBox ι n → ℤ → ℕ → Bool) (t : ℤ) (T : ℕ)
    (X : UnitBox ι n) (L : List ι) : UnitBox ι n :=
  L.foldl (fixNext test t T) X

theorem fixList_spec (h : X.Admissible) (hq : GoodTest ℓ test) (L : List ι) :
    Fixing ℓ t T X (fixList test t T X L) ∧
    ∀ i ∈ L, i ∈ (fixList test t T X L).fixed := by
  induction L generalizing X with
  | nil => exact ⟨.refl h,by simp⟩
  | cons i L ih =>
    obtain ⟨hy,hi⟩ := fixNext_spec (t := t) (T := T) h hq i
    obtain ⟨hz,hL⟩ := ih hy.valid
    refine ⟨hy.trans hz,fun j hj ↦ ?_⟩
    rcases List.mem_cons.mp hj with rfl|hj
    · exact hz.prev hi
    exact hL j hj

variable [Fintype ι]

def fixAll (test : UnitBox ι n → ℤ → ℕ → Bool) (t : ℤ) (T : ℕ)
    (X : UnitBox ι n) : UnitBox ι n :=
  fixList test t T X univ.toList

theorem fixAll_spec (h : X.Admissible) (hq : GoodTest ℓ test) :
    Fixing ℓ t T X (fixAll test t T X) ∧ ∀ i, i ∈ (fixAll test t T X).fixed := by
  obtain ⟨h₁,h₂⟩ := fixList_spec (t := t) (T := T) h hq univ.toList
  exact ⟨h₁,fun i ↦ h₂ i (by simp)⟩

end GroupOptimization.TrimodularIP.UnitBox
