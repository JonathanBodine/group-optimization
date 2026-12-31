import GeneralDeltaChallenges.LaminarSplits

/-! # Restriction and complementation of compatible splits -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Laminar

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair

variable {I J L K : Type} {A B C D X Y Z : Set I} {P Q : Set (Set I)}
    {R S T : Set J} {f g h : J → Bits I} {i j l : J} {x y z : I} {m n k r t : ℕ}

theorem constant.restrict {a : Bits I} (h : constant a A) (sub : B ⊆ A) : constant a B :=
  fun _ hx _ hy ↦ h _ (sub hx) _ (sub hy)

theorem active.pair (h : active f i A) : ∃ x ∈ A, ∃ y ∈ A, f i x ≠ f i y := by
  unfold active constant at h
  push Not at h
  exact h

theorem active.mono (h : active f i A) (sub : A ⊆ B) : active f i B :=
  fun no ↦ h (no.restrict sub)

theorem compatible.restrict (c : compatible f R A) (sub : S ⊆ R) (inc : B ⊆ A) :
    compatible f S B := by
  intro i hi j hj full
  apply c i (sub hi) j (sub hj)
  intro a b
  obtain ⟨x,hx,h⟩ := full a b
  exact ⟨x,inc hx,h⟩

theorem flips.restrict (c : flips f g R P) (sub : S ⊆ R) (inc : Q ⊆ P) :
    flips f g S Q := fun i hi A ha ↦ c i (sub hi) A (inc ha)

theorem localFit.restrict (c : localFit f R P) (sub : S ⊆ R) (inc : Q ⊆ P) :
    localFit f S Q := by
  intro T ts num
  obtain ⟨g,fg,good⟩ := c T (ts.trans sub) num
  exact ⟨g,fg.restrict Set.Subset.rfl inc,good.restrict Set.Subset.rfl (Set.sUnion_mono inc)⟩

theorem flips.agree (c : flips f g R P) (hi : i ∈ R) (ha : A ∈ P) (hx : x ∈ A) (hy : y ∈ A) :
    f i x = f i y ↔ g i x = g i y := by
  have eq : f i x - g i x = f i y - g i y := c i hi A ha x hx y hy
  constructor
  · intro e
    rw [e] at eq
    exact sub_right_inj.mp eq
  intro e
  rw [e] at eq
  exact sub_left_inj.mp eq

theorem flips.active_iff (c : flips f g R P) (hi : i ∈ R) (ha : A ∈ P) :
    active f i A ↔ active g i A :=
  not_congr (forall_congr' fun _ ↦ forall_congr' fun hx ↦ forall_congr' fun _ ↦
    forall_congr' fun hy ↦ c.agree hi ha hx hy)

theorem flips.compatible_iff (c : flips f g R {A}) :
    compatible f R A ↔ compatible g R A := by
  have step {f g : J → Bits I} (c : flips f g R {A}) (good : compatible f R A) :
      compatible g R A := by
    intro i hi j hj full
    obtain ⟨x,hx,_⟩ := full 0 0
    apply good i hi j hj
    intro a b
    obtain ⟨y,hy,u,v⟩ := full (a - (f i x - g i x)) (b - (f j x - g j x))
    have ei : f i y - g i y = f i x - g i x := c i hi A rfl y hy x hx
    have ej : f j y - g j y = f j x - g j x := c j hj A rfl y hy x hx
    rw [← ei,eq_sub_iff_add_eq] at u
    rw [← ej,eq_sub_iff_add_eq] at v
    exact ⟨y,hy,by rw [← u]; abel,by rw [← v]; abel⟩
  refine ⟨step c,step ?_⟩
  intro i hi X hX x hx y hy
  rw [← neg_sub,Pi.neg_apply,Pi.neg_apply,c i hi X hX x hx y hy]

end GroupOptimization.GeneralDeltaIP.Laminar
