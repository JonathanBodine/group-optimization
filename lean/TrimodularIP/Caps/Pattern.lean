import TrimodularIP.Caps.Private

/-! # Forbidden four by four patterns in Claim 7.G -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Caps

open scoped Classical
open Circuits Representatives Sites Sites.Projection Linkage Matrix Finset Function

variable {ι κ τ : Type} [Fintype ι] {n : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ : Fin n → ℤ} {I J S T : Finset ι}
  {u : τ → Fin n → ℝ} {x y z d : Fin n → ℝ}

variable {i j k : ι} {r : κ}

/-- The two universal hits and one omitted site forbid a mark. -/
theorem separated (h : LocalData D F γ I) (hx : Excludes D F γ)
    (hf : Free D I (centered F r)) (hi : Through D F I r i)
    (hj : Through D F I r j) (hk : ¬ Through D F I r k) : ¬ Marked D I {i,j,k} :=
  fun hm ↦ hk ((spans_single h (no_two h hx) hf hi hj).2.2 _ hm)

abbrev Pattern := Matrix (Fin 4) (Fin 4) Bool

abbrev compatible (B : Pattern) : Prop :=
  (∀ i j, i ≠ j → ∃ r, B r i ≠ B r j) ∧
  (∀ r s, r ≠ s → ∃ i, B r i = true ∧ B s i = true) ∧
  (∀ i j k, i ≠ j → i ≠ k → j ≠ k →
    (∃ r, B r i = true ∧ B r j = true ∧ B r k = false) ∨
    (i ≠ 3 ∧ j ≠ 3 ∧ k ≠ 3) ∨
    (∃ r, B r j = true ∧ B r k = true ∧ B r i = false) ∨
    (∃ r, B r i = true ∧ B r k = true ∧ B r j = false))

def signature (B : Pattern) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦ if B i j then 2/3 else -1/3

structure Displays (D : Matrix ι (Fin n) ℤ) (F : Matrix κ (Fin n) ℝ) (I : Finset ι)
    (p : Fin 4 → ι) (R : Fin 4 → κ) (B : Pattern) : Prop where
  inside : ∀ i, p i ∈ I
  free : ∀ a, Free D I (centered F (R a))
  test : ∀ a i, Through D F I (R a) (p i) ↔ B a i = true

variable {p : Fin 4 → ι} {R : Fin 4 → κ} {B : Pattern}

section
open scoped Classical

theorem Displays.triple (A : Displays D F I p R B)
    (h : LocalData D F γ I) (hx : Excludes D F γ)
    (hb : compatible B) (hn : ¬ Marked D I {p 0,p 1,p 2}) :
    TripleFree D I (univ.image p) := by
  intro T ht hm
  obtain ⟨x,y,z,hxy,hxz,hyz,rfl⟩ := card_eq_three.mp hm.1
  obtain ⟨i,_,rfl⟩ := mem_image.mp (ht (show x ∈ ({x,y,z} : Finset ι) by simp))
  obtain ⟨j,_,rfl⟩ := mem_image.mp (ht (show y ∈ ({p i,y,z} : Finset ι) by simp))
  obtain ⟨k,_,rfl⟩ := mem_image.mp (ht (show z ∈ ({p i,p j,z} : Finset ι) by simp))
  have sep (a i j k) (hi : B a i = true) (hj : B a j = true) (hk : B a k = false) :=
    separated h hx (A.free a) ((A.test a i).mpr hi) ((A.test a j).mpr hj)
      (show ¬ Through D F I (R a) (p k) by rw [A.test,hk];decide)
  rcases hb.2.2 i j k (mt (congrArg p) hxy) (mt (congrArg p) hxz) (mt (congrArg p) hyz)
    with ⟨a,h1,h2,h3⟩|⟨hi,hj,hk⟩|⟨a,h1,h2,h3⟩|⟨a,h1,h2,h3⟩
  · exact sep a i j k h1 h2 h3 hm
  · have sub (l : Fin 4) (hl : l ≠ 3) : p l ∈ ({p 0,p 1,p 2} : Finset ι) := by
      fin_cases l <;> simp
      exact (hl rfl).elim
    have hs := insert_subset (sub _ hi) (insert_subset (sub _ hj)
      (singleton_subset_iff.mpr (sub _ hk)))
    exact tripleFreeThree hn _ hs hm
  · apply sep a j k i h1 h2 h3
    rwa [show ({p j,p k,p i} : Finset ι) = {p i,p j,p k} by ext; simp; tauto]
  apply sep a i k j h1 h2 h3
  rwa [show ({p i,p k,p j} : Finset ι) = {p i,p j,p k} by ext; simp; tauto]

theorem Displays.bound [Fintype κ] (A : Displays D F I p R B) (h : LocalData D F γ I)
    (hx : Excludes D F γ) (hb : compatible B) (hn : ¬ Marked D I {p 0,p 1,p 2}) :
    |(signature B).det| ≤ 1 := by
  have hi : Injective p := by
    intro i j he
    by_contra hne
    obtain ⟨a,ha⟩ := hb.1 i j hne
    exact ha (Bool.eq_iff_iff.mpr (by rw [← A.test,← A.test,he]))
  have hs : Intersecting D F I (univ.image R) := by
    constructor
    · intro a ha
      obtain ⟨i,_,rfl⟩ := mem_image.mp ha
      exact A.free _
    intro a ha b hb' hn
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    obtain ⟨j,_,rfl⟩ := mem_image.mp hb'
    obtain ⟨k,h1,h2⟩ := hb.2.1 i j (mt (congrArg R) hn)
    exact ⟨_,A.inside k,(A.test _ _).mpr h1,(A.test _ _).mpr h2⟩
  obtain ⟨c,u,hc,hu,hlo⟩ := simultaneous h hx hs A.inside hi
  have bd := centeredMinor h.rows (selectedJoint h hx hu hc (A.triple h hx hb hn)) R id
  convert bd using 3
  ext i j
  simp only [signature,of_apply,id_eq]
  split
  · next he => exact (universalLift ((A.test _ _).mpr he) (hu.1.lifts _)).symm
  next he => exact (missedAtMinimum h (hu.1.lifts j) (hlo _ (mem_image_of_mem R (mem_univ i)) _)
    (mt (A.test i j).mp he)).symm

end

set_option synthInstance.maxSize 4096

def deletion : Pattern := !![false,true,true,true;
    true,false,true,true;
    true,true,false,true;
    true,true,true,false]

theorem Displays.deletionImpossible [Fintype κ] (A : Displays D F I p R deletion)
    (h : LocalData D F γ I) (hx : Excludes D F γ) : False := by
  have hb : compatible deletion := by
    refine ⟨?_,?_,?_⟩
    · intro i j;fin_cases i <;> fin_cases j <;> decide
    · intro i j;fin_cases i <;> fin_cases j <;> decide
    intro i j k;fin_cases i <;> fin_cases j <;> fin_cases k <;> decide
  have hn := separated h hx (A.free 2) ((A.test 2 0).mpr (by decide))
    ((A.test 2 1).mpr (by decide)) (show ¬ Through D F I (R 2) (p 2) by rw [A.test]; decide)
  have hd := A.bound h hx hb hn
  norm_num [det4,Matrix.det_fin_three,signature,deletion] at hd

def common : Pattern := !![false,true,true,true;
    true,false,true,true;
    true,true,false,true;
    false,false,false,true]

theorem Displays.commonImpossible [Fintype κ] (A : Displays D F I p R common)
    (h : LocalData D F γ I) (hx : Excludes D F γ) : False := by
  have hb : compatible common := by
    refine ⟨?_,?_,?_⟩
    · intro i j;fin_cases i <;> fin_cases j <;> decide
    · intro i j;fin_cases i <;> fin_cases j <;> decide
    intro i j k;fin_cases i <;> fin_cases j <;> fin_cases k <;> decide
  have hn := separated h hx (A.free 2) ((A.test 2 0).mpr (by decide))
    ((A.test 2 1).mpr (by decide)) (show ¬ Through D F I (R 2) (p 2) by rw [A.test]; decide)
  have hd := A.bound h hx hb hn
  norm_num [det4,Matrix.det_fin_three,signature,common] at hd

def middleFirst : Pattern := !![true,false,false,true;
    true,true,false,false;
    true,true,true,true;
    false,true,false,true]

theorem Displays.middleFirstImpossible [Fintype κ] (A : Displays D F I p R middleFirst)
    (h : LocalData D F γ I) (hx : Excludes D F γ) (hn : ¬ Marked D I {p 0,p 1,p 2}) : False := by
  have hb : compatible middleFirst := by
    refine ⟨?_,?_,?_⟩
    · intro i j;fin_cases i <;> fin_cases j <;> decide
    · intro i j;fin_cases i <;> fin_cases j <;> decide
    intro i j k;fin_cases i <;> fin_cases j <;> fin_cases k <;> decide
  have hd := A.bound h hx hb hn
  norm_num [det4,Matrix.det_fin_three,signature,middleFirst] at hd

def middleSecond : Pattern := !![true,false,false,true;
    true,true,true,false;
    false,false,true,true;
    false,true,false,true]

theorem Displays.middleSecondImpossible [Fintype κ] (A : Displays D F I p R middleSecond)
    (h : LocalData D F γ I) (hx : Excludes D F γ) (hn : ¬ Marked D I {p 0,p 1,p 2}) : False := by
  have hb : compatible middleSecond := by
    refine ⟨?_,?_,?_⟩
    · intro i j;fin_cases i <;> fin_cases j <;> decide
    · intro i j;fin_cases i <;> fin_cases j <;> decide
    intro i j k;fin_cases i <;> fin_cases j <;> fin_cases k <;> decide
  have hd := A.bound h hx hb hn
  norm_num [det4,Matrix.det_fin_three,signature,middleSecond] at hd

end GroupOptimization.TrimodularIP.Caps
