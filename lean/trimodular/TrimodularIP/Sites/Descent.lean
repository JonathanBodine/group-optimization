import TrimodularIP.Sites.Clique
import TrimodularIP.Representatives.Descent
import TrimodularIP.Representatives.CircuitLifts

/-!
# Lemma 5.5, descent to a strictly positive price

A coordinate basis of the hidden kernel gives a complementary section.
We descend the bounded signed form by representing its restriction to
this section on visible coordinates. The nonnegative form descends by
a nonnegative representative vanishing on the hidden support.
-/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Sites

open Circuits Representatives Matrix Finset Function
open scoped Classical

variable {ι : Type} [Fintype ι] {V : Submodule ℝ (ι → ℝ)}

namespace Selection

variable {S B : Set ι} {a g h q : ι → ℤ} {J T : Finset ι} {j : ℤ}

theorem cut_project (hc : CoordBasis (inside V S) B) (_hB : B ⊆ S) :
    project (inside V Bᶜ) S = project V S := by
  apply le_antisymm
  · intro x hx
    obtain ⟨y,hy,he⟩ := mem_project.mp hx
    exact mem_project.mpr ⟨y,(mem_inside.mp hy).1,he⟩
  intro x hx
  obtain ⟨y,hy,rfl⟩ := mem_project.mp hx
  choose p hp he hz using (fun i : B ↦ hc.col i i.property)
  let w := ∑ i : B, y i • realVec (p i)
  have hw : w ∈ inside V S := Submodule.sum_mem _ fun i _ ↦
    Submodule.smul_mem _ _ (hp i).elementary.mem
  obtain ⟨hm,hs⟩ := mem_inside.mp hw
  refine mem_project.mpr ⟨y-w, mem_inside.mpr ⟨V.sub_mem hy hm, ?_⟩,
    by rw [hide_sub,hide_eq_zero.mpr hs,sub_zero]⟩
  intro i hi hi'
  apply hi
  rw [Pi.sub_apply,sub_eq_zero]
  unfold w
  rw [Finset.sum_apply,sum_eq_single (⟨i,hi'⟩ : B)]
  · simpa using (show y i = y i * (p ⟨i,hi'⟩ i : ℝ) by rw [he ⟨i,hi'⟩]; simp)
  · intro k _ hk
    simp [hz k i hi' (fun he ↦ hk (Subtype.ext he.symm))]
  · simp

/-- One visible integral row evaluates on a circuit lift for every
signed projected circuit and on a lattice lift for every lattice vector. -/
theorem descend_row (hv : UnitSpace V) (S : Set ι) (h : ι → ℤ) :
    ∃ h' : ι → ℤ,
      (∀ q, Circuit (project V S) q → ∃ p, Circuit V p ∧ hide S p = q ∧ h' ⬝ᵥ q = h ⬝ᵥ p) ∧
      (∀ q, realVec q ∈ project V S → ∃ p, realVec p ∈ V ∧ hide S p = q ∧ h' ⬝ᵥ q = h ⬝ᵥ p) := by
  have hs : Separates (inside V S) S := by
    intro x hx he
    ext i
    by_contra hn
    exact hn (he i ((mem_inside.mp hx).2 hn))
  obtain ⟨B,hB,hc⟩ := chooseBasis (unit_inside hv S) hs
  have eq := cut_project hc hB
  let W := inside V Bᶜ
  have hz (x) (hx : x ∈ inside W S) : realVec h ⬝ᵥ x = 0 := by
    obtain ⟨hw,hs⟩ := mem_inside.mp hx
    obtain ⟨hm,hz⟩ := mem_inside.mp hw
    have he := hc.sep x (mem_inside.mpr ⟨hm,hs⟩) (fun i hi ↦ by
      by_contra hn; exact hz hn hi)
    rw [he,dotProduct_zero]
  obtain ⟨h',hide',he⟩ := visibleRow (unit_inside hv Bᶜ) hz
  have read (p : ι → ℤ) (hp : realVec p ∈ W) : h' ⬝ᵥ hide S p = h ⬝ᵥ p := by
    rw [dot_hide hide']
    exact Int.cast_injective (α := ℝ) (by rw [← realVec_dot,← realVec_dot,he _ hp])
  refine ⟨h',?_,?_⟩
  · intro q hq
    obtain ⟨p,hp,rfl⟩ := project_lift (unit_inside hv Bᶜ) (S := S) (eq.symm ▸ hq)
    exact ⟨p,circuit_inside hp,rfl,read p hp.elementary.mem⟩
  · intro q hq
    obtain ⟨p,hp,rfl⟩ := latticeLift (unit_inside hv Bᶜ) (S := S) (eq.symm ▸ hq)
    exact ⟨p,(mem_inside.mp hp).1,rfl,read p hp⟩

/-- A coordinate face captures exactly the zero set of a nonnegative
form on the nonnegative cone. -/
theorem zero_face (V : Submodule ℝ (ι → ℝ)) (f : ι → ℝ)
    (hn : ∀ x ∈ V, 0 ≤ x → 0 ≤ f ⬝ᵥ x) :
    ∃ S : Set ι, ∀ x, 0 ≤ x → (x ∈ inside V S ↔ x ∈ V ∧ f ⬝ᵥ x = 0) := by
  obtain ⟨a,ha,he⟩ := nonneg_dual (row f) hn
  refine ⟨{i | a i = 0},fun x hx ↦ ?_⟩
  rw [mem_inside]
  refine and_congr_right fun hv ↦ ?_
  change _ ↔ row f x = 0
  rw [← he _ hv,dotProduct,sum_eq_zero_iff_of_nonneg (fun i _ ↦ mul_nonneg (ha i) (hx i))]
  constructor
  · intro hs i _
    by_cases hi : x i = 0
    · simp [hi]
    · simp [show a i = 0 from hs hi]
  · intro hz i hi
    exact (mul_eq_zero.mp (hz i (mem_univ _))).resolve_right hi

theorem cover (W : Submodule ℝ (ι → ℝ)) :
    ∃ x ∈ W, 0 ≤ x ∧ ∀ y ∈ W, 0 ≤ y → support y ⊆ support x := by
  let A := {i | ∃ y ∈ W, 0 ≤ y ∧ y i ≠ 0}
  choose y hy hp hn using (fun i : A ↦ i.property)
  refine ⟨∑ i : A, y i, W.sum_mem (fun i _ ↦ hy i),sum_nonneg (fun i _ ↦ hp i), ?_⟩
  intro z hz hz' i hi
  let j : A := ⟨i,z,hz,hz',hi⟩
  rw [mem_support,Finset.sum_apply]
  exact (lt_of_lt_of_le (lt_of_le_of_ne (hp j i) (Ne.symm (hn j)))
    (single_le_sum (f := fun k ↦ y k i) (fun k _ ↦ hp k i) (mem_univ j))).ne'

def Dom (V : Submodule ℝ (ι → ℝ)) (g : ι → ℤ) (t : ℝ) (T : Finset ι) : Prop :=
  ∀ x ∈ V, 0 ≤ x → t * ∑ i ∈ T, x i ≤ realVec g ⬝ᵥ x

structure Data (V : Submodule ℝ (ι → ℝ)) (J : Finset ι) (g h : ι → ℤ) : Prop where
  unit : UnitSpace V
  pos : ∀ x ∈ V, 0 ≤ x → 0 ≤ realVec g ⬝ᵥ x
  res : ∀ q, Circuit V q → 0 ≤ q → (g ⬝ᵥ q) % 3 ≠ 2
  one : ∀ q, Circuit V q → 0 ≤ q → 0 < ∑ i ∈ J, q i → g ⬝ᵥ q ≠ 1
  cong : ∀ q, realVec q ∈ V → (3 : ℤ) ∣ g ⬝ᵥ q - h ⬝ᵥ q
  signed : ∀ q, Circuit V q → |h ⬝ᵥ q| ≤ 3

theorem Data.mono (D : Data V J g h) (ht : T ⊆ J) : Data V T g h :=
  { D with one := fun q hq hp hs ↦ D.one q hq hp (hs.trans_le (sum_le_sum_of_subset_of_nonneg ht (fun i _ _ ↦ hp i))) }

theorem Dom.circuit (hd : Dom V g j T) (hq : Circuit V q) (hp : 0 ≤ q) :
    j * ∑ i ∈ T, q i ≤ g ⬝ᵥ q := by
  have := hd _ hq.elementary.mem (fun i ↦ by simpa using hp i)
  rw [realVec_dot] at this
  simp only [realVec_apply] at this
  exact_mod_cast this



theorem of_circuits (hv : UnitSpace V) (hr : ∀ q, Circuit V q → 0 ≤ q →
    j * ∑ i ∈ T, q i ≤ g ⬝ᵥ q) : Dom V g j T := by
  intro w hw hw'
  let f := row (realVec g - (j : ℝ) • marks T)
  have hf (q) (hq : Circuit V q) (hp : 0 ≤ q) : 0 ≤ f (realVec q) := by
    change 0 ≤ (realVec g - (j : ℝ) • marks T) ⬝ᵥ _
    rw [sub_dotProduct,realVec_dot,smul_dotProduct,smul_eq_mul,marks_dot,sub_nonneg]
    simp only [realVec_apply]
    exact_mod_cast hr q hq hp
  have := cone_nonneg hv.stable f hf w hw hw'
  change 0 ≤ (realVec g - (j : ℝ) • marks T) ⬝ᵥ w at this
  rwa [sub_dotProduct,smul_dotProduct,smul_eq_mul,marks_dot,sub_nonneg] at this

theorem Data.descend (D : Data V T g h) (hj : 1 ≤ j) (hd : Dom V g j T) :
    ∃ (W : Submodule ℝ (ι → ℝ)) (a b : ι → ℤ), Data W T a b ∧ Dom W a j T ∧
      (∀ q, Circuit W q → 0 ≤ q → 1 ≤ a ⬝ᵥ q) ∧
      ∀ P ⊆ T, ∀ t, Dom W a t P → Dom V g t P := by
  obtain ⟨Z,hZ⟩ := zero_face V (realVec g) D.pos
  obtain ⟨x,hx,hp,hmax⟩ := cover (inside V Z)
  obtain ⟨hV,hzero⟩ := (hZ x hp).mp hx
  let S := support x
  let W := project V S
  have hT (i : ι) (hi : i ∈ T) : i ∉ S := by
    have hle := hd x hV hp
    rw [hzero] at hle
    have h := single_le_sum (f := x) (fun k _ ↦ hp k) hi
    have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
    intro hn
    exact hn (le_antisymm (h.trans (nonpos_of_mul_nonpos_right hle
      (by linarith : (0 : ℝ) < j))) (hp _))
  obtain ⟨a,ha,he⟩ := integral_nonneg_dual D.unit.dual D.pos
  have hz (i) (hi : i ∈ S) : a i = 0 := by
    have h := (sum_eq_zero_iff_of_nonneg (s := univ)
      (fun i _ ↦ mul_nonneg (show 0 ≤ realVec a i by simpa using ha i) (hp i))).mp
        ((he x hV).trans hzero) i (mem_univ _)
    simpa using (mul_eq_zero.mp h).resolve_right hi
  have hread (q : ι → ℤ) (hq : realVec q ∈ V) : a ⬝ᵥ hide S q = g ⬝ᵥ q := by
    rw [dot_hide hz]
    exact Int.cast_injective (α := ℝ) (by rw [← realVec_dot, ← realVec_dot, he _ hq])
  obtain ⟨b,hb,hb'⟩ := descend_row D.unit S h
  have lift (q) (hq : Circuit W q) (hn : 0 ≤ q) :
      ∃ p, Circuit V p ∧ 0 ≤ p ∧ hide S p = q ∧ a ⬝ᵥ q = g ⬝ᵥ p := by
    obtain ⟨p,hh,rfl,hhp⟩ := nonnegativeLift D.unit hV hp hq
    refine ⟨p,hh,fun i ↦ ?_,rfl,hread _ hh.elementary.mem⟩
    by_cases hi : i ∈ S
    · exact hhp i hi
    · rw [← hide_of_notMem p hi]; exact hn i
  have hn (w : ι → ℝ) (_ : w ∈ W) (hw : 0 ≤ w) : 0 ≤ realVec a ⬝ᵥ w :=
    sum_nonneg (fun i _ ↦ mul_nonneg (by simpa using ha i) (hw i))
  have ht (p : ι → ℤ) : ∑ i ∈ T, hide S p i = ∑ i ∈ T, p i :=
    sum_congr rfl fun i hi ↦ hide_of_notMem p (hT i hi)
  refine ⟨W,a,b,⟨unit_project D.unit S,hn,?_,?_,?_,?_⟩,?_,?_,?_⟩
  · intro q hq hp
    obtain ⟨p,hc,hn,_,hr⟩ := lift q hq hp
    rw [hr]
    exact D.res p hc hn
  · intro q hq hp hs
    obtain ⟨p,hc,hn,rfl,hr⟩ := lift q hq hp
    rw [hr]
    rw [ht] at hs
    exact D.one p hc hn hs
  · intro q hq
    obtain ⟨p,hh,rfl,hh'⟩ := hb' q hq
    rw [hread p hh, hh']
    exact D.cong p hh
  · intro q hq
    obtain ⟨p,hh,_,hh'⟩ := hb q hq
    rw [hh']
    exact D.signed p hh
  · apply of_circuits (unit_project D.unit S)
    intro q hq hp
    obtain ⟨p,hc,hn,rfl,hr⟩ := lift q hq hp
    rw [ht,hr]
    exact hd.circuit hc hn
  · intro q hq hp
    obtain ⟨p,hc,hn,rfl,hr⟩ := lift q hq hp
    rw [hr]
    have hp' : 0 ≤ realVec p := fun i ↦ by simpa using hn i
    have hh := D.pos _ hc.elementary.mem hp'
    by_contra hz'
    have hz'' : realVec g ⬝ᵥ realVec p = 0 := by
      rw [realVec_dot] at hh ⊢
      have hh' : 0 ≤ g ⬝ᵥ p := by exact_mod_cast hh
      exact_mod_cast (show g ⬝ᵥ p = 0 by omega)
    exact hq.elementary.ne (by
      rw [← hide_realVec]
      exact hide_eq_zero.mpr (hmax _ ((hZ _ hp').mpr ⟨hc.elementary.mem,hz''⟩) hp'))
  · intro P hP t hdom v hv hv'
    have h := hdom _ (hide_mem S hv) (hide_nonneg S hv')
    have heq : realVec a ⬝ᵥ hide S v = realVec a ⬝ᵥ v := by
      refine sum_congr rfl fun i _ ↦ ?_
      by_cases hi : i ∈ S
      · simp [hz i hi]
      · rw [hide_of_notMem v hi]
    rwa [heq, he v hv, sum_congr rfl (g := v)
      (fun i hi ↦ hide_of_notMem v (hT i (hP hi)))] at h

end Selection
end GroupOptimization.TrimodularIP.Sites
