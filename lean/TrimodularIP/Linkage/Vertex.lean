import TrimodularIP.Linkage.Descending
import TrimodularIP.Linkage.Direction

/-! # The vertex case of the bordered minors lemma -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Linkage

open Circuits Representatives Sites Sites.Projection Matrix Finset Function
open scoped Classical

variable {ι κ τ : Type} [Fintype ι] {n : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ r : Fin n → ℤ} {I J S T : Finset ι}
  {x y z d : Fin n → ℝ} {i j a b : ι} {P c : Form n}

variable {p : τ → ι} {u : τ → Fin n → ℝ} {B : Set ι} {w : B → Fin n → ℝ}
  {s t : τ} {K : Finset τ}

variable [Fintype τ]

def Vertex (D : Matrix ι (Fin n) ℤ) (p : τ → ι) (u : τ → Fin n → ℝ) :=
  ∀ y, Fixed D (pinned D p u) y → y = 0

structure Witness (D : Matrix ι (Fin n) ℤ) (I : Finset ι) (c : Form n)
    (p : τ → ι) (u : τ → Fin n → ℝ) (K : Finset τ) (d : Fin n → ℝ) : Prop where
  edge : Edge D p u d
  improves : Improves D I c u d
  hits : ∀ s ∈ K, Touches D u d s
  joint : Vertex D p u → Joint D (attachDir (-d) u)
  fixed : ¬ Vertex D p u → Fixed D (pinned D p u) d

theorem Tests.vertexCase (h : Tests D I c p u K) (hm : LocalData D F γ I)
    (hv : Vertex D p u) (hno : ¬ Optimal D I c (∑ t, u t)) :
    ∃ d, Witness D I c p u K d := by
  let Z := {i | CommonZero D u i}
  let R : (Fin n → ℝ) →ₗ[ℝ] (Z → ℝ) := LinearMap.pi fun i ↦ position D i.val
  have hinj : ∀ z ∈ kernel D I, R z = 0 → z = 0 := by
    intro z hz he
    apply hv
    rintro i (⟨k,rfl⟩|hi)
    · exact mem_kernel.mp hz _ (h.inside k)
    exact congrFun he (⟨i,hi⟩ : Z)
  unfold Optimal at hno
  push Not at hno
  obtain ⟨y,hy,hy',hc⟩ := hno
  have ex : ∃ d ∈ kernel D I, 0 < c d ∧ R d ≤ 0 := by
    refine ⟨_,(kernel D I).neg_mem hy',by simpa using sub_pos.mpr hc,?_⟩
    intro i
    change position D i.val _ ≤ 0
    rw [neg_sub,map_sub,sub_nonpos,map_sum,sum_eq_zero (fun k _ ↦ i.property k)]
    exact hy i.val
  obtain ⟨d,hd,hc',hr,⟨k,hk⟩,hline⟩ := descending hinj ex
  have he : Edge D p u d := by
    refine ⟨h.unit hm,fun t ↦ mem_kernel.mp hd _ (h.inside t),fun z hz hzero ↦ ?_⟩
    apply hline
    · refine mem_kernel.mpr fun i hi ↦ ?_
      by_cases hp : i ∈ Set.range p
      · obtain ⟨t,rfl⟩ := hp
        exact hz t
      have hzi : CommonZero D u i := fun t ↦ (h.site hm hi t).trans
        (ite_eq_right (fun he ↦ hp ⟨t,he.symm⟩))
      exact hzero i hzi (mem_kernel.mp hd i hi)
    intro i hi hdi
    exact hi (hzero i.val i.property hdi)
  have him : Improves D I c u d := ⟨hd,hc',fun i hi ↦ hr ⟨i,hi⟩⟩
  have hk' : position D k.val d = -1 := hk
  have hp : Pivot D (-d) k.val := by
    refine ⟨by simp [hk'],fun y hy hz ↦ ?_⟩
    obtain ⟨t,rfl⟩ := he.line y (fun j ↦ hy _ (by simp [he.kernel]))
      (fun j _ hj ↦ hy j (by simp [hj]))
    simp [hk'] at hz
    simp [hz]
  exact ⟨d,he,him,fun _ hs ↦ h.touches hm him (.inr hp) hs,
    fun _ ↦ he.joint k.property hk',fun hn ↦ (hn hv).elim⟩

end GroupOptimization.TrimodularIP.Linkage
