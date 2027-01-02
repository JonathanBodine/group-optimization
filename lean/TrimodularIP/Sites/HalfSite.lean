import TrimodularIP.Sites.Global
import TrimodularIP.Sites.UnhitSelect

/-! # Half of a hit site is a projected vertex under H1 -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Sites

open Circuits Representatives Matrix Finset Function
open scoped Classical

variable {ι : Type} [Fintype ι] {V : Submodule ℝ (ι → ℝ)}

namespace Projection

variable {κ : Type} {n : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ f H Y : Fin n → ℤ} {I J : Finset ι}
  {M η : ℝ}

variable {S U : Finset ι} {i j : ι} {r : Fin n → ℤ} {x y : Fin n → ℝ}

variable [Fintype κ] {q t : Index ι κ → ℤ} {P : Form n}

open GroupOptimization.TrimodularIP.Positive

variable {v d : Fin n → ℝ} {p l : ι} {a : ι ⊕ κ} {z : ι ⊕ κ → ℤ}

variable {h : LocalData D F γ I} {u w : ι → ℝ}

def halfSite (p : ι) : ι → ℝ := Pi.single p (1/2:ℝ)

omit [Fintype ι] in
theorem half_here (p : ι) : halfSite p p = 1/2 := by simp [halfSite]

omit [Fintype ι] in
theorem half_away (hi : i ≠ p) : halfSite p i = 0 := by simp [halfSite,hi]

theorem half_feasible (h : LocalData D F γ I) (hp : p ∈ I) :
    Feasible D F I (halfSite p) := by
  rw [feasible_iff h]
  intro q hq
  rw [halfSite,dotProduct_single]
  rcases levels h hq ⟨p,hp⟩ with hb|hb|hb|hb
  · linarith [normal_zero h hq hb p]
  · rcases normal_hit h hq hb hp with e|e <;> linarith
  · rw [normal_in h _ hp]
    linarith [two_thirds h hq hb ⟨p,hp⟩]
  linarith [(abs_le.mp (normal_bound h hq p)).2]

theorem half_tight (h : LocalData D F γ I) (hp : p ∈ I)
    (hq : Cancellation D F I q) (hb : 0 < beta q)
    (ht : normal h q ⬝ᵥ halfSite p = beta q) :
    beta q = 1/3 ∧ p ∈ hitSet h q := by
  rw [halfSite,dotProduct_single] at ht
  rcases levels h hq ⟨p,hp⟩ with he|he|he|he
  · linarith
  · exact ⟨he,mem_filter.mpr ⟨hp,by linarith⟩⟩
  all_goals linarith [(abs_le.mp (normal_bound h hq p)).2]

theorem half_projected (h : LocalData D F γ I) (hp : p ∈ I) (hit : Hit h {p}) :
    ProjectedVertex D F Set.univ I (halfSite p) := by
  obtain ⟨_,q,hq,hb,hh⟩ := (hit_def _ _).mp hit
  have hg := hh _ (mem_singleton_self p)
  intro x y hx hy _ _ he
  have hz (i) (hi : i ∈ I) (hn : i ≠ p) :
      (realMat D *ᵥ x) i = 0 ∧ (realMat D *ᵥ y) i = 0 := by
    have e := he i hi
    rw [half_away hn] at e
    constructor <;> linarith [(hx.1 i).1,(hy.1 i).1]
  have upper (v : Fin n → ℝ) (hv : InQ3 D F v)
      (ho : ∀ i ∈ I, i ≠ p → (realMat D *ᵥ v) i = 0) :
      (realMat D *ᵥ v) p ≤ 1/2 := by
    have hu : Over D I v (Pi.single p ((realMat D *ᵥ v) p)) := by
      intro i hi
      by_cases hn : i = p
      · simp [hn]
      simp [hn,ho i hi hn]
    have ht := (feasible_iff h _).mp
      (show Feasible D F I (realMat D *ᵥ v) from ⟨_,hv,fun _ _ ↦ rfl⟩) q hq
    rw [over_dot h hu,dotProduct_single,hg,hb] at ht
    linarith
  intro i hi
  by_cases hn : i = p
  · subst i
    have ha := he p hp
    rw [half_here] at ha ⊢
    linarith [upper x hx (fun i hi hn ↦ (hz i hi hn).1),
      upper y hy (fun i hi hn ↦ (hz i hi hn).2)]
  exact (hz i hi hn).1.trans (half_away hn).symm

theorem half_chart (h : LocalData D F γ I) (hp : p ∈ I) (hit : Hit h {p}) :
    ∃ v, Chart D F γ v 2 ∧ Over D I v (halfSite p) := by
  obtain ⟨v,hv,ho⟩ := project_vertex h (half_feasible h hp) (half_projected h hp hit)
  have he := (ho p hp).trans (half_here p)
  obtain ⟨m,hc⟩ := chart_exists h.rows hv (by
    rintro ⟨r,rfl,_⟩
    rw [← realVec_mulVec,realVec_apply] at he
    have : (2:ℤ) * (D *ᵥ r) p = 1 := by exact_mod_cast (show 2 * ((D *ᵥ r) p : ℝ) = 1 by linarith)
    omega)
  rcases hc.prime with rfl|rfl
  · exact ⟨v,hc,ho⟩
  obtain ⟨k,hk⟩ := hc.grid (.inl p)
  rw [read_old,he] at hk
  norm_num at hk
  have : (2:ℤ) * k = 3 := by exact_mod_cast (show 2 * (k:ℝ) = 3 by linarith)
  omega


end Projection
end GroupOptimization.TrimodularIP.Sites
