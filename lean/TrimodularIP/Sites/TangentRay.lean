import TrimodularIP.Sites.Leaves

/-! # Primitive tangent summands and inherited equalities -/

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

structure TangentRay (D : Matrix ι (Fin n) ℤ) (F : Matrix κ (Fin n) ℝ)
    (v d : Fin n → ℝ) : Prop where
  witness : ∃ z, Circuit (T D F v).range z ∧ T D F v d = realVec z ∧ 0 ≤ z

theorem decompose_tangent {m : ℤ} (hc : Chart D F γ v m) (hd : 0 ≤ T D F v d) :
    ∃ (k : ℕ) (r : Fin k → Fin n → ℝ) (w : Fin k → ℝ),
      (∀ i, TangentRay D F v (r i) ∧ 0 < w i ∧ support (T D F v (r i)) ⊆ support (T D F v d)) ∧
      (∑ i, w i • r i) = d := by
  obtain ⟨l,hl⟩ := decomposition hc.unit.stable (show T D F v d ∈ (T D F v).range from ⟨_,rfl⟩)
  have ht (i : Fin l.length) := hl.terms (l.get i) (l.get_mem i)
  choose r hr using fun i ↦ (ht i).2.1.elementary.mem
  refine ⟨l.length,r,fun i ↦ (l.get i).weight,fun i ↦
    ⟨⟨_,(ht i).2.1,hr i,nonneg_of_conforms hd (ht i).2.2⟩,(ht i).1,?_⟩,?_⟩
  · rw [hr]
    exact (ht i).2.2.subset
  apply hc.injective
  rw [map_sum,← hl.sum]
  have hs : total l = ∑ i : Fin l.length, (l.get i).value := by
    have he := congrArg (fun xs ↦ total xs) (List.ofFn_get l)
    simpa only [total,List.map_ofFn,List.sum_ofFn,comp_def] using he.symm
  rw [hs]
  apply sum_congr rfl
  intro i _
  rw [map_smul,hr]
  rfl

theorem TangentRay.admitted (hr : TangentRay D F v d)
    (h : LocalData D F γ I) {m : ℤ} (hc : Chart D F γ v m) (he : Over D I v u) :
    Admitted h u (realMat D *ᵥ d) := by
  obtain ⟨_,hz,hd,hn⟩ := hr.witness
  exact tight_direction h hc he hz hd hn

theorem TangentRay.binary (hr : TangentRay D F v d)
    {m : ℤ} (hc : Chart D F γ v m) (hi : (realMat D *ᵥ v) i = 0) :
    (realMat D *ᵥ d) i = 0 ∨ (realMat D *ᵥ d) i = 1 := by
  obtain ⟨z,hz,hd,hn⟩ := hr.witness
  rw [← T_old (F := F) hi,hd,realVec_apply]
  have hb := abs_le.mp (hc.unit.unit z hz (.inl i))
  have h0 : 0 ≤ z (.inl i) := hn _
  rcases (show z (.inl i) = 0 ∨ z (.inl i) = 1 by omega) with e|e <;> simp [e]

theorem TangentRay.bound (hr : TangentRay D F v d)
    (hc : Chart D F γ v 3) (i : ι) : |(realMat D *ᵥ d) i| ≤ 1 := by
  obtain ⟨_,hz,hd,_⟩ := hr.witness
  exact hc.one_bound hz hd (.inl i)

theorem TangentRay.step (hr : TangentRay D F v d) :
    LatticeStep (T D F v d) := by
  obtain ⟨z,_,hd,_⟩ := hr.witness
  exact ⟨z,hd.symm⟩

theorem TangentRay.weight_lower (hr : TangentRay D F v d)
    (h : LocalData D F γ I) (hex : Excludes D F γ) (hc : Chart D F γ v 3)
    (hw : wt D I v = 1) (hp : 0 < wt D I d) : 2 ≤ wt D I d := by
  obtain ⟨a,s,ha⟩ := oriented_exists h hc hw
  obtain ⟨t,ht⟩ := step_character h hc hw ha hr.step
  obtain ⟨k,hk⟩ := slope_integral hc hr.step a s
  have he : wt D I d = ((3*t-k:ℤ):ℝ) := by push_cast;linarith
  obtain ⟨z,hz,hd,hn⟩ := hr.witness
  have nn : 0 ≤ T D F v d := by
    rw [hd]
    exact fun j ↦ by simpa using (show 0 ≤ z j from hn j)
  have hne := forbidden h hex hc hw hz hd nn 0
  norm_num at hne
  rw [he] at hp hne ⊢
  have h1 : (0:ℤ) < 3*t-k := by exact_mod_cast hp
  have h2 : 3*t-k ≠ (1:ℤ) := by exact_mod_cast hne
  exact_mod_cast (show 2 ≤ 3*t-k by omega)

theorem positive_summand (h : LocalData D F γ I) {m : ℤ} (hc : Chart D F γ v m)
    (he : Over D I v u) (hw : Admitted h u w) (hp : 0 < ∑ i ∈ I, w i) :
    ∃ y, TangentRay D F v y ∧ 0 < wt D I y ∧
      (∀ i ∈ I, u i = 0 → w i = 0 → (realMat D *ᵥ y) i = 0) ∧
      ∀ q, Cancellation D F I q → normal h q ⬝ᵥ u = beta q →
        normal h q ⬝ᵥ w = 0 → normal h q ⬝ᵥ (realMat D *ᵥ y) = 0 := by
  obtain ⟨d,hd,hx⟩ := lift_direction h hc.feasible he hw
  obtain ⟨k,r,b,hr,hs⟩ := decompose_tangent hc hd
  rw [← over_wt hx,← hs,map_sum] at hp
  obtain ⟨i,hi⟩ : ∃ i, 0 < wt D I (b i • r i) := by
    by_contra! hn
    exact hp.not_ge (sum_nonpos (fun i _ ↦ hn i))
  rw [map_smul,smul_eq_mul] at hi
  refine ⟨r i,(hr i).1,pos_of_mul_pos_right hi (hr i).2.1.le,?_,?_⟩
  · intro j hj hu hw
    have hz : (realMat D *ᵥ v) j = 0 := (he j hj).trans hu
    rw [← T_old (F := F) hz]
    exact not_ne_iff.mp fun hn ↦ (hr i).2.2 hn (by
      rw [T_old hz,hx j hj,hw])
  intro q hq hu hw
  have hn (l : Fin k) (_ : l ∈ univ) :
      b l * (normal h q ⬝ᵥ (realMat D *ᵥ r l)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (hr l).2.1.le ((hr l).1.admitted h hc he q hq hu)
  rw [← over_dot h hx,← hs,mulVec_sum,dotProduct_sum] at hw
  simp only [mulVec_smul,dotProduct_smul,smul_eq_mul] at hw
  exact (mul_eq_zero.mp ((sum_eq_zero_iff_of_nonpos hn).mp hw i (mem_univ i))).resolve_left
    (hr i).2.1.ne'

end Projection
end GroupOptimization.TrimodularIP.Sites
