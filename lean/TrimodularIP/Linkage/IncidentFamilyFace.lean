import TrimodularIP.Linkage.IncidentFamily

/-! # From geometric faces of the fiber tangent cone to joint columns -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Linkage

open Circuits Representatives Sites Sites.Projection Matrix Finset Function
open scoped Classical

variable {ι κ τ : Type} [Fintype ι] {n : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ r s : Fin n → ℤ} {I : Finset ι}
  {z d e : Fin n → ℝ} {c : Form n} {p : τ → ι} {u : τ → Fin n → ℝ}

/-- Tangent cone of the fiber at z. Only active position bounds constrain a step. -/
def fiberTangent (D : Matrix ι (Fin n) ℤ) (I : Finset ι) (z : Fin n → ℝ) :=
  {d | d ∈ kernel D I ∧ ∀ i, position D i z = 0 → 0 ≤ position D i d}

/-- Primitive lattice generator of a one-dimensional face. -/
def IncidentRay (D : Matrix ι (Fin n) ℤ) (I : Finset ι) (z : Fin n → ℝ)
    (r : Fin n → ℤ) : Prop :=
  r ≠ 0 ∧ univ.gcd (fun i ↦ (r i).natAbs) = 1 ∧
    IsExtreme ℝ (fiberTangent D I z) {x | ∃ a : ℝ, 0 ≤ a ∧ x = a • realVec r}

/-- A two-sided infinitesimal move from a point on a face stays in that face. -/
theorem tangent_face_move {A : Set (Fin n → ℝ)} (hf : IsExtreme ℝ (fiberTangent D I z) A)
    (hd : d ∈ A) (he : e ∈ kernel D I)
    (hz : ∀ i, position D i z = 0 → position D i d = 0 → position D i e = 0) :
    ∃ t : ℝ, 0 < t ∧ d + t • e ∈ A := by
  obtain ⟨hk,hp⟩ := hf.subset hd
  obtain ⟨t,ht,hs⟩ := short (Set.toFinite {i | position D i z = 0}) (fun i ↦ position D i d)
    (fun i ↦ |position D i e|) (fun i hi ↦ hp i hi) (fun i hi hi' ↦ by simp [hz i hi hi'])
  refine ⟨t,ht,hf.left_mem_of_mem_openSegment (y := d - t • e) ?_ ?_ hd ?_⟩
  · refine ⟨(kernel D I).add_mem hk ((kernel D I).smul_mem _ he),fun i hi ↦ ?_⟩
    rw [map_add,map_smul,smul_eq_mul]
    linarith [hs i hi,mul_le_mul_of_nonneg_left (neg_le_abs (position D i e)) ht.le]
  · refine ⟨(kernel D I).sub_mem hk ((kernel D I).smul_mem _ he),fun i hi ↦ ?_⟩
    rw [map_sub,map_smul,smul_eq_mul]
    linarith [hs i hi,mul_le_mul_of_nonneg_left (le_abs_self (position D i e)) ht.le]
  refine ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,?_⟩
  ext i
  simp
  ring

theorem IncidentRay.turn (hr : IncidentRay D I z r) (h : LocalData D F γ I)
    (hc : Corner D I z) : Turn D I z (realVec r) := by
  have hm : realVec r ∈ {x | ∃ a : ℝ, 0 ≤ a ∧ x = a • realVec r} :=
    ⟨1,zero_le_one,by simp⟩
  obtain ⟨hk,hp⟩ := hr.2.2.subset hm
  have line (y) (hy : y ∈ kernel D I)
      (hz : ∀ i, position D i z = 0 → position D i (realVec r) = 0 → position D i y = 0) :
      ∃ a : ℝ, y = a • realVec r := by
    obtain ⟨t,ht,a,_,he⟩ := tangent_face_move hr.2.2 hm hy hz
    refine ⟨(a-1)/t,?_⟩
    have he' : t • y = (a-1) • realVec r := by
      rw [sub_smul,one_smul,← he,add_sub_cancel_left]
    rw [div_eq_inv_mul, mul_smul,← he',inv_smul_smul₀ ht.ne']
  refine ⟨hk,hp,?_,line⟩
  obtain ⟨i,hi,hi'⟩ : ∃ i, position D i z = 0 ∧ 0 < position D i (realVec r) := by
    by_contra! hn
    have he := hc _ hk (fun j hj ↦ le_antisymm (hn j hj) (hp j hj))
    exact hr.1 (by simpa using he)
  let m := (D *ᵥ r) i
  have em : position D i (realVec r) = (m:ℝ) := by rw [position_apply,← realVec_mulVec]; rfl
  rw [em] at hi'
  have pivot : Pivot D ((m:ℝ)⁻¹ • realVec r) i := by
    refine ⟨by rw [map_smul,smul_eq_mul,em,inv_mul_cancel₀ hi'.ne'],?_⟩
    intro y hy hyi
    have hy' (j) (hj : position D j (realVec r) = 0) := hy j (by simp [hj])
    obtain ⟨a,rfl⟩ := line y (mem_kernel.mpr fun j hj ↦ hy' j (mem_kernel.mp hk j hj))
      (fun j _ ↦ hy' j)
    rw [map_smul,smul_eq_mul,em] at hyi
    rw [(mul_eq_zero.mp hyi).resolve_right hi'.ne',zero_smul]
  obtain ⟨v,hv⟩ := pivot.integral h.rows
  have hd : m.natAbs ∣ univ.gcd (fun j ↦ (r j).natAbs) := by
    refine Finset.dvd_gcd fun j _ ↦ ?_
    have hj : r j = m * v j := by
      have eq : realVec r = (m:ℝ) • realVec v := by rw [hv,smul_inv_smul₀ hi'.ne']
      have ej := congrFun eq j
      simp only [realVec,Pi.smul_apply,smul_eq_mul] at ej
      exact_mod_cast ej
    rw [hj,Int.natAbs_mul]
    exact dvd_mul_right _ _
  rw [hr.2.1,Nat.dvd_one] at hd
  have mp : 0 < m := by exact_mod_cast hi'
  exact ⟨i,hi,by rw [em,show m = 1 by omega,Int.cast_one]⟩

/-- Extremality of the sector spanned by two tangent rays gives the plane condition. -/
theorem along_of_face (hd : d ∈ fiberTangent D I z) (he : e ∈ fiberTangent D I z)
    (hf : IsExtreme ℝ (fiberTangent D I z)
      {x | ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ x = a • d + b • e}) :
    Along D I z d e := by
  intro y hy hz
  have hm : d + e ∈ {x | ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ x = a • d + b • e} :=
    ⟨1,1,zero_le_one,zero_le_one,by simp⟩
  obtain ⟨t,ht,a,b,_,_,eq⟩ := tangent_face_move hf hm hy (by
    intro i hi hi'
    rw [map_add] at hi'
    exact hz i hi (by linarith [hd.2 i hi,he.2 i hi]) (by linarith [hd.2 i hi,he.2 i hi]))
  have eq' : t • y = (a-1) • d + (b-1) • e := by
    rw [sub_smul,sub_smul,one_smul,one_smul,sub_add_sub_comm,← eq,add_sub_cancel_left]
  refine ⟨t⁻¹ * (a-1),t⁻¹ * (b-1),?_⟩
  rw [mul_smul,mul_smul,← smul_add,← eq',inv_smul_smul₀ ht.ne']

theorem Selected.incidentFaces [Fintype τ] (hu : Selected D I p u c) (h : LocalData D F γ I)
    (hg : Generic D c) (hm : NoMulti D I (univ.image p)) :
    let v := ∑ t, u t
    Joint D u ∧
    (∀ r, IncidentRay D I v r → Joint D (attachDir (realVec r) u)) ∧
    ∀ r s, IncidentRay D I v r → IncidentRay D I v s → r ≠ s →
      IsExtreme ℝ (fiberTangent D I v)
        {x | ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ x = a • realVec r + b • realVec s} →
      Joint D (attachDir (realVec s) (attachDir (realVec r) u)) := by
  obtain ⟨hc,hj,h₁,h₂⟩ := hu.incidentFamily h hg hm
  refine ⟨hj,fun _ hr ↦ h₁ _ (hr.turn h hc),?_⟩
  intro r s hr hs hne hf
  have dr := hr.turn h hc
  have ds := hs.turn h hc
  exact h₂ _ _ dr ds (fun e ↦ hne (realVec_injective e))
    (along_of_face ⟨dr.kernel,dr.tangent⟩ ⟨ds.kernel,ds.tangent⟩ hf)

end GroupOptimization.TrimodularIP.Linkage
