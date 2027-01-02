import TrimodularIP.Sites.TightSlacks

/-! # Reading the physical lattice and denominator from signed slacks -/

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

variable {ι' κ' : Type} [Fintype ι'] [Fintype κ']
  {D' : Matrix ι' (Fin n) ℤ} {F' : Matrix κ' (Fin n) ℝ}
  {γ' : Fin n → ℤ} {I' : Finset ι'} {μ : Fin n → ℝ}

def Grid (D : Matrix ι (Fin n) ℤ) (F : Matrix κ (Fin n) ℝ) (m : ℤ) (x : Fin n → ℝ) :=
  ∀ a, ∃ k : ℤ, (m:ℝ) * slack D F (atom a) x = (k:ℝ)

theorem grid_iff {m : ℤ} : Grid D F m v ↔
    ∀ a, ∃ k : ℤ, (m:ℝ) * Positive.read D F v a = k := by
  constructor
  · intro hg a
    simpa only [slack_atom,Bool.false_eq_true,ite_false] using hg (a,false)
  rintro hg ⟨a,b⟩
  obtain ⟨k,hk⟩ := hg a
  rw [slack_atom]
  cases b
  · exact ⟨k,hk⟩
  exact ⟨m-k,by simp only [ite_true,Int.cast_sub];linarith⟩

theorem physical_lattice (hm : MassRows D F γ) :
    Grid D F 1 v ↔ ∃ r, realVec r = v ∧ TargetResidue γ r := by
  rw [grid_iff]
  simp only [Int.cast_one,one_mul]
  constructor
  · intro hg
    choose i hi using hm.identityRows
    choose z hz using hg
    let r := fun j ↦ z (.inl (i j))
    have he : realVec r = v := by
      ext j
      have h' := hz (.inl (i j))
      rw [read_old,hi] at h'
      exact h'.symm
    obtain ⟨a⟩ := hm.loose
    have ha := hz (.inr a)
    rw [read_loose,← he] at ha
    obtain ⟨k,hk⟩ := residue_eval hm.rounding r a
    refine ⟨r,he,z (.inr a)-k-1,?_⟩
    exact_mod_cast (show ((γ ⬝ᵥ r : ℤ) : ℝ) - 2 = 3 * ((z (.inr a):ℝ)-k-1) by linarith)
  rintro ⟨r,rfl,hr⟩
  exact integral_read hm hr

theorem no_grid (hm : MassRows D F γ) (hex : Excludes D F γ)
    (hv : InQ3 D F v) : ¬Grid D F 1 v := by
  intro hg
  obtain ⟨r,rfl,hr⟩ := (physical_lattice hm).mp hg
  exact hex r hv hr

theorem chart_grid {m : ℤ} (hc : Chart D F γ v m) : Grid D F m v :=
  grid_iff.mpr hc.grid

theorem grid_three (hm : MassRows D F γ) (hex : Excludes D F γ)
    (hv : Vertex D F v) (hg : Grid D F 3 v) : Chart D F γ v 3 := by
  obtain ⟨m,hc⟩ := chart_exists hm hv (mt (physical_lattice hm).mpr (no_grid hm hex hv.1))
  rcases hc.prime with rfl|rfl
  · exfalso
    apply no_grid hm hex hv.1
    intro a
    obtain ⟨s,hs⟩ := hg a
    obtain ⟨t,ht⟩ := chart_grid hc a
    refine ⟨s-t,?_⟩
    norm_num at hs ht ⊢
    linarith
  exact hc

theorem grid_point {m : ℤ} (hg : Grid D F m v) (hm : MassRows D F γ) :
    ∃ Y : Fin n → ℤ, realVec Y = (m:ℝ) • v := by
  choose i hi using hm.identityRows
  choose z hz using grid_iff.mp hg
  refine ⟨fun j ↦ z (.inl (i j)),?_⟩
  ext j
  have he := hz (.inl (i j))
  rw [read_old,hi] at he
  exact he.symm

theorem grid_sum {m : ℤ} (hg : Grid D F m v) (q : Index ι κ → ℤ) :
    ∃ k : ℤ, (m:ℝ) * slack D F q v = (k:ℝ) := by
  choose z hz using hg
  refine ⟨∑ a, q a * z a,?_⟩
  rw [slack_sum,mul_sum,Int.cast_sum]
  exact sum_congr rfl fun i _ ↦ by rw [Int.cast_mul,← hz,realVec_apply];ring

theorem slab_atoms : InQ3 D F x ↔ ∀ a, 0 ≤ slack D F (atom a) x := by
  rw [slab_iff]
  simp only [slack,atom_read,atom_beta,sub_nonneg]
  rfl

omit [Fintype ι] [Fintype κ] in
theorem origin_vertex (hm : MassRows D F γ) : Vertex D F 0 := by
  constructor
  · constructor <;> intro i <;> simp
    norm_num
  intro d hd he
  apply hm.rounding.injective
  ext i
  have hi := (hd.1 i).1
  have hi' := (he.1 i).1
  simp [mulVec_neg] at hi hi' ⊢
  linarith

theorem origin_grid (D : Matrix ι (Fin n) ℤ) (F : Matrix κ (Fin n) ℝ) : Grid D F 3 0 := by
  apply grid_iff.mpr
  rintro (i|j)
  · exact ⟨0,by simp⟩
  exact ⟨1,by simp⟩


end Projection
end GroupOptimization.TrimodularIP.Sites
