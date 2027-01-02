import TrimodularIP.Sites.GlobalMinimum

/-! # Following each site through a change of origin on the zero face -/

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

omit [Fintype ι] [Fintype κ] in
theorem zero_at_sites (hv : InQ3 D F v) (hw : wt D I v = 0) (i : I) :
    (realMat D *ᵥ v) i.val = 0 := by
  rw [wt_eval] at hw
  exact (sum_eq_zero_iff_of_nonneg (fun j _ ↦ (hv.1 j).1)).mp hw _ i.property

theorem zero_chart (h : LocalData D F γ I) (hex : Excludes D F γ)
    (hv : Vertex D F v) (hw : wt D I v = 0 ∨ wt D I v = 1) : Chart D F γ v 3 := by
  obtain ⟨m,hc⟩ := chart_exists h.rows hv (mt (physical_lattice h.rows).mpr
    (no_grid h.rows hex hv.1))
  rcases hc.prime with rfl|rfl
  · obtain ⟨t,ht⟩ := grid_height h _ hc.grid
    norm_num at ht
    rcases hw with hw|hw
    · have : (3:ℤ)*t = 2 := by exact_mod_cast (show 3*(t:ℝ) = 2 by linarith)
      omega
    have : (3:ℤ)*t = 4 := by exact_mod_cast (show 3*(t:ℝ) = 4 by linarith)
    omega
  exact hc

theorem Change.keep (c : Change D F D' F' v) (i : ι) (hi : (realMat D *ᵥ v) i = 0) :
    ∃ j : ι', ∀ x, (realMat D' *ᵥ x) j = (realMat D *ᵥ c.point x) i := by
  obtain ⟨a,ha⟩ := c.backward (.inl i,false)
  have he (x) : (realMat D *ᵥ c.point x) i = slack D' F' (atom a) x := by
    simpa only [slack_atom,Bool.false_eq_true,ite_false,read_old,point] using ha x
  have hz := he 0
  rw [c.origin,hi] at hz
  rcases a with ⟨j|k,b⟩ <;> cases b <;> norm_num [slack_atom] at hz
  exact ⟨j,fun x ↦ by simpa [slack_atom] using (he x).symm⟩

structure SitesMap (D : Matrix ι (Fin n) ℤ) (F : Matrix κ (Fin n) ℝ)
    (D' : Matrix ι' (Fin n) ℤ) (F' : Matrix κ' (Fin n) ℝ) (v : Fin n → ℝ)
    (I : Finset ι) (I' : Finset ι') extends Change D F D' F' v where
  e : I ≃ I'
  site : ∀ x (i : I), (realMat D' *ᵥ x) (e i).val = (realMat D *ᵥ toChange.point x) i.val

theorem Change.sites (c : Change D F D' F' v) (h : LocalData D F γ I)
    (hv : InQ3 D F v) (hw : wt D I v = 0) :
    ∃ I' : Finset ι', ∃ s : SitesMap D F D' F' v I I', s.toChange = c := by
  choose f hf using fun i : I ↦ c.keep i.val (zero_at_sites hv hw i)
  have hi : Injective f := by
    intro i j hij
    obtain ⟨x,hx⟩ := c.onto (realVec (lift h i))
    have he := (hf i x).symm.trans ((congrArg (realMat D' *ᵥ x) hij).trans (hf j x))
    rw [hx,(unit_eval h i).2 i i.property,(unit_eval h i).2 j j.property,ite_eq_left rfl] at he
    by_contra hn
    rw [ite_eq_right (show j.val ≠ i.val from fun e ↦ hn (Subtype.ext e.symm))] at he
    norm_num at he
  let K := univ.image f
  let g : I → K := fun i ↦ ⟨f i,mem_image.mpr ⟨i,mem_univ _,rfl⟩⟩
  have hg : Bijective g := by
    refine ⟨fun i j e ↦ hi (congrArg Subtype.val e),fun j ↦ ?_⟩
    obtain ⟨i,_,he⟩ := mem_image.mp j.property
    exact ⟨i,Subtype.ext he⟩
  exact ⟨K,⟨c,Equiv.ofBijective g hg,fun x i ↦ hf i x⟩,rfl⟩


end Projection
end GroupOptimization.TrimodularIP.Sites
