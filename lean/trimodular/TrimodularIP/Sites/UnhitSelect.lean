import TrimodularIP.Sites.Partners

/-! # TU selection at an unhit anchor

We keep all sites in the tangent cone and use only the requested leaf
subset as marks. The domination and congruences hold before any sites
are fixed to zero.
-/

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

open Selection

def oldSites (κ : Type) (S : Finset ι) : Finset (ι ⊕ κ) :=
  S.map ⟨Sum.inl,Sum.inl_injective⟩

omit [Fintype ι] [Fintype κ] in
theorem old_sum (S : Finset ι) (x : ι ⊕ κ → ℝ) :
    ∑ i ∈ oldSites κ S, x i = ∑ i ∈ S, x (.inl i) := sum_map _ _ _

omit [Fintype ι] [Fintype κ] in
theorem old_subset {J : Finset (ι ⊕ κ)} (hs : J ⊆ oldSites κ S) :
    ∃ P ⊆ S, J = oldSites κ P := by
  refine ⟨S.filter fun i ↦ (.inl i : ι ⊕ κ) ∈ J,filter_subset _ _,?_⟩
  ext i
  constructor
  · intro hi
    obtain ⟨j,hj,e⟩ := mem_map.mp (hs hi)
    exact mem_map.mpr ⟨j,mem_filter.mpr ⟨hj,by rw [← e] at hi;exact hi⟩,e⟩
  intro hi
  obtain ⟨j,hj,rfl⟩ := mem_map.mp hi
  exact (mem_filter.mp hj).2

def leafGain (κ : Type) (I : Finset ι) (p : ι) : ι ⊕ κ → ℝ :=
  (2:ℝ) • marks (oldSites κ (I.erase p)) + Pi.single (.inl p) 1

theorem leaf_eval (I : Finset ι) (p : ι) (x : ι ⊕ κ → ℝ) :
    leafGain κ I p ⬝ᵥ x = 2 * ∑ i ∈ I.erase p, x (.inl i) + x (.inl p) := by
  rw [leafGain,add_dotProduct,smul_dotProduct,smul_eq_mul,marks_dot,old_sum,single_dotProduct,
    one_mul]

theorem leaf_lower (hs : S ⊆ I.erase p) {X : ι ⊕ κ → ℝ} (hn : 0 ≤ X) :
    2 * ∑ i ∈ oldSites κ S, X i ≤ leafGain κ I p ⬝ᵥ X := by
  rw [leaf_eval,old_sum]
  have he : ∑ i ∈ S, X (.inl i) ≤ ∑ i ∈ I.erase p, X (.inl i) :=
    sum_le_sum_of_subset_of_nonneg hs (fun i _ _ ↦ hn _)
  linarith [show 0 ≤ X (.inl p) from hn _]

theorem leaf_lattice (I : Finset ι) (p : ι) (z : ι ⊕ κ → ℤ) :
    leafGain κ I p ⬝ᵥ realVec z = ((2 * ∑ i ∈ I.erase p, z (.inl i) + z (.inl p) : ℤ) : ℝ) := by
  simp [leaf_eval]

theorem leaf_height (hp : p ∈ I) (he : Over D I v (Positive.single p)) (d : Fin n → ℝ) :
    leafGain κ I p ⬝ᵥ T D F v d =
      3 * ∑ i ∈ I.erase p, T D F v d (.inl i) - wt D I d := by
  have hh (i) (hi : i ∈ I.erase p) : T D F v d (.inl i) = (realMat D *ᵥ d) i := by
    obtain ⟨h1,h2⟩ := mem_erase.mp hi
    exact T_old (by rw [he i h2];simp [Positive.single,h1])
  have hl : T D F v d (.inl p) = -(realMat D *ᵥ d) p := by
    rw [T_eval,read_old,he p hp]
    simp [Positive.single,inward,stacked,fromRows_mulVec]
  rw [leaf_eval,hl,sum_congr rfl hh,wt_eval,← add_sum_erase I _ hp]
  ring

theorem tangent_row {m : ℤ} (hc : Chart D F γ v m) (P : Form n) :
    ∃ b : ι ⊕ κ → ℝ, ∀ d, b ⬝ᵥ T D F v d = P d := by
  obtain ⟨R,hR⟩ := LinearMap.exists_leftInverse_of_injective (T D F v)
    (LinearMap.ker_eq_bot.mpr hc.injective)
  obtain ⟨b,hb⟩ := row_of_form (P.comp R)
  refine ⟨b,fun d ↦ ?_⟩
  rw [hb,LinearMap.comp_apply,show R (T D F v d) = d from LinearMap.congr_fun hR d]

theorem select_unhit (h : LocalData D F γ I) (hex : Excludes D F γ)
    (hc : Chart D F γ v 3) (hp : p ∈ I) (he : Over D I v (Positive.single p))
    (hs : S ⊆ I.erase p) :
    ∃ P ⊆ S, cubeRoot S.card ≤ 90 * P.card ∧
      ∀ d, 0 ≤ T D F v d → 3 * ∑ i ∈ P, T D F v d (.inl i) ≤ leafGain κ I p ⬝ᵥ T D F v d := by
  have hw : wt D I v = 1 := by rw [over_wt he];simp [Positive.single,hp]
  obtain ⟨a,s,ha⟩ := oriented_exists h hc hw
  obtain ⟨b,hb⟩ := tangent_row hc (Slope D F a s)
  let V := (T D F v).range
  let g := leafGain κ I p
  let J := oldSites κ S
  have hi : IntegralOn V g := fun z _ ↦ ⟨_,leaf_lattice _ _ _⟩
  have hd : IntegralOn V ((3:ℝ)⁻¹ • (g-b)) := by
    rintro z ⟨d,hd⟩
    obtain ⟨t,ht⟩ := step_character h hc hw ha ⟨_,hd.symm⟩
    rw [smul_dotProduct,smul_eq_mul,sub_dotProduct,← hd,hb,
      show g = leafGain κ I p from rfl,leaf_height hp he]
    refine ⟨(∑ i ∈ I.erase p, z (.inl i)) - t,?_⟩
    rw [hd]
    simp only [realVec_apply,Int.cast_sub,Int.cast_sum]
    linarith
  have hg (x : ι ⊕ κ → ℝ) (_ : x ∈ V) (hx : 0 ≤ x) : 0 ≤ g ⬝ᵥ x :=
    le_trans (mul_nonneg (by norm_num) (sum_nonneg (fun i _ ↦ hx i))) (leaf_lower hs hx)
  have hr (z) (hz : Circuit V z) (hn : 0 ≤ z) :
      ∃ r : ℤ, g ⬝ᵥ realVec z = r ∧ r % 3 ≠ 2 := by
    obtain ⟨d,hd⟩ := hz.elementary.mem
    obtain ⟨r,hr⟩ := hi z hz.elementary.mem
    refine ⟨r,hr,fun he' ↦ ?_⟩
    have ht : 0 ≤ T D F v d := by
      rw [hd]
      exact fun i ↦ by simpa using (show 0 ≤ z i from hn i)
    let t := ∑ i ∈ I.erase p, z (.inl i)
    apply forbidden h hex hc hw hz hd ht (t-(r+1)/3)
    have hm : r = 3*((r+1)/3)-1 := by omega
    have hm' : (r:ℝ) = 3*(((r+1)/3:ℤ):ℝ)-1 := by exact_mod_cast hm
    have hf := leaf_height (F := F) hp he d
    rw [hd,hr] at hf
    simp only [realVec_apply] at hf
    simp only [t,Int.cast_sub,Int.cast_sum]
    linarith
  have ho (z) (_ : Circuit V z) (hn : 0 ≤ z) (ht : 0 < ∑ i ∈ J, z i) :
      g ⬝ᵥ realVec z ≠ 1 := by
    have hx : 0 ≤ realVec z := fun i ↦ by simpa using (show 0 ≤ z i from hn i)
    have hu : (1:ℝ) ≤ ∑ i ∈ J, realVec z i := by
      simp only [realVec_apply]
      exact_mod_cast (show 1 ≤ ∑ i ∈ J, z i by omega)
    have hh : 2 * ∑ i ∈ J, realVec z i ≤ g ⬝ᵥ realVec z := leaf_lower hs hx
    linarith
  have hb' (z) (hz : Circuit V z) : |b ⬝ᵥ realVec z| ≤ 3 := by
    obtain ⟨d,hd⟩ := hz.elementary.mem
    rw [← hd,hb];exact slope_bound hc ha hz hd
  obtain ⟨P,hP,hsize,hl⟩ := (tu_select hc.unit J hi hd hg hr ho hb').1 2 (.inr rfl) J
    Subset.rfl (fun x _ hx ↦ by norm_num; exact leaf_lower hs hx)
  obtain ⟨R,hR,rfl⟩ := old_subset hP
  refine ⟨R,hR,by simpa [J,oldSites] using hsize,fun d hn ↦ ?_⟩
  have hf := hl _ ⟨d,rfl⟩ hn
  rw [old_sum] at hf
  norm_num at hf
  exact hf

end Projection
end GroupOptimization.TrimodularIP.Sites
