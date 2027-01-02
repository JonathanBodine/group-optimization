import TrimodularIP.Representatives.Auxiliary

/-! # Independent changes of a charged lift

Project away the four selected blocks at once. A lift of a projected
circuit is a circuit if it vanishes somewhere on every block. This
implements the basis pivots of Step 3 without constructing a basis.
-/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Representatives

open Matrix Finset Function Circuits Sites
open scoped Classical

variable {ι κ : Type} [Fintype ι] [Fintype κ] {V : Submodule ℝ (ι → ℝ)}
  {F : κ → ι → ℤ} {a b d : κ} {i j : ι} {h q r : ι → ℤ} {p : ℕ}
  {B D : Set ι} {A : Finset (ι → ℤ)} {c : (ι → ℝ) →ₗ[ℝ] ℝ} {δ β : ℝ}
  {s t u z : ℤ}

omit [Fintype ι] in
theorem inside_nested (V : Submodule ℝ (ι → ℝ)) (hs : B ⊆ D) :
    inside (inside V D) B = inside V B := by
  ext x
  simp only [mem_inside]
  exact ⟨fun h ↦ ⟨h.1.1,h.2⟩,fun h ↦ ⟨⟨h.1,h.2.trans hs⟩,h.2⟩⟩

theorem Apart.disjoint (ha : Apart (inside V (blocks A)) A)
    (hc : ∀ q ∈ A, Circuit V q) (hq : q ∈ A) (hr : r ∈ A)
    (hne : q ≠ r) (hi : q i ≠ 0) : r i = 0 := by
  by_contra h
  exact ha q hq r hr hne i hi i h
    ⟨_,circuit_restrict (hc q hq) (block_subset hq),hi,hi⟩

theorem Apart.lift (ha : Apart (inside V (blocks A)) A)
    (hv : UnitSpace V) (hc : ∀ q ∈ A, Circuit V q)
    (hm : realVec q ∈ V) (hp : Circuit (project V (blocks A)) (hide (blocks A) q))
    (hz : ∀ r ∈ A, ∃ i, r i ≠ 0 ∧ q i = 0) : Circuit V q := by
  apply circuitLift hm hp
  intro y hy he
  by_contra hn
  obtain ⟨i,hi⟩ := exists_coord hn
  obtain ⟨u,hu,hs,_⟩ := conformalAt (unit_inside hv _).stable hy hi
  obtain ⟨r,hr,hsub⟩ := ha.subset hu (by simpa using (mem_inside.mp hu.elementary.mem).2)
  obtain ⟨j,hj,hqj⟩ := hz r hr
  exact elementary_zero (hc r hr).elementary (circuit_inside hu).elementary.mem
    (by simpa using hsub) (i := j) (by simpa using hj) ((hs j).1 (he j hqj))
    |> hu.elementary.ne

theorem zero_on_block (hq : Circuit V q)
    (hp : Circuit (project V (blocks A)) (hide (blocks A) q))
    (hr : Circuit V r) (hra : r ∈ A) : ∃ i, r i ≠ 0 ∧ q i = 0 := by
  by_contra! hn
  have hs : support (realVec r) ⊆ support (realVec q) := by
    simp only [support_realVec]
    exact fun i hi ↦ hn i hi
  have he := hq.elementary.minimal _ hr.elementary.mem hr.elementary.ne hs
  have hq' : support q ⊆ blocks A := by
    simp only [support_realVec] at he
    rw [← he]
    exact block_subset hra
  exact hp.elementary.ne (by rw [hide_eq_zero.mpr hq']; simp)

theorem chargedLift (hv : UnitSpace V) (hp : 0 < p) (hb : Balanced V p h B)
    (hne : ∃ v : ι → ℤ, realVec v ∈ V ∧ ¬ (p : ℤ) ∣ h ⬝ᵥ v) :
    ∃ q, Circuit V q ∧ Circuit (project V B) (hide B q) ∧ ¬(p : ℤ) ∣ h ⬝ᵥ q := by
  obtain ⟨k,_,hd⟩ := characterDescent hv hp hb
  obtain ⟨v,hm,hn⟩ := hne
  have hm' : realVec (hide B v) ∈ project V B := by rw [← hide_realVec]; exact hide_mem _ hm
  obtain ⟨r,hr,_,hr'⟩ := conformalOutside (unit_project hv B) hm' (G := neutral p k)
    (fun he ↦ hn ((hd v hm).dvd_iff.mp he))
  obtain ⟨q,hq,rfl⟩ := project_lift hv hr
  exact ⟨q,hq,hr,fun he ↦ hr' ((hd q hq.elementary.mem).dvd_iff.mpr he)⟩

def Sees (F : κ → ι → ℤ) (q r : ι → ℤ) : Prop :=
  ∃ a, F a ⬝ᵥ r ≠ 0 ∧ F a ⬝ᵥ q ≠ 0

omit [Fintype κ] in
theorem manyMarks (hv : UnitSpace V) (hp : 0 < p)
    (ha : Apart (inside V (blocks A)) A) (hf : SeparatedMarks F A)
    (hc : ∀ r ∈ A, Circuit V r) (hn : ∀ r ∈ A, 0 ≤ r)
    (he : ∀ r ∈ A, ∃ a, F a ⬝ᵥ r ≠ 0) (hb : Balanced V p h (blocks A))
    (hne : ∃ v : ι → ℤ, realVec v ∈ V ∧ ¬ (p : ℤ) ∣ h ⬝ᵥ v)
    (hits : ∀ q, Circuit V q → ¬ (p : ℤ) ∣ h ⬝ᵥ q → ∀ r ∈ A, ∃ i, q i ≠ 0 ∧ r i ≠ 0) :
    ∃ q, Circuit V q ∧ ∀ r ∈ A, Sees F q r := by
  have aux (T : Finset (ι → ℤ)) (ht : T ⊆ A) :
      ∃ q, Circuit V q ∧ Circuit (project V (blocks A)) (hide (blocks A) q) ∧
        ¬ (p : ℤ) ∣ h ⬝ᵥ q ∧ ∀ r ∈ T, Sees F q r := by
    induction T using Finset.induction_on with
    | empty =>
      obtain ⟨q,hq,hm,hch⟩ := chargedLift hv hp hb hne
      exact ⟨q,hq,hm,hch,by simp⟩
    | @insert r T hr ih =>
      have hra := ht (mem_insert_self r T)
      have hta := (subset_insert r T).trans ht
      obtain ⟨q,hq,hm,hch,hs⟩ := ih hta
      by_cases hseen : Sees F q r
      · exact ⟨q,hq,hm,hch,by simpa [hseen] using hs⟩
      obtain ⟨i,hi,hri⟩ := hits q hq hch r hra
      have hri' : r i = 1 := by
        have := abs_le.mp (hv.unit r (hc _ hra) i)
        have : 0 ≤ r i := hn r hra i
        omega
      let y := q - q i • r
      have hy : realVec y ∈ V := by
        rw [real_sub,real_zsmul]
        exact V.sub_mem hq.elementary.mem (V.smul_mem _ (hc _ hra).elementary.mem)
      have hsupp : support (q i • r) ⊆ blocks A := by
        intro j hj
        exact block_subset hra (by intro h; exact hj (by simp [show r j = 0 from h]))
      have hproj : Circuit (project V (blocks A)) (hide (blocks A) y) := by
        rw [hide_sub,hide_eq_zero.mpr hsupp,sub_zero]; exact hm
      have hcy : Circuit V y := by
        apply ha.lift hv hc hy hproj
        intro u hu
        by_cases hur : u = r
        · subst u
          exact ⟨i,hri,by simp [y,hri']⟩
        obtain ⟨j,hj,hz⟩ := zero_on_block hq hm (hc u hu) hu
        exact ⟨j,hj,by simp [y,hz,ha.disjoint hc hu hra hur hj]⟩
      refine ⟨y,hcy,hproj,?_,?_⟩
      · intro h
        have hd := hb _ (hc _ hra).elementary.mem (block_subset hra)
        rw [dotProduct_sub, dotProduct_smul, smul_eq_mul] at h
        exact hch ((dvd_sub_left (dvd_mul_of_dvd_right hd _)).mp h)
      rw [Finset.forall_mem_insert]
      constructor
      · obtain ⟨a,ha'⟩ := he r hra
        have hz : F a ⬝ᵥ q = 0 := by by_contra h; exact hseen ⟨a,ha',h⟩
        refine ⟨a,ha',?_⟩
        rw [dotProduct_sub, dotProduct_smul, smul_eq_mul,hz,zero_sub]
        exact neg_ne_zero.mpr (mul_ne_zero hi ha')
      · intro u hu
        obtain ⟨a,hau,haq⟩ := hs u hu
        have hur : u ≠ r := by rintro rfl; contradiction
        refine ⟨a,hau,?_⟩
        rwa [dotProduct_sub,dotProduct_smul,hf u (hta hu) r hra hur a hau,smul_zero,sub_zero]
  obtain ⟨q,hq,_,_,hs⟩ := aux A (by rfl)
  exact ⟨q,hq,hs⟩

end GroupOptimization.TrimodularIP.Representatives
