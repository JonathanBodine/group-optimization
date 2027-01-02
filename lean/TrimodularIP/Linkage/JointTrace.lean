import TrimodularIP.Linkage.Trace

/-! # Joint columns for the simultaneous selection and the original ray -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Linkage

open Circuits Representatives Sites Sites.Projection Matrix Finset Function
open scoped Classical

variable {ι κ τ : Type} [Fintype ι] {n : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ r : Fin n → ℤ} {I J S T : Finset ι}
  {x y z d : Fin n → ℝ} {i j a b : ι} {P c : Form n}

variable {k l m : κ} {v e w : Fin n → ℝ} {Q : Form n}

variable [Fintype κ] {h : LocalData D F γ I} {q : Fin n → ℤ}

namespace Catalog
variable (C : Catalog h J r)
include C

theorem joint {u : J → Fin n → ℝ} (hu : Selected D I (Subtype.val : J → ι) u c)
    (hg : Generic D c) : Joint D (attachDir (realVec r) u) := by
  obtain ⟨S,k,L⟩ := C.start
  obtain ⟨a,hp⟩ := ray_pivot h C.ray L.first
  have hz := hu.1.sum_mem h univ
  rw [site_image] at hz
  have hn : NoMulti D I (univ.image (Subtype.val : J → ι)) := by rw [site_image]; exact C.noMulti
  have ho := (hu.optimal h hn).corner hg hz.1
  obtain ⟨f,H⟩ := fiber_prism h C.sub C.noMulti hz
    (fun _ hy ↦ ho _ hy.1) ⟨C.zero,C.ray.nonneg⟩ hp C.avoids
  have ha (i : J) := C.avoids _ i.property _ (hu.1.lifts i) a (ne_zero_of_eq_one hp.1)
  have he (i : ι) (hi : i ∈ I) : position D i (realVec r) = 0 := mem_kernel.mp C.zero i hi
  refine ⟨fun o ↦ o.elim a Subtype.val,?_,?_⟩
  · rintro (_|i) (_|j)
    · simp [attachDir,hp.1]
    · simp [attachDir,ha]
    · simp [attachDir,he _ (hu.1.inside i)]
    by_cases hij : i = j
    · simp [attachDir,hij,hu.1.site h (hu.1.inside j)]
    have hij' : i.val ≠ j.val := fun h ↦ hij (Subtype.ext h)
    simp [attachDir,hij,hij',hu.1.site h (hu.1.inside i)]
  intro y hb hy
  have hk : y ∈ kernel D I := by
    apply mem_kernel.mpr
    intro i hi
    by_cases hi' : i ∈ J
    · exact hy (some ⟨i,hi'⟩)
    apply hb i
    rintro (_|t)
    · exact he _ hi
    have hne : i ≠ t.val := fun e ↦ hi' (e.symm ▸ t.property)
    simp [attachDir,hu.1.site h hi t,hne]
  apply ho _ hk
  apply H.separate hk _ (hy none)
  intro i hi
  have h₁ : 0 ≤ position D i (∑ t, u t) := hz.1 i
  have h₂ : 0 ≤ position D i (realVec r) := C.ray.nonneg i
  rw [map_add] at hi
  apply hb
  rintro (_|t)
  · exact (show position D i (realVec r) = 0 by linarith)
  exact hu.1.below h t _ (by linarith)

theorem joint_trace : ∃ u : J → Fin n → ℝ, Joint D (attachDir (realVec r) u) ∧
    ∀ S k, ListEntry h J (realVec r) S k → ∀ i : J,
      centered F k (u i) = if i.val ∈ S then 2/3 else -1/3 := by
  obtain ⟨S,k,L⟩ := C.start
  obtain ⟨i,hi,_⟩ := L.pair
  obtain ⟨x,hx⟩ := best_exists h C.free (L.cover.1 hi)
  obtain ⟨c,hg,hf,_,href⟩ := refineLift h C.free (L.cover.1 hi) hx
  obtain ⟨u,hu⟩ := selectLifts (p := (Subtype.val : J → ι)) h
    (fun i ↦ C.sub i.property) Subtype.val_injective hf
  exact ⟨u,C.joint hu hg,fun _ _ L i ↦ C.trace L i.property
    (href _ (C.sub i.property) _ ⟨hu.1.lifts i,hu.2.2 i⟩)⟩

end Catalog

end GroupOptimization.TrimodularIP.Linkage
