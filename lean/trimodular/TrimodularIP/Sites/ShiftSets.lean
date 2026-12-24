import TrimodularIP.Sites.ShiftProjection

/-! # Transferring hit sets and covers, including their exact coefficients -/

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

namespace SitesMap
variable (s : SitesMap D F D' F' v I I') {S' : Finset ι'}

def Correspond (S : Finset ι) (S' : Finset ι') :=
  S ⊆ I ∧ S' ⊆ I' ∧ ∀ i : I, (s.e i).val ∈ S' ↔ i.val ∈ S

theorem Correspond.symm {s : SitesMap D F D' F' v I I'} (hc : s.Correspond S S') :
    s.inverse.Correspond S' S := by
  refine ⟨hc.2.1,hc.1,fun j ↦ ?_⟩
  have he := (hc.2.2 (s.e.symm j)).symm
  rw [s.e.apply_symm_apply] at he
  exact he

theorem Correspond.empty (s : SitesMap D F D' F' v I I') : s.Correspond ∅ ∅ :=
  ⟨empty_subset _,empty_subset _,by simp⟩

theorem Correspond.single (s : SitesMap D F D' F' v I I') (i : I) :
    s.Correspond {i.val} {(s.e i).val} := by
  refine ⟨singleton_subset_iff.mpr i.property,singleton_subset_iff.mpr (s.e i).property,
    fun j ↦ ?_⟩
  rw [mem_singleton,mem_singleton]
  exact ⟨fun e ↦ congrArg Subtype.val (s.e.injective (Subtype.ext e)),
    fun e ↦ congrArg Subtype.val (congrArg s.e (Subtype.ext e))⟩

theorem Correspond.union {s : SitesMap D F D' F' v I I'} {U' : Finset ι'}
    (hc : s.Correspond S S') (hd : s.Correspond U U') :
    s.Correspond (S ∪ U) (S' ∪ U') :=
  ⟨union_subset hc.1 hd.1,union_subset hc.2.1 hd.2.1,fun i ↦ by
    rw [mem_union,mem_union,hc.2.2,hd.2.2]⟩

theorem Correspond.move {s : SitesMap D F D' F' v I I'}
    (hc : s.Correspond S S') (h : LocalData D F γ I) (h' : LocalData D' F' γ' I')
    {a b : ℝ} (hp : 0 < b) (hq : Cancellation D F I q) (hb : beta q = b)
    (he : ∀ i : I, i.val ∈ S → coeff h q i = a) :
    ∃ t, Cancellation D' F' I' t ∧ beta t = b ∧ ∀ j : I', j.val ∈ S' → coeff h' t j = a := by
  obtain ⟨t,ht,htb,_,he'⟩ := s.preserve h h' hq (hb.symm ▸ hp)
  refine ⟨t,ht,htb.trans hb,fun j hj ↦ ?_⟩
  obtain ⟨i,rfl⟩ := s.e.surjective j
  exact (he' i).trans (he i ((hc.2.2 i).mp hj))

theorem Correspond.hit {s : SitesMap D F D' F' v I I'}
    (hc : s.Correspond S S') (h : LocalData D F γ I) (h' : LocalData D' F' γ' I') :
    Hit h S ↔ Hit h' S' := by
  constructor
  · rintro ⟨_,q,hq,hb,he⟩
    exact ⟨hc.2.1,hc.move h h' (by norm_num) hq hb he⟩
  rintro ⟨_,q,hq,hb,he⟩
  exact ⟨hc.1,hc.symm.move h' h (by norm_num) hq hb he⟩

theorem Correspond.covered {s : SitesMap D F D' F' v I I'}
    (hc : s.Correspond S S') (h : LocalData D F γ I) (h' : LocalData D' F' γ' I') :
    Covered h S ↔ Covered h' S' := by
  constructor
  · rintro ⟨_,q,hq,hb,he⟩
    exact ⟨hc.2.1,hc.move h h' (by norm_num) hq hb he⟩
  rintro ⟨_,q,hq,hb,he⟩
  exact ⟨hc.1,hc.symm.move h' h (by norm_num) hq hb he⟩

end SitesMap

end Projection
end GroupOptimization.TrimodularIP.Sites
