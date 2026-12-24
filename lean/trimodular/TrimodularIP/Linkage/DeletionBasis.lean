import TrimodularIP.Linkage.PositiveBasis

/-! # Columns for a deletion with nonzero lineality (Appendix C.1) -/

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

def pinned (D : Matrix ι (Fin n) ℤ) (p : τ → ι) (u : τ → Fin n → ℝ) :=
  Set.range p ∪ {i | CommonZero D u i}

def dropSite (t : τ) {α : Type} (g : τ → α) : {j // j ≠ t} → α :=
  fun j ↦ g j.val

structure DeletionBasis (D : Matrix ι (Fin n) ℤ) (c : Form n)
    (p : τ → ι) (u : τ → Fin n → ℝ) (s : τ) (B : Set ι) (w : B → Fin n → ℝ) : Prop
    extends PositiveBasis D c (pinned D p u) B w where
  sites : UnitRead D p u
  own : ∀ i ∈ B, Exclusive D u s i

omit [Fintype ι] in
theorem UnitRead.drop (h : UnitRead D p u) (s : τ) :
    UnitRead D (dropSite s p) (dropSite s u) := by
  intro j k
  simp [dropSite,h _ _,Subtype.ext_iff]

omit [Fintype ι] in
theorem Exclusive.drop (h : Exclusive D u t i) (ht : t ≠ s) :
    Exclusive D (dropSite s u) ⟨t,ht⟩ i := by
  intro k
  simp [dropSite,h _,Subtype.ext_iff]

namespace DeletionBasis

variable (h : DeletionBasis D c p u s B w)
include h

omit [Fintype ι] in
theorem kills (j : B) (k : τ) : position D (p k) (w j) = 0 :=
  h.fixed j _ (.inl ⟨k,rfl⟩)

omit [Fintype ι] in
theorem zero (j : B) (hi : CommonZero D u i) : position D i (w j) = 0 :=
  h.fixed j _ (.inr hi)

omit [Fintype ι] in
theorem one (j : B) : position D j.val (w j) = 1 := by
  simpa using h.unit j j

omit [Fintype ι] in
theorem edge (j : B) : Edge D (dropSite s p) (dropSite s u) (w j) := by
  refine ⟨h.sites.drop s,fun k ↦ h.kills j k.val,fun y hy hz ↦ ⟨position D j.val y,?_⟩⟩
  apply sub_eq_zero.mp
  apply h.sep
  · intro i hi
    rw [map_sub,map_smul,h.fixed j i hi,smul_zero,sub_zero]
    rcases hi with ⟨k,rfl⟩|hi
    · by_cases hk : k = s
      · subst k
        apply hz _ _ (h.kills j s)
        intro l
        rw [dropSite,h.sites,ite_eq_right (Ne.symm l.property)]
      exact hy ⟨k,hk⟩
    exact hz i (fun l ↦ hi l.val) (h.zero j hi)
  · intro i hi
    let k : B := ⟨i,hi⟩
    change position D k.val _ = _
    rw [map_sub,map_smul]
    by_cases hk : k = j
    · rw [hk,h.one,smul_eq_mul,mul_one,sub_self]
    have hk' : position D k.val (w j) = 0 := (h.unit k j).trans (ite_eq_right hk)
    rw [hk',smul_zero,sub_zero]
    exact hz _ (fun l ↦ (h.own i hi l.val).trans (ite_eq_right (Ne.symm l.property))) hk'

theorem residual : Pivot D (u s - ∑ j, w j) (p s) := by
  refine ⟨by simp [map_sum,h.sites _ _,h.kills],fun y hz hy ↦ h.sep y ?_ ?_⟩
  · intro i hi
    rcases hi with ⟨k,rfl⟩|hi
    · by_cases hk : k = s
      · exact hk.symm ▸ hy
      apply hz
      simp [h.sites _ _,hk,h.kills]
    apply hz
    simp [show position D i (u s) = 0 from hi s,h.zero _ hi]
  · intro i hi
    apply hz
    have he : position D i (∑ j, w j) = 1 := by
      simpa using (Exclusive.read (B := univ) (t := (⟨i,hi⟩ : B)) (h.unit ⟨i,hi⟩))
    rw [map_sub,he,h.own i hi,ite_eq_left rfl,sub_self]

omit [Fintype ι] in
theorem full [Subsingleton B] (j : B) : Edge D p u (w j) := by
  refine ⟨h.sites,h.kills j,fun y hy hz ↦ ⟨position D j.val y,?_⟩⟩
  apply sub_eq_zero.mp
  apply h.sep
  · intro i hi
    rw [map_sub,map_smul,h.fixed j i hi,smul_zero,sub_zero]
    rcases hi with ⟨k,rfl⟩|hi
    · exact hy k
    exact hz i hi (h.zero j hi)
  · intro i hi
    rw [show i = j.val from congrArg Subtype.val (Subsingleton.elim (⟨i,hi⟩ : B) j)]
    simp [h.one]

end DeletionBasis

end GroupOptimization.TrimodularIP.Linkage
