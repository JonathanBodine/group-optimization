import TrimodularIP.Linkage.Vertex

/-! # The nonvertex case of Lemma 6.1 -/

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

variable [Fintype τ] {l m : τ}

omit [Fintype τ] in
theorem LiftFamily.bound_centered (h : LiftFamily D I p u)
    (hm : LocalData D F γ I) (s : τ) (j : κ) : centered F j (u s) < 1 := by
  obtain ⟨r,hr,he⟩ := h.lifts s
  rw [← he]
  rcases centered_lift hm hr j with e|e <;> linarith

namespace Tests

variable (h : Tests D I c p u K) (hm : LocalData D F γ I)
include h hm

theorem nonempty_basis (hv : ¬ Vertex D p u) (hs : s ∈ K) :
    ∃ (B : Set ι) (w : B → Fin n → ℝ) (_ : B), DeletionBasis D c p u s B w := by
  obtain ⟨B,w,hb⟩ := h.basis hm hs
  have hn : Nonempty B := by
    by_contra! he
    exact hv fun y hy ↦ hb.sep y hy (fun i hi ↦ isEmptyElim (⟨i,hi⟩ : B))
  exact ⟨B,w,hn.some,hb⟩

theorem shared (hv : ¬ Vertex D p u) (hr : Reading D F P)
    (hs : s ∈ K) (ht : t ∈ K) (hl : l ∈ K)
    (hst : s ≠ t) (hsl : s ≠ l) (htl : t ≠ l)
    (hmiss : P (u s) < 1) (hh : 1 < P (u t) + P (u l)) :
    ∃ d, Witness D I c p u K d := by
  obtain ⟨B,w,j,hb⟩ := h.nonempty_basis hm hv hs
  have forced (k : B) : P (w k) = 1 := by
    exact (hb.edge k).pair hm (h.improves hm hb k).1 hr
      ((h.all_touch hm hb k ht).drop hst.symm) ((h.all_touch hm hb k hl).drop hsl.symm)
      (fun he ↦ htl (congrArg Subtype.val he)) hh
  let this : Subsingleton B := hb.small hm.rows hr hmiss forced
  exact ⟨w j,hb.full j,h.improves hm hb j,fun _ ha ↦ h.all_touch hm hb j ha,
    fun he ↦ (hv he).elim,fun _ ↦ hb.fixed j⟩

theorem four (hv : ¬ Vertex D p u) (hs : s ∈ K) (ht : t ∈ K) (hl : l ∈ K) (hm' : m ∈ K)
    (hst : s ≠ t) (hsl : s ≠ l) (hsm : s ≠ m)
    (htl : t ≠ l) (htm : t ≠ m) (hlm : l ≠ m)
    (h₁ : position D i (u t) = 1) (h₂ : position D i (u l) = 1)
    (h₃ : position D i (u m) = 1) : False := by
  obtain ⟨B,w,j,hb⟩ := h.nonempty_basis hm hv hs
  exact (hb.edge j).no_three hm.rows ((h.all_touch hm hb j ht).drop hst.symm)
    ((h.all_touch hm hb j hl).drop hsl.symm) ((h.all_touch hm hb j hm').drop hsm.symm)
    (fun e ↦ htl (congrArg Subtype.val e)) (fun e ↦ htm (congrArg Subtype.val e))
    (fun e ↦ hlm (congrArg Subtype.val e)) h₁ h₂ h₃

end Tests

end GroupOptimization.TrimodularIP.Linkage
