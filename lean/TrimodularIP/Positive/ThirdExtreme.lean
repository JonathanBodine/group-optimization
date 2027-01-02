import TrimodularIP.Positive.ThirdGrid

/-!
# Third-step extremality on the retained face (§10, sampling)

Primitivity is in the chart lattice of tight readings. The physical
direction need not itself be an integer vector in the original coordinates.
-/

noncomputable section
namespace GroupOptimization.TrimodularIP.Positive

open Circuits Matrix Sites Representatives Marked Negative Finset Function
open scoped Classical

variable {ι κ : Type} [Fintype ι] [Fintype κ] {n : ℕ}
  {D : Matrix ι (Fin n) ℤ} {F : Matrix κ (Fin n) ℝ}
  {γ : Fin n → ℤ} {v d : Fin n → ℝ} {p : ℤ} {q : ι ⊕ κ → ℤ}
  {j : κ} {L : (Fin n → ℝ) →ₗ[ℝ] ℝ} {ℓ : ι → ℝ}
  {P S : Set ι} {I U : Finset ι} {δ : ℝ}

/-- The vertex test on the full slab implies the same test on its face.
The ray test uses decompositions in the face's tangent cone. -/
structure FaceRay (D : Matrix ι (Fin n) ℤ) (F : Matrix κ (Fin n) ℝ)
    (v d : Fin n → ℝ) (P : Set ι) (q : ι ⊕ κ → ℤ) : Prop where
  vertex : Vertex D F v
  base : On D P v
  direction : On D P d
  ne : d ≠ 0
  tangent : 0 ≤ T D F v d
  image : T D F v d = realVec q
  circuit : Circuit (space D F v P) q
  primitive : univ.gcd (fun i ↦ (q i).natAbs) = 1
  extreme : ∀ x y, On D P x → On D P y → 0 ≤ T D F v x → 0 ≤ T D F v y →
    x + y = d → ∃ t : ℝ, 0 ≤ t ∧ x = t • d

theorem Chart.slab_vertex (h : Chart D F γ v p) : Vertex D F v := by
  refine ⟨h.feasible,fun x hp hm ↦ h.injective ?_⟩
  have hx := T_slab (v := v) hp
  have hy := T_slab (v := v) hm
  rw [add_sub_cancel_left] at hx
  rw [show v - x - v = -x by abel,map_neg,neg_nonneg] at hy
  rw [map_zero]
  exact le_antisymm hy hx

theorem Chart.third_extreme (h : Chart D F γ v p)
    (hq : Circuit (T D F v).range q) (hd : T D F v d = realVec q) (hn : 0 ≤ q)
    (hv : On D P v) (hs : On D P (v + (1/3:ℝ) • d)) : FaceRay D F v d P q := by
  have hy : On D P d := by
    intro i hi
    by_contra he
    have hz := hs.off he
    rw [mulVec_add,mulVec_smul,Pi.add_apply,hv.off he,zero_add,Pi.smul_apply,
      smul_eq_mul] at hz
    exact hi ((mul_eq_zero.mp hz).resolve_left (by norm_num))
  have hc : Circuit (space D F v P) q := by
    have ht := (mem_inside.mp (in_space (v := v) (F := F) hy)).2
    rw [hd,support_realVec] at ht
    exact circuit_restrict hq ht
  have nt : 0 ≤ T D F v d := by
    rw [hd]
    intro i
    change (0:ℝ) ≤ q i
    exact_mod_cast (show 0 ≤ q i from hn i)
  refine ⟨h.slab_vertex,hv,hy,fun e ↦ hq.elementary.ne (by rw [← hd,e,map_zero]),
    nt,hd,hc,hc.primitive,?_⟩
  intro x y hxp _ hx hy he
  have le : T D F v x ≤ realVec q := by
    rw [← hd,← he,map_add]
    exact le_add_of_nonneg_right hy
  have sub : support (T D F v x) ⊆ support (realVec q) := by
    intro i hi
    exact ((lt_of_le_of_ne (hx i) (Ne.symm hi)).trans_le (le i)).ne'
  obtain ⟨t,ht⟩ := hc.elementary.line (in_space hxp) sub
  refine ⟨t,?_,h.injective (by rw [map_smul,hd,ht])⟩
  obtain ⟨i,hi⟩ := exists_coord hc.elementary.ne
  rw [hd] at nt
  have pos : 0 < realVec q i := lt_of_le_of_ne (nt i) (Ne.symm hi)
  apply (mul_nonneg_iff_of_pos_right pos).mp
  change 0 ≤ (t • realVec q) i
  rw [← ht]
  exact hx i

theorem Context.third_patch_extreme (c : Context D F γ j S I L ℓ δ)
    (h : Chart D F γ v p) (hq : Circuit (T D F v).range q)
    (hd : T D F v d = realVec q) (hn : 0 ≤ q) (hu : U ⊆ I)
    (hw : Within (supp D v ∪ supp D d) S I U)
    (hc : 3 * L v + oldLoss D κ v ℓ ⬝ᵥ T D F v d + U.card * δ < 1/12) :
    ∃ P, Patch D F γ j P U ∧ Within P S I U ∧ FaceRay D F v d P q ∧
      On D P (v + (1/3:ℝ) • d) ∧ InQ3 D F (v + (1/3:ℝ) • d) ∧
      fee ℓ P ≤ 3 * L v + oldLoss D κ v ℓ ⬝ᵥ T D F v d + U.card * δ := by
  obtain ⟨P,hp,hp',hv,_,hs,hf,hfee⟩ := c.third_patch h hq hd hn hu hw hc
  exact ⟨P,hp,hp',h.third_extreme hq hd hn hv hs,hs,hf,hfee⟩

end GroupOptimization.TrimodularIP.Positive
