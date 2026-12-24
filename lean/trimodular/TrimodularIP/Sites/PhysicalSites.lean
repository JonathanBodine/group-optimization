import TrimodularIP.Sites.ModularBound

/-! # Reading the new sites on the original physical lattice (§5) -/

noncomputable section
namespace GroupOptimization.TrimodularIP.Sites.Projection

open Circuits Matrix Finset Function GroupOptimization.TrimodularIP.Positive
open scoped Classical

variable {ι κ ι' κ' : Type} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ']
  {n : ℕ} {D : Matrix ι (Fin n) ℤ} {F : Matrix κ (Fin n) ℝ} {γ : Fin n → ℤ}
  {D' : Matrix ι' (Fin n) ℤ} {F' : Matrix κ' (Fin n) ℝ}
  {γ' : Fin n → ℤ} {I' : Finset ι'} {v : Fin n → ℝ}
  {X : UnitBox (ι ⊕ κ) n} {B : Matrix (Fin n) (Fin n) ℤ} {o : Fin n → ℤ}

/-- Transport a physical displacement into the new chart. Each site reads
a signed physical row on displacements. On integral displacements the sum
is a multiple of three, by subtracting two evaluations on the target coset. -/
theorem Change.physicalSites (c : Change D F D' F' v) (g : Physical D F γ X B o)
    (hm : MassRows D F γ) (h' : LocalData D' F' γ' I') :
    ∃ (e : I' → ι ⊕ κ) (s : I' → ℤ) (L : (Fin n → ℝ) → (Fin n → ℝ)),
      Surjective L ∧ (∀ i, s i = 1 ∨ s i = -1) ∧
      (∀ i x, (realMat D' *ᵥ L x) i.val = (s i : ℝ) * (realMat X.Q *ᵥ x) (e i)) ∧
      ∀ z : Fin n → ℤ, ∃ k : ℤ, wt D' I' (L (realVec z)) = 3 * (k : ℝ) := by
  let y (x : Fin n → ℝ) := c.L.symm (realVec o + realMat B *ᵥ x - v)
  let L (x : Fin n → ℝ) := c.L.symm (realMat B *ᵥ x)
  have hy (x) : c.point (y x) = realVec o + realMat B *ᵥ x := by
    simp [point, y]
  have hd (x) : L x = y x - y 0 := by
    simp only [L, y, mulVec_zero, add_zero, ← map_sub]
    congr 1
    abel
  choose a ha using fun i : I' ↦ c.forward (.inl i.val, false)
  refine ⟨fun i ↦ (a i).1, fun i ↦ if (a i).2 then -1 else 1, L, ?_, ?_, ?_, ?_⟩
  · intro w
    refine ⟨(realMat B)⁻¹ *ᵥ c.L w, ?_⟩
    simp [L,mulVec_mulVec,mul_nonsing_inv _ g.unit]
  · intro i
    cases h : (a i).2 <;> simp [h]
  · intro i x
    have hi (t) : (realMat D' *ᵥ y t) i.val =
        if (a i).2 then 1 - X.slack t (a i).1 else X.slack t (a i).1 := by
      have hh := ha i (y t)
      rw [← Change.point, hy, slack_atom, read_old, ← Prod.eta (a i), slack_atom,
        ← g.slack] at hh
      simpa using hh
    rw [hd,mulVec_sub,Pi.sub_apply,hi,hi]
    cases h : (a i).2 <;> simp [UnitBox.slack,h]
  intro z
  have hw (r : Fin n → ℤ) : ∃ k : ℤ, wt D' I' (y (realVec r)) = 2 + 3 * (k:ℝ) := by
    obtain ⟨w, hw, ht⟩ := (c.transfer hm h'.rows (y (realVec r))).mpr
      (g.target (hy _).symm ⟨r,rfl⟩)
    rw [← hw]
    exact wt_target h' ht
  obtain ⟨t,ht⟩ := hw z
  obtain ⟨u,hu⟩ := hw 0
  refine ⟨t-u,?_⟩
  rw [hd,map_sub,ht]
  simp only [show realVec (0 : Fin n → ℤ) = 0 by ext; simp] at hu
  rw [hu, Int.cast_sub]
  ring

/-- The physical labels of the new sites are distinct and independent
over the reals, but the signed sum is a nontrivial dependence modulo three. -/
theorem Change.physicalDependence (c : Change D F D' F' v) (g : Physical D F γ X B o)
    (hm : MassRows D F γ) (h' : LocalData D' F' γ' I') :
    ∃ (K : Finset (ι ⊕ κ)) (a : ι ⊕ κ → ℤ), K.card = I'.card ∧
      LinearIndepOn ℝ (realMat X.Q).row (K : Set (ι ⊕ κ)) ∧ X.Dependence K 3 a := by
  obtain ⟨e,s,L,onto,hs,he,hkill⟩ := c.physicalSites g hm h'
  have sep (i : I') : ∃ x, (realMat X.Q *ᵥ x) (e i) ≠ 0 ∧
      ∀ j, j ≠ i → (realMat X.Q *ᵥ x) (e j) = 0 := by
    obtain ⟨r,_,hi,hj⟩ := h'.lifts i.val i.property
    obtain ⟨x,hx⟩ := onto (realVec r)
    refine ⟨x,?_,?_⟩
    · have hh := he i x
      rw [hx,← realVec_mulVec,realVec_apply,hi,Int.cast_one] at hh
      exact right_ne_zero_of_mul (hh.symm.trans_ne one_ne_zero)
    intro j hji
    have hh := he j x
    rw [hx,← realVec_mulVec,realVec_apply,hj _ j.property (fun h ↦ hji (Subtype.ext h)),
      Int.cast_zero] at hh
    exact (mul_eq_zero.mp hh.symm).resolve_left (by rcases hs j with h|h <;> simp [h])
  have hinj : Injective e := by
    intro i j h
    obtain ⟨x,hx,hj⟩ := sep i
    by_contra hn
    exact hx (h.symm ▸ hj j (Ne.symm hn))
  let K := univ.image e
  have hk : (K : Set (ι ⊕ κ)) = Set.range e := by ext; simp [K]
  let a := Function.extend e s 0
  have ha (i) : a (e i) = s i := hinj.extend_apply _ _ i
  have hz (j) (hj : j ∉ Set.range e) : a j = 0 := Function.extend_apply' _ _ j hj
  refine ⟨K,a,by simp [K,card_image_of_injective _ hinj],?_,?_⟩
  · rw [hk,linearIndepOn_range_iff hinj,Fintype.linearIndependent_iff]
    intro t ht i
    obtain ⟨x,hx,hj⟩ := sep i
    have hsum := congrArg (fun r ↦ r ⬝ᵥ x) ht
    change (∑ j : I', t j • realMat X.Q (e j)) ⬝ᵥ x = (0 : Fin n → ℝ) ⬝ᵥ x at hsum
    rw [sum_dotProduct,zero_dotProduct,sum_eq_single_of_mem i (mem_univ i) ?_,
      smul_dotProduct,smul_eq_mul] at hsum
    · exact (mul_eq_zero.mp hsum).resolve_right hx
    intro j _ hji
    rw [smul_dotProduct,smul_eq_mul]
    exact mul_eq_zero_of_right _ (hj j hji)
  constructor
  · exact fun j hj ↦ hz j (by rw [← hk]; exact hj)
  · have hn : I'.Nonempty := by
      by_contra h
      obtain ⟨i,hi⟩ := h'.rows.nonzero
      have hh := h'.character (Pi.single i 1)
      simp [not_nonempty_iff_eq_empty.mp h] at hh
      exact hi hh
    obtain ⟨i,hi⟩ := hn
    refine ⟨e ⟨i,hi⟩,?_⟩
    rw [ha]
    rcases hs ⟨i,hi⟩ with h|h <;> rw [h] <;> norm_num
  intro z
  obtain ⟨k,hk'⟩ := hkill z
  refine ⟨k,?_⟩
  have hsum : (∑ i : I', s i * (X.Q *ᵥ z) (e i)) = a ⬝ᵥ (X.Q *ᵥ z) :=
    Fintype.sum_of_injective e hinj _ (fun j ↦ a j * (X.Q *ᵥ z) j)
      (fun j hj ↦ by rw [hz j hj,zero_mul]) (fun i ↦ by rw [ha])
  rw [← hsum]
  rw [wt_eval,sum_subtype I' (p := fun i ↦ i ∈ I') (fun _ ↦ Iff.rfl)] at hk'
  simp only [he,← realVec_mulVec,realVec_apply] at hk'
  exact_mod_cast hk'

end GroupOptimization.TrimodularIP.Sites.Projection
