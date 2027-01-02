import TrimodularIP.Positive.Face

/-!
# Minimizing loss in a prescribed site fiber
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.Positive

open Circuits Matrix Sites Representatives Marked Negative Finset Function
open scoped Classical

variable {ι κ τ : Type} {n : ℕ} {D : Matrix ι (Fin n) ℤ} {F : Matrix κ (Fin n) ℝ}
  {γ : Fin n → ℤ} {v y z : Fin n → ℝ} {j : κ} {L : (Fin n → ℝ) →ₗ[ℝ] ℝ}

variable {S : Set ι} {J A : Finset ι}

variable {I : Finset ι} {a : ι → ℝ}

structure Fiber (D : Matrix ι (Fin n) ℤ) (F : Matrix κ (Fin n) ℝ)
    (S : Set ι) (I : Finset ι) (a : ι → ℝ) (x : Fin n → ℝ) : Prop where
  onFace : On D S x
  slab : InQ3 D F x
  readings : ∀ i ∈ I, (realMat D *ᵥ x) i = a i

def Corner (D : Matrix ι (Fin n) ℤ) (F : Matrix κ (Fin n) ℝ)
    (S : Set ι) (I : Finset ι) (a : ι → ℝ) (x : Fin n → ℝ) : Prop :=
  Fiber D F S I a x ∧ ∀ d, Fiber D F S I a (x+d) → Fiber D F S I a (x-d) → d = 0

theorem slab_closed (D : Matrix ι (Fin n) ℤ) (F : Matrix κ (Fin n) ℝ) :
    IsClosed {x | InQ3 D F x} := by
  have he : {x | InQ3 D F x} = ⋂ i, {x | read D F x i ∈ Set.Icc 0 1} := by
    ext; simp [slab,Set.mem_Icc]
  rw [he]
  apply isClosed_iInter
  intro i
  have h : Continuous (fun x ↦ read D F x i) :=
    continuous_const.add ((continuous_apply i).comp
      (continuous_const.matrix_mulVec (continuous_id (X := Fin n → ℝ))))
  exact isClosed_Icc.preimage h

theorem fixed_closed (D : Matrix ι (Fin n) ℤ) (I : Set ι) (a : ι → ℝ) :
    IsClosed {x | ∀ i ∈ I, (realMat D *ᵥ x) i = a i} := by
  simp only [Set.ofPred_forall]
  refine isClosed_iInter fun i ↦ isClosed_iInter fun _ ↦ ?_
  exact isClosed_eq ((continuous_apply i).comp (continuous_const.matrix_mulVec continuous_id))
    continuous_const

theorem fiber_compact (hm : MassRows D F γ) (S : Set ι) (I : Finset ι) (a : ι → ℝ) :
    IsCompact {x | Fiber D F S I a x} := by
  have he : {x | Fiber D F S I a x} = {x | InQ3 D F x} ∩
      {x | ∀ i ∈ Sᶜ, (realMat D *ᵥ x) i = (0 : ι → ℝ) i} ∩
      {x | ∀ i ∈ (I : Set ι), (realMat D *ᵥ x) i = a i} := by
    ext x
    constructor
    · exact fun h ↦ ⟨⟨h.slab,fun _ hi ↦ h.onFace.off hi⟩,h.readings⟩
    rintro ⟨⟨hy,hf⟩,hr⟩
    exact ⟨fun i hi ↦ by by_contra hn; exact hi (hf i hn),hy,hr⟩
  have hc : IsClosed {x | Fiber D F S I a x} := by
    rw [he]
    exact ((slab_closed D F).inter (fixed_closed D Sᶜ 0)).inter (fixed_closed D I a)
  apply (isCompact_Icc (a := (0 : Fin n → ℝ)) (b := 1)).of_isClosed_subset hc
  intro x hx
  have hb (i : Fin n) : 0 ≤ x i ∧ x i ≤ 1 := by
    obtain ⟨k,hk⟩ := hm.identityRows i
    rw [← hk x]
    exact hx.slab.1 _
  exact ⟨fun i ↦ (hb i).1,fun i ↦ (hb i).2⟩

theorem Fiber.corner (hm : MassRows D F γ) (hy : Fiber D F S I a y)
    (L : (Fin n → ℝ) →ₗ[ℝ] ℝ) :
    ∃ v, Corner D F S I a v ∧ L v ≤ L y := by
  let U := {x | Fiber D F S I a x}
  have hc : IsCompact U := fiber_compact hm _ _ _
  have hl := L.continuous_of_finiteDimensional
  obtain ⟨m,hm',hmin⟩ := hc.exists_isMinOn ⟨y,hy⟩ hl.continuousOn
  let W := U ∩ {x | L x = L m}
  have hw : IsCompact W := hc.inter_right (isClosed_eq hl continuous_const)
  obtain ⟨v,⟨hvs,hve⟩,he⟩ := hw.extremePoints_nonempty ⟨m,hm',rfl⟩
  change L v = L m at hve
  refine ⟨v,⟨hvs,?_⟩,hve.le.trans (hmin hy)⟩
  intro d hp hn
  have h₁ : L m ≤ L (v+d) := hmin hp
  have h₂ : L m ≤ L (v-d) := hmin hn
  rw [map_add] at h₁
  rw [map_sub] at h₂
  have hy' : v+d ∈ W := ⟨hp,show L (v+d) = L m by rw [map_add]; linarith⟩
  have hz' : v-d ∈ W := ⟨hn,show L (v-d) = L m by rw [map_sub]; linarith⟩
  exact add_eq_left.mp (he hy' hz' ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,by module⟩)


def ProjectedVertex (D : Matrix ι (Fin n) ℤ) (F : Matrix κ (Fin n) ℝ)
    (S : Set ι) (I : Finset ι) (a : ι → ℝ) : Prop :=
  ∀ x y, InQ3 D F x → InQ3 D F y → On D S x → On D S y →
    (∀ i ∈ I, (realMat D *ᵥ x) i + (realMat D *ᵥ y) i = 2 * a i) →
    ∀ i ∈ I, (realMat D *ᵥ x) i = a i

theorem segment_on (hv : On D S v) (hp : InQ3 D F (v+y)) (hn : InQ3 D F (v-y)) :
    On D S (v+y) ∧ On D S (v-y) := by
  have he (i) (hi : i ∉ S) : (realMat D *ᵥ (v+y)) i = 0 ∧ (realMat D *ᵥ (v-y)) i = 0 := by
    have h₁ := (hp.1 i).1
    have h₂ := (hn.1 i).1
    rw [mulVec_add,Pi.add_apply,hv.off hi] at h₁ ⊢
    rw [mulVec_sub,Pi.sub_apply,hv.off hi] at h₂ ⊢
    constructor <;> linarith
  exact ⟨fun i hi ↦ by by_contra hh; exact hi (he i hh).1,
    fun i hi ↦ by by_contra hh; exact hi (he i hh).2⟩

theorem Corner.vertex {P : Set ι} {J : Finset ι} (h : Corner D F S I a v)
    (hv : On D P v) (hp : ProjectedVertex D F P J a) (hj : J ⊆ I)
    (hz : ∀ i ∈ I, i ∉ J → a i = 0) : Vertex D F v := by
  refine ⟨h.1.slab,?_⟩
  intro d hx hy
  obtain ⟨hx',hy'⟩ := segment_on h.1.onFace hx hy
  obtain ⟨h₁,h₂⟩ := segment_on hv hx hy
  have he (i) (hi : i ∈ I) :
      (realMat D *ᵥ (v+d)) i + (realMat D *ᵥ (v-d)) i = 2 * a i := by
    rw [mulVec_add,mulVec_sub,Pi.add_apply,Pi.sub_apply,h.1.readings i hi];ring
  have h₃ := hp _ _ hx hy h₁ h₂ (fun i hi ↦ he i (hj hi))
  have h₄ (i) (hi : i ∈ I) : (realMat D *ᵥ (v+d)) i = a i := by
    by_cases hi' : i ∈ J
    · exact h₃ i hi'
    linarith [hz i hi hi',he i hi,(hx.1 i).1,(hy.1 i).1]
  exact h.2 d ⟨hx',hx,h₄⟩ ⟨hy',hy,fun i hi ↦ by linarith [he i hi,h₄ i hi]⟩

def single (p : ι) (i : ι) : ℝ := if i = p then 1 else 0

def pair (p k : ι) (i : ι) : ℝ :=
  (2/3:ℝ) * single p i + (1/3:ℝ) * single k i

def midpointAt (p k l : ι) (i : ι) : ℝ :=
  single p i + (1/2:ℝ) * single k i + (1/2:ℝ) * single l i

theorem single_extreme (p : ι) : ProjectedVertex D F S I (single p) := by
  intro x y hx hy _ _ he i hi
  have h₁ := he i hi
  unfold single at *
  split_ifs at h₁ ⊢ <;> linarith [hx.1 i,hy.1 i]

end GroupOptimization.TrimodularIP.Positive
