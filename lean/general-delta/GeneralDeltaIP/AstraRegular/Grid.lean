import GeneralDeltaChallenges.AstraRegularGrid
import GeneralDeltaIP.GridOpp.Dual

/-! # Changing coordinates in represented minors -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Regular.FiniteGrid

open Binary Function Module
open Grid (Edge Vertex)
open scoped Classical

open Replication

variable {K E F G : Type} [Field K] {U : Submodule K (E → K)}
    {V : Submodule K (F → K)} {W : Submodule K (G → K)}

theorem scaled_one (U : Submodule K (E → K)) : scale 1 U = U := by
  have e : diagonal (1 : E → Kˣ) = LinearMap.id := by ext x i; simp [diagonal]
  simp [scale,e]

theorem scaled_mul (a b : E → Kˣ) (U : Submodule K (E → K)) :
    scale a (scale b U) = scale (a*b) U := by
  have e : (diagonal a).comp (diagonal b) = diagonal (a*b) := by
    ext x i
    simp [diagonal,mul_assoc]
  rw [scale,scale,scale,← Submodule.map_comp,e]

theorem scaled_read (a : E → Kˣ) (U : Submodule K (E → K)) (f : F → E) :
    copies (scale a U) f = scale (a ∘ f) (copies U f) := by
  rw [copies,scale,scale,copies,← Submodule.map_comp,← Submodule.map_comp]
  rfl

theorem scaled_dual [Fintype E] (a : E → Kˣ) (U : Submodule K (E → K)) :
    dual (scale a U) = scale a⁻¹ (dual U) := by
  have dot (x y) : diagonal a x ⬝ᵥ diagonal a⁻¹ y = x ⬝ᵥ y := by
    apply Finset.sum_congr rfl
    intro i _
    change a i * x i * (↑(a i)⁻¹ * y i) = x i * y i
    rw [mul_mul_mul_comm]
    simp
  ext z
  constructor
  · intro hz
    have eq : diagonal a⁻¹ (diagonal a z) = z := by
      ext i
      simp [diagonal]
    refine ⟨_,mem_dual.mpr ?_,eq⟩
    intro x hx
    rw [← dot,eq]
    exact mem_dual.mp hz _ ⟨x,hx,rfl⟩
  rintro ⟨y,hy,rfl⟩
  apply mem_dual.mpr
  rintro _ ⟨x,hx,rfl⟩
  exact (dot _ _).trans (mem_dual.mp hy x hx)

theorem scaled_section (a : E → Kˣ) (U : Submodule K (E → K)) (S : Set E) :
    sectionSpace (scale a U) S = scale (a ∘ Subtype.val) (sectionSpace U S) := by
  ext z
  constructor
  · intro hz
    obtain ⟨_,⟨x,hx,rfl⟩,off,rfl⟩ := mem_sectionSpace.mp hz
    refine ⟨_,mem_sectionSpace.mpr ⟨x,hx,?_,rfl⟩,rfl⟩
    ext i
    exact (mul_eq_zero.mp (show ↑(a i) * x i = 0 from congrFun off i)).resolve_left (a i).ne_zero
  rintro ⟨y,hy,rfl⟩
  obtain ⟨x,hx,off,rfl⟩ := mem_sectionSpace.mp hy
  refine mem_sectionSpace.mpr ⟨_,⟨x,hx,rfl⟩,?_,rfl⟩
  ext i
  exact mul_eq_zero_of_right _ (congrFun off i)

theorem scaled_steps (a : E → Kˣ) (h : Minor U V) : ∃ b, Minor (scale a U) (scale b V) := by
  induction h with
  | refl => exact ⟨a,.refl⟩
  | project _ S ih =>
    obtain ⟨b,m⟩ := ih
    refine ⟨b ∘ Subtype.val,?_⟩
    have p := m.project S
    change Minor _ (copies (scale b _) (Subtype.val (p := (· ∈ S)))) at p
    rw [scaled_read] at p
    exact p
  | sectionSpace _ S ih =>
    obtain ⟨b,m⟩ := ih
    exact ⟨_,(scaled_section b _ S) ▸ (m.sectionSpace S)⟩

theorem ScaledMinor.of_has (h : HasMinor U V) : ScaledMinor U V :=
  ⟨1,by rwa [scaled_one]⟩

theorem ScaledMinor.pre (h : ScaledMinor V W) (m : HasMinor U V) : ScaledMinor U W := by
  obtain ⟨a,g⟩ := h
  exact ⟨a,m.trans g⟩

theorem ScaledMinor.rescale (h : ScaledMinor U V) (a : E → Kˣ) : ScaledMinor (scale a U) V := by
  obtain ⟨b,I,X,m,e,eq⟩ := h
  obtain ⟨c,hc⟩ := scaled_steps a m
  exact ⟨(c ∘ e) * b,I,_,hc,e,by rw [scaled_read,eq,scaled_mul]⟩

theorem ScaledMinor.trans (h : ScaledMinor U V) (g : ScaledMinor V W) : ScaledMinor U W := by
  obtain ⟨a,m⟩ := h
  exact (g.rescale a).pre m

theorem ScaledMinor.dual [Fintype E] [Fintype F] (h : ScaledMinor U V) :
    ScaledMinor (Binary.dual U) (Binary.dual V) := by
  obtain ⟨a,h⟩ := h
  exact ⟨a⁻¹,by rw [← scaled_dual]; exact h.dual⟩

end GroupOptimization.GeneralDeltaIP.Astra.Regular.FiniteGrid
