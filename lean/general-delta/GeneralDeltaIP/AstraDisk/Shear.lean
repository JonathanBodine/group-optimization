import GeneralDeltaIP.AstraDisk.Interpolate

/-! # Shear maps with prescribed action on marked segments -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Function Filter Topology Metric
open scoped Classical

namespace Clusters

variable {I : Type} {x y : I → ℝ} {p q u v : I → XY}
    {F G : XY → XY}

def Flat (p : I → XY) := Injective (fun i ↦ (p i).1)

def Tilted (u : I → XY) := ∀ i, (u i).1 ≠ 0

def swapXY (x : XY) : XY := (x.2,x.1)

structure Germs (F : XY → XY) (p u q v : I → XY) : Prop where
  continuous : Continuous F
  inject : Injective F
  localLine : ∀ i, ∀ᶠ t : ℝ in 𝓝 0, F (p i + t • u i) = q i + t • v i

lemma Germs.point (g : Germs F p u q v) (i : I) : F (p i) = q i := by
  simpa using (g.localLine i).self_of_nhds

lemma Germs.comp {r w : I → XY} (g : Germs F p u q v) (h : Germs G q v r w) :
    Germs (G ∘ F) p u r w := by
  refine ⟨h.continuous.comp g.continuous,h.inject.comp g.inject,fun i ↦ ?_⟩
  filter_upwards [g.localLine i,h.localLine i] with t l r
  rw [comp_apply,l,r]

lemma Germs.swap : Germs swapXY p u (swapXY ∘ p) (swapXY ∘ u) :=
  ⟨by unfold swapXY; fun_prop,fun _ _ h ↦ congrArg swapXY h,fun _ ↦ Eventually.of_forall
    fun _ ↦ rfl⟩

def shear (f : ℝ → ℝ) (x : XY) : XY := (x.1,x.2 + f x.1)

lemma shear.inject (f : ℝ → ℝ) : Injective (shear f) := by
  rintro ⟨x,y⟩ ⟨z,t⟩ h
  simp only [shear,Prod.mk.injEq] at h
  obtain ⟨rfl,w⟩ := h
  exact Prod.ext rfl (add_right_cancel w)

def put (p : I → XY) (z : I → ℝ) := fun i ↦ ((p i).1,z i)

lemma shear.make [Finite I] (hp : Flat p) (hu : Tilted u) (z w : I → ℝ) :
    ∃ f, Germs f p u (put p z) (put u w) := by
  obtain ⟨f,c,h⟩ := affineGerms hp (fun i ↦ z i - (p i).2)
    (fun i ↦ (w i - (u i).2)/(u i).1)
  refine ⟨shear f,by unfold shear; fun_prop,shear.inject f,fun i ↦ ?_⟩
  have t : Tendsto (fun t : ℝ ↦ (p i).1 + t*(u i).1) (𝓝 0) (𝓝 (p i).1) := by
    simpa using (show Continuous (fun t : ℝ ↦ (p i).1 + t*(u i).1) by fun_prop).tendsto 0
  filter_upwards [t.eventually (h i)] with x k
  refine Prod.ext rfl ?_
  change (p i).2 + x*(u i).2 + f ((p i).1+x*(u i).1) = z i + x*w i
  rw [k]
  have := hu i
  field_simp
  ring

def lean (a : ℝ) (p : XY) : XY := (p.1+a*p.2,p.2)

lemma lean.germs (a : ℝ) : Germs (lean a) p u (lean a ∘ p) (lean a ∘ u) := by
  refine ⟨by unfold lean; fun_prop,?_,fun i ↦ Eventually.of_forall fun t ↦ ?_⟩
  · rintro ⟨x,y⟩ ⟨z,t⟩ h
    simp only [lean,Prod.mk.injEq] at h
    obtain ⟨w,rfl⟩ := h
    exact Prod.ext (add_right_cancel w) rfl
  refine Prod.ext ?_ rfl
  simp only [lean,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,comp_apply,
    smul_eq_mul]
  ring

end Clusters

end GroupOptimization.GeneralDeltaIP.Astra.Disk
