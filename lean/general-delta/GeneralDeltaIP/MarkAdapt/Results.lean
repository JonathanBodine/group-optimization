import GeneralDeltaChallenges.MarkAdapt
import GeneralDeltaIP.BlockClear.Pins

/-! # Boundary forms in the chosen representative coordinates

Subtract the unique private word with prescribed slot values and read the
three labels of the remainder. This is a linear operation on arbitrary
inputs. On feasible words the remainder agrees locally with a center word,
so the three readings detect precisely the private section.
-/

namespace GroupOptimization.GeneralDeltaIP.Mark

open Binary Block Wing Function
open scoped Classical

namespace Adaptation

variable {ι C : Type} {B : Submodule (ZMod 2) (ι → ZMod 2)} {D I : Set ι}
    {e : Fin 3 → ι} {p : ι → C}

theorem completion (h : Private B D I) :
    ∃ f : (ι → ZMod 2) →ₗ[ZMod 2] (ι → ZMod 2),
      ∀ x, f x ∈ B ∧ support (f x) ⊆ D ∧ ∀ i ∈ D ∩ I, f x i = x i := by
  choose z hz using fun x ↦ (h x).exists
  have off (x) (i : ι) (hi : i ∉ D) : z x i = 0 :=
    by_contra fun live ↦ hi ((hz x).2.1 live)
  refine ⟨{ toFun := z, map_add' := ?_, map_smul' := ?_ },hz⟩
  · intro x y
    refine (h (x+y)).unique (hz _) ⟨B.add_mem (hz x).1 (hz y).1,?_,?_⟩
    · intro i live
      by_contra hi
      exact live (by simp [off x i hi,off y i hi])
    intro i hi
    simp [(hz x).2.2 i hi,(hz y).2.2 i hi]
  intro a x
  refine (h (a • x)).unique (hz _) ⟨B.smul_mem a (hz x).1,?_,?_⟩
  · intro i live
    by_contra hi
    exact live (by simp [off x i hi])
  intro i hi
  simp [(hz x).2.2 i hi]

theorem triangle {g : Ports ι} (tri : Triangle (center B I) e)
    (lift : ∀ x ∈ B, ∃ y ∈ center B I, ∀ j, g j x = y (e j))
    (agree : ∀ x ∈ center B I, ∀ j, g j x = x (e j)) :
    Triangle (B.map (mark D g)) Sum.inr := by
  refine ⟨Sum.inr_injective,fun a b c ↦ ?_⟩
  rw [← tri.2]
  constructor
  · rintro ⟨_,⟨x,hx,rfl⟩,rfl,rfl,rfl⟩
    obtain ⟨y,hy,eq⟩ := lift x hx
    exact ⟨y,hy,(eq 0).symm,(eq 1).symm,(eq 2).symm⟩
  rintro ⟨x,hx,rfl,rfl,rfl⟩
  exact ⟨_,⟨x,hx.1,rfl⟩,agree x hx 0,agree x hx 1,agree x hx 2⟩

theorem build [Fintype C] (hp : Pivots B p I) (hd : Whole p D) (priv : Private B D I)
    (reads : ReadsAll (center B I) D e) : ∃ g, Adapts B D I e g := by
  obtain ⟨f,spec⟩ := completion priv
  let g : Ports ι := fun j ↦ (LinearMap.proj (e j)).comp (LinearMap.id - f)
  have eval (x) (j) : g j x = x (e j) - f x (e j) := rfl
  have agree (x) (hx : x ∈ center B I) (j) : g j x = x (e j) := by
    have zero : f x = 0 := by
      refine (priv x).unique (spec x) ⟨B.zero_mem,by simp,fun i hi ↦ ?_⟩
      exact (congrFun (LinearMap.mem_ker.mp hx.2) ⟨i,hi.2⟩).symm
    rw [eval,zero,Pi.zero_apply,sub_zero]
  have clear (x) (hx : x ∈ B) :
      ∃ y ∈ center B I, ∀ i ∈ D, x i - f x i = y i := by
    have mem : restrictCoords (ZMod 2) D (x - f x) ∈ project (center B I) D := by
      rw [hp.project_center hd]
      exact ⟨mem_project.mpr ⟨_,B.sub_mem hx (spec x).1,rfl⟩,LinearMap.mem_ker.mpr
        (funext fun i ↦ sub_eq_zero.mpr ((spec x).2.2 _ i.property).symm)⟩
    obtain ⟨y,hy,eq⟩ := mem_project.mp mem
    exact ⟨y,hy,fun i hi ↦ (congrFun eq ⟨i,hi⟩).symm⟩
  refine ⟨g,⟨?_,triangle reads.2.1 ?_ agree⟩,?_,agree⟩
  · intro x hx
    constructor
    · intro zero
      obtain ⟨y,hy,eq⟩ := clear x hx
      have vanish := reads.2.2 y hy (fun j ↦ (eq _ (reads.1 j)).symm.trans (zero j))
      refine mem_sectionSpace.mpr ⟨f x,(spec x).1,?_,?_⟩
      · exact funext fun i ↦ show f x i = 0 from
          by_contra fun h ↦ i.property ((spec x).2.1 h)
      exact funext fun i ↦ (sub_eq_zero.mp ((eq i i.property).trans (vanish i i.property))).symm
    intro mem j
    obtain ⟨z,hz,pin,eq⟩ := mem_sectionSpace.mp mem
    have same : f x = z := by
      refine (priv x).unique (spec x) ⟨hz,?_,fun i hi ↦ congrFun eq ⟨i,hi.1⟩⟩
      exact fun i ne ↦ by_contra fun out ↦ ne (congrFun pin ⟨i,out⟩)
    rw [eval,same]
    exact sub_eq_zero.mpr (congrFun eq ⟨_,reads.1 j⟩).symm
  · intro x hx
    obtain ⟨y,hy,eq⟩ := clear x hx
    exact ⟨y,hy,fun j ↦ eq _ (reads.1 j)⟩
  intro x y eq j
  have same : f x = f y := (priv y).unique
    ⟨(spec x).1,(spec x).2.1,fun i hi ↦ ((spec x).2.2 i hi).trans (eq i hi.1)⟩ (spec y)
  rw [eval,eval,same,eq _ (reads.1 j)]

end Adaptation

theorem adapt : Adapt := by
  intro ι C _ _ B p I c e hp reads
  exact Adaptation.build hp (fun _ _ eq hi ↦ eq.symm.trans hi) (hp c) reads

end GroupOptimization.GeneralDeltaIP.Mark
