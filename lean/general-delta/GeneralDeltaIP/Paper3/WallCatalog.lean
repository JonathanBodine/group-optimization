import GeneralDeltaIP.Paper3.WallChart
import GeneralDeltaIP.DevicePins.Reading

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S3.WallInputs

open Binary Relations Device Function Replication Block
open scoped Classical

variable {E M C : Type} {U Y : Space E} {V : Space M}
    {t : E → C} {s : M → C} {f : Bits E →ₗ[ZMod 2] Bits M}


variable {I : Type} {j : I → M} {g : M → Form I}

def Correct (Y : Space E) (f : Bits E →ₗ[ZMod 2] Bits M) (j : I → M)
    (g : M → Form I) :=
  ∀ x ∈ Y, LinearMap.pi g (data j f x) = f x

theorem forms (bij : Bijective (coord (Y.map f) j)) : ∃ g, Correct Y f j g := by
  let e := LinearEquiv.ofBijective _ bij
  let p := (Y.map f).subtype.comp e.symm.toLinearMap
  refine ⟨fun i ↦ (LinearMap.proj i).comp p,?_⟩
  intro x hx
  let v : Y.map f := ⟨_,x,hx,rfl⟩
  change (e.symm (e v)).val = v.val
  rw [e.symm_apply_apply]

theorem pinned (P : Set E) (z : Bits I) :
    z ∈ attainable (rel Y f j) P ↔ ∃ x ∈ center Y P, data j f x = z := by
  constructor
  · rintro ⟨v,hv,rfl⟩
    obtain ⟨mem,zero⟩ := Wing.mem_center_iff.mp hv
    obtain ⟨h,eq⟩ := relMem.mp mem
    exact ⟨_,Wing.mem_center_iff.mpr ⟨h,fun _ hi ↦ zero _ (Set.mem_image_of_mem _ hi)⟩,eq.symm⟩
  rintro ⟨x,hx,rfl⟩
  obtain ⟨mem,zero⟩ := Wing.mem_center_iff.mp hx
  refine ⟨_,Wing.mem_center_iff.mpr ⟨inject mem j f,?_⟩,rfl⟩
  rintro _ ⟨i,hi,rfl⟩
  exact zero i hi

theorem catalog [Fintype E] [Fintype C] [Fintype M] [Fintype I]
    (fr : Frame t s Y f) (input : Inputs t (s ∘ j) (rel Y f j))
    (full : Surjective (coord (Y.map f) j)) (corr : Correct Y f j g) :
    Catalog t (rel Y f j) s g := by
  have val (x) (hx : x ∈ Y) (k) : g k (data j f x) = f x k := congrFun (corr x hx) k
  refine ⟨?_,?_⟩
  · intro i a
    constructor
    · intro h
      have kill (x) (_ : x ∈ Y) (zero : ∀ k ∈ s ⁻¹' {i}, f x k = 0) :
          (a.comp (data j f)) x = 0 := by
        rw [LinearMap.comp_apply,← localForm _ _ _ input _ _ h]
        have eq : ((s ∘ j) ⁻¹' {i}).indicator (data j f x) = 0 := by
          ext k
          by_cases hk : k ∈ (s ∘ j) ⁻¹' {i}
          · rw [Set.indicator_of_mem hk]
            exact zero _ hk
          exact Set.indicator_of_notMem hk _
        rw [eq,map_zero]
      rcases oneReading Y f _ _ (fr.shape i) kill with dead|⟨k,hk,agree⟩
      · exfalso
        apply h.1
        apply LinearMap.ext
        intro z
        obtain ⟨x,hx,rfl⟩ := surj full z
        exact dead x hx
      refine ⟨k,hk,LinearMap.ext fun z ↦ ?_⟩
      obtain ⟨x,hx,rfl⟩ := surj full z
      exact (val x hx k).trans (agree x hx).symm
    rintro ⟨k,rfl,rfl⟩
    obtain ⟨P,sub,eq⟩ := fr.expose k
    refine ⟨?_,P,sub,?_⟩
    · obtain ⟨x,hx,ne⟩ := fr.live k
      intro h
      rw [← val x hx,h] at ne
      exact ne rfl
    ext z
    rw [pinned,LinearMap.mem_ker]
    constructor
    · rintro ⟨x,hx,rfl⟩
      have hit : f x ∈ center (Y.map f) {k} := eq.le ⟨x,hx,rfl⟩
      exact (val x hx.1 k).trans ((Wing.mem_center_iff.mp hit).2 k rfl)
    obtain ⟨x,hx,rfl⟩ := surj full z
    rw [val x hx]
    intro zero
    have hit : f x ∈ center (Y.map f) {k} := Wing.mem_center_iff.mpr
      ⟨⟨x,hx,rfl⟩,by rintro _ rfl; exact zero⟩
    obtain ⟨y,hy,agree⟩ := eq.ge hit
    exact ⟨y,hy,congrArg (read (ZMod 2) j) agree⟩
  intro k l same agree
  apply fr.distinct _ _ same
  intro x hx
  rw [← val x hx,← val x hx,agree]

theorem frameCompress [Fintype E] [Fintype C] [Fintype M]
    (fr : Frame t s Y f) (real : Realizes Y f U) :
    CompressionOn t U (U.map f) := by
  obtain ⟨I,_,j,inj,bij⟩ := chart (Y.map f)
  obtain ⟨g,corr⟩ := forms bij
  have input := inputs fr inj bij.2
  refine ⟨I,inferInstance,s ∘ j,rel Y f j,s,g,input,catalog fr input bij.2 corr,?_,?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact ⟨_,corr x (real.1 hx)⟩
  apply le_antisymm
  · intro x hx
    have hy := real.1 hx
    exact ⟨_,⟨inject hy j f,⟨x,hx,(corr x hy).symm⟩⟩,rfl⟩
  rintro _ ⟨v,⟨hv,mem⟩,rfl⟩
  obtain ⟨hy,eq⟩ := relMem.mp hv
  obtain ⟨x,hx,agree⟩ := Submodule.mem_comap.mp mem
  rw [eq,corr _ hy] at agree
  have inside : phys E I v - x ∈ U :=
    real.2 ⟨Y.sub_mem hy (real.1 hx),LinearMap.mem_ker.mpr (by rw [map_sub,agree,sub_self])⟩
  simpa using U.add_mem inside hx

theorem stepCompress [Fintype E] [Fintype M] {h : ℕ} (step : Step U V h) :
    ∃ W Z, Polarity U W ∧ distance W Z ≤ h ∧ Compression Z V := by
  obtain ⟨C,_,t,s,Y,W,Z,f,fr,pol,dist,real,rfl⟩ := step
  exact ⟨W,Z,pol,dist,(frameCompress fr real).raw⟩

end GroupOptimization.GeneralDeltaIP.Paper.S3.WallInputs
