import GeneralDeltaChallenges.DeviceMinor
import GeneralDeltaIP.DevicePins.Results
import GeneralDeltaIP.DeviceExtract.Combine

/-! # Reading an internally four-connected minor on its surviving marks -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Device

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations GroupOptimization.GeneralDeltaIP.Flag Block

variable {E M T V C : Type} {A B D S Q P : Set E} {X U W H : Space E}
    {e : Fin 3 → E} {x y : Bits E} {k b n d : ℕ}
    {r : C → Fin 3 → E} {J : Finset C}
    {t : E → C} {s : M → C} {Y : Space E} {V' : Space M}
    {f : Bits E →ₗ[ZMod 2] Bits M} {c : C}
    {I : Type} {l : I → E} {u : Bits I →ₗ[ZMod 2] Bits I}

theorem Shape.mono {Z Z' : Space M} {S : Set M} (h : Shape Z S) (sub : Z' ≤ Z) :
    Shape Z' S := by
  rcases h with single | ⟨a,inj,eq,even⟩
  · exact .inl single
  exact .inr ⟨a,inj,eq,fun _ hx ↦ even _ (sub hx)⟩

theorem Frame.slice (fr : Frame t s Y f) (hx : x ∈ center Y P)
    (c : C) (off : ∀ j ∈ s ⁻¹' {c}, f x j = 0) :
    (t ⁻¹' {c}).indicator x ∈ center (Y ⊓ LinearMap.ker f) P := by
  refine Wing.mem_center_iff.mpr ⟨⟨fr.blocks {c} _ hx.1,LinearMap.mem_ker.mpr ?_⟩,?_⟩
  · rw [fr.blockMap _ _ hx.1]
    funext j
    by_cases h : j ∈ s ⁻¹' {c}
    · exact (Set.indicator_of_mem h _).trans (off j h)
    exact Set.indicator_of_notMem h _
  intro e he
  by_cases h : e ∈ t ⁻¹' {c}
  · exact (Set.indicator_of_mem h _).trans ((Wing.mem_center_iff.mp hx).2 e he)
  exact Set.indicator_of_notMem h _

theorem Realizes.pin {Q : Set M} (h : Realizes Y f U)
    (eq : (center Y P).map f = center (Y.map f) Q) :
    (center U P).map f = center (U.map f) Q := by
  apply le_antisymm
  · rintro _ ⟨x,hx,rfl⟩
    have mem : x ∈ center Y P := ⟨h.1 hx.1,hx.2⟩
    exact ⟨⟨x,hx.1,rfl⟩,(eq.le (Submodule.mem_map_of_mem mem)).2⟩
  intro z hz
  obtain ⟨x,hx,rfl⟩ := eq.ge (show z ∈ center (Y.map f) Q from
    ⟨Submodule.map_mono h.1 hz.1,hz.2⟩)
  exact ⟨x,⟨h.mem hx.1 hz.1,hx.2⟩,rfl⟩

theorem Frame.entry [Fintype E] [Fintype M]
    (fr : Frame t s Y f) (h : Realizes Y f U) (loc : LocalMap (t ∘ l) u)
    (zero : privatePart Y f P l ≤ LinearMap.ker u)
    (dis : Distinct ((survive U P l).map u) (t ∘ l)) (i : I) :
    ∃ j, s j = t (l i) ∧ ∀ x ∈ center U P, u (x ∘ l) i = f x j := by
  let a := (LinearMap.proj i).comp (u.comp (Replication.read (ZMod 2) l))
  let c := t (l i)
  have kill (x) (hx : x ∈ center Y P) (off : ∀ j ∈ s ⁻¹' {c}, f x j = 0) :
      a x = 0 := by
    let y := (t ⁻¹' {c}).indicator x
    have mem : y ∘ l ∈ privatePart Y f P l := ⟨_,fr.slice hx c off,rfl⟩
    have outside : u (x ∘ l - y ∘ l) i = 0 := by
      apply loc
      intro b eq
      exact sub_eq_zero.mpr (Set.indicator_of_mem (show l b ∈ t ⁻¹' {c} from eq) x).symm
    rw [map_sub,LinearMap.mem_ker.mp (zero mem),sub_zero] at outside
    exact outside
  have shape := (fr.shape c).mono (Submodule.map_mono (show center Y P ≤ Y from inf_le_left))
  rcases oneReading _ _ _ _ shape kill with all|⟨j,hj,eq⟩
  · obtain ⟨_,⟨_,⟨x,hx,rfl⟩,rfl⟩,ne⟩ := dis.1 i
    exact (ne (all x ⟨h.1 hx.1,hx.2⟩)).elim
  exact ⟨j,hj,fun x hx ↦ eq x ⟨h.1 hx.1,hx.2⟩⟩

theorem readBack : ReadBack := by
  intro E M C _ _ _ t s Y f fr U h I _ P l u loc zero dis
  choose a tag val using fr.entry h loc zero dis
  obtain ⟨Q,eq⟩ := pinMarks t s Y f fr P
  have marks := h.pin eq
  refine ⟨Q,a,?_,?_,?_⟩
  · intro i j same
    apply dis.2 i j
    · exact (tag i).symm.trans ((congrArg s same).trans (tag j))
    rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
    exact (val i x hx).trans ((congrArg (f x) same).trans (val j x hx).symm)
  · apply Set.disjoint_left.mpr
    rintro _ hit ⟨i,rfl⟩
    obtain ⟨_,⟨_,⟨x,hx,rfl⟩,rfl⟩,ne⟩ := dis.1 i
    have mem := marks.le (Submodule.mem_map_of_mem hx)
    exact ne ((val i x hx).trans ((Wing.mem_center_iff.mp mem).2 _ hit))
  unfold survive
  rw [← marks]
  ext w
  constructor
  · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
    exact ⟨f x,⟨x,hx,rfl⟩,funext fun i ↦ (val i x hx).symm⟩
  rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
  exact ⟨x ∘ l,⟨x,hx,rfl⟩,funext fun i ↦ val i x hx⟩

end GroupOptimization.GeneralDeltaIP.Device
