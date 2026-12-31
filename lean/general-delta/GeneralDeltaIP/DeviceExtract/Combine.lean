import GeneralDeltaIP.DeviceExtract.Labels
import GeneralDeltaIP.DevicePins.Paste

/-! # The whole compression before the star operations -/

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
    {l : ∀ c : C, ↥(s ⁻¹' {c}) → E} {a : C → Option (Fin 3 → M)} {Z : C → Set E}

theorem Realizes.mem (h : Realizes Y f U) (hx : x ∈ Y) (hit : f x ∈ U.map f) :
    x ∈ U := by
  obtain ⟨y,hy,eq⟩ := hit
  have hsub : x-y ∈ Y ⊓ LinearMap.ker f :=
    ⟨Y.sub_mem hx (h.1 hy),LinearMap.mem_ker.mpr (by rw [map_sub,eq,sub_self])⟩
  exact (sub_add_cancel x y) ▸ U.add_mem (h.2 hsub) hy

namespace Extraction

theorem combined [Fintype C] (fr : Frame t s Y f) (h : Realizes Y f U)
    (pos : ∀ i, Positions t s Y f i (Z i) (l i) (a i)) :
    Replication.copies (center U (⋃ i, Z i)) (slot l) =
      (U.map f).comap (turn (triples a) univ) := by
  ext w
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨mem,pins⟩ := Wing.mem_center_iff.mp hx
    refine ⟨x,mem,?_⟩
    symm
    funext j
    let w := x ∘ slot l
    have rel (i : C) : Set.EqOn (decode (a i) w) (f x) (s ⁻¹' {i}) := by
      apply ((pos i).values x (h.1 mem) w).mp
      exact ⟨x,Wing.mem_center_iff.mpr ⟨h.1 mem,fun _ hm ↦ pins _ (Set.mem_iUnion.mpr ⟨i,hm⟩)⟩,
        rfl,funext fun b ↦ congrArg x (slot_eq (l := l) i b).symm⟩
    exact (value pos w (s j) (show j ∈ s ⁻¹' {s j} from rfl)).trans (rel (s j) rfl)
  rintro ⟨y,hy,hv⟩
  have step (i : C) : ∃ x ∈ center Y (Z i), f x = f y ∧
      x ∘ l i = w ∘ Subtype.val := by
    apply ((pos i).values y (h.1 hy) w).mpr
    rw [hv]
    exact (value pos w i).symm
  choose x hx fx lx using step
  let z := fun e ↦ x (t e) e
  obtain ⟨hz,fz⟩ := fr.paste x (fun i ↦ (hx i).1)
  have same : f z = f y := fz.trans (funext fun j ↦ congrFun (fx (s j)) j)
  refine ⟨z,Wing.mem_center_iff.mpr ⟨h.mem hz ⟨y,hy,same.symm⟩,?_⟩,?_⟩
  · intro e he
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp he
    have hi' : t e = i := (pos i).pins hi
    exact (Wing.mem_center_iff.mp (hx (t e))).2 e (hi'.symm ▸ hi)
  funext j
  change x (t (slot l j)) (slot l j) = w j
  rw [tag_slot pos]
  exact congrFun (lx (s j)) ⟨j,rfl⟩

end Extraction

open Extraction in
theorem extract_of_positions (getPos : ChoosePositions) : Extract := by
  intro E M C _ _ _ t s Y f fr U h
  choose Z l a pos using getPos t s Y f fr
  exact ⟨Chosen a,inferInstance,triples a,⋃ i, Z i,slot l,apart pos,even pos h,
    injective pos,away pos,combined fr h pos⟩

end GroupOptimization.GeneralDeltaIP.Device
