import GeneralDeltaChallenges.DeviceExtract
import GeneralDeltaIP.DeviceTurns.Basic

/-! # The disjoint list of blocks needing a star operation -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Device.Extraction

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations GroupOptimization.GeneralDeltaIP.Flag Block

variable {E M T V C : Type} {A B D S Q P : Set E} {X U W H : Space E}
    {e : Fin 3 → E} {x y : Bits E} {k b n d : ℕ}
    {r : C → Fin 3 → E} {J : Finset C}
    {t : E → C} {s : M → C} {Y : Space E} {V' : Space M}
    {f : Bits E →ₗ[ZMod 2] Bits M} {c : C}
    {l : ∀ c : C, ↥(s ⁻¹' {c}) → E} {a : C → Option (Fin 3 → M)} {Z : C → Set E}

def slot {s : M → C} (l : ∀ c : C, ↥(s ⁻¹' {c}) → E) (j : M) : E :=
  l (s j) ⟨j,rfl⟩

theorem slot_eq (i : C) (j : ↥(s ⁻¹' {i})) : slot l j.val = l i j := by
  rcases j with ⟨j,hj⟩
  change s j = i at hj
  subst i
  rfl

variable (pos : ∀ i, Positions t s Y f i (Z i) (l i) (a i))
include pos

theorem tag_slot (j : M) : t (slot l j) = s j := (pos (s j)).inside ⟨_,rfl⟩

theorem injective : Injective (slot l) := by
  intro j k eq
  have same : s k = s j := by rw [← tag_slot pos k,← tag_slot pos j,eq]
  let b : ↥(s ⁻¹' {s j}) := ⟨k,same⟩
  have h := show (⟨j,rfl⟩ : ↥(s ⁻¹' {s j})) = b from
    (pos (s j)).injective (eq.trans (slot_eq (l := l) (s j) b))
  exact congrArg Subtype.val h

theorem away : Disjoint (⋃ i, Z i) (Set.range (slot l)) := by
  apply Set.disjoint_left.mpr
  rintro _ h ⟨j,rfl⟩
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp h
  have eq : t (slot l j) = i := (pos i).pins hi
  rw [tag_slot pos] at eq
  subst i
  exact Set.disjoint_left.mp (pos _).apart hi ⟨_,rfl⟩

abbrev Chosen (a : C → Option (Fin 3 → M)) := {i // (a i).isSome}

def triples (a : C → Option (Fin 3 → M)) (i : Chosen a) := (a i.val).get i.property

omit pos in
theorem chosen (i : Chosen a) : a i.val = some (triples a i) :=
  (Option.some_get i.property).symm

theorem labels (i : Chosen a) : Set.range (triples a i) = s ⁻¹' {i.val} :=
  ((pos i.val).triple _ (chosen i)).2.1

variable [Fintype C]

theorem apart : Apart (triples a) univ := by
  refine ⟨fun i _ ↦ ((pos i.val).triple _ (chosen i)).1,?_⟩
  intro i _ j _ ne
  rw [labels pos,labels pos]
  exact Set.disjoint_left.mpr fun _ hi hj ↦ ne (Subtype.ext ((show s _ = i.val from hi).symm.trans hj))

theorem even (h : Realizes Y f U) : Even (U.map f) (triples a) univ := by
  rintro i _ _ ⟨y,hy,rfl⟩
  exact ((pos i.val).triple _ (chosen i)).2.2 _ (h.1 hy)

theorem value (w : Bits M) (i : C) :
    Set.EqOn (turn (triples a) univ w) (decode (a i) w) (s ⁻¹' {i}) := by
  intro j hj
  cases eq : a i with
  | none =>
    apply turn_off w j
    intro z _ mem
    rw [labels pos] at mem
    have same : z.val = i := (show s j = z.val from mem).symm.trans hj
    have h := z.property
    simp [same,eq] at h
  | some r =>
    let z : Chosen a := ⟨i,by simp [eq]⟩
    have same : triples a z = r := Option.some.inj ((chosen z).symm.trans eq)
    have mem : j ∈ Set.range (triples a z) := (labels pos z).symm ▸
      (show j ∈ s ⁻¹' {z.val} from hj)
    obtain ⟨u,rfl⟩ := mem
    change _ = omitOne r w _
    rw [(apart pos).turn_link (mem_univ z),← same,omitOne_apply,shift_on,mul_one]

end GroupOptimization.GeneralDeltaIP.Device.Extraction
