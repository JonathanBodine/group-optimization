import GeneralDeltaChallenges.MarkCount
import GeneralDeltaIP.Binary.Projection
import GeneralDeltaIP.Replication.Read

/-! # Lifting a panel from a projection

Each target block retains just its three designated readings. Distinct
exterior labels and pins therefore lift outside every target block.
Pinning the lifted coordinates commutes with projection, so both sides
of the comparison undergo the same pinning and coordinate reading.
-/

namespace GroupOptimization.GeneralDeltaIP.Mark

open Binary Block Function Replication
open scoped Classical

namespace Lifting

variable {ι C : Type} {n : ℕ} {p : ι → C} {M : Finset C} {X : Set ι}
  {e : ↥M → Fin 3 → ι} {r : ↥M → Fin 3 → ↥X} {τ : Fin n → ↥M}
  {f : Fin n → Fin 3 → ↥X}

theorem retained (comp : Compression p M X e r) (inside : ∀ c j, e c j ∈ fiber p c.val)
    (c : ↥M) (x : ↥X) (hx : x.val ∈ fiber p c.val) : ∃ j, x = r c j := by
  change p x.val = c.val at hx
  rcases (comp.2 _).mp x.property with miss | ⟨d,j,eq⟩
  · exact (miss (hx.symm ▸ c.property)).elim
  have same : c = d := Subtype.ext
    (hx.symm.trans ((congrArg p eq).trans (inside d j)))
  subst d
  exact ⟨j,Subtype.ext (eq.trans (comp.1 c j).symm)⟩

theorem layout (comp : Compression p M X e r) (inside : ∀ c j, e c j ∈ fiber p c.val)
    (distinct : Injective τ) (inj : Injective (labels (r ∘ τ) f)) :
    Layout (fun i ↦ fiber p (τ i).val) (fun i j ↦ (f i j).val) := by
  have unique (i j) (a b) (eq : (f i a).val = (f j b).val) :
      ((i, Sum.inr a) : Panel n) = (j, Sum.inr b) :=
    inj (Subtype.ext eq)
  have outside (i j) (a) : (f i a).val ∉ fiber p (τ j).val := by
    intro h
    obtain ⟨b,hb⟩ := retained comp inside (τ j) (f i a) h
    have eq : ((i, Sum.inr a) : Panel n) = (j, Sum.inl b) := inj hb
    cases eq
  constructor
  · intro i a b eq
    exact Sum.inr.inj (congrArg Prod.snd (unique i i a b eq))
  · intro i
    apply Set.disjoint_left.mpr
    rintro _ hi ⟨a,rfl⟩
    exact outside i i a hi
  intro i j ne
  apply Set.disjoint_left.mpr
  rintro x (hi|⟨a,rfl⟩) (hj|⟨b,he⟩)
  · exact ne (distinct (Subtype.ext ((show p x = (τ i).val from hi).symm.trans hj)))
  · subst x
    exact outside j i b hi
  · exact outside i j a hj
  exact ne (congrArg Prod.fst (unique i j a b he.symm))

theorem pins (A : Submodule (ZMod 2) (ι → ZMod 2)) (H : Set ↥X) :
    center (project A X) H = copies (center A (Subtype.val '' H)) Subtype.val := by
  ext y
  constructor
  · rintro ⟨⟨x,hx,rfl⟩,hz⟩
    refine mem_copies.mpr ⟨x,⟨hx,LinearMap.mem_ker.mpr ?_⟩,rfl⟩
    funext i
    obtain ⟨j,hj,eq⟩ := i.property
    change x i.val = 0
    rw [← eq]
    exact congrFun (LinearMap.mem_ker.mp hz) ⟨j,hj⟩
  rintro ⟨x,⟨hx,hz⟩,rfl⟩
  exact ⟨mem_project.mpr ⟨x,hx,rfl⟩,LinearMap.mem_ker.mpr
    (funext fun i ↦ congrFun (LinearMap.mem_ker.mp hz) ⟨i.val,Set.mem_image_of_mem _ i.property⟩)⟩

theorem panel_eq (comp : Compression p M X e r) (A : Submodule (ZMod 2) (ι → ZMod 2))
    (H : Set ↥X) (τ : Fin n → ↥M) (f : Fin n → Fin 3 → ↥X) :
    panel A (Subtype.val '' H) (e ∘ τ) (fun i j ↦ (f i j).val) =
      panel (project A X) H (r ∘ τ) f := by
  rw [panel,panel,pins,copies_comp]
  congr 1
  funext z
  rcases z with ⟨i,j|j⟩
  · exact (comp.1 (τ i) j).symm
  rfl

end Lifting

theorem liftPanel : LiftPanel := by
  intro ι C _ n A p M X e r V L comp inside exhibit
  obtain ⟨τ,f,H,b,distinct,_,inj,miss,eq⟩ := exhibit
  refine ⟨τ,fun i j ↦ (f i j).val,Subtype.val '' H,b,
    Lifting.layout comp inside distinct inj,?_,?_⟩
  · intro i
    apply Set.disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩ hi
    obtain ⟨j,rfl⟩ := Lifting.retained comp inside (τ i) x hi
    exact miss (i,.inl j) hx
  rw [Lifting.panel_eq comp,← eq]
  exact (distance_map_le (center (project A X) H) (center V H)
    (read (ZMod 2) (labels (r ∘ τ) f))).trans
      (distance_inf_le (project A X) V (LinearMap.ker (restrictCoords (ZMod 2) H)))

end GroupOptimization.GeneralDeltaIP.Mark
