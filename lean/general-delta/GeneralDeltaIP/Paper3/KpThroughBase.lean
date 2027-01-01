import GeneralDeltaIP.Paper3.KpExtract
import GeneralDeltaIP.CliqueThroughSlots.Results

/-!
# Lemma 3.14, folded cells and their vector-valued gains
-/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

namespace Kp

open Matrix Binary Relations Block Clique Function
open Module (finrank)
open scoped Classical


namespace Through

variable {E M : Type} {k l : ℕ} {U A W : Space E} {Q : Set E} {tag : E → E}
  {f : Bits E →ₗ[ZMod 2] Bits M} {g : Bits E →ₗ[ZMod 2] Bits (Fin k)}
  {R O : Set M} {i : E} {h : M → Gain.Word k}

/-- A difference of two distinct readings is carried by a single elementary
word in the folded cell. Equal readings will use a cleared original word. -/
def Good (A : Space E) (tag : E → E) (f : Bits E →ₗ[ZMod 2] Bits M)
    (g : Bits E →ₗ[ZMod 2] Bits (Fin k)) (R O : Set M)
    (i : E) (h : M → Gain.Word k) : Prop :=
  ∀ u ∈ inners (boundary A tag f) R i, ∀ v ∈ inners (boundary A tag f) R i,
    h u ≠ h v → ∃ x, Pair.Elementary (privateSpace (fold A f O) tag i) x ∧
      f x = pair u v ∧ g x = h u + h v

theorem zero : Good A tag f g R O i 0 := fun _ _ _ _ ne ↦ (ne rfl).elim

theorem shift (ok : Good A tag f g R O i h) (z : Gain.Word k) :
    Good A tag f g R O i (fun u ↦ h u + z) := by
  intro u hu v hv ne
  obtain ⟨x,hx,eq,val⟩ := ok u hu v hv (fun same ↦ ne (congrArg (· + z) same))
  refine ⟨x,hx,eq,?_⟩
  have zz : z + z = 0 := funext fun _ ↦ CharTwo.add_self_eq_zero _
  rw [val,add_add_add_comm,zz,add_zero]

theorem inside {T : E → Set M} : inners T R i ⊆ T i ∩ R := by
  unfold inners
  split
  · exact Set.Subset.rfl
  · exact Set.empty_subset _

/-- Subtract one base value to express all the projected differences as
allowed through bits in a single cell. -/
theorem down (ok : Good A tag f g R O i h)
    (p : Gain.Word k →ₗ[ZMod 2] Gain.Word k) (β : Fin k) :
    ∃ z : ZMod 2, ∀ v ∈ inners (boundary A tag f) R i,
      ThroughBit A tag f (p.comp g) R O β i v (p (h v) β + z) := by
  rcases (inners (boundary A tag f) R i).eq_empty_or_nonempty with none | ⟨u,hu⟩
  · exact ⟨0,fun v hv ↦ (Set.notMem_empty v (none ▸ hv)).elim⟩
  refine ⟨p (h u) β,?_⟩
  intro v hv
  by_cases van : p (h v) β + p (h u) β = 0
  · exact .inl van
  have ne : h v ≠ h u := fun eq ↦ van (by rw [eq,CharTwo.add_self_eq_zero])
  obtain ⟨x,hx,fx,gx⟩ := ok v hv u hu ne
  refine .inr ⟨v,(inside hv).2,u,(inside hu).2,fun eq ↦ ne (congrArg h eq),x,hx,fx,?_⟩
  rw [LinearMap.comp_apply,gx,map_add,Pi.add_apply]
  exact (by decide : ∀ a : ZMod 2, a ≠ 0 → a = 1) _ van

variable [Fintype E] [Fintype M]

theorem small (disp : SplitDisplay U Q l tag A W f g) (sub : ¬ boundary A tag f i ⊆ R)
    {a b : M} (ha : a ∈ boundary A tag f i ∩ R) (hb : b ∈ boundary A tag f i ∩ R)
    (ab : a ≠ b) : boundary A tag f i ∩ R ⊆ {a,b} := by
  have lt := Set.ncard_lt_ncard (show boundary A tag f i ∩ R ⊂ boundary A tag f i from
    ⟨Set.inter_subset_left,fun h ↦ sub (fun _ hx ↦ (h hx).2)⟩)
  have size := disp.boundary_small i
  have part : ({a,b} : Set M) ⊆ boundary A tag f i ∩ R :=
    Set.insert_subset ha (Set.singleton_subset_iff.mpr hb)
  exact (Set.eq_of_subset_of_ncard_le part (by rw [Set.ncard_pair ab]; omega)).symm.subset

/-- A nonzero projected gain forces exactly two retained contacts. The same
elementary word then realizes either orientation of their difference. -/
theorem up (disp : SplitDisplay U Q l tag A W f g) (clear : Cleared A tag f g R)
    (p : Gain.Word k →ₗ[ZMod 2] Gain.Word k) (β : Fin k) (w : Bits M)
    (allow : ∀ v ∈ inners (boundary A tag f) R i, ThroughBit A tag f (p.comp g) R O β i v (w v)) :
    ∃ h, Good A tag f g R O i h ∧ ∀ v ∈ inners (boundary A tag f) R i, w v = p (h v) β := by
  by_cases trivial : ∀ v ∈ inners (boundary A tag f) R i, w v = 0
  · refine ⟨0,zero,fun v hv ↦ ?_⟩
    simp [trivial v hv]
  push Not at trivial
  obtain ⟨j,hj,live⟩ := trivial
  obtain ⟨a,ha,b,hb,ab,x,hx,fx,bit⟩ := (allow j hj).resolve_left live
  rw [LinearMap.comp_apply] at bit
  obtain ⟨ca,cb⟩ := ThroughSlots.ends hx.1 fx ab
  have sub : ¬ boundary A tag f i ⊆ R := by
    intro bad
    rw [clear.whole i ⟨a,ca⟩ bad x (ThroughSlots.old hx.1),map_zero] at bit
    exact zero_ne_one bit
  have part := small disp sub ⟨ca,ha⟩ ⟨cb,hb⟩ ab
  refine ⟨fun u ↦ w u • g x,?_,?_⟩
  · intro u hu v hv ne
    have diff : w u ≠ w v := fun eq ↦ ne (congrArg (fun z ↦ z • g x) eq)
    have uv : u ≠ v := fun eq ↦ diff (congrArg w eq)
    refine ⟨x,hx,fx.trans ?_,?_⟩
    · have su : u = a ∨ u = b := part (inside hu)
      have sv : v = a ∨ v = b := part (inside hv)
      rcases su with rfl|rfl <;> rcases sv with rfl|rfl
      · exact (uv rfl).elim
      · rfl
      · rw [pair,pair,add_comm]
      · exact (uv rfl).elim
    rw [← add_smul,(by decide : ∀ a b : ZMod 2, a ≠ b → a + b = 1) _ _ diff,one_smul]
  intro v _
  rw [map_smul,Pi.smul_apply,bit,smul_eq_mul,mul_one]

theorem supply (disp : SplitDisplay U Q l tag A W f g) (clear : Cleared A tag f g R)
    (O : Set M) (proj : Space (Fin k) → Gain.Word k →ₗ[ZMod 2] Gain.Word k)
    (ker : ∀ Γ, LinearMap.ker (proj Γ) = Γ) :
    Gain.Supply (inners (boundary A tag f) R) (Good A tag f g R O) proj
      (fun Γ β ↦ ThroughBit A tag f ((proj Γ).comp g) R O β) := by
  refine ⟨fun _ ↦ ⟨0,zero⟩,fun _ _ ok ↦ shift ok,ker,?_,?_⟩
  · intro Γ β h ok
    choose z valid using fun i ↦ down (ok i) (proj Γ) β
    exact ⟨z,valid⟩
  intro Γ β w allow
  choose h ok lifts using fun i ↦ up disp clear (proj Γ) β (w i) (allow i)
  refine ⟨h,0,0,0,ok,fun _ ↦ zero,fun _ ↦ zero,?_⟩
  intro i v hv
  simp [lifts i v hv]

end Through

end Kp

end GroupOptimization.GeneralDeltaIP.Paper.S3
