import GeneralDeltaChallenges.RelationReduced
import GeneralDeltaIP.GroupLaws.Basic

/-! # Restricting the marked coordinates to a supporting set -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Relations.Prune

open Module Function Finset Block Wing
open scoped Classical

variable {E M : Type} {T L : Rel E M} {D : Set M}

def name (E : Type) (D : Set M) : E ⊕ D → E ⊕ M := Sum.map id Subtype.val

def cut (E : Type) (D : Set M) : Bits (E ⊕ M) →ₗ[ZMod 2] Bits (E ⊕ D) :=
  LinearMap.funLeft _ _ (name E D)

def prune (T : Rel E M) (D : Set M) := T.map (cut E D)

def pad (D : Set M) : Bits D →ₗ[ZMod 2] Bits M :=
  LinearMap.pi fun m ↦ if h : m ∈ D then LinearMap.proj ⟨m,h⟩ else 0

def expand (E : Type) (D : Set M) : Bits (E ⊕ D) →ₗ[ZMod 2] Bits (E ⊕ M) :=
  LinearMap.pi (Sum.elim (fun e ↦ LinearMap.proj (.inl e))
    (fun m ↦ (LinearMap.proj m).comp ((pad D).comp (marks E D))))

theorem pad_mem (z : Bits D) (i : D) : pad D z i.val = z i := by
  change (if h : i.val ∈ D then (LinearMap.proj ⟨i.val,h⟩ : Bits D →ₗ[ZMod 2] ZMod 2)
    else 0) z = _
  rw [dite_eq_left i.property]
  rfl

theorem pad_out (z : Bits D) {m : M} (h : m ∉ D) : pad D z m = 0 := by
  change (if k : m ∈ D then (LinearMap.proj ⟨m,k⟩ : Bits D →ₗ[ZMod 2] ZMod 2)
    else 0) z = _
  rw [dite_eq_right h]
  rfl

theorem pad_support (z : Bits D) :
    support (pad D z) = Subtype.val '' support z := by
  ext m
  constructor
  · intro h
    have hm : m ∈ D := by_contra fun hn ↦ h (pad_out z hn)
    exact ⟨⟨m,hm⟩,fun e ↦ h ((pad_mem z ⟨m,hm⟩).trans e),rfl⟩
  rintro ⟨i,h,rfl⟩
  exact fun e ↦ h ((pad_mem z i).symm.trans e)

theorem pad_weight (z : Bits D) : wt (pad D z) = wt z := by
  rw [wt,pad_support,Set.ncard_image_of_injective _ Subtype.val_injective]
  rfl

theorem outside (sub : active T ⊆ D) {x} (hx : x ∈ T) {m} (hm : m ∉ D) :
    x (.inr m) = 0 := by
  by_contra ne
  exact hm (sub ⟨x,hx,ne⟩)

theorem invert (sub : active T ⊆ D) {x} (hx : x ∈ T) : expand E D (cut E D x) = x := by
  funext i
  rcases i with e|m
  · rfl
  change pad D (marks E D (cut E D x)) m = _
  by_cases hm : m ∈ D
  · exact pad_mem _ ⟨m,hm⟩
  rw [pad_out _ hm,outside sub hx hm]

theorem recover (sub : active T ⊆ D) {x} (hx : x ∈ T) :
    pad D (marks E D (cut E D x)) = marks E M x :=
  congrArg (marks E M) (invert sub hx)

theorem inj (sub : active T ⊆ D) {x y} (hx : x ∈ T) (hy : y ∈ T)
    (eq : cut E D x = cut E D y) : x = y :=
  (invert sub hx).symm.trans ((congrArg _ eq).trans (invert sub hy))

theorem reach (T : Rel E M) (D : Set M) : active (prune T D) = Subtype.val ⁻¹' active T := by
  ext i
  constructor
  · rintro ⟨_,⟨x,hx,rfl⟩,h⟩
    exact ⟨x,hx,h⟩
  rintro ⟨x,hx,h⟩
  exact ⟨_,⟨x,hx,rfl⟩,h⟩

theorem count (sub : active T ⊆ D) :
    (active (prune T D)).ncard = (active T).ncard := by
  rw [reach,← Set.ncard_image_of_injective ((Subtype.val : D → M) ⁻¹' active T) Subtype.val_injective,
    Set.image_preimage_eq_of_subset]
  exact fun m h ↦ ⟨⟨m,sub h⟩,rfl⟩

theorem subset (le : L ≤ T) (sub : active T ⊆ D) : active L ⊆ D := by
  rintro _ ⟨x,hx,hn⟩
  exact sub ⟨x,le hx,hn⟩

theorem rank [Fintype E] [Fintype M] (sub : active T ⊆ D) :
    finrank (ZMod 2) (prune T D) = finrank (ZMod 2) T := by
  have f : Injective ((cut E D).comp T.subtype) :=
    fun x y h ↦ Subtype.ext (inj sub x.property y.property h)
  have h := LinearMap.finrank_range_of_inj f
  rwa [LinearMap.range_comp,Submodule.range_subtype] at h

end GroupOptimization.GeneralDeltaIP.Relations.Prune
