import GeneralDeltaChallenges.SwitchFrames
import GeneralDeltaIP.GridRead.Results

/-! # Restricting a frame and contracting a bipartite matching -/

namespace GroupOptimization.GeneralDeltaIP.Switch

open Relations Grid Function Matrix
open scoped Classical

theorem frameMinor : FrameMinor := by
  intro V R W I _ _ _ _ A a b ia ib
  let P : Set (V ⊕ R) := Sum.inl '' (Set.range b)ᶜ
  let f := Sum.map b a
  let B : I → Bits W := fun i j ↦ A (a i) (b j)
  have off (i) : f i ∉ P := by
    rcases i with j|i
    · rintro ⟨v,hv,eq⟩
      exact hv ⟨j,(Sum.inl.inj eq).symm⟩
    rintro ⟨v,_,eq⟩
    exact Sum.inl_ne_inr eq
  have restrict (y : Bits V) (zero : ∀ v ∉ Set.range b, y v = 0) :
      Sum.elim y (applyRows A y) ∘ f =
        Sum.elim (y ∘ b) (applyRows B (y ∘ b)) := by
    funext i
    rcases i with j|i
    · rfl
    change A (a i) ⬝ᵥ y = B i ⬝ᵥ (y ∘ b)
    symm
    exact Fintype.sum_of_injective b ib _ _
      (fun v hv ↦ by rw [zero v hv,mul_zero]) (fun _ ↦ rfl)
  refine (readMinor _ _).mpr ⟨P,f,ib.sumMap ia,off,?_⟩
  ext x
  rw [mem_pinRead]
  constructor
  · rintro ⟨_,⟨y,rfl⟩,pin,rfl⟩
    exact ⟨y ∘ b,(restrict y (fun v hv ↦ pin _ ⟨v,hv,rfl⟩)).symm⟩
  rintro ⟨w,rfl⟩
  let y := (Set.range b).indicator (extend b w 0)
  have zero : ∀ v ∉ Set.range b, y v = 0 := fun _ hv ↦ Set.indicator_of_notMem hv _
  have back : y ∘ b = w := funext fun j ↦
    (Set.indicator_of_mem (Set.mem_range_self j) _).trans (ib.extend_apply w 0 j)
  refine ⟨_,⟨y,rfl⟩,?_,?_⟩
  · rintro _ ⟨v,hv,rfl⟩
    exact zero v hv
  change Sum.elim y (applyRows A y) ∘ f = Sum.elim w (applyRows B w)
  rw [restrict y zero,back]

theorem matchMinor : Match := by
  intro n
  let P : Set (Rect n n) := {e | e.1 = e.2}
  let f : Clique.Edge n → Rect n n := fun e ↦ e.val.swap
  have inj : Injective f := fun _ _ h ↦ Subtype.ext (congrArg Prod.swap h)
  refine (readMinor _ _).mpr ⟨P,f,inj,fun e ↦ e.property.ne.symm,?_⟩
  ext x
  rw [mem_pinRead]
  constructor
  · rintro ⟨_,⟨p,rfl⟩,pin,rfl⟩
    have same (i : Fin n) : p (.inr i) = p (.inl i) := sub_eq_zero.mp (pin (i,i) rfl)
    refine ⟨p ∘ Sum.inl,?_⟩
    funext e
    change p (.inl e.val.1) - p (.inl e.val.2) = p (.inr e.val.1) - p (.inl e.val.2)
    rw [same]
  rintro ⟨u,rfl⟩
  refine ⟨_,⟨Sum.elim u u,rfl⟩,?_,rfl⟩
  rintro ⟨i,j⟩ eq
  change i = j at eq
  change u j - u i = 0
  rw [eq,sub_self]

end GroupOptimization.GeneralDeltaIP.Switch
