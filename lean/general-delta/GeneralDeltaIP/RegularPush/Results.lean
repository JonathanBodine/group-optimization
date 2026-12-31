import GeneralDeltaChallenges.RegularCompress
import GeneralDeltaIP.DevicePins.Reading
import GeneralDeltaIP.RegularEnforce.Coverage

/-! # Carrying sparse equations through a boundary compression

On the projected shore, an equation of the original space reads at most
one boundary coordinate. Its other terms keep their original labels.
-/

namespace GroupOptimization.GeneralDeltaIP.RecoverRegular

open Binary BinaryCode Finset Matrix
open scoped Classical

variable {n p : ℕ} {U : Space n} {S T : Finset (Fin n)} {F : Box n p}
    {f : (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2}

private theorem portShape (low : order U S ≤ 2) (ports : Ports U S F) :
    Device.Shape ((upper U S).map F.vecMulLinear) Set.univ := by
  have count : p ≤ 1 ∨ p = 3 := by
    rw [ports.count]
    interval_cases order U S <;> decide
  rcases count with small | rfl
  · exact .inl fun i _ j _ ↦ Fin.ext (by omega)
  refine .inr ⟨id,Function.injective_id,Set.range_id,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  have even : (x ᵥ* F) 2 = (x ᵥ* F) 0 + (x ᵥ* F) 1 :=
    ((ports.image _).mp ⟨x,hx,rfl⟩) rfl
  change (x ᵥ* F) 0 + (x ᵥ* F) 1 + (x ᵥ* F) 2 = 0
  rw [even,CharTwo.add_self_eq_zero]

private theorem portRead (low : order U S ≤ 2) (ports : Ports U S F)
    (valid : U ≤ LinearMap.ker f) :
    (∀ x ∈ upper U S, f x = 0) ∨
      ∃ j : Fin p, ∀ x ∈ upper U S, f x = F.vecMulLinear x j := by
  have kill (x) (hx : x ∈ upper U S)
      (zero : ∀ j ∈ (Set.univ : Set (Fin p)), F.vecMulLinear x j = 0) : f x = 0 := by
    have mem := (ports.kernel x hx).mp (funext fun j ↦ zero j (Set.mem_univ j))
    exact LinearMap.mem_ker.mp (valid (mem_lower.mp mem).1)
  exact (Device.oneReading _ _ _ f (portShape low ports) kill).imp_right
    fun ⟨j,_,eq⟩ ↦ ⟨j,eq⟩

private theorem interior (low : order U S ≤ 2) (ports : Ports U S F)
    (valid : U ≤ LinearMap.ker f) (support : ∀ x, (∀ a ∈ T, x a = 0) → f x = 0) :
    ∃ L : Finset (Fin (Sᶜ.card + p)), L.card ≤ (T ∩ S).card ∧
      ∀ x ∈ allowedWords U S, (∀ i ∈ L, send S F x i = 0) → f (keepOn S x) = 0 := by
  by_cases hit : (T ∩ S).Nonempty
  · rcases portRead low ports valid with vanish | ⟨j,eq⟩
    · exact ⟨∅,by simp,fun x hx _ ↦ vanish (keepOn S x) hx⟩
    refine ⟨{j.natAdd Sᶜ.card},by rw [card_singleton]; exact card_pos.mpr hit,?_⟩
    intro x hx zero
    rw [eq (keepOn S x) hx]
    simpa only [send,LinearMap.coe_mk,AddHom.coe_mk,Fin.append_right,signal,LinearMap.comp_apply] using
      zero (j.natAdd Sᶜ.card) (mem_singleton_self _)
  refine ⟨∅,by simp,fun x _ _ ↦ support _ fun i hi ↦ ?_⟩
  exact ite_eq_right (show i ∉ S from fun h ↦ hit ⟨i,mem_inter.mpr ⟨hi,h⟩⟩)

private theorem exterior (T : Finset (Fin n)) (S : Finset (Fin n)) (F : Box n p) :
    ∃ L : Finset (Fin (Sᶜ.card + p)), L.card ≤ (T \ S).card ∧
      ∀ x, (∀ i ∈ L, send S F x i = 0) → ∀ i ∈ T \ S, x i = 0 := by
  have pick (i : ↥(T \ S)) : ∃ a : Fin Sᶜ.card, Sᶜ.orderEmbOfFin rfl a = i.val := by
    obtain ⟨a,eq⟩ := (Sᶜ.orderIsoOfFin rfl).surjective
      ⟨i.val,mem_compl.mpr (mem_sdiff.mp i.property).2⟩
    exact ⟨a,congrArg Subtype.val eq⟩
  choose a eq using pick
  let pos := fun i ↦ (a i).castAdd p
  refine ⟨(T \ S).attach.image pos,card_image_le.trans_eq card_attach,?_⟩
  intro x zero i hi
  have h := zero (pos ⟨i,hi⟩) (mem_image_of_mem _ (mem_attach _ _))
  change Fin.append (x ∘ Sᶜ.orderEmbOfFin rfl) (signal S F x) ((a ⟨i,hi⟩).castAdd p) = 0 at h
  rw [Fin.append_left,Function.comp_apply,eq] at h
  exact h

theorem pushCover : PushCover := by
  intro n p U S F R low ports covers f sparse valid x hx
  obtain ⟨T,small,support⟩ := sparse
  obtain ⟨K,sk,outside⟩ := exterior T S F
  obtain ⟨L,sl,inside⟩ := interior low ports valid support
  have le : (K ∪ L).card ≤ 3 := by
    apply (card_union_le _ _).trans
    apply (Nat.add_le_add sk sl).trans
    rwa [card_sdiff_add_card_inter]
  have lift := (coverage 3 _ _).mp covers (K ∪ L) le
    (mem_upper.mpr ⟨send S F x,hx.2,rfl⟩)
  obtain ⟨_,⟨y,hy,rfl⟩,eq⟩ := mem_upper.mp lift
  have same (i) (hi : i ∈ K ∪ L) : send S F (x - y) i = 0 := by
    rw [map_sub,Pi.sub_apply,sub_eq_zero]
    simpa [PathCube.keep,hi] using congrFun eq i
  have yo : y ∈ allowedWords U S := mem_upper.mpr ⟨y,hy,rfl⟩
  have left := inside (x-y) ((allowedWords U S).sub_mem hx.1 yo)
    (fun i hi ↦ same i (mem_union_right _ hi))
  have right := outside (x-y) (fun i hi ↦ same i (mem_union_left _ hi))
  have zero : f ((x-y) - keepOn S (x-y)) = 0 := by
    apply support
    intro i hi
    change (x-y) i - (if i ∈ S then (x-y) i else 0) = 0
    by_cases h : i ∈ S
    · rw [ite_eq_left h,sub_self]
    rw [ite_eq_right h,sub_zero]
    exact right i (mem_sdiff.mpr ⟨hi,h⟩)
  rw [map_sub,left,sub_zero,map_sub,LinearMap.mem_ker.mp (valid hy),sub_zero] at zero
  exact LinearMap.mem_ker.mpr zero

end GroupOptimization.GeneralDeltaIP.RecoverRegular
