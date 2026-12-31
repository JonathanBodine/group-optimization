import GeneralDeltaChallenges.LaminarSample
import GeneralDeltaIP.LaminarBasics.Basic
import GeneralDeltaIP.InterpolationCounts.Results

/-! # Sampling a failure of local compatibility on the active parts -/

namespace GroupOptimization.GeneralDeltaIP.Laminar

open Relations Function
open scoped Classical

theorem activeSet : ActiveSet := by
  intro I J _ _ f R S P twiceR sub size
  let F (i) := {A ∈ P | active f i A}
  have small (i) (hi : i ∈ S) : (F i).ncard ≤ 2 := by
    by_contra! many
    obtain ⟨T,inc,card⟩ := Set.exists_subset_card_eq (show 3 ≤ (F i).ncard from many)
    obtain ⟨A,B,C,ab,ac,bc,rfl⟩ := Set.ncard_eq_three.mp card
    have ha := inc (show A ∈ ({A,B,C} : Set (Set I)) by simp)
    have hb := inc (show B ∈ ({A,B,C} : Set (Set I)) by simp)
    have hc := inc (show C ∈ ({A,B,C} : Set (Set I)) by simp)
    exact (twiceR i (sub hi) A ha.1 B hb.1 C hc.1 ha.2 hb.2 hc.2).elim ab
      (fun h ↦ h.elim ac bc)
  have inc : {A ∈ P | ∃ i ∈ S, active f i A} ⊆ ⋃ i ∈ S, F i := by
    rintro A ⟨ha,i,hi,act⟩
    exact Set.mem_iUnion₂.mpr ⟨i,hi,ha,act⟩
  exact (Set.ncard_le_ncard inc).trans ((Interpolation.unionBound S F 2 small).trans (by omega))

namespace Sampling

variable {I J : Type} {P D : Set (Set I)} {S : Set J} {f : J → Bits I}

theorem enumerate [Fintype J] (live : S.Nonempty) (size : S.ncard ≤ 4) :
    ∃ (row : Fin 4 → J) (idx : J → Fin 4), (∀ a, row a ∈ S) ∧ ∀ i ∈ S, row (idx i) = i := by
  let _ : Nonempty S := live.to_subtype
  obtain ⟨p⟩ : Nonempty (S ↪ Fin 4) := by
    apply Embedding.nonempty_of_card_le
    rwa [Fintype.card_fin,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
  refine ⟨fun a ↦ (invFun p a).val,extend Subtype.val p 0,fun a ↦ (invFun p a).property,?_⟩
  intro i hi
  have eq : extend Subtype.val p 0 i = p ⟨i,hi⟩ :=
    Subtype.val_injective.extend_apply p 0 ⟨i,hi⟩
  rw [eq]
  exact congrArg Subtype.val (leftInverse_invFun p.injective ⟨i,hi⟩)

/-- Enumerate one column for each realised joint reading in each active part.
Unused slots may all point to the same column. -/
theorem columns [Fintype I] (f : J → Bits I) (row : Fin 4 → J)
    (dis : parts P) (sub : D ⊆ P) (size : D.ncard ≤ 8) (live : (⋃₀ D).Nonempty) :
    ∃ (col : Fin 128 → I) (pick : I → Fin 128),
      (∀ b, col b ∈ ⋃₀ P) ∧
      (∀ A ∈ D, ∀ x ∈ A, col (pick x) ∈ A ∧ ∀ a, f (row a) (col (pick x)) = f (row a) x) ∧
      (∀ A ∈ P, A ∉ D → ∀ x ∈ A, pick x = 0) := by
  obtain ⟨x₀,h₀⟩ := live
  let U := ⋃₀ D
  choose owner inside belongs using fun x : U ↦ Set.mem_sUnion.mp x.property
  let key : U → D × Bits (Fin 4) := fun x ↦
    (⟨owner x,inside x⟩,fun a ↦ f (row a) x.val)
  obtain ⟨slot⟩ : Nonempty (D × Bits (Fin 4) ↪ Fin 128) := by
    apply Embedding.nonempty_of_card_le
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fun,Fintype.card_fin,ZMod.card,
      ← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
    omega
  let _ : Nonempty U := ⟨⟨x₀,h₀⟩⟩
  let keySlot := slot ∘ key
  let col := fun b ↦ (invFun keySlot b).val
  let pick := fun x ↦ if h : x ∈ U then keySlot ⟨x,h⟩ else 0
  refine ⟨col,pick,fun b ↦ Set.sUnion_mono sub (invFun keySlot b).property,?_,?_⟩
  · intro A ha x hx
    have mem : x ∈ U := Set.mem_sUnion.mpr ⟨A,ha,hx⟩
    let t : U := ⟨x,mem⟩
    let v := invFun keySlot (keySlot t)
    have eq : key v = key t :=
      slot.injective (invFun_eq (show keySlot t ∈ Set.range keySlot from Set.mem_range_self t))
    have orig : owner t = A := by_contra fun ne ↦
      Set.disjoint_left.mp (dis (sub (inside t)) (sub ha) ne) (belongs t) hx
    have same : owner v = A := (congrArg (fun k ↦ k.1.val) eq).trans orig
    simp only [pick,dite_eq_left mem]
    exact ⟨same ▸ belongs v,congrFun (congrArg Prod.snd eq)⟩
  intro A ha out x hx
  have miss : x ∉ U := by
    intro mem
    obtain ⟨B,hb,xb⟩ := Set.mem_sUnion.mp mem
    have ne : A ≠ B := fun eq ↦ out (eq.symm ▸ hb)
    exact Set.disjoint_left.mp (dis ha (sub hb) ne) hx xb
  exact dite_eq_right miss

end Sampling

theorem activeSample : ActiveSample := by
  intro I J _ _ f R P dis tw fail
  unfold localFit at fail
  push Not at fail
  obtain ⟨S,sub,small,bad⟩ := fail
  let D := {A ∈ P | ∃ i ∈ S, active f i A}
  have live : D.Nonempty := by
    by_contra none
    apply bad
    refine ⟨0,?_,?_⟩
    · intro i hi A ha
      have flat : constant (f i) A := by_contra fun act ↦ none ⟨A,ha,i,hi,act⟩
      simpa using flat
    intro i _ j _ full
    obtain ⟨x,_,eq,_⟩ := full 1 0
    exact zero_ne_one eq
  obtain ⟨A,ha,i,hi,act⟩ := live
  obtain ⟨x,hx,_⟩ := act.pair
  have activeCol : (⋃₀ D).Nonempty := ⟨x,Set.mem_sUnion.mpr ⟨A,⟨ha,i,hi,act⟩,hx⟩⟩
  obtain ⟨row,idx,inside,back⟩ := Sampling.enumerate ⟨i,hi⟩ small
  obtain ⟨col,pick,within,sample,idle⟩ := Sampling.columns f row dis
    (show D ⊆ P from fun _ h ↦ h.1) (activeSet f R S P tw sub small) activeCol
  let part (b c) := ∃ A ∈ P, col b ∈ A ∧ col c ∈ A
  refine ⟨⟨row,col,part,?_⟩,fun a ↦ sub (inside a),within,fun _ _ h ↦ h⟩
  intro u fixed
  by_contra good
  -- A successful assignment on the sample would extend to the whole array.
  let g (j : J) (y : I) := f j (col (pick y)) - u (idx j) (pick y)
  apply bad
  refine ⟨g,?_,?_⟩
  · intro j hj B hb y hy z hz
    by_cases hit : B ∈ D
    · obtain ⟨my,ey⟩ := sample B hit y hy
      obtain ⟨mz,ez⟩ := sample B hit z hz
      have same := fixed (idx j) (pick y) (pick z) ⟨B,hb,my,mz⟩
      have atY := ey (idx j)
      have atZ := ez (idx j)
      rw [back j hj] at atY atZ
      simp only [Pi.sub_apply,g,atY,atZ,sub_sub_cancel,same]
    have flat : constant (f j) B := by_contra fun act ↦ hit ⟨hb,j,hj,act⟩
    simp only [Pi.sub_apply,g,idle B hb hit y hy,idle B hb hit z hz,flat y hy z hz]
  intro j hj k hk full
  apply good
  refine ⟨idx j,idx k,?_⟩
  intro a b
  obtain ⟨y,_,l,r⟩ := full a b
  rw [back j hj,back k hk]
  exact ⟨pick y,l,r⟩

end GroupOptimization.GeneralDeltaIP.Laminar
