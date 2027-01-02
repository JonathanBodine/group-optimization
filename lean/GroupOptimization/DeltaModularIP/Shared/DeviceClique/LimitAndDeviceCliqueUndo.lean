import GroupOptimization.DeltaModularIP.Shared.Device.Steps
import GroupOptimization.DeltaModularIP.Shared.DeviceClique.Limit
import GroupOptimization.DeltaModularIP.Shared.RationalWall.Complete
import GroupOptimization.DeltaModularIP.Shared.Clique.SeamRelation

/-! # Tracing a single retained triangle coordinate back to a spoke -/

namespace GroupOptimization.DeltaModularIP.Shared.DeviceClique

open Relations Device Device.Touch Block Replication Function
open scoped Classical

variable {E I : Type} {U : Space E} {e : Fin 3 → E} {q : I → E}

/-- If no pin lies on the triangle, the common shift can zero any one
spoke without changing the image or disturbing the other pins. -/
private theorem extra_pin (inj : Injective e) (free : shift e ∈ U)
    (P : Set E) (away : ∀ j, e j ∉ P) (j : Fin 3) :
    (center U (insert (e j) (touch e P))).map (omitOne e) =
      (center U (touch e P)).map (omitOne e) := by
  apply le_antisymm
  · apply Submodule.map_mono
    intro x hx
    obtain ⟨mem,zero⟩ := Wing.mem_center_iff.mp hx
    exact Wing.mem_center_iff.mpr ⟨mem,fun i hi ↦ zero i (.inr hi)⟩
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨mem,zero⟩ := Wing.mem_center_iff.mp hx
  refine ⟨x + x (e j) • shift e,Wing.mem_center_iff.mpr
    ⟨U.add_mem mem (U.smul_mem _ free),?_⟩,?_⟩
  · rintro i (rfl|hi)
    · simp [shift_on,CharTwo.add_self_eq_zero]
    have out : i ∉ Set.range e := by
      rcases hi with ⟨out,_⟩|⟨_,l,hl,_⟩
      · exact out
      exact (away l hl).elim
    simp [zero i hi,shift,out]
  have skip : omitOne e (shift e) = 0 := by
    change shift e + parity e (shift e) • shift e = 0
    rw [parity_shift inj,one_smul]
    exact funext fun i ↦ CharTwo.add_self_eq_zero (shift e i)
  rw [map_add,map_smul,skip,smul_zero,add_zero]

private theorem pinned_mate (inj : Injective e) (free : shift e ∈ U)
    (P : Set E) (a : Fin 3) :
    ∃ (j : Fin 3) (P' : Set E), j ≠ a ∧ e j ∈ P' ∧
      center (U.map (omitOne e)) P = (center U P').map (omitOne e) := by
  rw [pins inj free]
  by_cases hit : ∃ l, e l ∈ P
  · obtain ⟨l,hl⟩ := hit
    obtain ⟨j,ja,jl⟩ := third a l
    exact ⟨j,touch e P,ja,.inr ⟨⟨j,rfl⟩,l,hl,inj.ne jl⟩,rfl⟩
  obtain ⟨j,ja⟩ := exists_ne a
  exact ⟨j,insert (e j) (touch e P),ja,Set.mem_insert _ _,
    (extra_pin inj free P (fun l hl ↦ hit ⟨l,hl⟩) j).symm⟩

private theorem selected (thin : Thin q e) :
    ∃ a, ∀ i, q i ∈ Set.range e → q i = e a := by
  by_cases hit : ∃ i, q i ∈ Set.range e
  · obtain ⟨i,a,eq⟩ := hit
    exact ⟨a,fun k hk ↦ (congrArg q (thin hk (show q i ∈ Set.range e from ⟨a,eq⟩))).trans eq.symm⟩
  exact ⟨0,fun i hi ↦ (hit ⟨i,hi⟩).elim⟩

theorem undo :
    open Finset Matrix Module Binary Cap Saturation in
    open Clique in
    ∀ {E I : Type} [Fintype E] [Fintype I] (U : Space E)
      (q : I → E) (P : Set E) (R : Space I) (e : Fin 3 → E),
      Injective e → shift e ∈ U → Survivor (U.map (omitOne e)) q P R →
      Thin q e → Active R → ∃ q' P', Survivor U q' P' R ∧
        ∀ i, q' i = q i ∨ (q i ∈ Set.range e ∧ q' i ∈ Set.range e) := by
  rintro E I _ _ U q P R e inj free ⟨iq,_,image⟩ thin active
  obtain ⟨a,chosen⟩ := selected thin
  obtain ⟨j,P',ja,pin,lift⟩ := pinned_mate inj free P a
  obtain ⟨k,ka,kj⟩ := third a j
  let q' := fun i ↦ if q i ∈ Set.range e then e k else q i
  have mono : Injective q' := by
    intro i l same
    unfold q' at same
    split_ifs at same with hi hl hl
    · exact thin hi hl
    · exact (hl ⟨k,same⟩).elim
    · exact (hi ⟨k,same.symm⟩).elim
    exact iq same
  have read_eq (x) (hx : x ∈ center U P') :
      read (ZMod 2) q (omitOne e x) = read (ZMod 2) q' x := by
    funext i
    by_cases hi : q i ∈ Set.range e
    · rw [read_apply,read_apply,show q' i = e k from ite_eq_left hi,chosen i hi,
        mate ja.symm ka.symm kj.symm,(Wing.mem_center_iff.mp hx).2 _ pin,zero_add]
    rw [read_apply,read_apply,other hi,show q' i = q i from ite_eq_right hi]
  have same : copies (center U P') q' = R := by
    rw [lift] at image
    refine Eq.trans ?_ image
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨_,⟨x,hx,rfl⟩,read_eq x hx⟩
    rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
    exact ⟨x,hx,(read_eq x hx).symm⟩
  refine ⟨q',P',⟨mono,Set.disjoint_left.mpr ?_,same⟩,?_⟩
  · rintro _ ⟨i,rfl⟩ hi
    obtain ⟨z,hz,live⟩ := active i
    rw [← same] at hz
    obtain ⟨x,hx,rfl⟩ := hz
    exact live ((Wing.mem_center_iff.mp hx).2 _ hi)
  intro i
  by_cases hi : q i ∈ Set.range e
  · exact .inr ⟨hi,k,(show q' i = e k from ite_eq_left hi).symm⟩
  exact .inl (ite_eq_right hi)

end GroupOptimization.DeltaModularIP.Shared.DeviceClique

/-! # Undoing a family of disjoint star replacements -/

namespace GroupOptimization.DeltaModularIP.Shared.DeviceClique

open Device Finset
open scoped Classical

theorem reverse_of_undo (one : (
    open Matrix Module Binary Function Cap Saturation in
    open Relations Replication Block Clique in
    ∀ {E I : Type} [Fintype E] [Fintype I] (U : Space E)
      (q : I → E) (P : Set E) (R : Space I) (e : Fin 3 → E),
      Injective e → shift e ∈ U → Survivor (U.map (omitOne e)) q P R →
      Thin q e → Active R → ∃ q' P', Survivor U q' P' R ∧
        ∀ i, q' i = q i ∨ (q i ∈ Set.range e ∧ q' i ∈ Set.range e))) :
    open Matrix Module Binary Function Cap Saturation in
    open Relations Replication Block Clique in
    ∀ {E I C : Type} [Fintype E] [Fintype I] (U : Space E)
      (q : I → E) (P : Set E) (R : Space I) (r : C → Fin 3 → E) (J : Finset C),
      Apart r J → Free U r J → Survivor (U.map (turn r J)) q P R →
      (∀ j ∈ J, Thin q (r j)) → Active R → ∃ q' P', Survivor U q' P' R := by
  intro E I C _ _ U q P R r J apart free surv thin active
  induction J using Finset.induction_on generalizing q P with
  | empty =>
    rw [turn_empty,Submodule.map_id] at surv
    exact ⟨q,P,surv⟩
  | @insert i J hi ih =>
    have mem := mem_insert_self i J
    have sub : J ⊆ insert i J := subset_insert _ _
    have next : shift (r i) ∈ U.map (turn r J) :=
      ⟨_,free i mem,apart.turn_shift hi⟩
    rw [apart.turn_insert hi,Submodule.map_comp] at surv
    obtain ⟨q',P',prev,moved⟩ := one _ q P R (r i) (apart.1 i mem) next surv (thin i mem) active
    refine ih q' P' (apart.mono sub) (fun j hj ↦ free j (sub hj)) prev ?_
    intro j hj
    have dis := apart.2 j (sub hj) i mem (fun eq ↦ hi (eq ▸ hj))
    have old : q' ⁻¹' Set.range (r j) ⊆ q ⁻¹' Set.range (r j) := by
      intro a ha
      change q a ∈ Set.range (r j)
      rcases moved a with eq | both
      · rw [← eq]
        exact ha
      exact (Set.disjoint_left.mp dis ha both.2).elim
    exact fun _ ha _ hb ↦ thin j (sub hj) (old ha) (old hb)

end GroupOptimization.DeltaModularIP.Shared.DeviceClique

/-! # Lifting one surviving position per star and passing to the other polarity -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.DeviceClique

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication Block Device Clique

variable {E M C I : Type} {U W : Space E} {R : Space I} {P : Set E}
    {r : C → Fin 3 → E} {J : Finset C} {e : Fin 3 → E} {q : I → E}

theorem Survivor.minor (h : Survivor U q P R) : HasMinor U R :=
  (Grid.readMinor U R).mpr ⟨P,q,h.1,fun i ↦ Set.disjoint_left.mp h.2.1
    (Set.mem_range_self i),h.2.2⟩

theorem Survivor.opposite [Fintype E] [Fintype I] (h : Survivor U q P R) :
    Survivor (dual U) q (P ∪ Set.range q)ᶜ (dual R) := by
  have off (i) : q i ∉ P := Set.disjoint_left.mp h.2.1 (Set.mem_range_self i)
  refine ⟨h.1,Set.disjoint_left.mpr (fun _ hit out ↦ out (Or.inr hit)),?_⟩
  rw [← h.2.2,Mark.PanelDuality.dual_copies h.1 off]

theorem recover :
    ∀ {E I C : Type} [Fintype E] [Fintype I] (U : Space E)
      (q : I → E) (P : Set E) (R : Space I) (r : C → Fin 3 → E) (J : Finset C),
      Apart r J → Even U r J → Survivor U q P R → (∀ j ∈ J, Thin q (r j)) →
      Active R → HasMinor (U.comap (turn r J)) R := by
  intro E I C _ _ U q P R r J apart even surv thin live
  have initial : Survivor ((U.comap (turn r J)).map (turn r J)) q P R := by
    rwa [even.map_comap_turn]
  obtain ⟨q',P',other⟩ := reverse_of_undo undo _ q P R r J apart (apart.free_comap U) initial thin live
  exact other.minor

theorem Lacks.minor [Fintype E] [Fintype I] {n : ℕ} (lack : Lacks n U)
    (h : HasMinor U R) : Lacks n R :=
  ⟨fun m ↦ lack.1 (h.trans m),fun m ↦ lack.2 (h.dual.trans m)⟩

theorem Lacks.change [Fintype E] {n : ℕ} (lack : Lacks n U)
    (pol : Polarity U W) : Lacks n W := by
  rcases pol with rfl|rfl
  · exact lack
  exact ⟨lack.2,by rw [dual_dual]; exact lack.1⟩

theorem edit :
    ∀ {E : Type} [Fintype E] (U W : Space E) (p b : ℕ),
      Lacks p U → distance U W ≤ b → Lacks ((2*b+1)*p) W := by
  intro E _ U W p b lack cost
  rw [distance_comm] at cost
  exact ⟨fun m ↦ lack.1 (RationalWall.nearClique _ _ _ _ cost m),
    fun m ↦ lack.2 (RationalWall.nearClique _ _ _ _ (by rwa [distance_dual]) m)⟩

end GroupOptimization.DeltaModularIP.Shared.DeviceClique

end

/-! # Selecting at most one edge from each device -/

namespace GroupOptimization.DeltaModularIP.Shared.DeviceClique

open Binary Relations Replication Block Device Clique
open scoped Classical

/-- The ranges of the selected triples and the remaining singleton labels
form colour classes of size at most three. -/
private theorem colours {E C : Type} [Fintype E] {r : C → Fin 3 → E} {J : Finset C}
    (apart : Apart r J) :
    ∃ tag : E → C ⊕ E, (∀ j ∈ J, ∀ x ∈ Set.range (r j), tag x = .inl j) ∧
      ∀ a, (tag ⁻¹' {a}).ncard ≤ 3 := by
  let tag (x : E) : C ⊕ E :=
    if h : ∃ j ∈ J, x ∈ Set.range (r j) then .inl h.choose else .inr x
  refine ⟨tag,?_,?_⟩
  · intro j hj x hx
    have hit : ∃ i ∈ J, x ∈ Set.range (r i) := ⟨j,hj,hx⟩
    have eq : hit.choose = j := by
      by_contra ne
      exact Set.disjoint_left.mp (apart.2 _ hit.choose_spec.1 j hj ne) hit.choose_spec.2 hx
    unfold tag
    rw [dite_eq_left hit,eq]
  rintro (j|y)
  · have sub : tag ⁻¹' {Sum.inl j} ⊆ Set.range (r j) := by
      intro x hx
      change tag x = Sum.inl j at hx
      unfold tag at hx
      split at hx
      · next h => exact Sum.inl.inj hx ▸ h.choose_spec.2
      contradiction
    refine (Set.ncard_le_ncard sub).trans ?_
    rw [← Set.image_univ]
    exact le_trans Set.ncard_image_le (by rw [Set.ncard_univ,Nat.card_fin])
  have sub : tag ⁻¹' {Sum.inr y} ⊆ {y} := by
    intro x hx
    change tag x = Sum.inr y at hx
    unfold tag at hx
    split at hx
    · contradiction
    exact Sum.inr.inj hx
  exact (Set.ncard_le_ncard sub).trans (by simp)

theorem chooseThin :
    open Finset Matrix Module Function Cap Saturation in
    ∀ s, ∃ n, ∀ {E C : Type} [Fintype E] (U : Space E)
      (r : C → Fin 3 → E) (J : Finset C),
      Apart r J → HasMinor U (gradient n) →
        ∃ (q : Edge s → E) (P : Set E), Specified U q P ∧ ∀ j ∈ J, Thin q (r j) := by
  intro s
  obtain ⟨n,get⟩ := rainbow s 3
  refine ⟨n,?_⟩
  intro E C _ U r J apart minor
  obtain ⟨P,q,inj,off,eq⟩ := (Grid.readMinor U _).mp minor
  have spec : Specified U q P :=
    ⟨inj,Set.disjoint_left.mpr (by rintro _ ⟨i,rfl⟩; exact off i),eq⟩
  obtain ⟨tag,same,few⟩ := colours apart
  have small (a : C ⊕ E) : ((tag ∘ q) ⁻¹' {a}).ncard ≤ 3 :=
    (Set.ncard_le_ncard_of_injOn q (fun _ h ↦ h) inj.injOn).trans (few a)
  obtain ⟨f,distinct⟩ := get n le_rfl (tag ∘ q) small
  refine ⟨_,P,spec.thin f,?_⟩
  intro j hj i hi k hk
  exact distinct ((same j hj _ hi).trans (same j hj _ hk).symm)

theorem gradientActive :
    open Finset Matrix Module Function Cap Saturation in
    ∀ s, 3 ≤ s → Active (gradient s) ∧ Active (dual (gradient s)) := by
  intro s large
  constructor
  · intro e
    let u : Bits (Fin s) := Pi.single e.val.1 1
    refine ⟨difference s u,⟨u,rfl⟩,?_⟩
    change u e.val.1 - u e.val.2 ≠ 0
    simp [u,e.property.ne.symm]
  have spec : Specified (gradient s) id ∅ := by
    refine ⟨Function.injective_id,by simp,?_⟩
    rw [copies_id]
    ext x
    simp [Wing.mem_center_iff]
  intro e
  obtain ⟨x,hx,one,_⟩ := EdgeLift.lift spec large e
  exact ⟨x,hx,one.trans_ne one_ne_zero⟩

end GroupOptimization.DeltaModularIP.Shared.DeviceClique

/-! # Clique transfer in both polarities through one simultaneous compression -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.DeviceClique

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication Block Device Clique

variable {E M C I : Type} {U W : Space E} {R : Space I} {P : Set E}
    {r : C → Fin 3 → E} {J : Finset C} {e : Fin 3 → E} {q : I → E}

theorem replacements :
    ∀ s, 3 ≤ s → ∃ n, ∀ {E C : Type} [Fintype E] (U : Space E)
      (r : C → Fin 3 → E) (J : Finset C), Apart r J → Even U r J →
      Lacks s (U.comap (turn r J)) → Lacks n U := by
  intro s large
  obtain ⟨n,h⟩ := chooseThin s
  obtain ⟨live,co⟩ := gradientActive s large
  refine ⟨n,?_⟩
  intro E C _ U r J apart even small
  constructor
  · intro big
    obtain ⟨q,P,spec,thin⟩ := h U r J apart big
    exact small.1 (recover _ _ _ _ r J apart even spec thin live)
  intro big
  obtain ⟨q,P,spec,thin⟩ := h (dual U) r J apart big
  have raw : Survivor (dual U) q P (gradient s) := spec
  have dualSpec := raw.opposite
  rw [dual_dual] at dualSpec
  have largeDual := (recover _ _ _ _ r J apart even dualSpec thin co).dual
  rw [dual_dual] at largeDual
  exact small.2 largeDual

theorem compress :
    ∀ p, 3 ≤ p → ∃ n, ∀ {E M : Type} [Fintype E] [Fintype M]
      (U : Space E) (V : Space M), Lacks p U → Compression U V → Lacks n V := by
  intro p large
  obtain ⟨n,h⟩ := replacements p large
  refine ⟨n,?_⟩
  intro E M _ _ U V lack device
  obtain ⟨C,_,t,s,Y,f,fr,real,rfl⟩ := Device.normalize U V device
  obtain ⟨I,_,r,P,l,ap,ev,inj,dis,eq⟩ := Device.extract t s Y f fr U real
  apply h _ r _ ap ev
  apply lack.minor
  exact (Survivor.minor (q := l) (P := P) ⟨inj,dis.symm,eq⟩)

theorem graphLimit :
    ∀ p b, 3 ≤ p → ∃ n, ∀ {E F M : Type} [Fintype E] [Fintype F] [Fintype M]
      (U W : Space E) (R L : Space F) (Z : Space M),
      Lacks p U → distance U W ≤ b → HasMinor W R → Polarity R L → Compression L Z →
        Lacks n Z := by
  intro p b large
  have enough : 3 ≤ (2*b+1)*p := large.trans (Nat.le_mul_of_pos_left p (by omega))
  obtain ⟨n,h⟩ := compress _ enough
  refine ⟨n,?_⟩
  intro E F M _ _ _ U W R L Z lack dist sub pol device
  exact h L Z (((edit U W p b lack dist).minor sub).change pol) device

end GroupOptimization.DeltaModularIP.Shared.DeviceClique

end
