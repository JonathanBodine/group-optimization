import GroupOptimization.DeltaModularIP.Shared.Border.Pivot
import GroupOptimization.DeltaModularIP.Shared.Flow.ForcedBoard

/-! # Cyclic successor sets and an ordering in their absence -/

namespace GroupOptimization.DeltaModularIP.Shared.Border

open Function
open scoped Classical

theorem short :
    open Finset Matrix Module Binary Cap Saturation in
    open Relations Block PairRepair Strip Replication in
    ∀ {I : Type} [Fintype I] (r : I → I → Prop) (A : Set I), successors r A →
      ∃ D ⊆ A, bottom r D := by
  intro I _ r A live
  let family := {D | D ⊆ A ∧ successors r D}
  obtain ⟨D,⟨sub,hd⟩,least⟩ :=
    Set.exists_min_image family Set.ncard family.toFinite ⟨A,Set.Subset.rfl,live⟩
  exact ⟨D,sub,hd,fun E he ok ↦
    Set.eq_of_subset_of_ncard_le he (least E ⟨he.trans sub,ok⟩)⟩

variable {I : Type} {r : I → I → Prop} {D : Set I}

/-- A nonempty subset closed under a chosen successor already exhausts
the minimal set. -/
private theorem exhaustive (h : bottom r D) (f : D → D)
    (edge : ∀ i, r i.val (f i).val) (S : Set D) (some : S.Nonempty)
    (step : ∀ i ∈ S, f i ∈ S) : ∀ i : D, i ∈ S := by
  have eq : Subtype.val '' S = D := by
    apply h.2 _ (by rintro _ ⟨i,_,rfl⟩; exact i.property)
    refine ⟨some.image _,?_⟩
    rintro _ ⟨i,hi,rfl⟩
    exact ⟨_,⟨f i,step i hi,rfl⟩,edge i⟩
  intro i
  obtain ⟨j,hj,same⟩ := eq.symm.subset i.property
  exact (show j = i from Subtype.ext same) ▸ hj

private theorem full [Fintype I] (h : bottom r D) (f : D → D)
    (edge : ∀ i, r i.val (f i).val) : Bijective f := by
  obtain ⟨x,hx⟩ := h.1.1
  have onto : Surjective f := exhaustive h f edge (Set.range f)
    ⟨_,Set.mem_range_self (⟨x,hx⟩ : D)⟩ (fun i _ ↦ Set.mem_range_self i)
  exact ⟨Finite.injective_iff_surjective.mpr onto,onto⟩

theorem uniqueNext :
    open Finset Matrix Module Binary Cap Saturation in
    open Relations Block PairRepair Strip Replication in
    ∀ {I : Type} [Fintype I] (r : I → I → Prop) (D : Set I), bottom r D →
      ∃ p : Equiv.Perm D, ∀ i j : D, r i.val j.val ↔ j = p i := by
  intro I _ r D h
  have choice (i : D) : ∃ j : D, r i.val j.val := by
    obtain ⟨j,hj,e⟩ := h.1.2 _ i.property
    exact ⟨⟨j,hj⟩,e⟩
  choose f edge using choice
  have perm := full h f edge
  refine ⟨Equiv.ofBijective f perm,fun i j ↦ ?_⟩
  change r i.val j.val ↔ j = f i
  refine ⟨fun e ↦ ?_,by rintro rfl; exact edge i⟩
  let g := fun k ↦ if k = i then j else f k
  have alt (k : D) : r k.val (g k).val := by
    by_cases eq : k = i
    · simpa [g,eq] using e
    simpa [g,eq] using edge k
  obtain ⟨k,rfl⟩ := perm.2 j
  by_cases eq : k = i
  · exact congrArg f eq
  exact (eq ((full h g alt).1 (by simp [g]))).elim

theorem period :
    open Finset Matrix Module Binary Cap Saturation in
    open Relations Block PairRepair Strip Replication in
    ∀ {I : Type} [Fintype I] (r : I → I → Prop) (D : Set I) (p : Equiv.Perm D),
      bottom r D → (∀ i j : D, r i.val j.val ↔ j = p i) →
      ∃ k : ℕ, 0 < k ∧ k ≤ D.ncard ∧ ∀ i, p^[k] i = i := by
  intro I _ r D p h next
  obtain ⟨x,hx⟩ := h.1.1
  let orbit (j : Fin (Fintype.card D + 1)) := p^[j.val] ⟨x,hx⟩
  obtain ⟨i,j,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt orbit
    (by rw [Fintype.card_fin]; exact Nat.lt_succ_self _)
  obtain ⟨s,t,lt,same⟩ : ∃ s t, s < t ∧ orbit s = orbit t := by
    rcases lt_or_gt_of_ne ne with hlt | hgt
    · exact ⟨i,j,hlt,eq⟩
    exact ⟨j,i,hgt,eq.symm⟩
  let k := t.val - s.val
  have pos : s.val < t.val := lt
  have bound : k ≤ D.ncard := by
    rw [← Nat.card_coe_set_eq,Nat.card_eq_fintype_card]
    exact (Nat.sub_le _ _).trans (Nat.le_of_lt_succ t.isLt)
  have fixed : p^[k] (orbit s) = orbit s := by
    conv_rhs => rw [same]
    unfold orbit
    rw [← iterate_add_apply,show k + s.val = t.val from Nat.sub_add_cancel pos.le]
  refine ⟨k,Nat.sub_pos_of_lt pos,bound,?_⟩
  apply exhaustive h p (fun i ↦ (next i _).mpr rfl) {i | p^[k] i = i} ⟨_,fixed⟩
  intro i hi
  change p^[k] i = i at hi
  change p^[k] (p i) = p i
  rw [← iterate_succ_apply,iterate_succ_apply',hi]

theorem height :
    open Finset Matrix Module Binary Cap Saturation in
    open Relations Block PairRepair Strip Replication in
    ∀ {I : Type} [Fintype I] (r : I → I → Prop), (∀ D, ¬ successors r D) →
      ∃ f : I → ℕ, Injective f ∧ ∀ i j, r i j → f i < f j := by
  intro I _ r empty
  obtain ⟨f,inj,order⟩ := Flow.topological (V := I) ⟨r⟩ Finset.univ
    (fun S _ h ↦ empty (↑S) ⟨h.1,h.2⟩)
  exact ⟨f,inj,fun i j ↦ order i (Finset.mem_univ _) j (Finset.mem_univ _)⟩

end GroupOptimization.DeltaModularIP.Shared.Border

/-! # A topological order of the alternating arcs in a repeated block -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Border

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair Strip Replication

variable {I J K L R C S T E F : Type} {U W : Space I} {x y z : Bits I}
    {A B D H P Q X Y Z : Set I} {h k m n r s w : ℕ}

def arc (B : Band R C S T) : R ⊕ C → R ⊕ C → Prop
  | .inl i,.inr j => rise B i j = 1
  | .inr j,.inl i => fall B i j = 1
  | _,_ => False

private theorem rows_continue (B : Band R C S T) {D : Set (R ⊕ C)}
    (live : successors (arc B) D) : successors (step B) (Sum.inl ⁻¹' D) := by
  constructor
  · obtain ⟨i|j,start⟩ := live.1
    · exact ⟨i,start⟩
    obtain ⟨i|k,inside,edge⟩ := live.2 _ start
    · exact ⟨i,inside⟩
    exact False.elim edge
  intro i hi
  obtain ⟨l|j,inside,edge⟩ := live.2 (.inl i) hi
  · exact False.elim edge
  obtain ⟨k|l,stay,next⟩ := live.2 _ inside
  · exact ⟨k,stay,j,edge,next⟩
  exact False.elim next

theorem acyclic_of_circuit (narrow' : (
    ∀ {R C S T I J : Type} (B : Band R C S T) (p : I → R) (q : J → C) (s t : ℕ),
      valid (tile B t) → Injective p → Injective q → s ≤ t → valid (tile (narrow B p q) s))) (find : (
    ∀ {R C S T : Type} [Fintype R] [Fintype C] (B : Band R C S T) (D : Set R),
      successors (step B) D →
      ∃ (I : Type) (_ : Fintype I) (_ : Nonempty I) (p : I → R) (q : I → C)
        (f : Equiv.Perm I) (k : ℕ), Injective p ∧ Injective q ∧
          circuit (narrow B p q) f ∧ 0 < k ∧ k ≤ min (Fintype.card R) (Fintype.card C) ∧
          ∀ i, f^[k] i = i))
    (zero : (
    ∀ {R S T : Type} [Fintype R] [Nonempty R] (B : Band R R S T) (p : Equiv.Perm R)
      (k : ℕ), 0 < k → (∀ i, p^[k] i = i) → circuit B p → obstruction (tile B (k+k)))) :
    ∀ {R C S T : Type} [Fintype R] [Fintype C] (B : Band R C S T) (t : ℕ),
      2 * min (Fintype.card R) (Fintype.card C) ≤ t → valid (tile B t) →
      ∃ f : R ⊕ C → ℕ, Injective f ∧
        (∀ i j, rise B i j = 1 → f (.inl i) < f (.inr j)) ∧
        (∀ i j, fall B i j = 1 → f (.inr j) < f (.inl i)) := by
  intro R C S T _ _ B t many good
  have leave (D : Set (R ⊕ C)) : ¬successors (arc B) D := by
    intro live
    obtain ⟨K,fin,non,p,q,f,k,one,inj,path,pos,le,period⟩ :=
      find B _ (rows_continue B live)
    have ok : valid (tile (narrow B p q) (k+k)) := narrow' B p q (k+k) t good one inj (by omega)
    exact ok (id : Fin (k+k) × K → _) (id : Fin (k+k) × K → _) injective_id injective_id
      (zero (narrow B p q) f k pos period path)
  obtain ⟨f,one,order⟩ := height (arc B) leave
  exact ⟨f,one,fun i j ↦ order (.inl i) (.inr j),fun i j ↦ order (.inr j) (.inl i)⟩

end GroupOptimization.DeltaModularIP.Shared.Border

end

/-! # Extracting a circuit of alternating arcs from a repeated band -/

namespace GroupOptimization.DeltaModularIP.Shared.Border

open Function
open scoped Classical

theorem narrowValid :
    open Finset Matrix Module Binary Cap Saturation in
    open Relations Block PairRepair Strip Replication in
    ∀ {R C S T I J : Type} (B : Band R C S T) (p : I → R) (q : J → C) (s t : ℕ),
      valid (tile B t) → Injective p → Injective q → s ≤ t → valid (tile (narrow B p q) s) := by
  intro R C S T I J B p q s t good ip iq le
  have inc : Injective (Fin.castLE le) := fun i j h ↦ Fin.ext (congrArg (@Fin.val t) h)
  have eq : tile (narrow B p q) s =
      pick (tile B t) (Prod.map (Fin.castLE le) p) (Prod.map (Fin.castLE le) q) := by
    simp [tile, narrow, pick, Function.comp_def]
  rw [eq]
  intro K L _ _ x y ix iy
  exact pickValid (tile B t) _ _ good (inc.prodMap ip) (inc.prodMap iq) x y ix iy

theorem findCircuit :
    open Finset Matrix Module Binary Cap Saturation in
    open Relations Block PairRepair Strip Replication in
    ∀ {R C S T : Type} [Fintype R] [Fintype C] (B : Band R C S T) (D : Set R),
      successors (step B) D →
      ∃ (I : Type) (_ : Fintype I) (_ : Nonempty I) (p : I → R) (q : I → C)
        (f : Equiv.Perm I) (k : ℕ), Injective p ∧ Injective q ∧
          circuit (narrow B p q) f ∧ 0 < k ∧ k ≤ min (Fintype.card R) (Fintype.card C) ∧
          ∀ i, f^[k] i = i := by
  intro R C S T _ _ B D live
  obtain ⟨A,_,base⟩ := short (step B) D live
  obtain ⟨f,next⟩ := uniqueNext (step B) A base
  obtain ⟨k,pos,bound,cycle⟩ := period (step B) A f base next
  have edge (i : A) : ∃ j, rise B i.val j = 1 ∧ fall B (f i).val j = 1 :=
    (next i (f i)).mpr rfl
  choose q up down using edge
  have onlyUp (i j : A) (hit : rise B i.val (q j) = 1) : i = j :=
    f.injective ((next i (f j)).mp ⟨q j,hit,down j⟩).symm
  have onlyDown (i j : A) (hit : fall B i.val (q j) = 1) : i = f j :=
    (next j i).mp ⟨q j,up j,hit⟩
  have inj : Injective q := fun i j eq ↦ onlyUp i j (by rw [← eq]; exact up i)
  have atMost : k ≤ Fintype.card A := by
    rwa [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
  refine ⟨A, inferInstance, base.1.1.to_subtype, Subtype.val, q, f, k,
    Subtype.val_injective, inj, ?_, pos, le_min
      (atMost.trans (Fintype.card_le_of_injective _ Subtype.val_injective))
      (atMost.trans (Fintype.card_le_of_injective _ inj)),cycle⟩
  have bit : ∀ x : ZMod 2, x ≠ 1 → x = 0 := by decide
  constructor
  · intro i j
    split
    · next eq => subst i; exact up j
    · next ne => exact bit _ (mt (onlyUp i j) ne)
  intro i j
  split
  · next eq => subst i; exact down j
  · next ne => exact bit _ (mt (onlyDown i j) ne)

end GroupOptimization.DeltaModularIP.Shared.Border

/-! # The alternating graph of sufficiently many equal blocks is acyclic -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Border

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

theorem acyclic :
    open Relations Block PairRepair Strip Replication in
    ∀ {R C S T : Type} [Fintype R] [Fintype C] (B : Band R C S T) (t : ℕ),
      2 * min (Fintype.card R) (Fintype.card C) ≤ t → valid (tile B t) →
      ∃ f : R ⊕ C → ℕ, Injective f ∧
        (∀ i j, rise B i j = 1 → f (.inl i) < f (.inr j)) ∧
        (∀ i j, fall B i j = 1 → f (.inr j) < f (.inl i)) := acyclic_of_circuit narrowValid findCircuit circuitZero

end GroupOptimization.DeltaModularIP.Shared.Border

end
