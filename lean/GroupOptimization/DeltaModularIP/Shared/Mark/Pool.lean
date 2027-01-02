import GroupOptimization.DeltaModularIP.Shared.Binary.SparseRepair
import GroupOptimization.DeltaModularIP.Shared.Mark.Zones

/-! # Exterior cuts after a partial contraction

For a cut in the untouched shore, submodularity bounds each shore's
rank loss by the corresponding loss at the boundary. The change of
total rank is common to all these cuts. Preserving the boundary order
therefore suffices to preserve the exterior orders.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Mark

open Module Block Binary
open scoped Classical

namespace Outside

variable {ι : Type} (B : Submodule (ZMod 2) (ι → ZMod 2))

theorem nested (D S : Set ι) :
    rk (project B D) (Subtype.val ⁻¹' S) = rk B (D ∩ S) := by
  let f : ↥((Subtype.val : D → ι) ⁻¹' S) ≃ ↥(D ∩ S) :=
    { toFun := fun i ↦ ⟨i.val.val,i.val.property,i.property⟩
      invFun := fun i ↦ ⟨⟨i.val,i.property.1⟩,i.property.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [rk,rk,← finrank_copies_equiv f (project B (D ∩ S)),project,project,
    Replication.copies,project,← Submodule.map_comp,← Submodule.map_comp]
  rfl

variable [Fintype ι]

theorem pin_rank (H S : Set ι) : rk (center B H) S + rk B H = rk B (S ∪ H) := by
  have kernel : center B H ⊓ LinearMap.ker (restrictCoords (ZMod 2) S) =
      center B (S ∪ H) := by
    ext x
    constructor
    · rintro ⟨⟨hx,hh⟩,hs⟩
      refine ⟨hx,LinearMap.mem_ker.mpr ?_⟩
      funext i
      rcases i.property with hi | hi
      · exact congrFun (LinearMap.mem_ker.mp hs) ⟨i,hi⟩
      exact congrFun (LinearMap.mem_ker.mp hh) ⟨i,hi⟩
    rintro ⟨hx,hz⟩
    have zero := LinearMap.mem_ker.mp hz
    exact ⟨⟨hx,LinearMap.mem_ker.mpr (funext fun i ↦ congrFun zero ⟨i,.inr i.property⟩)⟩,
      LinearMap.mem_ker.mpr (funext fun i ↦ congrFun zero ⟨i,.inl i.property⟩)⟩
  have rank (D : Set ι) : rk B D + finrank (ZMod 2) (center B D) = finrank (ZMod 2) B :=
    finrank_map_add_finrank_inf_ker B (restrictCoords (ZMod 2) D)
  have h := finrank_map_add_finrank_inf_ker (center B H) (restrictCoords (ZMod 2) S)
  rw [kernel] at h
  change rk (center B H) S + _ = _ at h
  have := rank H
  have := rank (S ∪ H)
  omega

/-- Express the order on retained labels D using ranks on the original ground. -/
theorem minor_order (H D S : Set ι) :
    cutOrder (project (center B H) D) (Subtype.val ⁻¹' S) + rk B H + rk B (D ∪ H) =
      rk B (D ∩ S ∪ H) + rk B (D ∩ Sᶜ ∪ H) := by
  have eq := cutOrder_add_finrank (project (center B H) D) (Subtype.val ⁻¹' S)
  change _ + rk (center B H) D = rk (project (center B H) D) (Subtype.val ⁻¹' S) +
    rk (project (center B H) D) (Subtype.val ⁻¹' S)ᶜ at eq
  rw [← Set.preimage_compl,nested,nested] at eq
  rw [← pin_rank,← pin_rank,← pin_rank]
  omega

end Outside

theorem exteriorOrder :
    open Finset Matrix Function Wing in
    ∀ {ι : Type} [Fintype ι] (B : Submodule (ZMod 2) (ι → ZMod 2)) (X Q H S : Set ι),
      Q ⊆ X → H ⊆ X \ Q → Holds B X Q H (cutOrder B X) → S ⊆ Xᶜ →
        cutOrder B S ≤ cutOrder (project (center B H) (Q ∪ Xᶜ))
          (Subtype.val ⁻¹' S) := by
  intro ι _ B X Q H S hq hh hold hs
  let D := Q ∪ Xᶜ
  have ds : D ∩ S = S := Set.inter_eq_right.mpr fun _ hi ↦ .inr (hs hi)
  have union : (S ∪ H) ∪ Xᶜ = Xᶜ ∪ H := by
    rw [Set.union_right_comm,Set.union_eq_self_of_subset_left hs]
  have inter : (S ∪ H) ∩ Xᶜ = S := by
    ext i
    have a := @hs i
    have b := @hh i
    simp only [Set.mem_compl_iff,Set.mem_sdiff,Set.mem_union,Set.mem_inter_iff] at a b ⊢
    tauto
  have union' : (D ∩ Sᶜ ∪ H) ∪ X = Sᶜ := by
    ext i
    have a := @hs i
    have b := @hh i
    simp only [D,Set.mem_compl_iff,Set.mem_sdiff,Set.mem_union,Set.mem_inter_iff] at a b ⊢
    tauto
  have inter' : (D ∩ Sᶜ ∪ H) ∩ X = Q ∪ H := by
    ext i
    have a := @hs i
    have b := @hh i
    have c := @hq i
    simp only [D,Set.mem_compl_iff,Set.mem_sdiff,Set.mem_union,Set.mem_inter_iff] at a b c ⊢
    tauto
  have left := finrank_project_submodular B (S ∪ H) Xᶜ
  have right := finrank_project_submodular B (D ∩ Sᶜ ∪ H) X
  rw [union,inter] at left
  rw [union',inter'] at right
  have cut := Outside.minor_order B H D S
  rw [ds] at cut
  have := cutOrder_add_finrank B S
  have := cutOrder_add_finrank B X
  unfold Holds at hold
  unfold rk at hold cut
  dsimp only [D] at cut right
  omega

end GroupOptimization.DeltaModularIP.Shared.Mark

/-! # A deletion or contraction preserving the minimum cut

Allow overlapping shores A and C in the linking inequality. Thus a failed
deletion and a failed contraction give two covers. Their opposite uncrossings
both cover the old ground set, since the contracted label is in both shores
of the second cover. The two strict deficits together exceed the possible
one-dimensional increase of the pinned rank.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Mark.Linking

open Binary Module

variable {ι : Type} [Fintype ι] (B : Submodule (ZMod 2) (ι → ZMod 2))

theorem mono {S T : Set ι} (h : S ⊆ T) : rk B S ≤ rk B T := by
  have ker : LinearMap.ker (restrictCoords (ZMod 2) T) ≤
      LinearMap.ker (restrictCoords (ZMod 2) S) := by
    intro x hx
    exact LinearMap.mem_ker.mpr (funext fun i ↦
      congrFun (LinearMap.mem_ker.mp hx) ⟨i,h i.property⟩)
  have := Submodule.finrank_mono (inf_le_inf_left B ker)
  have := finrank_map_add_finrank_inf_ker B (restrictCoords (ZMod 2) S)
  have := finrank_map_add_finrank_inf_ker B (restrictCoords (ZMod 2) T)
  unfold rk project
  omega

/-- Q and Z are the terminals, M the remaining free labels, and H the
labels already contracted. -/
def Bound (Q Z M H : Set ι) (k : ℕ) : Prop :=
  ∀ A C : Set ι, Q ⊆ A → Z ⊆ C → H ⊆ A → H ⊆ C → M ⊆ A ∪ C →
    k + rk B H + rk B (Q ∪ Z ∪ (M ∪ H)) ≤ rk B A + rk B C

variable {B} {Q Z M H : Set ι} {k : ℕ}

theorem Bound.step {e : ι} (h : Bound B Q Z (insert e M) H k) :
    Bound B Q Z M H k ∨ Bound B Q Z M (insert e H) k := by
  by_contra fail
  unfold Bound at fail
  push Not at fail
  obtain ⟨⟨A,C,qa,zc,ha,hc,ac,del⟩,⟨D,F,qd,zf,hd,hf,df,con⟩⟩ := fail
  have cover : insert e M ⊆ (A ∩ D) ∪ (C ∪ F) := by
    rintro x (rfl | hx)
    · exact .inr (.inr (hf (Set.mem_insert _ _)))
    rcases ac hx with a | c
    · rcases df hx with d | f
      · exact .inl ⟨a,d⟩
      · exact .inr (.inr f)
    exact .inr (.inl c)
  have other : insert e M ⊆ (A ∪ D) ∪ (C ∩ F) := by
    rintro x (rfl | hx)
    · exact .inl (.inr (hd (Set.mem_insert _ _)))
    rcases ac hx with a | c
    · exact .inl (.inl a)
    rcases df hx with d | f
    · exact .inl (.inr d)
    exact .inr ⟨c,f⟩
  have a := h _ _ (Set.subset_inter qa qd) (zc.trans Set.subset_union_left)
    (Set.subset_inter ha ((Set.subset_insert _ _).trans hd)) (hc.trans Set.subset_union_left) cover
  have b := h _ _ (qa.trans Set.subset_union_left) (Set.subset_inter zc zf)
    (ha.trans Set.subset_union_left) (Set.subset_inter hc ((Set.subset_insert _ _).trans hf)) other
  have eq : M ∪ insert e H = insert e M ∪ H := by ext; simp; tauto
  rw [eq] at con
  have total := mono B (show Q ∪ Z ∪ (M ∪ H) ⊆ Q ∪ Z ∪ (insert e M ∪ H) from
    Set.union_subset_union_right _ (Set.union_subset_union_left _ (Set.subset_insert e M)))
  have pin : rk B (insert e H) ≤ rk B H + 1 := Saturation.finrank_project_insert_le B H e
  have left : rk B (A ∪ D) + rk B (A ∩ D) ≤ rk B A + rk B D :=
    finrank_project_submodular B A D
  have right : rk B (C ∪ F) + rk B (C ∩ F) ≤ rk B C + rk B F :=
    finrank_project_submodular B C F
  omega

end GroupOptimization.DeltaModularIP.Shared.Mark.Linking

/-! # Preserving a lower bound on the order separating two shores -/

namespace GroupOptimization.DeltaModularIP.Shared.Mark

open Binary Module

namespace Linking

variable {ι : Type} [Fintype ι] {B : Submodule (ZMod 2) (ι → ZMod 2)}
  {Q Z X M H : Set ι} {k : ℕ}

theorem start (sub : Q ⊆ X) (order : ∀ S, Q ⊆ S → S ⊆ X → k ≤ cutOrder B S) :
    Bound B Q Xᶜ (X \ Q) ∅ k := by
  intro A C qa zc _ _ cover
  have left := order (X ∩ A) (Set.subset_inter sub qa) Set.inter_subset_left
  have right : (X ∩ A)ᶜ ⊆ C := by
    intro i hi
    by_cases hx : i ∈ X
    · have na : i ∉ A := fun h ↦ hi ⟨hx,h⟩
      exact (cover ⟨hx,fun h ↦ na (qa h)⟩).resolve_left na
    exact zc hx
  have empty : rk B ∅ = 0 := by
    have bot : project B ∅ = ⊥ := by
      refine eq_bot_iff.mpr (fun x _ ↦ ?_)
      rw [Submodule.mem_bot]
      exact funext fun i ↦ i.property.elim
    rw [rk,bot,finrank_bot]
  rw [empty,add_zero]
  refine (Nat.add_le_add left (finrank_project_le B _)).trans ?_
  rw [cutOrder_add_finrank]
  exact Nat.add_le_add (mono B Set.inter_subset_right) (mono B right)

theorem Bound.finish (h : Bound B Q Z M H k) :
    ∃ P ⊆ M ∪ H, Bound B Q Z ∅ P k := by
  induction M, Set.toFinite M using Set.Finite.induction_on generalizing H with
  | empty => exact ⟨H,Set.subset_union_right,h⟩
  | @insert e M _ _ ih =>
    rcases h.step with del | con
    · obtain ⟨P,hp,ok⟩ := ih del
      exact ⟨P,hp.trans (Set.union_subset_union_left _ (Set.subset_insert e M)),ok⟩
    obtain ⟨P,hp,ok⟩ := ih con
    rw [show M ∪ insert e H = insert e M ∪ H by ext; simp; tauto] at hp
    exact ⟨P,hp,ok⟩

end Linking

theorem link :
    open Finset Matrix Function Block Wing in
    open scoped Classical in
    ∀ {ι : Type} [Fintype ι] (B : Submodule (ZMod 2) (ι → ZMod 2)) (X Q : Set ι) (k : ℕ),
      Q ⊆ X → (∀ S, Q ⊆ S → S ⊆ X → k ≤ cutOrder B S) →
        ∃ H ⊆ X \ Q, Holds B X Q H k := by
  intro ι _ B X Q k sub order
  obtain ⟨H,hH,ok⟩ := (Linking.start sub order).finish
  rw [Set.union_empty] at hH
  refine ⟨H,hH,?_⟩
  have res := ok (Q ∪ H) (Xᶜ ∪ H) Set.subset_union_left Set.subset_union_left
    Set.subset_union_right Set.subset_union_right (Set.empty_subset _)
  rwa [Set.empty_union] at res

end GroupOptimization.DeltaModularIP.Shared.Mark

/-! # Rounding a cut by majority on marked triples

The two coordinates voting for a side determine the third coordinate
there. Thus each new side is determined by its original side, even if
coordinates within a triple repeat.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Mark

open Finset Binary Module
open scoped Classical

namespace Thinning

variable {ι C : Type} {e : C → Fin 3 → ι} {M : Finset C} {S T : Set ι}
    {B : Submodule (ZMod 2) (ι → ZMod 2)}

theorem votes_compl (v : Fin 3 → ι) (S : Set ι) : votes v Sᶜ ↔ ¬ votes v S := by
  simp only [votes,Set.mem_compl_iff]
  tauto

theorem votes_iff {v : Fin 3 → ι} {q : Prop} (h : ∀ i, v i ∈ S ↔ q) :
    votes v S ↔ q := by simp [votes,h]

theorem side_eq (h : ∀ c ∈ M, votes (e c) T ↔ votes (e c) S) :
    side e M T = side e M S := filter_congr h

private theorem vanishes {v : Fin 3 → ι} (sum : SumLaw B v) (h : votes v S)
    {x : ι → ZMod 2} (hx : x ∈ B) (zero : ∀ i ∈ S, x i = 0) :
    ∀ i, x (v i) = 0 := by
  have eq := sum x hx
  have all : x (v 0) = 0 ∧ x (v 1) = 0 ∧ x (v 2) = 0 := by
    rcases h with ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩
    · exact ⟨zero _ a,zero _ b,by rw [eq,zero _ a,zero _ b,add_zero]⟩
    · rw [zero _ a,zero _ b,zero_add] at eq
      exact ⟨zero _ a,eq.symm,zero _ b⟩
    rw [zero _ a,zero _ b,add_zero] at eq
    exact ⟨eq.symm,zero _ a,zero _ b⟩
  intro i
  fin_cases i
  · exact all.1
  · exact all.2.1
  · exact all.2.2

theorem rank [Fintype ι] (sum : ∀ c ∈ M, SumLaw B (e c))
    (marked : ∀ c ∈ M, ∀ i, e c i ∈ T ↔ votes (e c) S)
    (rest : ∀ j, (¬ ∃ c ∈ M, ∃ i, e c i = j) → j ∈ T → j ∈ S) :
    finrank (ZMod 2) (project B T) ≤ finrank (ZMod 2) (project B S) := by
  let Z := fun D : Set ι ↦ B ⊓ LinearMap.ker (restrictCoords (ZMod 2) D)
  have sub : Z S ≤ Z T := by
    rintro x ⟨hx,hz⟩
    have zero (i) (hi : i ∈ S) : x i = 0 := congrFun (LinearMap.mem_ker.mp hz) ⟨i,hi⟩
    refine ⟨hx,LinearMap.mem_ker.mpr ?_⟩
    funext j
    change x j = 0
    by_cases h : ∃ c ∈ M, ∃ i, e c i = j.val
    · obtain ⟨c,hc,i,eq⟩ := h
      have mem : e c i ∈ T := eq.symm ▸ j.property
      rw [← eq]
      exact vanishes (sum c hc) ((marked c hc i).mp mem) hx zero i
    exact zero _ (rest j h j.property)
  have dim (D) : finrank (ZMod 2) (project B D) + finrank (ZMod 2) (Z D) =
      finrank (ZMod 2) B := finrank_map_add_finrank_inf_ker B (restrictCoords (ZMod 2) D)
  have := dim S
  have := dim T
  have := Submodule.finrank_mono sub
  omega

end Thinning

open Thinning

theorem round :
    open Matrix Function Block Wing in
    ∀ {ι C : Type} [Fintype ι] (B : Submodule (ZMod 2) (ι → ZMod 2))
      (e : C → Fin 3 → ι) (M : Finset C) (S : Set ι), Separated e M →
      (∀ c ∈ M, SumLaw B (e c)) → ∃ T, Clean e M T ∧ side e M T = side e M S ∧
        cutOrder B T ≤ cutOrder B S := by
  intro ι C _ B e M S sep sum
  let T := {j | (∃ c ∈ M, (∃ i, e c i = j) ∧ votes (e c) S) ∨
    (¬ ∃ c ∈ M, ∃ i, e c i = j) ∧ j ∈ S}
  have marked (c) (hc : c ∈ M) (i) : e c i ∈ T ↔ votes (e c) S := by
    refine ⟨?_,fun h ↦ .inl ⟨c,hc,⟨i,rfl⟩,h⟩⟩
    rintro (⟨d,hd,⟨j,eq⟩,hv⟩|⟨hn,_⟩)
    · have he : d = c := by_contra fun h ↦ sep d hd c hc h j i eq
      exact he ▸ hv
    exact (hn ⟨c,hc,i,rfl⟩).elim
  have same (c) (hc : c ∈ M) := votes_iff (marked c hc)
  refine ⟨T,fun c hc i ↦ (marked c hc i).trans (same c hc).symm,side_eq same,?_⟩
  have left := Thinning.rank sum marked (by
    rintro j h (⟨c,hc,hi,_⟩|⟨_,hs⟩)
    · exact (h ⟨c,hc,hi⟩).elim
    exact hs)
  have other (c) (hc : c ∈ M) (i) : e c i ∈ Tᶜ ↔ votes (e c) Sᶜ := by
    rw [Set.mem_compl_iff,marked c hc,votes_compl]
  have right := Thinning.rank sum other (fun _ h ht hs ↦ ht (.inr ⟨h,hs⟩))
  exact Nat.sub_le_sub_right (Nat.add_le_add left right) _

end GroupOptimization.DeltaModularIP.Shared.Mark

/-! # Removing the additive loss in marked cut inequalities

If every proposed subfamily fails, take a rounded witness on the side
with fewer global marks. Each witness increases the excess of twice
the mark count over the order by at least one, while adding at most
the requested number of marks plus the original loss.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Mark

open Finset Binary
open scoped Classical

namespace Thinning

variable {ι C : Type} {e : C → Fin 3 → ι} {M L : Finset C} {S T : Set ι}
    {B : Submodule (ZMod 2) (ι → ZMod 2)} {l u : ℕ}

theorem clean_compl (h : Clean e M S) : Clean e M Sᶜ := by
  intro c hc i
  rw [Set.mem_compl_iff,h c hc,votes_compl]

theorem clean_union (hs : Clean e M S) (ht : Clean e M T) :
    Clean e M (S ∪ T) ∧ side e M (S ∪ T) = side e M S ∪ side e M T := by
  have both (c) (hc : c ∈ M) (i) :
      e c i ∈ S ∪ T ↔ votes (e c) S ∨ votes (e c) T := by
    rw [Set.mem_union,hs c hc,ht c hc]
  have eq (c) (hc : c ∈ M) := votes_iff (both c hc)
  refine ⟨fun c hc i ↦ (both c hc i).trans (eq c hc).symm,?_⟩
  ext c
  by_cases hc : c ∈ M
  · simp [side,hc,eq c hc]
  simp [side,hc]

theorem partition (e : C → Fin 3 → ι) (M : Finset C) (S : Set ι) :
    (side e M Sᶜ).card + (side e M S).card = M.card := by
  have eq : side e M Sᶜ = M \ side e M S := by
    ext c
    simp only [side,mem_filter,mem_sdiff,votes_compl]
    tauto
  rw [eq]
  exact card_sdiff_add_card_eq_card (filter_subset _ _)

theorem restrict (sub : L ⊆ M) (eq : side e M S = side e M T) :
    side e L S = side e L T := by
  apply side_eq
  intro c hc
  have h : c ∈ side e M S ↔ c ∈ side e M T := by rw [eq]
  simpa [side,sub hc] using h

variable [Fintype ι]

/-- Round the witness without changing the votes on the proposed
subfamily. Choose the smaller side with respect to all marks. -/
theorem witness (sep : Separated e M) (sum : ∀ c ∈ M, SumLaw B (e c))
    (links : Links B e M u) (sub : L ⊆ M) (fail : ¬ Links B e L 0) :
    ∃ T, Clean e M T ∧ cutOrder B T < 2 * (side e L T).card ∧
      (side e M T).card ≤ L.card + u := by
  unfold Links at fail
  obtain ⟨S,hS⟩ := not_forall.mp fail
  obtain ⟨T,ht,eq,le⟩ := Mark.round B e M S sep sum
  have bad : cutOrder B T < 2 * min (side e L T).card (side e L Tᶜ).card := by
    have hl := restrict sub eq
    have hr := partition e L T
    have hs := partition e L S
    rw [hl] at hr ⊢
    rw [show (side e L Tᶜ).card = (side e L Sᶜ).card by omega]
    exact le.trans_lt (by simpa using hS)
  have small (D : Set ι) (order : cutOrder B D < 2 * (side e L D).card)
      (few : (side e M D).card ≤ (side e M Dᶜ).card) :
      (side e M D).card ≤ L.card + u := by
    have link := links D
    rw [min_eq_left few] at link
    have count : (side e L D).card ≤ L.card := card_le_card (filter_subset _ _)
    omega
  rcases le_total (side e M T).card (side e M Tᶜ).card with h | h
  · have lo := bad.trans_le (Nat.mul_le_mul_left 2 (min_le_left ..))
    exact ⟨T,ht,lo,small T lo h⟩
  have lo : cutOrder B Tᶜ < 2 * (side e L Tᶜ).card := by
    rw [cutOrder_compl]
    exact bad.trans_le (Nat.mul_le_mul_left 2 (min_le_right ..))
  exact ⟨Tᶜ,clean_compl ht,lo,small Tᶜ lo (by rw [compl_compl]; exact h)⟩

theorem grow (sep : Separated e M) (sum : ∀ c ∈ M, SumLaw B (e c))
    (links : Links B e M u) (fail : ∀ L ⊆ M, L.card = l → ¬ Links B e L 0)
    (large : 2 * ((u+1) * (l+u)) + l ≤ M.card)
    (i : ℕ) (hi : i ≤ u+1) :
    ∃ S, Clean e M S ∧ cutOrder B S + i ≤ 2 * (side e M S).card ∧
      (side e M S).card ≤ i * (l+u) := by
  induction i with
  | zero =>
    refine ⟨∅,?_,?_,?_⟩ <;> simp [Clean,side,votes]
  | succ i ih =>
    obtain ⟨S,hs,lo,size⟩ := ih (by omega)
    have enough : l ≤ (side e M Sᶜ).card := by
      have := size.trans (Nat.mul_le_mul_right _ (show i ≤ u+1 by omega))
      have := partition e M S
      omega
    obtain ⟨L,hl,card⟩ := exists_subset_card_eq enough
    have sub : L ⊆ M := hl.trans (filter_subset _ _)
    obtain ⟨T,ht,lt,bound⟩ := witness sep sum links sub (fail L sub card)
    obtain ⟨clean,eq⟩ := clean_union hs ht
    have dis : Disjoint (side e M S) (side e L T) := by
      refine disjoint_left.mpr fun c h h' ↦ ?_
      exact (votes_compl _ _).mp (mem_filter.mp (hl (mem_filter.mp h').1)).2
        (mem_filter.mp h).2
    have more : side e M S ∪ side e L T ⊆ side e M (S ∪ T) := by
      rw [eq]
      exact union_subset_union (Subset.refl _) (filter_subset_filter _ sub)
    have lower := card_le_card more
    rw [card_union_of_disjoint dis] at lower
    refine ⟨S ∪ T,clean,?_,?_⟩
    · have := cutOrder_union_le B S T
      omega
    rw [eq,Nat.succ_mul]
    exact (card_union_le ..).trans (Nat.add_le_add size (by rwa [card] at bound))

end Thinning

theorem thin :
    open Matrix Module Function Block Wing in
    ∀ u l : ℕ, ∃ b : ℕ, ∀ {ι C : Type} [Fintype ι]
      (B : Submodule (ZMod 2) (ι → ZMod 2)) (e : C → Fin 3 → ι) (M : Finset C),
      b ≤ M.card → Separated e M → (∀ c ∈ M, SumLaw B (e c)) → Links B e M u →
        ∃ L ⊆ M, L.card = l ∧ Links B e L 0 := by
  intro u l
  refine ⟨2 * ((u+1) * (l+u)) + l,?_⟩
  intro ι C _ B e M large sep sum links
  by_contra! fail
  obtain ⟨S,_,lo,size⟩ := Thinning.grow sep sum links fail large (u+1) le_rfl
  have := Thinning.partition e M S
  have link := links S
  rw [min_eq_left (by omega)] at link
  omega

end GroupOptimization.DeltaModularIP.Shared.Mark

/-! # Independence of readings on two marks

The first two positions of each of two marks form a four-label shore
with exactly two votes. Its order is at least four, so every assignment
on these labels lifts to a word. The sum law gives the remaining entries.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Mark

open Binary Finset Module
open scoped Classical

namespace Distinct

variable {ι C : Type} [Fintype ι] [Fintype C] {B : Submodule (ZMod 2) (ι → ZMod 2)}
    {e : C → Fin 3 → ι}

theorem assignments (fr : Frame B e) {c d : C} (ne : c ≠ d) (a b : ZMod 2) :
    ∃ x ∈ B, x (e c 0) = a ∧ x (e c 1) = b ∧ ∀ j, x (e d j) = 0 := by
  let S : Set ι := {e c 0,e c 1,e d 0,e d 1}
  have eq : side e univ S = {c,d} := by
    ext t
    rw [side,mem_filter,mem_insert,mem_singleton]
    constructor
    · rintro ⟨_,vote⟩
      by_contra! different
      have out (j) : e t j ∉ S := by
        simp [S,fr.separate t (mem_univ _) c (mem_univ _) different.1,
          fr.separate t (mem_univ _) d (mem_univ _) different.2]
      simp [votes,out] at vote
    rintro (rfl | rfl)
    · exact ⟨mem_univ _,Or.inl (by simp [S])⟩
    exact ⟨mem_univ _,Or.inl (by simp [S])⟩
  have card : (side e univ S).card = 2 := by simp [eq,ne]
  have count := Thinning.partition e univ S
  rw [card_univ] at count
  have link := fr.links S
  have := fr.many
  have lower : 4 ≤ cutOrder B S := by omega
  have dc (i j) := fr.separate d (mem_univ _) c (mem_univ _) ne.symm i j
  have cd (i j) := (dc j i).symm
  have diff (u : C) : e u 0 ≠ e u 1 := (fr.inj u).ne (by decide)
  have size : Fintype.card S = 4 := by
    rw [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
    simp [S,cd,diff]
  have top : project B S = ⊤ := by
    apply Submodule.eq_of_le_of_finrank_le le_top
    rw [finrank_top,finrank_pi,size]
    exact lower.trans (cutOrder_le_finrank_project B S)
  let y (i : ι) := if i = e c 0 then a else if i = e c 1 then b else 0
  have mem : restrictCoords (ZMod 2) S y ∈ project B S := by rw [top]; exact Submodule.mem_top
  obtain ⟨x,hx,val⟩ := mem_project.mp mem
  have read (i) (hi : i ∈ S) : x i = y i := congrFun val ⟨i,hi⟩
  have d0 : x (e d 0) = 0 := by rw [read _ (by simp [S])]; simp [y,dc]
  have d1 : x (e d 1) = 0 := by rw [read _ (by simp [S])]; simp [y,dc]
  refine ⟨x,hx,?_,?_,?_⟩
  · rw [read _ (by simp [S])]; simp [y]
  · rw [read _ (by simp [S])]; simp [y,(diff c).symm]
  intro j
  fin_cases j
  · exact d0
  · exact d1
  exact (fr.sums d x hx).trans (by rw [d0,d1,zero_add])

end Distinct

theorem tripleTest :
    open Matrix Function Block Wing in
    ∀ {ι C : Type} [Fintype ι] [Fintype C] (B : Submodule (ZMod 2) (ι → ZMod 2))
      (e : C → Fin 3 → ι), Frame B e →
      (∀ c, Triangle B (e c)) ∧
      ∀ c d, c ≠ d → ∀ i j, ∃ x ∈ B, x (e c i) ≠ x (e d j) := by
  intro ι C _ _ B e fr
  constructor
  · intro c
    have : Nontrivial C := Fintype.one_lt_card_iff_nontrivial.mp (by have := fr.many; omega)
    obtain ⟨d,ne⟩ := exists_ne c
    refine ⟨fr.inj c,fun a b z ↦ ?_⟩
    constructor
    · rintro ⟨x,hx,rfl,rfl,rfl⟩
      exact fr.sums c x hx
    rintro rfl
    obtain ⟨x,hx,x0,x1,_⟩ := Distinct.assignments fr ne.symm a b
    exact ⟨x,hx,x0,x1,by rw [fr.sums c x hx,x0,x1]⟩
  intro c d ne i j
  obtain ⟨x,hx,x0,x1,zero⟩ := Distinct.assignments fr ne 1 0
  obtain ⟨y,hy,y0,y1,dead⟩ := Distinct.assignments fr ne 0 1
  fin_cases i
  · exact ⟨x,hx,by simpa [zero] using (show x (e c 0) ≠ 0 by simp [x0])⟩
  · exact ⟨y,hy,by simpa [dead] using (show y (e c 1) ≠ 0 by simp [y1])⟩
  exact ⟨x,hx,by change x (e c 2) ≠ _; simp [fr.sums c x hx,x0,x1,zero]⟩

end GroupOptimization.DeltaModularIP.Shared.Mark

/-! # Excluding zero and parallel labels from a smallest frame

An unmarked coordinate determined by at most one other coordinate can
be removed while preserving the order of the boundary. The stopping
criterion excludes this. Inside the marks, independence of the first
two entries and of pairs of marks excludes both degeneracies directly.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Mark

open Binary Block Wing Module
open scoped Classical

namespace Distinct

variable {ι C : Type} {B : Submodule (ZMod 2) (ι → ZMod 2)} {e : C → Fin 3 → ι}

theorem live {a : Fin 3 → ι} (h : Triangle B a) (i : Fin 3) :
    ∃ x ∈ B, x (a i) ≠ 0 := by
  obtain ⟨x,hx,x0,_,x2⟩ := (h.2 1 0 1).mpr (by simp)
  obtain ⟨y,hy,_,y1,_⟩ := (h.2 0 1 1).mpr (by simp)
  fin_cases i
  · exact ⟨x,hx,x0.symm ▸ one_ne_zero⟩
  · exact ⟨y,hy,y1.symm ▸ one_ne_zero⟩
  exact ⟨x,hx,x2.symm ▸ one_ne_zero⟩

theorem distinct {a : Fin 3 → ι} (h : Triangle B a) {i j : Fin 3}
    (same : ∀ x ∈ B, x (a i) = x (a j)) : i = j := by
  obtain ⟨x,hx,x0,x1,x2⟩ := (h.2 1 0 1).mpr (by simp)
  obtain ⟨y,hy,y0,y1,y2⟩ := (h.2 0 1 1).mpr (by simp)
  have eq := And.intro (same x hx) (same y hy)
  fin_cases i <;> fin_cases j <;> simp [x0,x1,x2,y0,y1,y2] at eq ⊢

theorem movable (B : Submodule (ZMod 2) (ι → ZMod 2)) (e : C → Fin 3 → ι)
    (X Q : Set ι) (small : Q.Subsingleton) : Movable B e X Q ∅ := by
  by_cases bare : Bare e Q
  · refine Or.inr ⟨bare,?_⟩
    rintro i hi j hj ⟨x,_,ne⟩
    exact (ne (congrArg x (small hi hj))).elim
  unfold Bare at bare
  push Not at bare
  obtain ⟨c,i,hi⟩ := bare
  exact Or.inl ⟨c,fun j hj ↦ ⟨i,small hi hj⟩⟩

variable [Fintype ι]

theorem holds {X Q : Set ι}
    (det : ∀ x ∈ B, (∀ i ∈ Q, x i = 0) → ∀ i ∈ X, x i = 0) :
    Holds B X Q ∅ (cutOrder B X) := by
  have sub : center B Q ≤ center B X := by
    rintro x ⟨hx,hq⟩
    exact ⟨hx,LinearMap.mem_ker.mpr (funext fun j ↦ det x hx
      (fun i hi ↦ congrFun (LinearMap.mem_ker.mp hq) ⟨i,hi⟩) j j.property)⟩
  have loss (D : Set ι) : rk B D + finrank (ZMod 2) (center B D) = finrank (ZMod 2) B :=
    finrank_map_add_finrank_inf_ker B (restrictCoords (ZMod 2) D)
  have empty : rk B ∅ = 0 := Nat.eq_zero_of_le_zero
    (by simpa [rk] using (project B (∅ : Set ι)).finrank_le)
  have cut : cutOrder B X + finrank (ZMod 2) B = rk B X + rk B Xᶜ :=
    cutOrder_add_finrank B X
  have top : rk B (Q ∪ Xᶜ) ≤ finrank (ZMod 2) B := finrank_project_le B _
  have := loss Q
  have := loss X
  have := Submodule.finrank_mono sub
  simp only [Holds,empty,Set.union_empty]
  omega

variable [Fintype C] {i j : ι}

theorem unmarked (step : (
    open Finset Matrix Function in
    ∀ {ι C : Type} [Fintype ι] [Fintype C] (B : Submodule (ZMod 2) (ι → ZMod 2))
      (e : C → Fin 3 → ι) (X Q H : Set ι), Smallest B e → Q ⊆ X → H ⊆ X \ Q →
      Bare e (X \ Q) → Movable B e X Q H → Holds B X Q H (cutOrder B X) → X ⊆ Q)) (h : Smallest B e) {Q : Set ι} (small : Q.Subsingleton)
    (off : ∀ c k, e c k ≠ i)
    (det : ∀ x ∈ B, (∀ t ∈ Q, x t = 0) → x i = 0) : i ∈ Q := by
  have bare : Bare e (insert i Q \ Q) := by
    rintro c k ⟨eq | ok,no⟩
    · exact off c k eq
    exact no ok
  have keep : Holds B (insert i Q) Q ∅ (cutOrder B (insert i Q)) := by
    apply holds
    rintro x hx zero t (rfl | ht)
    · exact det x hx zero
    exact zero t ht
  exact step B e _ _ _ h (Set.subset_insert _ _) (Set.empty_subset _) bare
    (movable B e _ _ small) keep (Set.mem_insert _ _)

theorem marked_of_parallel (step : (
    open Finset Matrix Function in
    ∀ {ι C : Type} [Fintype ι] [Fintype C] (B : Submodule (ZMod 2) (ι → ZMod 2))
      (e : C → Fin 3 → ι) (X Q H : Set ι), Smallest B e → Q ⊆ X → H ⊆ X \ Q →
      Bare e (X \ Q) → Movable B e X Q H → Holds B X Q H (cutOrder B X) → X ⊆ Q)) (h : Smallest B e)
    (ne : i ≠ j) (eq : ∀ x ∈ B, x i = x j) : ∃ c k, e c k = i := by
  by_contra! off
  have mem := unmarked step h (Q := {j}) Set.subsingleton_singleton off fun x hx zero ↦
    (eq x hx).trans (zero j rfl)
  exact ne mem

end Distinct

theorem simple_of_stop (step : (
    open Finset Matrix Function in
    ∀ {ι C : Type} [Fintype ι] [Fintype C] (B : Submodule (ZMod 2) (ι → ZMod 2))
      (e : C → Fin 3 → ι) (X Q H : Set ι), Smallest B e → Q ⊆ X → H ⊆ X \ Q →
      Bare e (X \ Q) → Movable B e X Q H → Holds B X Q H (cutOrder B X) → X ⊆ Q)) :
    open Finset Matrix Function in
    ∀ {ι C : Type} [Fintype ι] [Fintype C] (B : Submodule (ZMod 2) (ι → ZMod 2))
      (e : C → Fin 3 → ι), Smallest B e → Simple B := by
  intro ι C _ _ B e h
  obtain ⟨tri,diff⟩ := tripleTest B e h.toFrame
  refine ⟨?_,?_,fun i ↦ .inr ⟨i,Set.mem_univ _,fun _ _ ↦ rfl⟩⟩
  · intro i _
    by_contra! zero
    have off (c k) : e c k ≠ i := by
      obtain ⟨x,hx,ne⟩ := Distinct.live (tri c) k
      exact fun eq ↦ ne (eq.symm ▸ zero x hx)
    exact Distinct.unmarked step h Set.subsingleton_empty off (fun x hx _ ↦ zero x hx)
  intro i _ j _ eq
  by_contra ne
  obtain ⟨c,k,rfl⟩ := Distinct.marked_of_parallel step h ne eq
  obtain ⟨d,l,rfl⟩ := Distinct.marked_of_parallel step h (Ne.symm ne) fun x hx ↦ (eq x hx).symm
  by_cases same : c = d
  · subst d
    exact ne (congrArg (e c) (Distinct.distinct (tri c) eq))
  obtain ⟨x,hx,sep⟩ := diff c d same k l
  exact sep (eq x hx)

end GroupOptimization.DeltaModularIP.Shared.Mark

/-! # Whole marked edge sets and their vertex boundaries -/

namespace GroupOptimization.DeltaModularIP.Shared.Mark.Selection

open Finset Thinning
open scoped Classical

variable {ι C V : Type} [Fintype C] {G : Ends ι V}
  {e : C → Fin 3 → ι} {Y S : Set ι} {a : C → Fin 3 → V} {cog : Bool}

noncomputable abbrev marks (e : C → Fin 3 → ι) (S : Set ι) := side e univ S

theorem mono (e : C → Fin 3 → ι) (sub : Y ⊆ S) : marks e Y ⊆ marks e S := by
  intro c hc
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  rcases (mem_filter.mp hc).2 with h|h|h
  · exact .inl ⟨sub h.1,sub h.2⟩
  · exact .inr (.inl ⟨sub h.1,sub h.2⟩)
  exact .inr (.inr ⟨sub h.1,sub h.2⟩)

theorem down (h : minority e S) (sub : Y ⊆ S) : minority e Y :=
  (Nat.mul_le_mul_left 2 (card_le_card (mono e sub))).trans h

theorem count [Fintype ι] (net : Network G cog e a) (h : minority e S) :
    2 * (marks e S).card ≤ width G S := by
  have part := partition e univ S
  rw [card_univ] at part
  unfold minority at h
  have low := net.lower S
  rw [min_eq_left (by omega)] at low
  exact low.trans (Nat.sub_le _ _)

theorem clean_inter (h : Clean e univ Y) (g : Clean e univ S) : Clean e univ (Y ∩ S) := by
  simpa only [Set.compl_union,compl_compl] using
    clean_compl (clean_union (clean_compl h) (clean_compl g)).1

theorem clean_diff (h : Clean e univ Y) (g : Clean e univ S) :
    Clean e univ (Y \ S) ∧ marks e (Y \ S) = marks e Y \ marks e S := by
  refine ⟨clean_inter h (clean_compl g),?_⟩
  ext c
  have eq := votes_iff (v := e c) (S := Y \ S) (q := votes (e c) Y ∧ ¬ votes (e c) S)
    (fun i ↦ by rw [Set.mem_sdiff,h c (mem_univ _) i,g c (mem_univ _) i])
  simp [marks,side,eq]

theorem mark_range (sep : Separated e univ) (c : C) :
    Clean e univ (Set.range (e c)) ∧ marks e (Set.range (e c)) = {c} := by
  have h (d : C) (i) : e d i ∈ Set.range (e c) ↔ d = c := by
    constructor
    · rintro ⟨j,hj⟩
      exact by_contra fun ne ↦ sep d (mem_univ _) c (mem_univ _) ne i j hj.symm
    rintro rfl
    exact ⟨_,rfl⟩
  refine ⟨fun d _ i ↦ (h d i).trans (votes_iff (h d)).symm,?_⟩
  ext d
  simp [marks,side,votes_iff (h d)]

theorem empty (G : Ends ι V) : width G ∅ = 0 := by
  simp [width,border,touches]

theorem incident_pair {i : ι} {u v w : V} (meet : Meets G i u v) (h : Incident G i w) :
    w = u ∨ w = v := by
  unfold Meets at meet
  unfold Incident at h
  grind

theorem boundary {r : Fin 3 → ι} {t : Fin 3 → V} (form : Form G cog r t) :
    border G (Set.range r) ⊆ Set.range t := by
    rintro w ⟨⟨_,⟨j,rfl⟩,hw⟩,i,hi,inc⟩
    unfold Form at form
    split at form
    · obtain ⟨u,_,_,meet,only⟩ := form
      rcases incident_pair (meet j) hw with rfl | eq
      · exact (hi (only i inc)).elim
      exact ⟨j,eq.symm⟩
    obtain ⟨_,p,q,r'⟩ := form
    have mem {v z} (h : w = t v ∨ w = t z) : w ∈ Set.range t :=
      h.elim (fun e ↦ ⟨v,e.symm⟩) (fun e ↦ ⟨z,e.symm⟩)
    fin_cases j
    · exact mem (incident_pair p hw)
    · exact mem (incident_pair q hw)
    exact mem (incident_pair r' hw)

theorem triple [Fintype V] {r : Fin 3 → ι} {t : Fin 3 → V} (form : Form G cog r t) :
    width G (Set.range r) ≤ 3 := by
  have sub := boundary form
  have inj : Function.Injective t := by
    unfold Form at form
    split at form
    · obtain ⟨_,h⟩ := form
      exact h.1
    exact form.1
  exact (Set.ncard_le_ncard sub).trans (by rw [Set.ncard_range_of_injective inj,Nat.card_fin])

end GroupOptimization.DeltaModularIP.Shared.Mark.Selection

/-! # Maximal families charging three boundary vertices per mark -/

namespace GroupOptimization.DeltaModularIP.Shared.Mark.Selection

open Finset Thinning
open scoped Classical

variable {ι C V : Type} [Fintype C] {G : Ends ι V}
  {e : C → Fin 3 → ι} {a : C → Fin 3 → V} {cog : Bool} {s : ℕ} {Q : Finset C}

def Good (G : Ends ι V) (e : C → Fin 3 → ι) (Q : Finset C) : Prop :=
  ∀ S, Clean e univ S → minority e S → 3 * (Q ∩ marks e S).card ≤ width G S

theorem maximal (G : Ends ι V) (e : C → Fin 3 → ι) :
    ∃ Q, Good G e Q ∧ ∀ c ∉ Q, ¬ Good G e (insert c Q) := by
  let choices := univ.filter (Good G e)
  have ne : choices.Nonempty := by
    exact ⟨∅,mem_filter.mpr ⟨mem_univ _,fun _ _ _ ↦ by simp⟩⟩
  obtain ⟨Q,hQ,best⟩ := choices.exists_max_image card ne
  refine ⟨Q,(mem_filter.mp hQ).2,fun c hc g ↦ ?_⟩
  have bound := best (insert c Q) (mem_filter.mpr ⟨mem_univ _,g⟩)
  simp [hc] at bound

theorem violated (good : Good G e Q) {c : C} (fail : ¬ Good G e (insert c Q)) :
    ∃ S, Clean e univ S ∧ minority e S ∧ c ∈ marks e S ∧
      width G S ≤ 3 * (Q ∩ marks e S).card + 2 := by
  unfold Good at fail
  push Not at fail
  obtain ⟨S,clean,h,lt⟩ := fail
  have mem : c ∈ marks e S := by
    by_contra out
    rw [show insert c Q ∩ marks e S = Q ∩ marks e S by ext; simp; grind] at lt
    exact lt.not_ge (good S clean h)
  have sub : insert c Q ∩ marks e S ⊆ insert c (Q ∩ marks e S) := by
    intro x hx
    obtain ⟨p,q⟩ := mem_inter.mp hx
    exact mem_insert.mpr ((mem_insert.mp p).imp_right fun h ↦ mem_inter.mpr ⟨h,q⟩)
  have := (card_le_card sub).trans (card_insert_le ..)
  exact ⟨S,clean,h,mem,by omega⟩

variable [Fintype ι] [Fintype V]

theorem start (net : Network G cog e a) (Q : Finset C) :
    ∃ Y, Clean e univ Y ∧ marks e Y = Q ∧ width G Y ≤ 3 * Q.card := by
  induction Q using Finset.induction_on with
  | empty => exact ⟨∅,by simp [Clean,votes],by simp [marks,side,votes],by simp [empty]⟩
  | @insert c Q hc ih =>
    obtain ⟨Y,clean,eq,bound⟩ := ih
    obtain ⟨ok,single⟩ := mark_range net.separate c
    obtain ⟨whole,join⟩ := clean_union ok clean
    refine ⟨_,whole,join.trans ?_,?_⟩
    · change marks e (Set.range (e c)) ∪ marks e Y = _
      rw [single,eq,singleton_union]
    have := boundaryLaws G (Set.range (e c)) Y
    have := triple (net.form c)
    rw [card_insert_of_notMem hc]
    omega

theorem three (net : Network G cog e a) (good : Good G e Q) (many : s ≤ Q.card) :
    Pool G e s 3 ∅ Q (fun c ↦ Set.range (e c)) := by
  refine ⟨.inr rfl,by simp [Clean,votes],by simp [side,votes],by simp [empty],
    by simpa [empty] using many,?_,?_,?_,fun _ ↦ ⟨rfl,fun _ _ ↦ rfl⟩⟩
  · intro c hc
    obtain ⟨ok,single⟩ := mark_range net.separate c
    have small : minority e (Set.range (e c)) := by
      change 2 * (marks e _).card ≤ _
      rw [single,card_singleton]
      exact le_trans (by decide : 2 ≤ 6) net.many
    have lower := good _ ok small
    rw [single,inter_eq_right.mpr (singleton_subset_iff.mpr hc),card_singleton] at lower
    refine ⟨ok,single,by simp,?_⟩
    rw [Set.empty_union,empty,zero_add]
    exact le_antisymm (triple (net.form c)) lower
  · intro c hc d hd ne
    apply Set.disjoint_left.mpr
    rintro _ ⟨i,rfl⟩ ⟨j,eq⟩
    exact net.separate c (mem_univ _) d (mem_univ _) ne i j eq.symm
  intro S _ clean small j _ le
  rw [empty,zero_add]
  exact (Nat.mul_le_mul_left 3 le).trans (good _ clean small)

end GroupOptimization.DeltaModularIP.Shared.Mark.Selection

/-! # Saturating the common shore

A weighted sum of the mark count and the boundary slack bounds all
enlargements. A violation of the protection inequality reduces slack
enough to pay for every newly gained mark.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Mark.Selection

open Finset
open scoped Classical

variable {ι C V : Type} [Fintype C] {G : Ends ι V}
  {e : C → Fin 3 → ι} {a : C → Fin 3 → V} {cog : Bool} {s : ℕ} {Q : Finset C}
  {Y S : Set ι}

def threshold (s : ℕ) := 2 * (allowance s + 3*s + 2) + s * (allowance s + 1) + allowance s

structure Base (G : Ends ι V) (e : C → Fin 3 → ι) (s : ℕ) (Q : Finset C) (Y : Set ι) : Prop where
  clean : Clean e univ Y
  contains : Q ⊆ marks e Y
  small : (marks e Y).card ≤ allowance s
  width_le : width G Y ≤ allowance s
  full : ∀ S, Y ⊆ S → Clean e univ S → minority e S → width G S ≤ width G Y → S = Y
  protect : Protected G e s 2 Y (marks e Y)ᶜ

def cost (s m w : ℕ) := m + s * (w - 2*m)

theorem cost_le {m n w v j : ℕ} (pos : 1 ≤ s) (js : j ≤ s) (gain : m + j ≤ n) (le : 2*n ≤ v)
    (cheap : v ≤ w ∨ v < w + 2*j) : cost s n v ≤ cost s m w := by
  by_cases h : n ≤ m
  · have eq : n = m := by omega
    unfold cost
    rw [eq]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _
  have dec : v - 2*n + 1 + (n - (m + j)) ≤ w - 2*m := by omega
  have mul := Nat.mul_le_mul_left s dec
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_one] at mul
  have := Nat.le_mul_of_pos_left (n - (m+j)) pos
  unfold cost
  omega

variable [Fintype ι] [Fintype V]

theorem base (net : Network G cog e a) (hs : 3 ≤ s) (large : threshold s ≤ Fintype.card C)
    (small : Q.card < s) : ∃ Y, Base G e s Q Y := by
  let valid := fun S ↦ Clean e univ S ∧ minority e S ∧ Q ⊆ marks e S ∧
    cost s (marks e S).card (width G S) ≤ s + s*s
  let choices := univ.filter valid
  have ne : choices.Nonempty := by
    obtain ⟨U,whole,eq,bound⟩ := start net Q
    refine ⟨U,mem_filter.mpr ⟨mem_univ _,whole,?_,eq.ge,?_⟩⟩
    · change 2 * (marks e U).card ≤ _
      rw [eq]
      unfold threshold at large
      omega
    unfold cost
    rw [eq]
    exact Nat.add_le_add small.le (Nat.mul_le_mul_left _ (by omega))
  obtain ⟨Y,hy,maximal⟩ := choices.exists_max_image Set.ncard ne
  obtain ⟨whole,minor,sub,paid⟩ := (mem_filter.mp hy).2
  have lo := count net minor
  have paid' := paid
  unfold cost at paid'
  have := Nat.le_mul_of_pos_left (width G Y - 2 * (marks e Y).card) (show 0 < s by omega)
  have room : 2 * (s + s*s) ≤ allowance s := by unfold allowance; nlinarith
  have stop (S) (inc : Y ⊆ S) (ok : Clean e univ S) (few : minority e S)
      (j : ℕ) (js : j ≤ s) (gain : (marks e Y).card + j ≤ (marks e S).card)
      (cheap : width G S ≤ width G Y ∨ width G S < width G Y + 2*j) : S = Y := by
    have le := (cost_le (by omega) js gain (count net few) cheap).trans paid
    exact (Set.eq_of_subset_of_ncard_le inc (maximal S (mem_filter.mpr
      ⟨mem_univ _,ok,few,sub.trans (mono e inc),le⟩))).symm
  refine ⟨Y,whole,sub,by omega,by omega,?_,?_⟩
  · intro S inc ok few le
    exact stop S inc ok few 0 (Nat.zero_le _) (card_le_card (mono e inc)) (.inl le)
  intro S inc ok few j js hit
  have gain : (marks e Y).card + j ≤ (marks e S).card := by
    have eq : (marks e Y)ᶜ ∩ side e univ S = marks e S \ marks e Y := by
      ext c; simp [marks]; tauto
    rw [eq] at hit
    have := card_sdiff_add_card_eq_card (mono e inc)
    omega
  by_contra! fail
  have eq := stop S inc ok few j js gain (.inr fail)
  rw [eq] at gain fail
  omega

end GroupOptimization.DeltaModularIP.Shared.Mark.Selection

end

/-! # One extension per outside mark

Failure of the three-vertex charge supplies a witness. Its intersection
with the common shore pays for every old mark in the witness. The union
therefore gains precisely one mark and costs two additional vertices.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Mark.Selection

open Finset Thinning
open scoped Classical

variable {ι C V : Type} [Fintype C] {G : Ends ι V}
  {e : C → Fin 3 → ι} {a : C → Fin 3 → V} {cog : Bool} {s : ℕ} {Q : Finset C}
  {Y S T : Set ι} {c : C}

structure Extension (G : Ends ι V) (e : C → Fin 3 → ι) (Y : Set ι) (c : C) (S : Set ι) :
    Prop where
  sub : Y ⊆ S
  clean : Clean e univ S
  single : marks e S \ marks e Y = {c}
  total : width G S = width G Y + 2

theorem Base.gain (h : Base G e s Q Y) (sub : Y ⊆ S) (clean : Clean e univ S)
    (few : minority e S) {j : ℕ} (js : j ≤ s) (le : j ≤ (marks e S \ marks e Y).card) :
    width G Y + 2*j ≤ width G S := by
  apply h.protect S sub clean few j js
  rwa [show (marks e Y)ᶜ ∩ side e univ S = marks e S \ marks e Y by ext; simp [marks]; tauto]

theorem join (hs : Clean e univ S) (ht : Clean e univ T) :
    marks e (S ∪ T) = marks e S ∪ marks e T := (clean_union hs ht).2

variable [Fintype ι] [Fintype V]

theorem extension (net : Network G cog e a) (hs : 3 ≤ s) (large : threshold s ≤ Fintype.card C)
    (h : Base G e s Q Y) (small : Q.card < s) (good : Good G e Q)
    (maximal : ∀ c ∉ Q, ¬ Good G e (insert c Q)) (hc : c ∈ (marks e Y)ᶜ) :
    ∃ S, Extension G e Y c S := by
  have out := mem_compl.mp hc
  obtain ⟨S,clean,few,hit,cheap⟩ := violated good (maximal c (fun hq ↦ out (h.contains hq)))
  have inter : width G (Y ∩ S) ≥ 3 * (Q ∩ marks e S).card := by
    refine le_trans (Nat.mul_le_mul_left _ (card_le_card ?_))
      (good _ (clean_inter h.clean clean) (down few Set.inter_subset_right))
    intro d hd
    obtain ⟨q,m⟩ := mem_inter.mp hd
    refine mem_inter.mpr ⟨q,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    have all (j) : e d j ∈ Y ∩ S :=
      ⟨(h.clean d (mem_univ _) j).mpr (mem_filter.mp (h.contains q)).2,
       (clean d (mem_univ _) j).mpr (mem_filter.mp m).2⟩
    exact .inl ⟨all 0,all 1⟩
  have upper : width G (Y ∪ S) ≤ width G Y + 2 := by
    have := boundaryLaws G Y S
    omega
  have ok := (clean_union h.clean clean).1
  have minor : minority e (Y ∪ S) := by
    change 2 * (marks e (Y ∪ S)).card ≤ _
    rw [join h.clean clean]
    have := card_union_le (marks e Y) (marks e S)
    have := h.small
    have := count net few
    have := card_le_card (show Q ∩ marks e S ⊆ Q from inter_subset_left)
    unfold threshold at large
    omega
  have mem : c ∈ marks e (Y ∪ S) \ marks e Y :=
    mem_sdiff.mpr ⟨mono e Set.subset_union_right hit,out⟩
  have pos := card_pos.mpr ⟨_,mem⟩
  have lo := h.gain Set.subset_union_left ok minor (j := 1) (by omega) pos
  have one : (marks e (Y ∪ S) \ marks e Y).card ≤ 1 := by
    by_contra! two
    have := h.gain Set.subset_union_left ok minor (j := 2) (by omega) two
    omega
  refine ⟨_,Set.subset_union_left,ok,?_,le_antisymm upper lo⟩
  exact (eq_of_subset_of_card_le (singleton_subset_iff.mpr mem) (by simpa)).symm

end GroupOptimization.DeltaModularIP.Shared.Mark.Selection

/-! # Selecting a pool of disjoint pieces

Two distinct extensions cost at least four vertices together, so their
intersection costs no more than the common shore. Saturation gives
disjointness after that shore is removed.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Mark

open Finset Thinning
open scoped Classical

namespace Selection

variable {ι C V : Type} [Fintype C] [Fintype V] {G : Ends ι V}
  {e : C → Fin 3 → ι} {s : ℕ} {Q : Finset C} {Y S T : Set ι} {c d : C}

theorem separate (hs : 3 ≤ s) (large : threshold s ≤ Fintype.card C)
    (h : Base G e s Q Y) (a : Extension G e Y c S) (b : Extension G e Y d T)
    (ne : c ≠ d) : Disjoint (S \ Y) (T \ Y) := by
  have gain : marks e (S ∪ T) \ marks e Y = {c,d} := by
    rw [join a.clean b.clean,union_sdiff_distrib,a.single,b.single,singleton_union]
  have sub : Y ⊆ S ∪ T := a.sub.trans Set.subset_union_left
  have two : (marks e (S ∪ T) \ marks e Y).card = 2 := by simp [gain,ne]
  have few : minority e (S ∪ T) := by
    change 2 * (marks e (S ∪ T)).card ≤ _
    have := card_sdiff_add_card_eq_card (mono e sub)
    have := h.small
    unfold threshold at large
    omega
  have lower := h.gain sub (clean_union a.clean b.clean).1 few (by omega) two.ge
  have eq : S ∩ T = Y := by
    refine h.full _ (Set.subset_inter a.sub b.sub) (clean_inter a.clean b.clean)
      (down few (Set.inter_subset_left.trans Set.subset_union_left)) ?_
    have := boundaryLaws G S T
    rw [a.total,b.total] at this
    omega
  exact Set.disjoint_left.mpr fun _ hx hy ↦ hx.2 (eq ▸ (show _ ∈ S ∩ T from ⟨hx.1,hy.1⟩))

theorem two (hs : 3 ≤ s) (large : threshold s ≤ Fintype.card C)
    (h : Base G e s Q Y) (get : ∀ c ∈ (marks e Y)ᶜ, ∃ S, Extension G e Y c S) :
    ∃ L, Pool G e s 2 Y (marks e Y)ᶜ L := by
  choose! U spec using get
  refine ⟨fun c ↦ U c \ Y,.inl rfl,h.clean,h.small,h.width_le,?_,?_,?_,h.protect,by simp⟩
  · have := Nat.mul_le_mul_left s (Nat.add_le_add_right h.width_le 1)
    have := h.width_le
    have := h.small
    rw [card_compl]
    unfold threshold at large
    omega
  · intro c hc
    have a := spec c hc
    obtain ⟨clean,eq⟩ := clean_diff a.clean h.clean
    refine ⟨clean,eq.trans a.single,Set.disjoint_left.mpr fun _ hx hy ↦ hy.2 hx,?_⟩
    rw [show Y ∪ (U c \ Y) = U c by
          ext x
          have inc : x ∈ Y → x ∈ U c := fun hx ↦ a.sub hx
          simp; tauto]
    exact a.total
  exact fun c hc d hd ↦ separate hs large h (spec c hc) (spec d hd)

end Selection

open Selection

theorem choosePool :
    open Matrix Module Binary Function Block Wing in
    ∀ s : ℕ, 3 ≤ s → ∃ N : ℕ, ∀ {ι C V : Type} [Fintype ι] [Fintype C] [Fintype V]
      (G : Ends ι V) (cog : Bool) (e : C → Fin 3 → ι) (a : C → Fin 3 → V),
      N ≤ Fintype.card C → Network G cog e a → ∃ d Y F L, Pool G e s d Y F L := by
  intro s hs
  refine ⟨threshold s,?_⟩
  intro ι C V _ _ _ G cog e a large net
  obtain ⟨Q,good,best⟩ := Selection.maximal G e
  rcases le_or_gt s Q.card with many|small
  · exact ⟨3,∅,Q,_,three net good many⟩
  obtain ⟨Y,h⟩ := base net hs large small
  exact ⟨2,Y,(marks e Y)ᶜ,two hs large h
    (fun _ hc ↦ extension net hs large h small good best hc)⟩

end GroupOptimization.DeltaModularIP.Shared.Mark

/-! # The edge shore induced by the reachable interior of a piece -/

namespace GroupOptimization.DeltaModularIP.Shared.Mark.LocalTest

open Selection

variable {ι V : Type} {G : Ends ι V} {cog : Bool} {r : Fin 3 → ι} {t : Fin 3 → V}
  {Y L : Set ι} {X A : Set V}

def shore (G : Ends ι V) (Y L : Set ι) (r : Fin 3 → ι) (A : Set V) : Set ι :=
  Set.range r ∪ {i | i ∈ interior L r ∧ ∃ v ∈ A \ border G Y, Incident G i v}

/-- A star center has no incident edge outside the mark. -/
theorem corner (form : Form G cog r t) : border G (Set.range r) ⊆ Set.range t := by
  rintro w ⟨⟨_,⟨j,rfl⟩,hw⟩,i,hi,inc⟩
  unfold Form at form
  split at form
  · obtain ⟨u,_,_,meet,only⟩ := form
    rcases incident_pair (meet j) hw with rfl | eq
    · exact (hi (only i inc)).elim
    exact ⟨j,eq.symm⟩
  obtain ⟨_,p,q,r'⟩ := form
  have mem {v z} (h : w = t v ∨ w = t z) : w ∈ Set.range t :=
    h.elim (fun e ↦ ⟨v,e.symm⟩) (fun e ↦ ⟨z,e.symm⟩)
  fin_cases j
  · exact mem (incident_pair p hw)
  · exact mem (incident_pair q hw)
  exact mem (incident_pair r' hw)

theorem pair {u v : V} {i : ι} (p : Incident G i u) (q : Incident G i v) :
    v = u ∨ Meets G i u v := by
  unfold Incident at p q
  unfold Meets
  grind

theorem limited (form : Form G cog r t) (sub : Set.range r ⊆ L) (dis : Disjoint Y L)
    (start : Set.range t \ X ⊆ A) (stop : Disjoint A (exits G Y L))
    (closed : ∀ u ∈ A \ border G Y, ∀ v, Near G (interior L r) u v → v ∉ ∅ ∪ X → v ∈ A) :
    border G (shore G Y L r A) ⊆ X ∪ (A ∩ border G Y) := by
  rintro v ⟨⟨i,hi,touch⟩,j,hj,other⟩
  by_cases hx : v ∈ X
  · exact .inl hx
  have inA : v ∈ A := by
    rcases hi with mark | ⟨inside,u,hu,inc⟩
    · exact start ⟨corner form ⟨⟨i,mark,touch⟩,j,fun h ↦ hj (.inl h),other⟩,hx⟩
    rcases pair inc touch with rfl|meet
    · exact hu.1
    exact closed u hu v ⟨i,inside,meet⟩ (by simpa using hx)
  have inL : i ∈ L := hi.elim (fun h ↦ sub h) (fun h ↦ h.1.1)
  refine .inr ⟨inA,?_⟩
  by_contra out
  have off : j ∉ Y ∪ L := by
    rintro (hy|hl)
    · exact out ⟨⟨j,hy,other⟩,i,fun h ↦ Set.disjoint_left.mp dis h inL,touch⟩
    exact hj (.inr ⟨⟨hl,fun h ↦ hj (.inl h)⟩,v,⟨inA,out⟩,other⟩)
  exact Set.disjoint_left.mp stop inA ⟨⟨⟨i,.inr inL,touch⟩,j,off,other⟩,out⟩

theorem combined {S : Set ι} (h : border G S ⊆ X ∪ (A ∩ border G Y)) :
    border G (Y ∪ S) ⊆ border G Y ∪ X := by
  rintro v ⟨⟨i,hi,touch⟩,j,hj,other⟩
  rcases hi with y|s
  · exact .inl ⟨⟨i,y,touch⟩,j,fun z ↦ hj (.inl z),other⟩
  exact (h ⟨⟨i,s,touch⟩,j,fun z ↦ hj (.inr z),other⟩).elim Or.inr (fun z ↦ .inl z.2)

end GroupOptimization.DeltaModularIP.Shared.Mark.LocalTest

/-! # Three units are needed to separate a mark from the exterior

Without dropping the old boundary, the separator bounds the whole
boundary of the reachable shore. After a drop, adjoining the old shore
shows that the new mark would cost less than two vertices.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Mark

open Finset
open scoped Classical

namespace LocalTest

variable {ι C V : Type} [Fintype C] {e : C → Fin 3 → ι}
  {G : Ends ι V} {c : C} {S L : Set ι}

theorem whole (clean : Clean e univ L) (single : side e univ L = {c})
    (left : Set.range (e c) ⊆ S) (right : S ⊆ L) :
    Clean e univ S ∧ side e univ S = {c} := by
  have eq (d : C) (j) : e d j ∈ S ↔ d = c := by
    constructor
    · intro h
      have mem : d ∈ side e univ L :=
        mem_filter.mpr ⟨mem_univ _,(clean d (mem_univ _) j).mp (right h)⟩
      rwa [single,mem_singleton] at mem
    rintro rfl
    exact left ⟨_,rfl⟩
  refine ⟨fun d _ i ↦ (eq d i).trans (Thinning.votes_iff (eq d)).symm,?_⟩
  ext d
  simp [side,Thinning.votes_iff (eq d)]

theorem lower [Fintype ι] {a : C → Fin 3 → V} {cog : Bool} (net : Network G cog e a)
    (single : side e univ S = {c}) : 3 ≤ width G S := by
  have h := net.lower S
  have part := Thinning.partition e univ S
  rw [single,card_singleton,card_univ] at part
  rw [single,card_singleton] at h
  have := net.many
  omega

end LocalTest

open LocalTest

theorem innerTest :
    open Matrix Module Binary Function Block Wing in
    ∀ {ι V C : Type} [Fintype ι] [Fintype V] [Fintype C]
      (G : Ends ι V) (cog : Bool) (e : C → Fin 3 → ι) (a : C → Fin 3 → V)
      (s : ℕ) (Y : Set ι) (F T : Finset C) (L : C → Set ι) (c : C), 3 ≤ s →
      2 * (allowance s + s) ≤ Fintype.card C →
      Network G cog e a → Pool G e s 2 Y F L → Exits G s 2 Y T L → T ⊆ F → c ∈ T →
      Escape G (interior (L c) (e c)) ∅ (Set.range (a c))
        (exits G Y (L c)) (border G Y) 3 := by
  intro ι V C _ _ _ G cog e a s Y F T L c hs large net pool _ sub hc X A drop size start _
    stop avoid closed
  have mem := sub hc
  obtain ⟨clean,single,dis,_⟩ := pool.pieces c mem
  have mark : Set.range (e c) ⊆ L c := by
    have h : c ∈ side e univ (L c) := single.symm ▸ mem_singleton_self c
    rintro _ ⟨j,rfl⟩
    exact (clean c (mem_univ _) j).mpr (mem_filter.mp h).2
  let S := shore G Y (L c) (e c) A
  have edge : border G S ⊆ X ∪ (A ∩ border G Y) :=
    limited (net.form c) mark dis start stop closed
  obtain ⟨ok,eq⟩ := whole (S := S) clean single Set.subset_union_left
    (fun _ h ↦ h.elim (fun z ↦ mark z) (fun z ↦ z.1.1))
  cases drop with
  | false =>
    have bound : width G S ≤ X.ncard := by
      refine Set.ncard_le_ncard ?_
      exact fun _ h ↦ (edge h).resolve_right (fun z ↦ Set.disjoint_left.mp (avoid rfl) z.1 z.2)
    exact size.not_ge ((lower net eq).trans (bound.trans (Nat.le_add_right ..)))
  | true =>
    obtain ⟨good,union⟩ := Thinning.clean_union pool.clean ok
    rw [eq] at union
    have small : minority e (Y ∪ S) := by
      unfold minority
      rw [union]
      have := card_union_le (side e univ Y) ({c} : Finset C)
      rw [card_singleton] at this
      have := pool.small
      omega
    have gain := pool.protect _ Set.subset_union_left good small 1 (by omega)
      (card_pos.mpr ⟨c,mem_inter.mpr ⟨mem,by simp [union]⟩⟩)
    have bound : width G (Y ∪ S) ≤ width G Y + X.ncard :=
      (Set.ncard_le_ncard (combined edge)).trans (Set.ncard_union_le ..)
    simp at size
    omega

end GroupOptimization.DeltaModularIP.Shared.Mark

/-! # Corners and paths inside a piece -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Mark

open Finset Matrix Module Binary Function Block Wing
open scoped Classical

variable {ι C V : Type} {G : Ends ι V} {r : Fin 3 → ι} {a : Fin 3 → V}
    {cog : Bool} {Y L E : Set ι} {x y : V} {A : Set V}

theorem Form.inj (form : Form G cog r a) : Injective a := by
  unfold Form at form
  split at form
  · obtain ⟨u,h⟩ := form
    exact h.1
  exact form.1

theorem Meets.incident {i : ι} (h : Meets G i x y) :
    Incident G i x ∧ Incident G i y := by
  rcases h with h | h
  · exact ⟨.inl h.1,.inr h.2⟩
  exact ⟨.inr h.2,.inl h.1⟩

theorem Near.touches (h : Near G E x y) : x ∈ touches G E ∧ y ∈ touches G E := by
  obtain ⟨i,hi,m⟩ := h
  exact ⟨⟨i,hi,m.incident.1⟩,⟨i,hi,m.incident.2⟩⟩

theorem Form.corner (form : Form G cog r a) (h : Set.range r ⊆ L) (i : Fin 3) :
    a i ∈ touches G L := by
  unfold Form at form
  split at form
  · obtain ⟨u,_,_,m,_⟩ := form
    exact ⟨_,h (Set.mem_range_self i),(m i).incident.2⟩
  obtain ⟨_,p,q,_⟩ := form
  fin_cases i
  · exact ⟨_,h (Set.mem_range_self 0),p.incident.1⟩
  · exact ⟨_,h (Set.mem_range_self 0),p.incident.2⟩
  exact ⟨_,h (Set.mem_range_self 1),q.incident.2⟩

theorem Arm.inside (h : Arm G E x y A) (sub : E ⊆ L) (atX : x ∈ touches G L) :
    A ⊆ touches G L := by
  refine h.full (fun v ↦ v ∈ touches G L) ?_ _ h.start atX
  intro u _ v _ edge _
  obtain ⟨i,hi,m⟩ := edge.touches.2
  exact ⟨i,sub hi,m⟩

theorem Joined.single (G : Ends ι V) (E : Set ι) (x : V) : Joined G E {x} := by
  rintro _ _ _ rfl h _ rfl
  exact h

theorem Arm.trivial (G : Ends ι V) (E : Set ι) (x : V) : Arm G E x x {x} := by
  refine ⟨rfl,rfl,Joined.single _ _ _,?_,fun h ↦ (h rfl).elim⟩
  exact fun _ _ _ h ↦ (h.2 h.1).elim

end GroupOptimization.DeltaModularIP.Shared.Mark

end

/-! # Disjoint routes to the exits of a single piece -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Mark

open Finset Matrix Module Binary Function Block Wing
open scoped Classical

variable {ι C V : Type} {G : Ends ι V} {r : Fin 3 → ι} {a : Fin 3 → V}
    {cog : Bool} {Y L E : Set ι} {x y : V} {A : Set V}

theorem Pieces.inj {z : Fin 3 → V} {U : Fin 3 → Set V} (p : Pieces G Y L r a z U) :
    Injective z := by
  intro i j eq
  by_contra ne
  exact Set.disjoint_left.mp (p.disjoint i j ne) (p.each i).finish
    (eq.symm ▸ (p.each j).finish)

private theorem cover [Fintype V] {z : Fin 3 → V} {T B : Set V} (size : T.ncard = 2)
    (inj : Injective z) (ends : ∀ i, z i ∈ T ∪ B)
    (alone : ∀ i j, z i ∈ B → z j ∈ B → i = j) : T ⊆ Set.range z := by
  have sub : Set.range z \ B ⊆ T := by
    rintro _ ⟨⟨i,rfl⟩,h⟩
    exact (ends i).resolve_right h
  have small : (Set.range z ∩ B).ncard ≤ 1 := by
    apply Set.ncard_le_one_iff_subsingleton.mpr
    rintro _ ⟨⟨i,rfl⟩,a⟩ _ ⟨⟨j,rfl⟩,b⟩
    exact congrArg z (alone i j a b)
  have tot := Set.ncard_inter_add_ncard_sdiff_eq_ncard (Set.range z) B
  rw [Set.ncard_range_of_injective inj,Nat.card_fin] at tot
  exact (Set.eq_of_subset_of_ncard_le sub (by omega)).symm.le.trans Set.sdiff_subset

theorem inner_of_test (test : (
    ∀ {ι V C : Type} [Fintype ι] [Fintype V] [Fintype C]
      (G : Ends ι V) (cog : Bool) (e : C → Fin 3 → ι) (a : C → Fin 3 → V)
      (s : ℕ) (Y : Set ι) (F T : Finset C) (L : C → Set ι) (c : C), 3 ≤ s →
      2 * (allowance s + s) ≤ Fintype.card C →
      Network G cog e a → Pool G e s 2 Y F L → Exits G s 2 Y T L → T ⊆ F → c ∈ T →
      Escape G (interior (L c) (e c)) ∅ (Set.range (a c))
        (exits G Y (L c)) (border G Y) 3)) :
    ∀ {ι V C : Type} [Fintype ι] [Fintype V] [Fintype C]
      (G : Ends ι V) (cog : Bool) (e : C → Fin 3 → ι) (a : C → Fin 3 → V)
      (s d : ℕ) (Y : Set ι) (F T : Finset C) (L : C → Set ι) (c : C), 3 ≤ s →
      2 * (allowance s + s) ≤ Fintype.card C →
      Network G cog e a → Pool G e s d Y F L → Exits G s d Y T L → T ⊆ F → c ∈ T →
      ∃ y A, Pieces G Y (L c) (e c) (a c) y A := by
  intro ι V C _ _ _ G cog e a s d Y F T L c hs big net pool out sub hc
  have hform := net.form c
  have onL : Set.range (e c) ⊆ L c := by
    obtain ⟨clean,marks,_⟩ := pool.pieces c (sub hc)
    have h : c ∈ side e univ (L c) := by rw [marks]; exact mem_singleton_self _
    rintro _ ⟨i,rfl⟩
    exact (clean c (mem_univ _) i).mpr (mem_filter.mp h).2
  have n := out.count c hc
  rcases pool.degree with rfl|rfl
  · have safe := test G cog e a s Y F T L c hs big net pool out sub hc
    obtain ⟨y,A,h,dis,alone⟩ := arms G (interior (L c) (e c)) ∅ (exits G Y (L c))
      (border G Y) (a c) hform.inj (Set.disjoint_left.mpr fun _ hv ↦ hv.2)
      (by simp) (by simpa using safe)
    have inj : Injective y := by
      intro i j eq
      by_contra ne
      exact Set.disjoint_left.mp (dis i j ne) (h i).1.finish (eq.symm ▸ (h j).1.finish)
    have ys := fun i ↦ (h i).2.2.1
    exact ⟨y,A,fun i ↦ (h i).1,fun i ↦ (h i).1.inside Set.sdiff_subset
      (hform.corner onL i),dis,ys,cover n inj ys alone,fun i ↦ (h i).2.2.2⟩
  have eq : exits G Y (L c) = Set.range (a c) := by
    refine Set.eq_of_subset_of_ncard_le ?_ ?_
    · rw [(pool.three rfl).1,(pool.three rfl).2 c (sub hc)]
      simpa [exits,border,touches] using Selection.boundary hform
    rw [Set.ncard_range_of_injective hform.inj,Nat.card_fin,n]
  refine ⟨a c,fun i ↦ {a c i},fun i ↦ Arm.trivial _ _ _,
    fun i ↦ Set.singleton_subset_iff.mpr (hform.corner onL i),?_,?_,eq.le,?_⟩
  · exact fun i j ne ↦ Set.disjoint_singleton.mpr (hform.inj.ne ne)
  · exact fun i ↦ Or.inl (eq.symm ▸ Set.mem_range_self i)
  exact fun _ _ h _ ↦ h

end GroupOptimization.DeltaModularIP.Shared.Mark

end

/-! # Joining the three corners to the boundary -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Mark

open Finset Matrix Module Binary Function Block Wing
open scoped Classical

theorem innerArms :
    ∀ {ι V C : Type} [Fintype ι] [Fintype V] [Fintype C]
      (G : Ends ι V) (cog : Bool) (e : C → Fin 3 → ι) (a : C → Fin 3 → V)
      (s d : ℕ) (Y : Set ι) (F T : Finset C) (L : C → Set ι) (c : C), 3 ≤ s →
      2 * (allowance s + s) ≤ Fintype.card C →
      Network G cog e a → Pool G e s d Y F L → Exits G s d Y T L → T ⊆ F → c ∈ T →
      ∃ y A, Pieces G Y (L c) (e c) (a c) y A := inner_of_test innerTest

end GroupOptimization.DeltaModularIP.Shared.Mark

end

/-! # Separating surviving anchors by a vertex cut

A union of components outside Z induces an edge cut with boundary
contained in Z. Each surviving anchor votes for the corresponding shore.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Mark.Mass

open Finset Thinning
open scoped Classical

variable {ι C V : Type} {G : Ends ι V} {e : C → Fin 3 → ι}
    {D : Set ι} {Z K : Set V} {p : C → V}

def Closed (G : Ends ι V) (D : Set ι) (Z K : Set V) : Prop :=
  ∀ u ∈ K, ∀ v ∉ Z, Near G Dᶜ u v → v ∈ K

def edges (G : Ends ι V) (D : Set ι) (K : Set V) : Set ι :=
  {i | i ∉ D ∧ ∃ u ∈ K, Incident G i u}

theorem propagate (h : Closed G D Z K) {v : V} (hv : v ∉ Z)
    {i : ι} (hi : i ∈ edges G D K) (inc : Incident G i v) : v ∈ K := by
  obtain ⟨away,u,hu,hu'⟩ := hi
  rcases LocalTest.pair hu' inc with rfl|meet
  · exact hu
  exact h u hu v hv ⟨i,away,meet⟩

theorem cut (bound : border G D ⊆ Z) (h : Closed G D Z K) :
    border G (edges G D K) ⊆ Z := by
  rintro v ⟨⟨i,hi,inc⟩,j,hj,touch⟩
  by_contra hv
  have away : j ∉ D := fun a ↦ hv (bound ⟨⟨j,a,touch⟩,i,hi.1,inc⟩)
  exact hj ⟨away,v,propagate h hv hi inc,touch⟩

variable [Fintype C]

noncomputable abbrev tally (e : C → Fin 3 → ι) (p : C → V) (D : Set ι) (K : Set V) :=
  (side e univ Dᶜ).filter (fun c ↦ p c ∈ K)

theorem mem_tally {c : C} : c ∈ tally e p D K ↔ c ∈ side e univ Dᶜ ∧ p c ∈ K :=
  mem_filter

theorem voting (anc : Anchors G e p) {c : C} {S : Set ι}
    (inc : ∀ j, Incident G (e c j) (p c) → e c j ∈ S) : c ∈ side e univ S := by
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  rcases anc.2 c with h|h|h
  · exact .inl ⟨inc 0 h.1,inc 1 h.2⟩
  · exact .inr (.inl ⟨inc 0 h.1,inc 2 h.2⟩)
  exact .inr (.inr ⟨inc 1 h.1,inc 2 h.2⟩)

theorem inside (anc : Anchors G e p) (clean : Clean e univ D) :
    tally e p D K ⊆ side e univ (edges G D K) := by
  intro c hc
  obtain ⟨mem,hit⟩ := mem_filter.mp hc
  exact voting anc fun j inc ↦ ⟨((clean_compl clean) c (mem_univ _) j).mpr
    (mem_filter.mp mem).2,p c,hit,inc⟩

theorem outside (anc : Anchors G e p) (closed : Closed G D Z K) :
    tally e p D Zᶜ \ tally e p D K ⊆ side e univ (edges G D K)ᶜ := by
  intro c hc
  obtain ⟨live,off⟩ := mem_sdiff.mp hc
  obtain ⟨mem,safe⟩ := mem_tally.mp live
  exact voting anc fun _ inc h ↦ off (mem_filter.mpr ⟨mem,propagate closed safe h inc⟩)

variable [Fintype V]

theorem survives (anc : Anchors G e p) (Z : Set V) (D : Set ι) :
    Fintype.card C ≤ (side e univ D).card + Z.ncard + (tally e p D Zᶜ).card := by
  have sub : p '' (↑(tally e p D Z) : Set C) ⊆ Z := by
    rintro _ ⟨c,hc,rfl⟩
    exact (mem_filter.mp hc).2
  have le := Set.ncard_le_ncard sub
  rw [Set.ncard_image_of_injective _ anc.1,Set.ncard_coe_finset] at le
  have eq : (tally e p D Z).card + (tally e p D Zᶜ).card = (side e univ Dᶜ).card := by
    rw [show tally e p D Zᶜ = (side e univ Dᶜ).filter (fun c ↦ p c ∉ Z) by
      ext; simp]
    exact card_filter_add_card_filter_not (s := side e univ Dᶜ) (fun c ↦ p c ∈ Z)
  have part := partition e univ D
  rw [card_univ] at part
  omega

theorem big [Fintype ι] {a : C → Fin 3 → V} {cog : Bool}
    (net : Network G cog e a) (anc : Anchors G e p) (clean : Clean e univ D)
    (bound : border G D ⊆ Z) (large : 8 * (Z.ncard + (side e univ D).card + 1) ≤ Fintype.card C)
    (closed : Closed G D Z K) (many : Z.ncard < (tally e p D K).card) :
    Big e p D K := by
  have left := many.trans_le (card_le_card (inside anc clean))
  have small : width G (edges G D K) ≤ Z.ncard := Set.ncard_le_ncard (cut bound closed)
  have low := net.lower (edges G D K)
  have right := card_le_card (outside anc closed)
  have := survives anc Z D
  have : (tally e p D Zᶜ).card ≤ (tally e p D Zᶜ \ tally e p D K).card +
      (tally e p D K).card := card_le_card_sdiff_add_card
  change Fintype.card C < 2 * (tally e p D K).card
  omega

end GroupOptimization.DeltaModularIP.Shared.Mark.Mass

/-! # A connected majority of anchors

Minimize the size of a closed vertex set carrying more anchors than
the separator size. The cut inequality forces a majority. A failure
of propagation would split this set into two smaller closed sets,
each with at most as many anchors as the separator.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Mark

open Finset
open scoped Classical

namespace Mass

variable {ι C V : Type} [Fintype C] {G : Ends ι V} {e : C → Fin 3 → ι}
    {D : Set ι} {Z K : Set V} {p : C → V}

theorem reverse {u v : V} (h : Near G D u v) : Near G D v u := by
  obtain ⟨i,hi,a|b⟩ := h
  · exact ⟨i,hi,.inr a⟩
  exact ⟨i,hi,.inl b⟩

theorem connected (closed : Closed G D Z K) (big : 2 * Z.ncard < (tally e p D K).card)
    (minimal : ∀ S ⊂ K, Closed G D Z S → (tally e p D S).card ≤ Z.ncard) :
    Joined G Dᶜ K := by
  intro P step u hu pu v hv
  by_contra nv
  let A := {x ∈ K | P x}
  let B := {x ∈ K | ¬ P x}
  have ac : Closed G D Z A := by
    intro x hx y hy adj
    have mem := closed x hx.1 y hy adj
    exact ⟨mem,step x hx.1 y mem adj hx.2⟩
  have bc : Closed G D Z B := by
    intro x hx y hy adj
    have mem := closed x hx.1 y hy adj
    exact ⟨mem,fun h ↦ hx.2 (step y mem x hx.1 (reverse adj) h)⟩
  have la := minimal A ⟨fun _ h ↦ h.1,fun back ↦ nv (back hv).2⟩ ac
  have lb := minimal B ⟨fun _ h ↦ h.1,fun back ↦ (back hu).2 pu⟩ bc
  have sub : tally e p D K ⊆ tally e p D A ∪ tally e p D B := by
    intro c hc
    obtain ⟨a,b⟩ := mem_tally.mp hc
    by_cases h : P (p c)
    · exact mem_union.mpr (.inl (mem_tally.mpr ⟨a,b,h⟩))
    exact mem_union.mpr (.inr (mem_tally.mpr ⟨a,b,h⟩))
  have := (card_le_card sub).trans (card_union_le _ _)
  omega

end Mass

open Mass

/-- Delete a minority set of whole marks and a bounded set of
vertices containing its entire vertex boundary. -/
theorem largeSet :
    open Matrix Module Binary Function Block Wing in
    ∀ {ι C V : Type} [Fintype ι] [Fintype C] [Fintype V]
      (G : Ends ι V) (cog : Bool) (e : C → Fin 3 → ι) (a : C → Fin 3 → V)
      (p : C → V) (D : Set ι) (Z : Set V), Network G cog e a → Anchors G e p →
      Clean e univ D → border G D ⊆ Z →
      8 * (Z.ncard + (side e univ D).card + 1) ≤ Fintype.card C →
        ∃ K, Disjoint K Z ∧ Joined G Dᶜ K ∧ Big e p D K := by
  intro ι C V _ _ _ G cog e a p D Z net anc clean bound large
  let choices := univ.filter fun K : Set V ↦
    Disjoint K Z ∧ Closed G D Z K ∧ Z.ncard < (tally e p D K).card
  have ne : choices.Nonempty := by
    have := survives anc Z D
    exact ⟨Zᶜ,mem_filter.mpr ⟨mem_univ _,disjoint_compl_left,fun _ _ _ h _ ↦ h,by omega⟩⟩
  obtain ⟨K,hk,minimal⟩ := choices.exists_min_image Set.ncard ne
  obtain ⟨away,closed,many⟩ := (mem_filter.mp hk).2
  have heavy := Mass.big net anc clean bound large closed many
  refine ⟨K,away,connected (e := e) (p := p) closed ?_ ?_,heavy⟩
  · change Fintype.card C < 2 * (tally e p D K).card at heavy
    omega
  intro S sub cl
  by_contra! lt
  exact (Set.ncard_lt_ncard sub).not_ge (minimal S (mem_filter.mpr
    ⟨mem_univ _,away.mono_left sub.1,cl,lt⟩))

end GroupOptimization.DeltaModularIP.Shared.Mark

/-! # Connected sets over a restricted edge set -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Mark

open Finset Matrix Module Binary Function Block Wing
open scoped Classical

variable {ι V : Type} {G : Ends ι V} {E F : Set ι} {x y : V} {A B : Set V}

theorem Near.mono (edge : Near G E x y) (sub : E ⊆ F) : Near G F x y := by
  obtain ⟨i,h,m⟩ := edge
  exact ⟨i,sub h,m⟩

theorem Near.symm (edge : Near G E x y) : Near G E y x := by
  obtain ⟨i,h,m⟩ := edge
  exact ⟨i,h,m.symm⟩

theorem Joined.mono (h : Joined G E A) (sub : E ⊆ F) : Joined G F A := by
  intro P step
  exact h P fun u hu v hv uv ↦ step u hu v hv (uv.mono sub)

theorem Joined.empty (G : Ends ι V) (E : Set ι) : Joined G E ∅ := by
  rintro _ _ _ ⟨⟩

theorem Joined.bridge (ha : Joined G E A) (hb : Joined G E B)
    (ax : x ∈ A) (by' : y ∈ B) (xy : x = y ∨ Near G E x y) : Joined G E (A ∪ B) := by
  intro P step
  have spread {T : Set V} (ht : Joined G E T) (sub : T ⊆ A ∪ B) :=
    ht P fun u hu v hv ↦ step u (sub hu) v (sub hv)
  have ab : P x ↔ P y := by
    rcases xy with rfl|h
    · exact Iff.rfl
    exact ⟨step _ (.inl ax) _ (.inr by') h,step _ (.inr by') _ (.inl ax) h.symm⟩
  have left := spread ha Set.subset_union_left
  have right := spread hb Set.subset_union_right
  intro u hu pu v hv
  have base : P x := hu.elim (fun h ↦ left _ h pu _ ax)
    fun h ↦ ab.mpr (right _ h pu _ by')
  exact hv.elim (left _ ax base v) (right _ by' (ab.mp base) v)

theorem Joined.union (ha : Joined G E A) (hb : Joined G E B) (meet : (A ∩ B).Nonempty) :
    Joined G E (A ∪ B) := by
  obtain ⟨_,a,b⟩ := meet
  exact ha.bridge hb a b (.inl rfl)

theorem Line.mono {m : ℕ} {l : Fin m → V} (h : Line G E l) (sub : E ⊆ F) : Line G F l :=
  ⟨h.1,fun i j eq ↦ (h.2 i j eq).mono sub⟩

end GroupOptimization.DeltaModularIP.Shared.Mark

end

/-! # Votes and width of a sample of pieces -/

namespace GroupOptimization.DeltaModularIP.Shared.Mark.ExitSelection

open Finset
open scoped Classical

variable {ι C V : Type} {G : Ends ι V} {e : C → Fin 3 → ι} {s d : ℕ}
    {Y : Set ι} {L : C → Set ι} {F A : Finset C}

theorem sample_insert (Y : Set ι) (L : C → Set ι) (A : Finset C) (c : C) :
    sample Y L (insert c A) = sample Y L A ∪ L c := by
  ext i
  simp [sample,or_comm,or_left_comm]

theorem subset_sample (Y : Set ι) (L : C → Set ι) (A : Finset C) : Y ⊆ sample Y L A :=
  Set.subset_union_left

variable [Fintype C]

theorem sample_votes (pool : Pool G e s d Y F L) (sub : A ⊆ F) :
    Clean e univ (sample Y L A) ∧ side e univ (sample Y L A) = side e univ Y ∪ A := by
  induction A using Finset.induction_on with
  | empty => simp [sample,pool.clean]
  | @insert c A hc ih =>
    have mem := pool.pieces c (sub (mem_insert_self ..))
    obtain ⟨clean,votes⟩ := ih ((subset_insert _ _).trans sub)
    rw [sample_insert]
    obtain ⟨ok,eq⟩ := Thinning.clean_union clean mem.1
    refine ⟨ok,?_⟩
    rw [eq,votes,mem.2.1]
    ext; simp

theorem sample_card (pool : Pool G e s d Y F L) (sub : A ⊆ F) :
    (side e univ (sample Y L A)).card ≤ allowance s + A.card := by
  rw [(sample_votes pool sub).2]
  exact (card_union_le _ _).trans (Nat.add_le_add_right pool.small _)

theorem sample_lower (pool : Pool G e s d Y F L) (large : 2 * (allowance s + s) ≤ Fintype.card C)
    (sub : A ⊆ F) (size : A.card ≤ s) :
    width G Y + d * A.card ≤ width G (sample Y L A) := by
  obtain ⟨clean,eq⟩ := sample_votes pool sub
  have small : minority e (sample Y L A) := by
    unfold minority
    have := sample_card pool sub
    omega
  apply pool.protect _ (subset_sample _ _ _) clean small _ size
  rw [eq]
  exact card_le_card (subset_inter sub subset_union_right)

end GroupOptimization.DeltaModularIP.Shared.Mark.ExitSelection

/-! # Discarding pieces which consume a vertex of the old boundary

A vertex lost from the boundary forces every incident edge outside Y
into the piece. Edge-disjoint pieces thus cannot lose the same vertex.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Mark.ExitSelection

open Finset GraphReduction
open scoped Classical

variable {ι C V : Type} {G : Ends ι V} {Y X Z : Set ι} {v : V}

theorem consumed (old : v ∈ border G Y) (lost : v ∉ border G (Y ∪ X))
    {i : ι} (out : i ∉ Y) (inc : Incident G i v) : i ∈ X := by
  by_contra miss
  apply lost
  refine ⟨?_,i,fun h ↦ miss (h.resolve_left out),inc⟩
  rw [touches_union]
  exact .inl old.1

theorem contact (G : Ends ι V) (Y X : Set ι) : exits G Y X ⊆ touches G X := by
  rintro v ⟨⟨touch,i,out,inc⟩,new⟩
  rw [touches_union] at touch
  exact touch.resolve_left fun h ↦ new ⟨h,i,fun y ↦ out (.inl y),inc⟩

theorem shared (away : Disjoint Y Z) (dis : Disjoint X Z)
    (hx : v ∈ touches G X) (hz : v ∈ touches G Z) (off : v ∉ border G Y) :
    v ∈ exits G Y X := by
  obtain ⟨i,hi,inc⟩ := hz
  refine ⟨⟨?_,i,?_,inc⟩,off⟩
  · rw [touches_union]
    exact .inr hx
  rintro (hy|hx)
  · exact Set.disjoint_left.mp away hy hi
  exact Set.disjoint_left.mp dis hx hi

variable [Fintype C] [Fintype V] {e : C → Fin 3 → ι} {s d : ℕ}
    {L : C → Set ι} {F : Finset C}

theorem discard (pool : Pool G e s d Y F L) :
    ∃ T ⊆ F, s * (width G Y + 1) ≤ T.card ∧ ∀ c ∈ T, (exits G Y (L c)).ncard = d := by
  let bad := F.filter fun c ↦ ¬ border G Y ⊆ border G (Y ∪ L c)
  have sub : bad ⊆ F := filter_subset _ _
  have loss (c : ↥bad) : ∃ v : border G Y, v.val ∉ border G (Y ∪ L c.val) := by
    obtain ⟨v,hv,miss⟩ := Set.not_subset.mp (mem_filter.mp c.property).2
    exact ⟨⟨v,hv⟩,miss⟩
  choose f hf using loss
  have inj : Function.Injective f := by
    intro c b eq
    by_contra ne
    obtain ⟨i,out,inc⟩ := (f c).property.2
    have hc := consumed (f c).property (hf c) out inc
    have hb := consumed (f b).property (hf b) out (eq ▸ inc)
    have dis := pool.separate _ (sub c.property) _ (sub b.property) (fun h ↦ ne (Subtype.ext h))
    exact Set.disjoint_left.mp dis hc hb
  have bound : bad.card ≤ width G Y := by
    rw [width,← Nat.card_coe_set_eq,Nat.card_eq_fintype_card]
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f inj
  refine ⟨F \ bad,sdiff_subset,?_,?_⟩
  · have := card_sdiff_add_card_eq_card sub
    have := pool.many
    omega
  intro c hc
  obtain ⟨mem,good⟩ := mem_sdiff.mp hc
  have keep : border G Y ⊆ border G (Y ∪ L c) :=
    by_contra fun lost ↦ good (mem_filter.mpr ⟨mem,lost⟩)
  have eq := Set.ncard_union_add_ncard_inter (border G Y) (exits G Y (L c))
  have union : border G Y ∪ exits G Y (L c) = border G (Y ∪ L c) :=
    Set.union_sdiff_cancel keep
  have inter : border G Y ∩ exits G Y (L c) = ∅ := by ext; simp [exits]
  rw [union,inter,Set.ncard_empty] at eq
  have := (pool.pieces c mem).2.2.2
  unfold width at this
  omega

end GroupOptimization.DeltaModularIP.Shared.Mark.ExitSelection

/-! # Distinct exits survive in every small sample

Adding a piece can add only its exits to the boundary. The protected
lower bound forces equality at each step, so no old boundary vertex
disappears and none of the new exits is shared.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Mark

open Finset GraphReduction
open scoped Classical

namespace ExitSelection

variable {ι C V : Type} {G : Ends ι V} {e : C → Fin 3 → ι} {s d : ℕ}
    {Y : Set ι} {L : C → Set ι} {F A : Finset C} {c : C}

theorem border_insert (G : Ends ι V) (Y : Set ι) (L : C → Set ι) (A : Finset C) (c : C) :
    border G (sample Y L (insert c A)) ⊆ border G (sample Y L A) ∪ exits G Y (L c) := by
  rw [sample_insert]
  rintro v ⟨hit,i,out,inc⟩
  have back : v ∈ touches G (sample Y L A)ᶜ := ⟨i,fun h ↦ out (.inl h),inc⟩
  by_cases old : v ∈ touches G (sample Y L A)
  · exact .inl ⟨old,back⟩
  rw [touches_union] at hit
  refine .inr ⟨⟨?_,i,?_,inc⟩,?_⟩
  · rw [touches_union]
    exact .inr (hit.resolve_left old)
  · exact fun h ↦ out (Set.union_subset_union (subset_sample Y L A) Set.Subset.rfl h)
  rintro ⟨⟨j,hj,touch⟩,_⟩
  exact old ⟨j,subset_sample Y L A hj,touch⟩

variable [Fintype V]

theorem sample_upper (count : ∀ c ∈ A, (exits G Y (L c)).ncard = d) :
    width G (sample Y L A) ≤ width G Y + d * A.card := by
  induction A using Finset.induction_on with
  | empty => simp [sample]
  | @insert c A hc ih =>
    have step := (Set.ncard_le_ncard (border_insert G Y L A c)).trans (Set.ncard_union_le _ _)
    rw [count c (mem_insert_self ..)] at step
    have prev := ih fun b hb ↦ count b (mem_insert_of_mem hb)
    rw [card_insert_of_notMem hc,Nat.mul_succ]
    unfold width at prev ⊢
    omega

variable [Fintype C]

theorem sample_step (pool : Pool G e s d Y F L) (large : 2 * (allowance s + s) ≤ Fintype.card C)
    (sub : insert c A ⊆ F) (size : (insert c A).card ≤ s) (fresh : c ∉ A)
    (count : ∀ b ∈ insert c A, (exits G Y (L b)).ncard = d) :
    border G (sample Y L (insert c A)) = border G (sample Y L A) ∪ exits G Y (L c) ∧
      Disjoint (border G (sample Y L A)) (exits G Y (L c)) := by
  have lo := sample_lower pool large sub size
  rw [card_insert_of_notMem fresh,Nat.mul_succ] at lo
  have hi := sample_upper (A := A) fun b hb ↦ count b (mem_insert_of_mem hb)
  have bound := border_insert G Y L A c
  have union := Set.ncard_le_ncard bound
  have eq := Set.ncard_union_add_ncard_inter (border G (sample Y L A)) (exits G Y (L c))
  rw [count c (mem_insert_self ..)] at eq
  unfold width at lo hi
  exact ⟨Set.eq_of_subset_of_ncard_le bound (by omega),
    Set.disjoint_iff_inter_eq_empty.mpr ((Set.ncard_eq_zero).mp (by omega))⟩

end ExitSelection

open ExitSelection

theorem selectExits :
    open Matrix Module Binary Function Block Wing in
    ∀ {ι C V : Type} [Fintype ι] [Fintype C] [Fintype V] (G : Ends ι V)
      (e : C → Fin 3 → ι) (s d : ℕ) (Y : Set ι) (F : Finset C) (L : C → Set ι),
      3 ≤ s → 2 * (allowance s + s) ≤ Fintype.card C → Pool G e s d Y F L →
        ∃ T ⊆ F, Exits G s d Y T L := by
  intro ι C V _ _ _ G e s d Y F L hs large pool
  obtain ⟨T,sub,many,count⟩ := discard pool
  refine ⟨T,sub,many,count,fun c _ ↦ contact G Y (L c),?_,?_⟩
  · intro c hc b hb ne v hit
    by_contra off
    have sep := pool.separate c (sub hc) b (sub hb) ne
    have xc := shared (pool.pieces b (sub hb)).2.2.1 sep hit.1 hit.2 off
    have xb := shared (pool.pieces c (sub hc)).2.2.1 sep.symm hit.2 hit.1 off
    have ct : insert c ({b} : Finset C) ⊆ T := insert_subset hc (singleton_subset_iff.mpr hb)
    have size : (insert c ({b} : Finset C)).card ≤ s := by simp [ne]; omega
    have dis := (sample_step pool large (ct.trans sub) size (by simp [ne])
      (fun _ h ↦ count _ (ct h))).2
    exact Set.disjoint_left.mp dis (by simpa [sample] using xb.1) xc
  intro A ha size c hc
  have removed : insert c (A.erase c) = A := insert_erase hc
  have ct : insert c (A.erase c) ⊆ T := by rw [removed]; exact ha
  have eq := (sample_step pool large (ct.trans sub) (by rw [removed]; exact size)
    (notMem_erase _ _) (fun _ h ↦ count _ (ct h))).1
  rw [removed] at eq
  rw [eq]
  exact Set.subset_union_right

end GroupOptimization.DeltaModularIP.Shared.Mark

/-! # Moving a split marked triple to its majority shore

Two triangle edges already touch the entire triangle. Completing a star
may add a leaf, but then removes its center from the opposite shore.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Mark.RoundingEdges

open GraphReduction Selection
open scoped Classical

variable {ι V : Type} {G : Ends ι V} {S T : Set ι}
    {r : Fin 3 → ι} {a : Fin 3 → V} {cog : Bool}

theorem touches_mono (G : Ends ι V) (h : S ⊆ T) : touches G S ⊆ touches G T := by
  rintro v ⟨i,hi,inc⟩
  exact ⟨i,h hi,inc⟩

theorem endpoints {i : ι} {u v : V} (meet : Meets G i u v) (hi : i ∈ S) :
    u ∈ touches G S ∧ v ∈ touches G S := by
  rcases meet with ⟨p,q⟩ | ⟨p,q⟩
  · exact ⟨⟨i,hi,.inl p⟩,⟨i,hi,.inr q⟩⟩
  exact ⟨⟨i,hi,.inr q⟩,⟨i,hi,.inl p⟩⟩

theorem cycle (h : IsCycle G r a) (vote : votes r S) :
    touches G (S ∪ Set.range r) ⊆ touches G S := by
  obtain ⟨_,p,q,t⟩ := h
  have all : a 0 ∈ touches G S ∧ a 1 ∈ touches G S ∧ a 2 ∈ touches G S := by
    rcases vote with ⟨i,j⟩ | ⟨i,k⟩ | ⟨j,k⟩
    · exact ⟨(endpoints p i).1,(endpoints p i).2,(endpoints q j).2⟩
    · exact ⟨(endpoints p i).1,endpoints t k⟩
    exact ⟨(endpoints q j).1,endpoints t k⟩
  rw [touches_union]
  refine Set.union_subset Set.Subset.rfl ?_
  rintro v ⟨_,⟨i,rfl⟩,inc⟩
  fin_cases i
  · exact (incident_pair p inc).elim (fun eq ↦ eq.symm ▸ all.1) (fun eq ↦ eq.symm ▸ all.2.1)
  · exact (incident_pair q inc).elim (fun eq ↦ eq.symm ▸ all.1) (fun eq ↦ eq.symm ▸ all.2.2)
  exact (incident_pair t inc).elim (fun eq ↦ eq.symm ▸ all.2.1) (fun eq ↦ eq.symm ▸ all.2.2)

theorem missing (vote : votes r S) {j : Fin 3} (out : r j ∉ S) :
    ∀ i, r i ∉ S → i = j := by
  intro i hi
  unfold votes at vote
  fin_cases i <;> fin_cases j <;> grind

variable [Fintype V]

theorem star {u : V} (h : IsStar G r u a) (vote : votes r S)
    {j : Fin 3} (out : r j ∉ S) :
    width G (S ∪ Set.range r) ≤ width G S := by
  obtain ⟨_,_,meet,only⟩ := h
  have center : u ∈ touches G S := by
    rcases vote with ⟨hi,_⟩ | ⟨hi,_⟩ | ⟨hi,_⟩
    · exact (endpoints (meet 0) hi).1
    · exact (endpoints (meet 0) hi).1
    exact (endpoints (meet 1) hi).1
  have sub : touches G (S ∪ Set.range r) ⊆ insert (a j) (touches G S) := by
    rintro v ⟨i,hi|⟨k,rfl⟩,inc⟩
    · exact .inr ⟨i,hi,inc⟩
    by_cases mem : r k ∈ S
    · exact .inr ⟨r k,mem,inc⟩
    rw [missing vote out k mem] at inc
    rcases incident_pair (meet j) inc with rfl | eq
    · exact .inr center
    exact .inl eq
  have strict : touches G (S ∪ Set.range r)ᶜ ⊂ touches G Sᶜ := by
    refine ⟨touches_mono G (Set.compl_subset_compl.mpr Set.subset_union_left),fun back ↦ ?_⟩
    obtain ⟨i,hi,inc⟩ := back ((endpoints (meet j) (show r j ∈ Sᶜ from out)).1)
    exact hi (.inr (only i inc))
  have := (Set.ncard_le_ncard sub).trans (Set.ncard_insert_le _ _)
  have := Set.ncard_lt_ncard strict
  have := width_count G S
  have := width_count G (S ∪ Set.range r)
  omega

theorem add (h : Form G cog r a) (vote : votes r S) :
    width G (S ∪ Set.range r) ≤ width G S := by
  by_cases all : Set.range r ⊆ S
  · rw [Set.union_eq_self_of_subset_right all]
  obtain ⟨_,⟨j,rfl⟩,out⟩ := Set.not_subset.mp all
  unfold Form at h
  split at h
  · obtain ⟨u,hu⟩ := h
    exact star hu vote out
  have back : (S ∪ Set.range r)ᶜ ⊆ Sᶜ := Set.compl_subset_compl.mpr Set.subset_union_left
  exact Set.ncard_le_ncard (Set.inter_subset_inter (cycle h vote) (touches_mono G back))

omit [Fintype V] in
theorem compl (G : Ends ι V) (S : Set ι) : width G Sᶜ = width G S := by
  rw [width,width,border,border,compl_compl,Set.inter_comm]

theorem step (h : Form G cog r a) (marked : ∀ j, r j ∈ T ↔ votes r S)
    (rest : ∀ i ∉ Set.range r, i ∈ T ↔ i ∈ S) : width G T ≤ width G S := by
  by_cases vote : votes r S
  · have eq : T = S ∪ Set.range r := by
      ext i
      by_cases hi : i ∈ Set.range r
      · obtain ⟨j,rfl⟩ := hi
        exact iff_of_true ((marked j).mpr vote) (.inr (Set.mem_range_self j))
      simp [hi,rest i hi]
    rw [eq]
    exact add h vote
  have eq : Tᶜ = Sᶜ ∪ Set.range r := by
    ext i
    by_cases hi : i ∈ Set.range r
    · obtain ⟨j,rfl⟩ := hi
      exact iff_of_true (fun ht ↦ vote ((marked j).mp ht)) (.inr (Set.mem_range_self j))
    simp [hi,rest i hi]
  rw [← compl G T,← compl G S,eq]
  exact add h ((Thinning.votes_compl r S).mpr vote)

end GroupOptimization.DeltaModularIP.Shared.Mark.RoundingEdges

/-! # Rounding the marked edge sets of a network

Process the disjoint triples in any order. Each step preserves all other
edge memberships, and hence the vote of each unprocessed triple.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Mark

open Finset
open scoped Classical

namespace RoundingEdges

variable {ι C V : Type} [Fintype C] {G : Ends ι V} {cog : Bool}
    {e : C → Fin 3 → ι} {a : C → Fin 3 → V} {S : Set ι} {M : Finset C}

theorem marked (sep : Separated e univ) (S : Set ι) {c : C} (hc : c ∈ M) (j : Fin 3) :
    e c j ∈ rounded e M S ↔ votes (e c) S := by
  refine ⟨?_,fun vote ↦ .inl ⟨c,hc,Set.mem_range_self _,vote⟩⟩
  rintro (⟨d,_,⟨i,eq⟩,vote⟩ | ⟨off,_⟩)
  · have same : d = c := by_contra fun ne ↦ sep _ (mem_univ _) _ (mem_univ _) ne i j eq
    exact same ▸ vote
  exact (off c hc (Set.mem_range_self _)).elim

theorem unprocessed (sep : Separated e univ) (S : Set ι) {c : C} (hc : c ∉ M) (j : Fin 3) :
    e c j ∈ rounded e M S ↔ e c j ∈ S := by
  have off (d) (hd : d ∈ M) : e c j ∉ Set.range (e d) := by
    rintro ⟨i,eq⟩
    exact sep d (mem_univ _) c (mem_univ _) (fun same ↦ hc (same ▸ hd)) i j eq
  refine ⟨?_,fun h ↦ .inr ⟨off,h⟩⟩
  rintro (⟨d,hd,mem,_⟩ | ⟨_,h⟩)
  · exact (off d hd mem).elim
  exact h

omit [Fintype C] in
theorem unchanged {c : C} (i : ι) (hi : i ∉ Set.range (e c)) :
    i ∈ rounded e (insert c M) S ↔ i ∈ rounded e M S := by
  simp [rounded,-Set.mem_range,hi]

theorem width_le [Fintype V] (sep : Separated e univ) (form : ∀ c, Form G cog (e c) (a c))
    (M : Finset C) (S : Set ι) : width G (rounded e M S) ≤ width G S := by
  induction M using Finset.induction_on with
  | empty => simp [rounded]
  | @insert c M hc ih =>
    apply le_trans _ ih
    refine step (form c) ?_ (unchanged (c := c))
    intro j
    rw [marked sep S (mem_insert_self c M)]
    simp only [votes,unprocessed sep S hc]

theorem preserve {R : Set ι} (sub : R ⊆ S) (clean : Clean e univ R) :
    R ⊆ rounded e univ S := by
  intro i hi
  by_cases hit : ∃ c, i ∈ Set.range (e c)
  · obtain ⟨c,j,rfl⟩ := hit
    have vote := (clean c (mem_univ _) j).mp hi
    have mem : c ∈ Selection.marks e R := mem_filter.mpr ⟨mem_univ _,vote⟩
    exact .inl ⟨c,mem_univ _,Set.mem_range_self _,(mem_filter.mp (Selection.mono e sub mem)).2⟩
  exact .inr ⟨fun c _ mem ↦ hit ⟨c,mem⟩,sub hi⟩

end RoundingEdges

theorem roundBoundary :
    open Matrix Module Binary Function Block Wing in
    ∀ {ι C V : Type} [Fintype ι] [Fintype C] [Fintype V]
      (G : Ends ι V) (cog : Bool) (e : C → Fin 3 → ι) (a : C → Fin 3 → V)
      (S : Set ι), Network G cog e a →
        let T := rounded e univ S
        Clean e univ T ∧ side e univ T = side e univ S ∧ width G T ≤ width G S ∧
          ∀ R ⊆ S, Clean e univ R → R ⊆ T := by
  intro ι C V _ _ _ G cog e a S net T
  have marked (c : C) (j : Fin 3) : e c j ∈ T ↔ votes (e c) S :=
    RoundingEdges.marked net.separate S (mem_univ _) j
  have same (c) := Thinning.votes_iff (marked c)
  exact ⟨fun c _ j ↦ (marked c j).trans (same c).symm,
    Thinning.side_eq (fun c _ ↦ same c),RoundingEdges.width_le net.separate net.form _ _,
    fun _ sub clean ↦ RoundingEdges.preserve sub clean⟩

end GroupOptimization.DeltaModularIP.Shared.Mark

/-! # Connected intervals along a simple path -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Mark

open Finset Matrix Module Binary Function Block Wing
open scoped Classical

variable {ι V : Type} {G : Ends ι V} {E : Set ι} {d m : ℕ}
    {l : Fin m → V} {W R : Set V} {A : Fin 3 → Fin 3 → Set V}
    {g : Fin 3 → Fin 3 → ℕ} {Z : Fin 3 → Set ℕ}
    {I J : Set ℕ} {X Y U T : Set V}

theorem LinkSets.symm (h : LinkSets G E X Y) : LinkSets G E Y X := by
  obtain ⟨x,hx,y,hy,edge⟩ := h
  exact ⟨y,hy,x,hx,edge.symm⟩

theorem LinkSets.mono (h : LinkSets G E X Y) (x : X ⊆ U) (y : Y ⊆ T) :
    LinkSets G E U T := by
  obtain ⟨u,hu,v,hv,edge⟩ := h
  exact ⟨u,x hu,v,y hv,edge⟩

theorem Joined.link (hx : Joined G E X) (hy : Joined G E Y) (h : LinkSets G E X Y) :
    Joined G E (X ∪ Y) := by
  obtain ⟨u,hu,v,hv,edge⟩ := h
  exact hx.bridge hy hu hv (.inr edge)

theorem track_range (l : Fin m → V) (I : Set ℕ) : track l I ⊆ Set.range l := by
  rintro v ⟨i,_,hi⟩
  exact ⟨i,hi⟩

theorem track_mono (l : Fin m → V) (sub : I ⊆ J) : track l I ⊆ track l J := by
  rintro v ⟨i,h,hi⟩
  exact ⟨i,sub h,hi⟩

theorem Line.disjoint (line : Line G E l) (dis : Disjoint I J) :
    Disjoint (track l I) (track l J) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨i,hi,rfl⟩ ⟨j,hj,eq⟩
  exact Set.disjoint_left.mp dis hi ((line.1 eq) ▸ hj)

theorem Line.joined (line : Line G E l) (it : Interval m I) :
    Joined G E (track l I) := by
  intro P step
  have walk (i j : Fin m) (hi : i.val ∈ I) (hj : j.val ∈ I) (le : i.val ≤ j.val) :
      P (l i) ↔ P (l j) := by
    have reach (k : ℕ) (h : i.val ≤ k) : ∀ hk : k ≤ j.val,
        P (l i) ↔ P (l ⟨k,lt_of_le_of_lt hk j.isLt⟩) := by
      induction k, h using Nat.le_induction with
      | base => exact fun _ ↦ Iff.rfl
      | succ k h ih =>
        intro hk
        let a : Fin m := ⟨k,by omega⟩
        let b : Fin m := ⟨k+1,by omega⟩
        have x : l a ∈ track l I := ⟨a,it.2 _ hi _ hj _ h (by change k ≤ j.val; omega),rfl⟩
        have y : l b ∈ track l I := ⟨b,it.2 _ hi _ hj _ (by change i.val ≤ k+1; omega) hk,rfl⟩
        have edge := line.2 a b rfl
        exact (ih (by omega)).trans ⟨step _ x _ y edge,step _ y _ x edge.symm⟩
    exact reach _ le le_rfl
  rintro _ ⟨i,hi,rfl⟩ h _ ⟨j,hj,rfl⟩
  rcases le_total i.val j.val with ij|ji
  · exact (walk i j hi hj ij).mp h
  exact (walk j i hj hi ji).mpr h

theorem Stage.link (st : Stage G E d m l W R A g Z) {i j : Fin 3} (hj : j.val < d)
    (hit : g i j ∈ I) : LinkSets G E (A i j) (track l I) := by
  obtain ⟨u,hu,h⟩ := st.endEdge i j hj
  exact ⟨u,hu,_,⟨⟨_,st.pos.onLine i j hj⟩,hit,rfl⟩,h⟩

theorem Stage.disjoint (st : Stage G E d m l W R A g Z) {i j k h : Fin 3}
    (ne : (i,j) ≠ (k,h)) (one : j.val < d ∨ h.val < d) :
    Disjoint (A i j) (A k h) := by
  refine Set.disjoint_left.mpr fun v a b ↦ ?_
  have hit := st.sep _ _ _ _ ne (show v ∈ A i j ∩ A k h from ⟨a,b⟩)
  exact one.elim (fun x ↦ Set.disjoint_left.mp (st.clear i j x) a hit)
    fun x ↦ Set.disjoint_left.mp (st.clear k h x) b hit

theorem Stage.diff (st : Stage G E d m l W R A g Z) {i j k h : Fin 3} (ne : j ≠ h) :
    Disjoint (A i j) (A k h) := by
  have := st.pos.degree
  exact st.disjoint (by simp [ne]) (by omega)

theorem Stage.offTrack (st : Stage G E d m l W R A g Z) (i j : Fin 3) (I : Set ℕ) :
    Disjoint (A i j) (track l I) := (st.free i j).mono_right (track_range ..)

end GroupOptimization.DeltaModularIP.Shared.Mark

end

/-! # Joining a single slot of a group, on or off the path -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Mark.Layout

open Finset Matrix Module Binary Function Block Wing
open scoped Classical

variable {ι V : Type} {G : Ends ι V} {E : Set ι} {d m : ℕ}
    {l : Fin m → V} {W R : Set V} {A : Fin 3 → Fin 3 → Set V}
    {g : Fin 3 → Fin 3 → ℕ} {Z : Fin 3 → Set ℕ}

def bundle (l : Fin m → V) (d : ℕ) (A : Fin 3 → Fin 3 → Set V) (j : Fin 3) (I : Set ℕ) :=
  (A 0 j ∪ A 1 j ∪ A 2 j) ∪ (if j.val < d then track l I else ∅)

variable {j k : Fin 3} {I J : Set ℕ}

theorem part (l : Fin m → V) (d : ℕ) (A : Fin 3 → Fin 3 → Set V) (i j : Fin 3)
    (I : Set ℕ) : A i j ⊆ bundle l d A j I := by
  intro v hv
  left
  fin_cases i
  · exact .inl (.inl hv)
  · exact .inl (.inr hv)
  exact .inr hv

theorem covers {v : V} (hit : v ∈ bundle l d A j I) :
    (∃ i, v ∈ A i j) ∨ v ∈ track l I := by
  rcases hit with ((h|h)|h)|h
  · exact .inl ⟨0,h⟩
  · exact .inl ⟨1,h⟩
  · exact .inl ⟨2,h⟩
  split at h
  · exact .inr h
  exact False.elim h

theorem space (st : Stage G E d m l W R A g Z) (j k : Fin 3) : bundle l d A j (Z k) ⊆ R := by
  intro v hv
  rcases covers hv with ⟨i,hi⟩|h
  · exact st.arms i j hi
  exact st.room k h

theorem bundle_sep (st : Stage G E d m l W R A g Z) (ne : j ≠ k) (sep : Disjoint I J) :
    Disjoint (bundle l d A j I) (bundle l d A k J) := by
  refine Set.disjoint_left.mpr fun v x y ↦ ?_
  rcases covers x with ⟨i,hi⟩|h <;> rcases covers y with ⟨i',hi'⟩|h'
  · exact Set.disjoint_left.mp (st.diff ne) hi hi'
  · exact Set.disjoint_left.mp (st.offTrack ..) hi h'
  · exact Set.disjoint_left.mp (st.offTrack ..) hi' h
  exact Set.disjoint_left.mp (st.line.disjoint sep) h h'

theorem bundle_connected (st : Stage G E d m l W R A g Z) (it : Interval m I)
    (inside : j.val < d → ∀ i, g i j ∈ I) : Joined G E (bundle l d A j I) := by
  have x := st.joined 0 j
  have y := st.joined 1 j
  have z := st.joined 2 j
  unfold bundle
  split
  next hj =>
    have edge (i) := st.link (i := i) hj (inside hj i)
    have rest := st.line.joined it
    rw [Set.union_assoc,Set.union_assoc]
    exact x.link (y.link (z.link rest (edge 2)) ((edge 1).mono Set.Subset.rfl
      Set.subset_union_right)) ((edge 0).mono Set.Subset.rfl
        (Set.subset_union_right.trans Set.subset_union_right))
  next hj =>
    rw [Set.union_empty]
    obtain ⟨u,hu⟩ := (st.common 0 j (le_of_not_gt hj)).1
    have mem (i) := (st.common i j (le_of_not_gt hj)).2 hu
    exact (x.union y ⟨_,mem 0,mem 1⟩).union z ⟨u,.inl (mem 0),mem 2⟩

end GroupOptimization.DeltaModularIP.Shared.Mark.Layout

end

/-! # The two sides of a cut in a run of pairs -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Mark.Layout

open Finset Matrix Module Binary Function Block Wing
open scoped Classical

variable {ι V : Type} {G : Ends ι V} {E : Set ι} {d m : ℕ}
    {l : Fin m → V} {W R : Set V} {A : Fin 3 → Fin 3 → Set V}
    {g : Fin 3 → Fin 3 → ℕ} {Z : Fin 3 → Set ℕ}
    {i j k c : Fin 3} {I J : Set ℕ}

def slice (l : Fin m → V) (A : Fin 3 → Fin 3 → Set V) (i j k : Fin 3) (I : Set ℕ) :=
  A 1 j ∪ (A i k ∪ track l I)

theorem slice_connected (st : Stage G E d m l W R A g Z) (it : Interval m I)
    (hj : j.val < d) (hk : k.val < d) (x : g 1 j ∈ I) (y : g i k ∈ I) :
    Joined G E (slice l A i j k I) :=
  (st.joined 1 j).link ((st.joined i k).link (st.line.joined it) (st.link hk y))
    ((st.link hj x).mono Set.Subset.rfl Set.subset_union_right)

theorem slice_space (st : Stage G E d m l W R A g Z) (i j k : Fin 3) (sub : I ⊆ Z 0) :
    slice l A i j k I ⊆ R :=
  Set.union_subset (st.arms ..) (Set.union_subset (st.arms ..)
    ((track_mono l sub).trans (st.room 0)))

theorem slice_sep (st : Stage G E d m l W R A g Z) (ne : j ≠ k) (hj : j.val < d) (hk : k.val < d)
    (sep : Disjoint I J) : Disjoint (slice l A 0 j k I) (slice l A 2 k j J) := by
  simp only [slice,Set.disjoint_union_left,Set.disjoint_union_right]
  exact ⟨⟨st.diff ne,st.disjoint (by simp) (.inl hk),(st.offTrack ..).symm⟩,
    ⟨st.disjoint (by simp) (.inl hj),st.diff ne.symm,(st.offTrack ..).symm⟩,
    st.offTrack ..,st.offTrack ..,st.line.disjoint sep⟩

theorem slice_bundle (st : Stage G E d m l W R A g Z) (i : Fin 3) (jc : j ≠ c) (kc : k ≠ c)
    (sep : Disjoint I J) : Disjoint (slice l A i j k I) (bundle l d A c J) := by
  refine Set.disjoint_left.mpr fun v hit hv ↦ ?_
  rcases covers hv with ⟨a,ha⟩|h <;> rcases hit with x|y|z
  · exact Set.disjoint_left.mp (st.diff jc) x ha
  · exact Set.disjoint_left.mp (st.diff kc) y ha
  · exact Set.disjoint_left.mp (st.offTrack ..) ha z
  · exact Set.disjoint_left.mp (st.offTrack ..) x h
  · exact Set.disjoint_left.mp (st.offTrack ..) y h
  exact Set.disjoint_left.mp (st.line.disjoint sep) z h

theorem grow (st : Stage G E d m l W R A g Z) {B : Set V} (hi : i ≠ 1) {b : Fin 3} (kc : b ≠ c)
    (left : Disjoint (slice l A 0 j k I) B)
    (right : Disjoint (slice l A 2 k j J) B)
    (inc : A i c ⊆ B) (sub : B ⊆ R) (joined : Joined G E B) :
    ∃ T, B ⊆ T ∧ T ⊆ R ∧ Joined G E T ∧ Disjoint (slice l A 0 j k I) T ∧
      Disjoint (slice l A 2 k j J) T ∧ LinkSets G E (A i b) T := by
  rcases st.helper i hi with tri|⟨U,ur,uj,ul,ua,uc⟩
  · exact ⟨B,Set.Subset.rfl,sub,joined,left,right,(tri b c kc).mono Set.Subset.rfl inc⟩
  refine ⟨B ∪ U,Set.subset_union_left,Set.union_subset sub ur,joined.link uj
    ((uc c).mono inc Set.Subset.rfl),?_,?_,(uc b).mono Set.Subset.rfl Set.subset_union_right⟩
  · refine Set.disjoint_union_right.mpr ⟨left,?_⟩
    exact Set.disjoint_union_left.mpr ⟨(ua ..).symm,Set.disjoint_union_left.mpr
      ⟨(ua ..).symm,(ul.mono_right (track_range ..)).symm⟩⟩
  refine Set.disjoint_union_right.mpr ⟨right,?_⟩
  exact Set.disjoint_union_left.mpr ⟨(ua ..).symm,Set.disjoint_union_left.mpr
    ⟨(ua ..).symm,(ul.mono_right (track_range ..)).symm⟩⟩

end GroupOptimization.DeltaModularIP.Shared.Mark.Layout

end

/-! # Cutting a pair interval once and using the two flanks -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Mark

open Finset Matrix Module Binary Function Block Wing
open scoped Classical

namespace Layout

variable {ι V : Type} {G : Ends ι V} {E : Set ι} {d m : ℕ}
    {l : Fin m → V} {W R : Set V} {A : Fin 3 → Fin 3 → Set V}
    {g : Fin 3 → Fin 3 → ℕ} {Z : Fin 3 → Set ℕ}

theorem triangle {a b c : Fin 3} {X Y U : Set V} {B : Fin 3 → Set V}
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (hx : B a ⊆ X ∧ X ⊆ R ∧ Joined G E X)
    (hy : B b ⊆ Y ∧ Y ⊆ R ∧ Joined G E Y)
    (hu : B c ⊆ U ∧ U ⊆ R ∧ Joined G E U)
    (xy : Disjoint X Y) (xu : Disjoint X U) (yu : Disjoint Y U)
    (e₁ : LinkSets G E X Y) (e₂ : LinkSets G E X U) (e₃ : LinkSets G E Y U) :
    Configuration G E R B := by
  let D : Fin 3 → Set V := fun j ↦ if j = a then X else if j = b then Y else U
  have all := (by decide : ∀ a b c : Fin 3, a ≠ b → a ≠ c → b ≠ c →
    ∀ j : Fin 3, j = a ∨ j = b ∨ j = c) a b c ab ac bc
  have ha : D a = X := by simp [D]
  have hb : D b = Y := by simp [D,ab.symm]
  have hc : D c = U := by simp [D,ac.symm,bc.symm]
  have both (j k) (ne : j ≠ k) : Disjoint (D j) (D k) ∧ LinkSets G E (D j) (D k) := by
    rcases all j with rfl|rfl|rfl <;> rcases all k with rfl|rfl|rfl <;>
      try exact (ne rfl).elim
    · rw [ha,hb]; exact ⟨xy,e₁⟩
    · rw [ha,hc]; exact ⟨xu,e₂⟩
    · rw [hb,ha]; exact ⟨xy.symm,e₁.symm⟩
    · rw [hb,hc]; exact ⟨yu,e₃⟩
    · rw [hc,ha]; exact ⟨xu.symm,e₂.symm⟩
    rw [hc,hb]; exact ⟨yu.symm,e₃.symm⟩
  refine ⟨D,?_,fun j k ne ↦ (both j k ne).1,.inl fun j k ne ↦ (both j k ne).2⟩
  intro j
  rcases all j with rfl|rfl|rfl
  · rw [ha]; exact hx
  · rw [hb]; exact hy
  rw [hc]; exact hu

theorem split_interval {x y : ℕ} {I : Set ℕ} (line : Line G E l)
    (it : Interval m I) (hx : x ∈ I) (hy : y ∈ I) (lt : x < y) :
    Interval m (I ∩ Set.Iic x) ∧ Interval m (I ∩ Set.Ioi x) ∧
      Disjoint (I ∩ Set.Iic x) (I ∩ Set.Ioi x) ∧
      LinkSets G E (track l (I ∩ Set.Iic x)) (track l (I ∩ Set.Ioi x)) := by
  have mem := it.2 x hx y hy (x+1) (by omega) lt
  have adj := line.2 ⟨x,it.1 hx⟩ ⟨x+1,it.1 mem⟩ rfl
  refine ⟨⟨Set.inter_subset_left.trans it.1,?_⟩,⟨Set.inter_subset_left.trans it.1,?_⟩,
    Set.disjoint_left.mpr fun _ u v ↦ (not_lt_of_ge (Set.mem_Iic.mp u.2)) (Set.mem_Ioi.mp v.2),
    _,⟨_,⟨hx,Set.mem_Iic.mpr (le_refl x)⟩,rfl⟩,_,⟨_,⟨mem,Set.mem_Ioi.mpr (Nat.lt_succ_self x)⟩,rfl⟩,adj⟩
  · exact fun _ u _ v _ a b ↦ ⟨it.2 _ u.1 _ v.1 _ a b,Set.mem_Iic.mpr (b.trans (Set.mem_Iic.mp v.2))⟩
  exact fun _ u _ v _ a b ↦ ⟨it.2 _ u.1 _ v.1 _ a b,Set.mem_Ioi.mpr (lt_of_lt_of_le (Set.mem_Ioi.mp u.2) a)⟩

end Layout

end GroupOptimization.DeltaModularIP.Shared.Mark

end

/-! # Tripods and separate slots -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Mark

open Finset Matrix Module Binary Function Block Wing
open scoped Classical

open Layout

theorem tripodStep :
    ∀ {ι V : Type} (G : Ends ι V) (E : Set ι) (d m : ℕ) (l : Fin m → V)
      (W R : Set V) (A : Fin 3 → Fin 3 → Set V) (g : Fin 3 → Fin 3 → ℕ)
      (Z : Fin 3 → Set ℕ), Stage G E d m l W R A g Z → Tripod d g Z →
        Configuration G E R (A 1) := by
  intro ι V G E d m l W R A g Z st plan
  refine ⟨A 1,fun j ↦ ⟨Set.Subset.rfl,st.arms 1 j,st.joined 1 j⟩,
    fun _ _ ne ↦ st.diff ne,.inr ⟨track l (Z 0),st.room 0,
      st.line.joined (st.interval 0),fun j ↦ (st.offTrack 1 j _).symm,?_⟩⟩
  intro j
  exact st.link (by rw [plan.1]; exact j.isLt) (plan.2 j)

theorem parallelStep :
    ∀ {ι V : Type} (G : Ends ι V) (E : Set ι) (d m : ℕ) (l : Fin m → V)
      (W R : Set V) (A : Fin 3 → Fin 3 → Set V) (g : Fin 3 → Fin 3 → ℕ)
      (Z : Fin 3 → Set ℕ), Stage G E d m l W R A g Z → Parallel d g Z →
        Configuration G E R (A 1) := by
  intro ι V G E d m l W R A g Z st plan
  let X := fun j ↦ bundle l d A j (Z j)
  have sub (i j) : A i j ⊆ X j := part ..
  refine ⟨X,fun j ↦ ⟨sub 1 j,space st j j,bundle_connected st (st.interval j)
    (fun hj i ↦ plan i j hj)⟩,fun j k ne ↦ bundle_sep st ne (st.distinct _ _ ne),?_⟩
  rcases st.helper 0 (by decide) with tri|⟨U,ur,uj,ul,ua,uc⟩
  · exact .inl fun j k ne ↦ (tri j k ne).mono (sub 0 j) (sub 0 k)
  refine .inr ⟨U,ur,uj,?_,fun j ↦ (uc j).mono (sub 0 j) Set.Subset.rfl⟩
  intro j
  refine Set.disjoint_left.mpr fun v hv hit ↦ ?_
  rcases covers hit with ⟨i,hi⟩|h
  · exact Set.disjoint_left.mp (ua i j) hv hi
  exact Set.disjoint_left.mp ul hv (track_range _ _ h)

end GroupOptimization.DeltaModularIP.Shared.Mark

end

/-! # The middle mark acquires an exterior triangle -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Mark

open Finset Matrix Module Binary Function Block Wing
open scoped Classical

open Layout

theorem flankedStep :
    ∀ {ι V : Type} (G : Ends ι V) (E : Set ι) (d m : ℕ) (l : Fin m → V)
      (W R : Set V) (A : Fin 3 → Fin 3 → Set V) (g : Fin 3 → Fin 3 → ℕ)
      (Z : Fin 3 → Set ℕ), Stage G E d m l W R A g Z → Flanked d g Z →
        Configuration G E R (A 1) := by
  intro ι V G E d m l W R A g Z st plan
  obtain ⟨a,b,c,ab,ac,bc,bd,lo,hi,mem,slot⟩ := plan
  have mid := st.pos.sorted 1 ab
  have ad : a.val < d := lt_trans ab bd
  obtain ⟨ii,jj,sep,adj⟩ := split_interval st.line (st.interval 0) (mem 1).1 (mem 1).2 mid
  let I := Z 0 ∩ Set.Iic (g 1 a)
  let J := Z 0 ∩ Set.Ioi (g 1 a)
  have xl : Joined G E (slice l A 0 a b I) :=
    slice_connected st ii ad bd ⟨(mem 1).1,Set.mem_Iic.mpr le_rfl⟩
      ⟨(mem 0).2,Set.mem_Iic.mpr lo.le⟩
  have yr : Joined G E (slice l A 2 b a J) :=
    slice_connected st jj bd ad ⟨(mem 1).2,Set.mem_Ioi.mpr mid⟩
      ⟨(mem 2).1,Set.mem_Ioi.mpr (mid.trans hi)⟩
  have dis : Disjoint (Z 0) (Z 1) := st.distinct 0 1 (by decide)
  have x : Disjoint (slice l A 0 a b I) (bundle l d A c (Z 1)) :=
    slice_bundle st 0 ac bc (dis.mono_left Set.inter_subset_left)
  have y : Disjoint (slice l A 2 b a J) (bundle l d A c (Z 1)) :=
    slice_bundle st 2 bc ac (dis.mono_left Set.inter_subset_left)
  obtain ⟨B,b₁,br,bj,bx,by',lb⟩ :=
    grow st (i := 0) (by decide) bc x y (part ..) (space st c 1)
      (bundle_connected st (st.interval 1) slot)
  obtain ⟨U,b₂,ur,uj,ux,uy,ru⟩ :=
    grow st (i := 2) (by decide) ac bx by' ((part ..).trans b₁) br bj
  exact triangle ab.ne ac bc
    ⟨Set.subset_union_left,slice_space st 0 a b Set.inter_subset_left,xl⟩
    ⟨Set.subset_union_left,slice_space st 2 b a Set.inter_subset_left,yr⟩
    ⟨((part ..).trans b₁).trans b₂,ur,uj⟩ (slice_sep st ab.ne ad bd sep) ux uy
    (adj.mono (fun _ h ↦ .inr (.inr h)) (fun _ h ↦ .inr (.inr h)))
    (lb.mono (fun _ h ↦ .inr (.inl h)) b₂)
    (ru.mono (fun _ h ↦ .inr (.inl h)) Set.Subset.rfl)

end GroupOptimization.DeltaModularIP.Shared.Mark

end

/-! # Isolation of the marked star centers in the fan -/

namespace GroupOptimization.DeltaModularIP.Shared.Mark.Assembling

open Finset Function
open scoped Classical

variable {ι C V : Type} [Fintype ι] [Fintype C]
    {G : Ends ι V} {cog : Bool} {e : C → Fin 3 → ι} {a : C → Fin 3 → V}
    {s d m n : ℕ} {q : Fin s → C} {π : Fin s → Equiv.Perm (Fin 3)}
    {l : Fin m → V} {W : Set V} {K : Fin s → Fin 3 → Set V} {f : Fin s → Fin 3 → ℕ}
    {r : Fin n → Fin 3 → Fin s} {Z : Fin n → Fin 3 → Set ℕ}
    {i k : Fin n} {t : Fin s} {u : V}

omit [Fintype ι] [Fintype C] in
theorem no_edge (star : IsStar G (e (q t)) u (a (q t))) {v : V} :
    ¬ Near G (off e q) v u := by
  rintro ⟨b,hb,meet⟩
  obtain ⟨j,eq⟩ := star.2.2.2 b meet.incident.2
  exact hb t j eq.symm

omit [Fintype ι] [Fintype C] in
theorem no_line (fan : Fan G e a s d m q π l W K f)
    (star : IsStar G (e (q t)) u (a (q t))) : u ∉ Set.range l := by
  have deg := fan.pos.degree
  have top := fan.pos.onLine t 1 (by omega)
  have lt := fan.pos.sorted t (by decide : (0 : Fin 3) < 1)
  have many : 2 ≤ m := by omega
  rintro ⟨i,rfl⟩
  by_cases h : i.val + 1 < m
  · exact no_edge star (fan.line.2 i ⟨_,h⟩ rfl).symm
  exact no_edge star (fan.line.2 ⟨i.val-1,by omega⟩ i (by simp; omega))

theorem different (net : Network G cog e a) (fan : Fan G e a s d m q π l W K f)
    (star : IsStar G (e (q t)) u (a (q t))) {b : Fin s} (ne : t ≠ b)
    (j : Fin 3) : ¬ Incident G (e (q b) j) u := by
  intro hit
  obtain ⟨k,eq⟩ := star.2.2.2 _ hit
  exact net.separate _ (mem_univ _) _ (mem_univ _) (fan.inj.ne ne) k j eq

theorem no_arm (net : Network G cog e a) (fan : Fan G e a s d m q π l W K f)
    (star : IsStar G (e (q t)) u (a (q t))) (b : Fin s) (j : Fin 3) : u ∉ K b j := by
  have ne : a (q b) (π b j) ≠ u := by
    by_cases eq : t = b
    · subst b
      exact star.2.1 _
    obtain ⟨_,⟨k,rfl⟩,hit⟩ :=
      (net.form (q b)).corner (Set.Subset.rfl : Set.range (e (q b)) ⊆ _) (π b j)
    intro same
    exact different net fan star eq k (same ▸ hit)
  intro hu
  exact fan.joined b j (· ≠ u) (fun _ _ _ _ edge _ h ↦ no_edge star (h ▸ edge))
    _ (fan.corner b j) ne u hu rfl

end GroupOptimization.DeltaModularIP.Shared.Mark.Assembling

/-! # The sample keeps the old boundary and adds exactly d doors per piece -/

namespace GroupOptimization.DeltaModularIP.Shared.Mark.Outer

open Finset ExitSelection
open scoped Classical

variable {ι C V : Type} [Fintype C] [Fintype V] {G : Ends ι V}
  {e : C → Fin 3 → ι} {s d : ℕ} {Y : Set ι} {L : C → Set ι} {F T A : Finset C}

theorem keep (pool : Pool G e s d Y F L) (large : 2 * (allowance s + s) ≤ Fintype.card C)
    (ex : Exits G s d Y T L) (sub : T ⊆ F) (sel : A ⊆ T) (size : A.card ≤ s) :
    border G Y ⊆ border G (sample Y L A) := by
  induction A using Finset.induction_on with
  | empty => simp [sample]
  | @insert c A hc ih =>
    have eq := (sample_step pool large (sel.trans sub) size hc (fun _ h ↦ ex.count _ (sel h))).1
    rw [eq]
    exact (ih ((subset_insert ..).trans sel)
      ((card_le_card (subset_insert c A)).trans size)).trans Set.subset_union_left

theorem count (pool : Pool G e s d Y F L) (large : 2 * (allowance s + s) ≤ Fintype.card C)
    (ex : Exits G s d Y T L) (sub : T ⊆ F) (sel : A ⊆ T) (size : A.card = s) :
    Fintype.card ↥(doors G Y (sample Y L A)) = d * s := by
  have old := keep pool large ex sub sel size.le
  have hi := sample_upper (A := A) (L := L) (fun _ h ↦ ex.count _ (sel h))
  have lo := sample_lower pool large (sel.trans sub) size.le
  rw [size] at hi lo
  have eq := Set.ncard_inter_add_ncard_sdiff_eq_ncard (border G (sample Y L A)) (border G Y)
  rw [Set.inter_eq_self_of_subset_right old] at eq
  rw [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
  unfold width at hi lo
  unfold doors
  omega

end GroupOptimization.DeltaModularIP.Shared.Mark.Outer
