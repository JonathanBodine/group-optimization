import GeneralDeltaIP.AstraRegular.GridLink

/-! # Independent linking sets, contraction and common bases -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Regular.FiniteGrid

open Binary Function Module
open Grid (Edge Vertex)
open scoped Classical

open Finset Matrix
open Grid (FullyLinked)

variable {𝕜 : Type} [Field 𝕜]

section

variable {E : Type}

def Connects (U : Space 𝕜 E) (S T : Set E) (k : ℕ) : Prop :=
  ∀ A : Set E, S ⊆ A → Disjoint A T → k ≤ cutOrder U A

def overlap (U : Space 𝕜 E) (S T : Set E) := rk U S + rk U T - rk U (S ∪ T)

def capacity (U : Space 𝕜 E) (S T J : Set E) := overlap (center U J) S T

def nullity (U : Space 𝕜 E) (X : Set E) := X.ncard - rk U X

structure LinkingSet (U : Space 𝕜 E) (S T J : Set E) : Prop where
  off : Disjoint (S ∪ T) J
  ind : rk U J = J.ncard
  left : rk U (S ∪ J) = rk U S + J.ncard
  right : rk U (T ∪ J) = rk U T + J.ncard

def Shrink (𝕜 : Type) [Field 𝕜] : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space 𝕜 E) (S T : Set E) (g : ℕ),
    Disjoint S T → Connects U S T g → ∃ X ⊆ S, X.ncard = g ∧ Connects U X T g

def SharedTerminal (𝕜 : Type) [Field 𝕜] : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space 𝕜 E) (S T X : Set E) (g : ℕ),
    Disjoint S T → Disjoint (S ∪ T) X → 2*g ≤ X.ncard + 1 →
    Connects U S X X.ncard → Connects U T X X.ncard → Connects U S T g

def MaximumLink (𝕜 : Type) [Field 𝕜] : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space 𝕜 E) (S T : Set E) (k : ℕ),
    Disjoint S T → Connects U S T k → ∃ J : Set E, LinkingSet U S T J ∧ k ≤ capacity U S T J

def LinkCapacity (𝕜 : Type) [Field 𝕜] : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space 𝕜 E) (S T J : Set E),
    Disjoint S T → LinkingSet U S T J → ∀ H ⊆ J,
      LinkingSet U S T H ∧
      capacity U S T H = overlap U S T + nullity (center U (S ∪ T)) H ∧
      Connects U S T (capacity U S T H)

def CommonBasis (𝕜 : Type) [Field 𝕜] : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space 𝕜 E) (S T : Set E),
    Disjoint S T → S.ncard = T.ncard → Connects U S T S.ncard →
      ∃ C : Set E, Disjoint (S ∪ T) C ∧
        rk U (S ∪ C) = (S ∪ C).ncard ∧ rk U (T ∪ C) = (T ∪ C).ncard ∧
        rk U (S ∪ C) = finrank 𝕜 U ∧ rk U (T ∪ C) = finrank 𝕜 U

end

section

namespace Maximum

variable {E : Type} [Fintype E] {U : Space 𝕜 E} {S T H J : Set E} {k : ℕ}

/-- Select a basis of the added labels relative to a given set. -/
theorem basis (U : Space 𝕜 E) (S H : Set E) :
    ∃ J ⊆ H, rk U (S ∪ J) = rk U (S ∪ H) ∧ rk U (S ∪ J) = rk U S + J.ncard := by
  induction H, Set.toFinite H using Set.Finite.induction_on with
  | empty => exact ⟨∅,Set.Subset.rfl,rfl,by simp⟩
  | @insert e H fresh _ ih =>
    obtain ⟨J,sub,same,ind⟩ := ih
    by_cases eq : rk U (S ∪ H) = rk U (S ∪ insert e H)
    · exact ⟨J,sub.trans (Set.subset_insert _ _),same.trans eq,ind⟩
    have lo := Linking.mono U (show S ∪ H ⊆ S ∪ insert e H from
      Set.union_subset_union_right _ (Set.subset_insert e H))
    have hi : rk U (S ∪ insert e H) ≤ rk U (S ∪ H) + 1 := by
      rw [Set.union_insert]
      exact Saturation.finrank_project_insert_le U _ _
    let A := S ∪ insert e J
    have un : A ∪ (S ∪ H) = S ∪ insert e H := by
      ext x
      have h := @sub x
      simp only [A,Set.mem_union,Set.mem_insert_iff]
      tauto
    have inside : S ∪ J ⊆ A ∩ (S ∪ H) :=
      Set.subset_inter (Set.union_subset_union_right _ (Set.subset_insert e J))
        (Set.union_subset_union_right _ sub)
    have order : rk U (A ∪ (S ∪ H)) + rk U (A ∩ (S ∪ H)) ≤ rk U A + rk U (S ∪ H) :=
      finrank_project_submodular U _ _
    rw [un] at order
    have low := Linking.mono U inside
    have high := Linking.mono U (show A ⊆ S ∪ insert e H from
      Set.union_subset_union_right _ (Set.insert_subset_insert sub))
    have off : e ∉ J := fun h ↦ fresh (sub h)
    refine ⟨insert e J,Set.insert_subset_insert sub,?_,?_⟩
    · change rk U A = _
      omega
    rw [Set.ncard_insert_of_notMem off]
    change rk U A = _
    omega

def Attains (U : Space 𝕜 E) (S T H : Set E) (k : ℕ) : Prop :=
  k + rk U H + rk U (S ∪ T ∪ H) ≤ rk U (S ∪ H) + rk U (T ∪ H)

omit [Fintype E] in
theorem Attains.swap (ok : Attains U S T H k) : Attains U T S H k := by
  unfold Attains at *
  rw [Set.union_comm T S,add_comm (rk U (T ∪ H))]
  exact ok

theorem Attains.restrict (ok : Attains U S T H k) (sub : J ⊆ H)
    (same : rk U (S ∪ J) = rk U (S ∪ H)) : Attains U S T J k := by
  have bound : rk U (T ∪ J ∪ H) + rk U ((T ∪ J) ∩ H) ≤ rk U (T ∪ J) + rk U H :=
    finrank_project_submodular U _ _
  rw [Set.union_assoc,Set.union_eq_self_of_subset_left sub] at bound
  have pins := Linking.mono U (Set.subset_inter (show J ⊆ T ∪ J from Set.subset_union_right) sub)
  have all := Linking.mono U (Set.union_subset_union_right (S ∪ T) sub)
  unfold Attains at *
  omega

theorem additive (ok : Attains U S T H k)
    (least : ∀ J ⊆ H, Attains U S T J k → H.ncard ≤ J.ncard) :
    rk U (S ∪ H) = rk U S + H.ncard := by
  obtain ⟨J,sub,same,ind⟩ := basis U S H
  have eq := Set.eq_of_subset_of_ncard_le sub (least J sub (ok.restrict sub same))
  exact eq ▸ ind

end Maximum

theorem maximumLink : MaximumLink 𝕜 := by
  intro E _ U S T k dis con
  obtain ⟨H,off,ok⟩ := link U Tᶜ S k (fun _ h ↦ Set.disjoint_left.mp dis h)
    (fun A sub out ↦ con A sub (Set.disjoint_left.mpr fun _ h ↦ out h))
  unfold Holds at ok
  rw [compl_compl] at ok
  let F := {J : Set E | J ⊆ H ∧ Maximum.Attains U S T J k}
  have start : H ∈ F := ⟨Set.Subset.rfl,ok⟩
  obtain ⟨J,⟨sub,att⟩,least⟩ := Set.exists_min_image F Set.ncard F.toFinite ⟨_,start⟩
  have left := Maximum.additive att (fun I h m ↦ least _ ⟨h.trans sub,m⟩)
  have right := Maximum.additive att.swap (fun I h m ↦ least _ ⟨h.trans sub,m.swap⟩)
  have away : Disjoint (S ∪ T) J := by
    apply Set.disjoint_left.mpr
    intro x h hx
    exact h.elim (off (sub hx)).2 (off (sub hx)).1
  have bound : rk U (S ∪ J) + rk U (S ∩ J) ≤ rk U S + rk U J :=
    finrank_project_submodular U _ _
  have card : rk U J ≤ J.ncard := by
    rw [← Nat.card_coe_set_eq,Nat.card_eq_fintype_card,← finrank_pi (R := 𝕜)]
    exact (project U J).finrank_le
  refine ⟨J,⟨away,by omega,left,right⟩,?_⟩
  have l := Outside.pin_rank U J S
  have r := Outside.pin_rank U J T
  have all := Outside.pin_rank U J (S ∪ T)
  unfold Maximum.Attains at att
  unfold capacity overlap
  omega

end

section

variable {E : Type} [Fintype E] {U : Space 𝕜 E} {S T J : Set E} {k : ℕ}

namespace Capacity

theorem submod (U : Space 𝕜 E) (S T : Set E) :
    rk U (S ∪ T) + rk U (S ∩ T) ≤ rk U S + rk U T :=
  finrank_project_submodular U S T

theorem subadd (U : Space 𝕜 E) (S T : Set E) : rk U (S ∪ T) ≤ rk U S + rk U T :=
  (Nat.le_add_right ..).trans (submod U S T)

theorem card (U : Space 𝕜 E) (S : Set E) : rk U S ≤ S.ncard := by
  rw [← Nat.card_coe_set_eq,Nat.card_eq_fintype_card,← finrank_pi (R := 𝕜)]
  exact Submodule.finrank_le _

theorem cut_pin (U : Space 𝕜 E) (J A : Set E) :
    cutOrder (center U J) A ≤ cutOrder U A := by
  have split := subadd U (A ∩ J) (Aᶜ ∩ J)
  rw [← Set.union_inter_distrib_right,Set.union_compl_self,Set.univ_inter] at split
  have left := submod U A J
  have right := submod U Aᶜ J
  have l := Outside.pin_rank U J A
  have r := Outside.pin_rank U J Aᶜ
  have total : rk U J + finrank 𝕜 (center U J) = finrank 𝕜 U :=
    finrank_map_add_finrank_inf_ker U (restrictCoords 𝕜 J)
  have cut (V : Space 𝕜 E) : cutOrder V A + finrank 𝕜 V = rk V A + rk V Aᶜ :=
    cutOrder_add_finrank V A
  rw [← @Nat.add_le_add_iff_right _ _ (finrank 𝕜 U),cut U,← total,
    add_comm (rk U J),← add_assoc,cut (center U J)]
  omega

theorem mono_left (U : Space 𝕜 E) (T : Set E) {A : Set E} (sub : S ⊆ A) :
    overlap U S T ≤ overlap U A T := by
  have h := submod U (S ∪ T) A
  have le := Linking.mono U (show S ⊆ (S ∪ T) ∩ A from Set.subset_inter Set.subset_union_left sub)
  have eq : (S ∪ T) ∪ A = A ∪ T := by
    rw [Set.union_right_comm,Set.union_eq_self_of_subset_left sub]
  rw [eq] at h
  unfold overlap
  omega

theorem connects_overlap (U : Space 𝕜 E) (S T : Set E) : Connects U S T (overlap U S T) := by
  intro A sub dis
  have other : T ⊆ Aᶜ := fun _ ht ha ↦ Set.disjoint_left.mp dis ha ht
  have h := mono_left U A other
  unfold overlap at h
  rw [Set.union_comm T A,Set.union_comm Aᶜ A,add_comm (rk U T),add_comm (rk U Aᶜ)] at h
  refine (mono_left U T sub).trans (h.trans ?_)
  have full : project U Set.univ = U.map (restrictCoords 𝕜 Set.univ) := rfl
  have dim : rk U Set.univ = finrank 𝕜 U := by
    have inj : Function.Injective (restrictCoords 𝕜 (Set.univ : Set E)) :=
      fun _ _ eq ↦ funext fun i ↦ congrFun eq ⟨i,Set.mem_univ _⟩
    rw [rk,full]
    exact (Submodule.equivMapOfInjective _ inj U).finrank_eq.symm
  rw [Set.union_compl_self,dim]
  exact le_rfl

end Capacity

theorem Connects.unpin (h : Connects (center U J) S T k) : Connects U S T k :=
  fun A sub dis ↦ (h A sub dis).trans (Capacity.cut_pin U J A)

theorem connects_capacity (U : Space 𝕜 E) (S T J : Set E) :
    Connects U S T (capacity U S T J) :=
  (Capacity.connects_overlap (center U J) S T).unpin

end

section

variable {E : Type} [Fintype E] {U : Space 𝕜 E} {S T X Y J C A B : Set E}
    {g h k n : ℕ}

omit [Fintype E] in
theorem rank_univ (U : Space 𝕜 E) : rk U Set.univ = finrank 𝕜 U := by
  have inj : Injective (restrictCoords 𝕜 (Set.univ : Set E)) :=
    fun _ _ h ↦ funext fun i ↦ congrFun h ⟨i,Set.mem_univ _⟩
  exact (Submodule.equivMapOfInjective _ inj U).finrank_eq.symm

theorem rank_gain (U : Space 𝕜 E) (C : Set E) (sub : S ⊆ T) :
    rk U (T ∪ C) + rk U S ≤ rk U (S ∪ C) + rk U T := by
  have h : rk U (S ∪ C ∪ T) + rk U ((S ∪ C) ∩ T) ≤ rk U (S ∪ C) + rk U T :=
    finrank_project_submodular U _ _
  rw [Set.union_right_comm,Set.union_eq_self_of_subset_left sub] at h
  exact (Nat.add_le_add le_rfl (Linking.mono U (Set.subset_inter Set.subset_union_left sub))).trans h

theorem rank_extend (U : Space 𝕜 E) (S T : Set E) :
    ∃ C ⊆ T, Disjoint S C ∧ rk U (S ∪ C) = rk U (S ∪ T) ∧
      rk U (S ∪ C) = rk U S + C.ncard := by
  obtain ⟨C,sub,eq,add⟩ := Maximum.basis U S (T \ S)
  have union : S ∪ (T \ S) = S ∪ T := by ext; simp
  rw [union] at eq
  exact ⟨C,sub.trans Set.sdiff_subset,Set.disjoint_left.mpr fun _ h j ↦ (sub j).2 h,eq,add⟩

end

section

variable {E : Type} [Fintype E] {U : Space 𝕜 E} {S T X Y J C A B : Set E}
    {g h k n : ℕ}

theorem commonBasis : CommonBasis 𝕜 := by
  intro E _ U S T off card linked
  obtain ⟨J,link,high⟩ := maximumLink U S T _ off linked
  have boundS := Capacity.card U S
  have boundT := Capacity.card U T
  have ind := link.ind
  have left := link.left
  have right := link.right
  have a := Outside.pin_rank U J S
  have b := Outside.pin_rank U J T
  have c := Outside.pin_rank U J (S ∪ T)
  have ls : S ∪ J ⊆ S ∪ T ∪ J := Set.union_subset_union_left _ Set.subset_union_left
  have rs : T ∪ J ⊆ S ∪ T ∪ J := Set.union_subset_union_left _ Set.subset_union_right
  have lo := Linking.mono U ls
  have ro := Linking.mono U rs
  have sum := Capacity.subadd (center U J) S T
  unfold capacity overlap at high
  have ht : rk U (S ∪ T ∪ J) = S.ncard + J.ncard := by omega
  obtain ⟨C,_,dis,whole,add⟩ := rank_extend U (S ∪ T ∪ J) Set.univ
  rw [Set.union_univ,rank_univ] at whole
  have l := rank_gain U C ls
  have r := rank_gain U C rs
  have lmax := Linking.mono U (Set.union_subset_union_left C ls)
  have rmax := Linking.mono U (Set.union_subset_union_left C rs)
  have dl := dis.mono_left ls
  have dr := dis.mono_left rs
  obtain ⟨sj,tj⟩ := Set.disjoint_union_left.mp link.off
  refine ⟨J ∪ C,Set.disjoint_union_right.mpr ⟨link.off,dis.mono_left Set.subset_union_left⟩,?_⟩
  rw [← Set.union_assoc,← Set.union_assoc T,Set.ncard_union_eq dl,Set.ncard_union_eq dr,
    Set.ncard_union_eq sj,Set.ncard_union_eq tj]
  omega

end

end GroupOptimization.GeneralDeltaIP.Astra.Regular.FiniteGrid
