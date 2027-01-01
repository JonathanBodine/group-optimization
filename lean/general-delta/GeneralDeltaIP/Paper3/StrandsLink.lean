import GeneralDeltaIP.Paper3.StrandsHomogeneous

/-!
# Tutte linking by uncrossing, followed by homogeneous extraction
-/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

namespace Strand

open Function Rank
open scoped Classical


namespace Tutte

variable {ι : Type} (B : Rank ι)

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
  have total := Rank.mono B (show Q ∪ Z ∪ (M ∪ H) ⊆ Q ∪ Z ∪ (insert e M ∪ H) from
    Set.union_subset_union_right _ (Set.union_subset_union_left _ (Set.subset_insert e M)))
  have pin : rk B (insert e H) ≤ rk B H + 1 := B.insert_le e H
  have left : rk B (A ∪ D) + rk B (A ∩ D) ≤ rk B A + rk B D :=
    Rank.submod B A D
  have right : rk B (C ∪ F) + rk B (C ∩ F) ≤ rk B C + rk B F :=
    Rank.submod B C F
  omega

variable [Fintype ι]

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

end Tutte

namespace Maximum

variable {E : Type} [Fintype E] {U : Rank E} {S T H J : Set E} {k : ℕ}

def Attains (U : Rank E) (S T H : Set E) (k : ℕ) : Prop :=
  k + rk U H + rk U (S ∪ T ∪ H) ≤ rk U (S ∪ H) + rk U (T ∪ H)

omit [Fintype E] in
theorem Attains.swap (ok : Attains U S T H k) : Attains U T S H k := by
  unfold Attains at *
  rw [Set.union_comm T S,add_comm (rk U (T ∪ H))]
  exact ok

theorem Attains.restrict (ok : Attains U S T H k) (sub : J ⊆ H)
    (same : rk U (S ∪ J) = rk U (S ∪ H)) : Attains U S T J k := by
  have bound : rk U (T ∪ J ∪ H) + rk U ((T ∪ J) ∩ H) ≤ rk U (T ∪ J) + rk U H :=
    Rank.submod U _ _
  rw [Set.union_assoc,Set.union_eq_self_of_subset_left sub] at bound
  have pins := Rank.mono U (Set.subset_inter (show J ⊆ T ∪ J from Set.subset_union_right) sub)
  have all := Rank.mono U (Set.union_subset_union_right (S ∪ T) sub)
  unfold Attains at *
  omega

theorem additive (ok : Attains U S T H k)
    (least : ∀ J ⊆ H, Attains U S T J k → H.ncard ≤ J.ncard) :
    rk U (S ∪ H) = rk U S + H.ncard := by
  obtain ⟨J,sub,same,ind⟩ := U.basis S H
  have eq := Set.eq_of_subset_of_ncard_le sub (least J sub (ok.restrict sub same))
  exact eq ▸ ind

theorem initial (dis : Disjoint S T) (con : ConnectedAt U.rk S T k) :
    Tutte.Bound U S T ((S ∪ T)ᶜ) ∅ k := by
  intro A C sa tc _ _ cover
  have sub : S ⊆ A \ T := fun i hi ↦ ⟨sa hi,Set.disjoint_left.mp dis hi⟩
  have avoid : Disjoint T (A \ T) := Set.disjoint_left.mpr fun _ h g ↦ g.2 h
  have inc : Set.univ \ (A \ T) ⊆ C := by
    intro i hi
    by_cases mem : i ∈ T
    · exact tc mem
    have off : i ∉ A := fun hit ↦ hi.2 ⟨hit,mem⟩
    exact (cover (show i ∈ (S ∪ T)ᶜ by
      intro hit; exact hit.elim (fun h ↦ off (sa h)) mem)).resolve_left off
  have lo := con _ sub avoid
  have hi := U.add_sdiff Set.univ (A \ T)
  have c := U.mono inc
  have a := U.mono (Set.sdiff_subset : A \ T ⊆ A)
  unfold cut at lo
  rw [empty_rank,Set.union_empty,Set.union_compl_self]
  omega

theorem maximum_link (dis : Disjoint S T) (con : ConnectedAt U.rk S T k) :
    ∃ J : Set E, Disjoint (S ∪ T) J ∧ U.rk J = J.ncard ∧
      overlap U S J = 0 ∧ overlap U T J = 0 ∧ Attains U S T J k := by
  obtain ⟨H,off,ok⟩ := (initial dis con).finish
  rw [Set.union_empty] at off
  have top : Attains U S T H k := by
    have res := ok (S ∪ H) (T ∪ H) Set.subset_union_left Set.subset_union_left
      Set.subset_union_right Set.subset_union_right (Set.empty_subset _)
    rwa [Set.empty_union] at res
  let F := {J : Set E | J ⊆ H ∧ Attains U S T J k}
  obtain ⟨J,⟨sub,att⟩,least⟩ := Set.exists_min_image F Set.ncard F.toFinite
    ⟨H,Set.Subset.rfl,top⟩
  have left := additive att (fun I h m ↦ least _ ⟨h.trans sub,m⟩)
  have right := additive att.swap (fun I h m ↦ least _ ⟨h.trans sub,m.swap⟩)
  have le := U.add S J
  have card := U.card J
  refine ⟨J,Set.disjoint_left.mpr (fun _ h hx ↦ off (sub hx) h),by omega,?_,?_,att⟩
  · unfold overlap
    omega
  unfold overlap
  omega

theorem capacity_nullity (sep : overlap U S T = 0) (ind : U.rk J = J.ncard)
    (l : overlap U S J = 0) (r : overlap U T J = 0) :
    overlap (center U J) S T = nullity (center U (S ∪ T)) J := by
  rw [overlap_zero_iff] at sep l r
  have a := pin_rank U J S
  have b := pin_rank U J T
  have c := pin_rank U J (S ∪ T)
  have d := pin_rank U (S ∪ T) J
  rw [Set.union_comm J] at d
  unfold overlap nullity
  omega

end Maximum

theorem linking {n q : ℕ} (hn : 1 ≤ n) : Linking n q := by
  intro d hd
  obtain ⟨r,bound⟩ := extract_inside (q := q) hn hd
  refine ⟨r,?_⟩
  intro E _ U S T h dis sep con
  obtain ⟨H,off,ind,l,r',att⟩ := Maximum.maximum_link dis con
  have high : r ≤ nullity (center U (S ∪ T)) H := by
    rw [← Maximum.capacity_nullity sep ind l r']
    have a := pin_rank U H S
    have b := pin_rank U H T
    have c := pin_rank U H (S ∪ T)
    unfold overlap
    unfold Maximum.Attains at att
    omega
  have sub : H ⊆ Set.univ \ (S ∪ T) :=
    fun _ x ↦ ⟨Set.mem_univ _,fun y ↦ Set.disjoint_left.mp off y x⟩
  have hc : ClassOn n q U Set.univ := h
  obtain ⟨D,size,inside,hom⟩ := bound _ H ((hc.pin (Set.subset_univ _)).restrict sub) high
  have il := Rank.independent ind inside
  have sl := Nat.eq_zero_of_le_zero ((overlap_mono U Set.Subset.rfl inside).trans_eq l)
  have sr := Nat.eq_zero_of_le_zero ((overlap_mono U Set.Subset.rfl inside).trans_eq r')
  refine ⟨⋃₀ D,off.mono_right inside,il,sl,sr,⟨D,size,rfl,hom⟩,?_⟩
  change d-1 ≤ overlap (center U (⋃₀ D)) S T
  rw [Maximum.capacity_nullity sep il sl sr]
  obtain ⟨ε,le,law⟩ := hom.2.2
  have eq : {C ∈ D | C ⊆ ⋃₀ D} = D :=
    Set.Subset.antisymm (fun _ h ↦ h.1) (fun _ h ↦ ⟨h,Set.subset_sUnion_of_mem h⟩)
  have cost := law _ Set.Subset.rfl
  rw [eq,size] at cost
  change d-1 ≤ (⋃₀ D).ncard - rk (center U (S ∪ T)) (⋃₀ D)
  omega

end Strand

end GroupOptimization.GeneralDeltaIP.Paper.S3
