import GeneralDeltaChallenges.AstraWalksAtoms

/-! # Choosing a walk with fresh terminal nails -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Returns.Atoms
open Finset
open scoped Classical

variable {V A W H K : Type} {g m t M P T : ℕ}

variable {D : Data V A W} {C : Clan D g P} {B : Finset A} {η : Piece W A}

def touches (D : Data V A W) (a : A) (w : W) :=
  D.atom (D.v w 0) = some a ∨ D.atom (D.v w (D.len w)) = some a

theorem terminal_count (C : Clan D g P) (a : A) :
    (C.walks.filter (touches D a)).card ≤ 2*g := by
  rcases (C.walks.filter (touches D a)).eq_empty_or_nonempty with eq | ⟨w,hw⟩
  · simp [eq]
  obtain ⟨m,t⟩ := mem_filter.mp hw
  obtain ⟨_,⟨b,b₀,_,hb⟩,⟨c,c₀,_,hc⟩⟩ := C.terminal w m
  have nail : ∃ x, ∀ y, D.atom y = some a → y = x := by
    rcases t with e|e
    · rw [← Option.some.inj (b₀.symm.trans e)]
      exact ⟨_,hb⟩
    rw [← Option.some.inj (c₀.symm.trans e)]
    exact ⟨_,hc⟩
  obtain ⟨x,hx⟩ := nail
  refine (card_le_card ?_).trans (C.congestion x)
  intro z h
  obtain ⟨p,u⟩ := mem_filter.mp h
  refine mem_filter.mpr ⟨p,?_⟩
  rcases u with e|e
  · exact ⟨0,Nat.zero_le _,hx _ e⟩
  exact ⟨_,le_rfl,hx _ e⟩

theorem fresh (C : Clan D g P) (B : Finset A) (Z : Finset W)
    (h : B.card*(2*g)+Z.card < P) :
    ∃ w ∈ C.walks, w ∉ Z ∧ ∀ a ∈ B, ¬ touches D a w := by
  let U := B.biUnion fun a ↦ C.walks.filter (touches D a)
  have u : U.card ≤ B.card*(2*g) :=
    card_biUnion_le_card_mul _ _ _ (fun i _ ↦ terminal_count C i)
  have lt := (card_union_le U Z).trans_lt
    (lt_of_le_of_lt (Nat.add_le_add_right u _) (h.trans_le C.many))
  obtain ⟨w,m,n⟩ := exists_mem_notMem_of_card_lt_card lt
  exact ⟨w,m,(not_or.mp (mt mem_union.mpr n)).2,fun a b t ↦
    n (mem_union_left _ (mem_biUnion.mpr ⟨a,b,mem_filter.mpr ⟨m,t⟩⟩))⟩

theorem pick (C : Clan D g P) (B : Finset A) (Z : Finset W)
    (h : B.card*(2*g)+Z.card < P) :
    ∃ p : Piece W A, p.walk ∉ Z ∧ p.good C (B ∪ p.ends) ∧ Disjoint p.ends B ∧
      (∀ a ∈ p.ends, D.marking a) ∧ p.ends.card ≤ 2 := by
  obtain ⟨w,m,n,f⟩ := fresh C B Z h
  let U := (range (D.len w+1)).filter fun i ↦ ∃ a, D.atPos w i a ∧ a ∉ B
  obtain ⟨_,⟨a,ha,ma,_⟩,⟨b,hb,mb,_⟩⟩ := C.terminal w m
  have z : 0 ∈ U := mem_filter.mpr ⟨by simp,a,⟨ha,ma⟩,fun p ↦ f a p (.inl ha)⟩
  have t : D.len w ∈ U := mem_filter.mpr ⟨by simp,b,⟨hb,mb⟩,fun p ↦ f b p (.inr hb)⟩
  have valid (i) (v : i ∈ U) : i ≤ D.len w ∧ ∃ c, D.atPos w i c := by
    obtain ⟨l,c,d,_⟩ := mem_filter.mp v
    exact ⟨Nat.le_of_lt_succ (mem_range.mp l),c,d⟩
  obtain ⟨i,hi,j,hj,ij,step,q⟩ := C.rule w m U z t valid
  obtain ⟨_,c,hc,fc⟩ := mem_filter.mp hi
  obtain ⟨_,d,hd,fd⟩ := mem_filter.mp hj
  let p : Piece W A := ⟨w,i,j,c,d⟩
  have l := (valid j hj).1
  refine ⟨p,n,⟨m,ij,l,q,hc,hd,?_⟩,?_,?_,?_⟩
  · intro k ik kj e v
    change i ≤ k at ik
    change k ≤ j at kj
    by_cases eB : e ∈ B
    · exact mem_union_left _ eB
    refine mem_union_right _ ?_
    change e ∈ ({c,d} : Finset A)
    rcases eq_or_lt_of_le ik with rfl|ik
    · exact mem_insert.mpr (.inl (Option.some.inj (v.1.symm.trans hc.1)))
    have u := step k (mem_filter.mpr ⟨mem_range.mpr (by omega),e,v,eB⟩) ik
    obtain rfl := le_antisymm kj u
    exact mem_insert.mpr (.inr (mem_singleton.mpr (Option.some.inj (v.1.symm.trans hd.1))))
  · simp [p,Piece.ends,fc,fd]
  · simp [p,Piece.ends,hc.2,hd.2]
  exact (card_insert_le ..).trans (by simp)
end GroupOptimization.GeneralDeltaIP.AstraWalks.Returns.Atoms
