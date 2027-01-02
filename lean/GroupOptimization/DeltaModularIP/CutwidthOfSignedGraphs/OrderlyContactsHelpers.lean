import GroupOptimization.DeltaModularIP.CutwidthOfSignedGraphs.DisjointWitnessesHelpers

noncomputable section

namespace GroupOptimization.DeltaModularIP

variable {V E : Type}

open Cutwidth

variable [Fintype V] [Fintype E]

open Finset

variable [DecidableEq V]

variable {H' : SignedGraph V E} {a q b : ℕ}

open Shared.Flow GainGraphs
open private Shared.Flow.Equality.telescope from GroupOptimization.DeltaModularIP.Shared.Flow.Equality

variable {C : (underlying H').ConnectedComponent}

variable {C : (underlying H').ConnectedComponent}

open private GainGraphs.duplicate_tails from GroupOptimization.EP.GainGraph

section

omit [Fintype V] [Fintype E] [DecidableEq V]

theorem orderlyContacts_aux_unique (τ : EulerTour H' C) {𝓣} (ht : Tracks τ 𝓣)
    {S T} (hs : S ∈ 𝓣) (ht' : T ∈ 𝓣) {x} (hx : x ∈ S) (hx' : x ∈ T) : S = T :=
  Classical.byContradiction fun h ↦ Set.disjoint_left.mp (ht.2.1 hs ht' h) hx hx'

theorem orderlyContacts_aux_count (τ : EulerTour H' C) {𝓣} (ht : Tracks τ 𝓣)
    (B R : Finset (Fin τ.n)) (h : ∀ x y, x.val + 1 = y.val → y ∉ B → x ∉ R → y ∉ R →
      ∃ T ∈ 𝓣, x ∈ T ∧ y ∈ T) (zero : ∀ y : Fin τ.n, y.val = 0 → y ∈ B) :
    𝓣.card ≤ B.card + 2 * R.card := by
  classical
  choose m hm least using fun S : 𝓣 ↦ Set.exists_min_image (S.val) id
    (Set.toFinite _) (ht.1 _ S.property).1
  have inj : Function.Injective m := by
    intro i j eq
    exact Subtype.ext (orderlyContacts_aux_unique τ ht i.property j.property (hm i) (eq.symm ▸ hm j))
  let D := B ∪ R ∪ R.image SignedGraph.next
  have mem (i) : m i ∈ D := by
    by_contra hn
    have hB : m i ∉ B := fun hi ↦ hn (mem_union_left _ (mem_union_left _ hi))
    have hR : m i ∉ R := fun hi ↦ hn (mem_union_left _ (mem_union_right _ hi))
    have pos : (m i).val ≠ 0 := fun h ↦ hB (zero _ h)
    let x : Fin τ.n := ⟨(m i).val-1,by omega⟩
    have hx : x.val+1 = (m i).val := by dsimp [x]; omega
    have hX : x ∉ R := fun a ↦ hn (mem_union_right _ (mem_image.mpr
      ⟨x,a,alternatingTrailSignProduct_aux_next hx⟩))
    obtain ⟨T,hT,a,b⟩ := h x (m i) hx hB hX hR
    have eq := orderlyContacts_aux_unique τ ht hT i.property b (hm i)
    have le : m i ≤ x := least i _ (eq ▸ a)
    omega
  have size := Fintype.card_le_of_injective (fun i ↦ (⟨m i,mem i⟩ : D))
    (fun _ _ eq ↦ inj (congrArg Subtype.val eq))
  rw [Fintype.card_coe,Fintype.card_coe] at size
  exact size.trans ((card_union_le ..).trans
    ((Nat.add_le_add (card_union_le ..) card_image_le).trans (by omega)))

theorem orderlyContacts_aux_cut (τ : EulerTour H' C) {𝓣} (ht : Tracks τ 𝓣)
    (R : Finset (Fin τ.n)) :
    ∃ U, Refines τ U 𝓣 ∧ U.card ≤ 𝓣.card + 2 * R.card ∧
      ∀ S ∈ U, ∀ x ∈ S, x ∈ R → ∀ y ∈ S, y = x := by
  classical
  choose t hT mem using ht.2.2
  let m (x : Fin τ.n) := (t x, fun r : ↥R ↦ (x < r.val, r.val < x))
  let F x := {y | m y = m x}
  let U := univ.image F
  have inU (x) : F x ∈ U := mem_image_of_mem _ (mem_univ _)
  have sub (x) : F x ⊆ t x := by
    intro y hy
    have he : t y = t x := congrArg Prod.fst (show m y = m x from hy)
    exact he ▸ mem y
  have same {x y z} (h : m y = m x) (g : m z = m x) (w) (hb : y ≤ w) (hc : w ≤ z) :
      m w = m x := by
    have hw := (ht.1 _ (hT x)).2.1.out (sub x h) (sub x g) (show w ∈ Set.Icc y z from ⟨hb,hc⟩)
    refine Prod.ext (orderlyContacts_aux_unique τ ht (hT w) (hT x) (mem w) hw) ?_
    funext r
    have h₁ := congrFun (congrArg Prod.snd h) r
    have h₂ := congrFun (congrArg Prod.snd g) r
    simp only [m,Prod.mk.injEq,eq_iff_iff] at h₁ h₂ ⊢
    omega
  have track : Tracks τ U := by
    refine ⟨?_,?_,fun x ↦ ⟨_,inU x,rfl⟩⟩
    · intro T h
      obtain ⟨x,_,rfl⟩ := mem_image.mp h
      exact ⟨⟨x,rfl⟩,⟨fun _ hy _ hz _ hw ↦ same hy hz _ hw.1 hw.2⟩,
        (ht.1 _ (hT x)).2.2.mono (sub x)⟩
    intro S hS T hT hne
    obtain ⟨x,_,rfl⟩ := mem_image.mp hS
    obtain ⟨y,_,rfl⟩ := mem_image.mp hT
    exact Set.disjoint_left.mpr fun z (hx : m z = m x) (hy : m z = m y) ↦
      hne (by unfold F; rw [hx.symm.trans hy])
  choose b hb least using fun S : 𝓣 ↦ Set.exists_min_image S.val id
    (Set.toFinite _) (ht.1 _ S.property).1
  let B := univ.image b
  have bound : B.card ≤ 𝓣.card := by simpa [B] using card_image_le (f := b) (s := univ)
  have low (y) (hy : y ∉ B) : ∃ x ∈ t y, x < y := by
    let i : 𝓣 := ⟨_,hT y⟩
    exact ⟨b i,hb i,lt_of_le_of_ne (least i _ (mem y))
      (fun eq ↦ hy (mem_image.mpr ⟨i,mem_univ _,eq⟩))⟩
  refine ⟨U,⟨track,?_⟩, (orderlyContacts_aux_count τ track B R ?_ ?_).trans
    (Nat.add_le_add_right bound _),?_⟩
  · intro T h
    obtain ⟨x,_,rfl⟩ := mem_image.mp h
    exact ⟨_,hT x,sub x⟩
  · intro x y eq hy nx ny
    obtain ⟨z,hz,lt⟩ := low _ hy
    have hx := (ht.1 _ (hT y)).2.1.out hz (mem y) (show x ∈ Set.Icc z y from ⟨by omega,by omega⟩)
    refine ⟨_,inU y,Prod.ext (orderlyContacts_aux_unique τ ht (hT x) (hT y) (mem x) hx) ?_,rfl⟩
    funext r
    have h₁ : r.val ≠ x := fun h ↦ nx (h ▸ r.property)
    have h₂ : r.val ≠ y := fun h ↦ ny (h ▸ r.property)
    simp only [m,Prod.mk.injEq,eq_iff_iff]
    omega
  · intro y eq
    by_contra hy
    obtain ⟨_,_,lt⟩ := low y hy
    omega
  · intro S h x hx hr y hy
    obtain ⟨z,_,rfl⟩ := mem_image.mp h
    have eq := congrFun (congrArg Prod.snd ((show m y = m z from hy).trans
      (show m x = m z from hx).symm)) ⟨x,hr⟩
    simp only [m,Prod.mk.injEq,eq_iff_iff] at eq
    omega

end

section

omit [Fintype V] [Fintype E] [DecidableEq V]

theorem orderlyContacts_aux_compatible (τ : EulerTour H' C) {S T}
    (hs : Set.InjOn τ.v S) (ht : Set.InjOn τ.v T)
    (no : ∀ x y z w, ¬ OffendingPair τ S T x y z w) (o : ℤˣ)
    (hc : ∃ x y, Contact τ S T x y) : ∃ o', Compatible τ S T o o' := by
  obtain ⟨x,y,h⟩ := hc
  have order {i j k l} (p : Contact τ S T i j) (q : Contact τ S T k l)
      (lt : i < k) : (τ.d i = τ.d j ↔ τ.d k = τ.d l) ∧
      (τ.d i = τ.d j → j < l) ∧ (τ.d i ≠ τ.d j → l < j) := by
    have ne : j ≠ l := fun eq ↦ lt.ne (hs p.1 q.1
      (p.2.2.2.trans ((congrArg τ.v eq).trans q.2.2.2.symm)))
    have bad := no i j k l
    unfold OffendingPair at bad
    rcases lt_or_gt_of_ne ne with lt|gt <;> tauto
  have sign {i j} (p : Contact τ S T i j) : τ.d x = τ.d y ↔ τ.d i = τ.d j := by
    rcases lt_trichotomy x i with lt|rfl|gt
    · exact (order h p lt).1
    · have eq := ht h.2.1 p.2.1 (h.2.2.2.symm.trans p.2.2.2)
      rw [eq]
    exact (order p h gt).1.symm
  by_cases he : τ.d x = τ.d y
  · refine ⟨o,⟨fun i j p ↦ by rw [(sign p).mp he],?_⟩⟩
    intro i j k l p q
    rcases lt_trichotomy i k with lt|rfl|gt
    · have := (order p q lt).2.1 ((sign p).mp he)
      unfold Before; split <;> omega
    · rw [ht p.2.1 q.2.1 (p.2.2.2.symm.trans q.2.2.2)]
      simp [Before]
    have := (order q p gt).2.1 ((sign q).mp he)
    unfold Before; split <;> omega
  have neg {i j} (p : Contact τ S T i j) := mt (sign p).mpr he
  refine ⟨-o,⟨fun i j p ↦ by rw [disjointWitnesses_aux_opposite _ _ (neg p),neg_mul_neg],?_⟩⟩
  intro i j k l p q
  rcases lt_trichotomy i k with lt|rfl|gt
  · have := (order p q lt).2.2 (neg p)
    rcases Int.units_eq_one_or o with h|h <;> simp [Before,h] <;> omega
  · rw [ht p.2.1 q.2.1 (p.2.2.2.symm.trans q.2.2.2)]
    simp [Before]
  have := (order q p gt).2.2 (neg q)
  rcases Int.units_eq_one_or o with h|h <;> simp [Before,h] <;> omega

theorem orderlyContacts_aux_inherit (τ : EulerTour H' C) {𝓣 U}
    (ht : Tracks τ 𝓣) (ref : Refines τ U 𝓣) {S T} (hs : S ∈ U) (ht' : T ∈ U)
    {x y z w} (off : OffendingPair τ S T x y z w) :
    ∃ A ∈ 𝓣, ∃ B ∈ 𝓣, A ≠ B ∧ OffendingPair τ A B x y z w := by
  obtain ⟨A,ha,sa⟩ := ref.2 S hs
  obtain ⟨B,hb,sb⟩ := ref.2 T ht'
  obtain ⟨⟨hx,hy,ne,v⟩,⟨hz,hw,k,u⟩,h⟩ := off
  refine ⟨A,ha,B,hb,?_,⟨sa hx,sb hy,ne,v⟩,⟨sa hz,sb hw,k,u⟩,h⟩
  rintro rfl
  exact ne ((ht.1 _ ha).2.2 (sa hx) (sb hy) v)

theorem orderlyContacts_aux_refine (τ : EulerTour H' C) {𝓣 U}
    (ht : Tracks τ 𝓣) (ho : Orderly τ 𝓣) (ref : Refines τ U 𝓣) : Orderly τ U := by
  intro S hs T ht' _
  have no : ∀ x y z w, ¬ OffendingPair τ S T x y z w := by
    intro x y z w off
    obtain ⟨A,ha,B,hb,ne,bad⟩ := orderlyContacts_aux_inherit τ ht ref hs ht' off
    exact (ho A ha B hb ne).1 _ _ _ _ bad
  exact ⟨no,orderlyContacts_aux_compatible τ (ref.1.1 _ hs).2.2 (ref.1.1 _ ht').2.2 no⟩

end
end GroupOptimization.DeltaModularIP
end
