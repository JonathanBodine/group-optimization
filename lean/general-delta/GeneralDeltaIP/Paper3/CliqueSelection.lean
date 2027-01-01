import GeneralDeltaIP.Paper3.CliqueMatch

/-!
# Disjoint representatives and matched-pair readouts
-/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

open Binary Relations Block Clique Function GroupOptimization.GeneralDeltaIP.Flag
open Module (finrank)
open scoped Classical


namespace Kp

variable {I M : Type} [Fintype I] [Fintype M]

theorem inject_members (S : I → Set M) (large : ∀ i, Fintype.card I ≤ (S i).ncard) :
    ∃ f : I → M, Injective f ∧ ∀ i, f i ∈ S i := by
  have hn (i : I) : (S i).Nonempty := by
    have : Nonempty I := ⟨i⟩
    exact (Set.ncard_pos (Set.toFinite _)).mp (Fintype.card_pos.trans_le (large i))
  choose g hg using hn
  have extend (T : Finset I) : ∃ f : I → M, Set.InjOn f T ∧ ∀ i ∈ T, f i ∈ S i := by
    induction T using Finset.induction_on with
    | empty => exact ⟨g,by simp,by simp⟩
    | @insert i T hi ih =>
      obtain ⟨f,hf,mem⟩ := ih
      have hsize : (f '' (T : Set I)).ncard < (S i).ncard := by
        refine lt_of_le_of_lt Set.ncard_image_le ?_
        rw [Set.ncard_coe_finset]
        exact (Finset.card_lt_univ_of_notMem hi).trans_le (large i)
      obtain ⟨x,hx,ne⟩ := Set.exists_mem_notMem_of_ncard_lt_ncard hsize
      let f' (j : I) := if j = i then x else f j
      have same (j) (hj : j ∈ T) : f' j = f j := by
        have n : j ≠ i := fun h ↦ hi (h ▸ hj)
        simp [f',n]
      have diff (j) (hj : j ∈ T) : f' j ≠ f' i := by
        rw [same j hj, show f' i = x by simp [f']]
        exact fun eq ↦ ne ⟨j,hj,eq⟩
      refine ⟨f',?_,?_⟩
      · intro a ha b hb eq
        rcases Finset.mem_insert.mp ha with ha'|ha' <;>
          rcases Finset.mem_insert.mp hb with hb'|hb'
        · exact ha'.trans hb'.symm
        · exact (diff b hb' (eq.symm.trans (congrArg f' ha'))).elim
        · exact (diff a ha' (eq.trans (congrArg f' hb'))).elim
        exact hf ha' hb' (by rwa [same a ha',same b hb'] at eq)
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl|hj
      · simpa [f'] using hx
      rw [same j hj]
      exact mem _ hj
  obtain ⟨f,hf,mem⟩ := extend Finset.univ
  exact ⟨f,fun _ _ e ↦ hf (Finset.mem_univ _) (Finset.mem_univ _) e,
    fun i ↦ mem i (Finset.mem_univ _)⟩

namespace Matching

variable (m : Matching I M)

omit [Fintype M] in
theorem used_card : m.used.ncard ≤ 2 * Fintype.card I := by
  rw [two_mul]
  have bound (f : I → M) : (Set.range f).ncard ≤ Fintype.card I := by
    rw [← Set.image_univ]
    exact le_trans Set.ncard_image_le (by rw [Set.ncard_univ,Nat.card_eq_fintype_card])
  exact (Set.ncard_union_le _ _).trans (Nat.add_le_add (bound _) (bound _))

theorem remaining (z : Bits M) : wt z ≤ 2*Fintype.card I + wt (m.merge z) := by
  let T := support z \ m.used
  have rem : T.ncard ≤ wt (m.merge z) := by
    let f : T → m.Nodes := fun i ↦ Sum.inr ⟨i.val,i.property.2⟩
    have inj : Injective f := by
      intro i j hij
      exact Subtype.ext (by simpa [f] using hij)
    have sub : f '' Set.univ ⊆ support (m.merge z) := by
      rintro _ ⟨i,_,rfl⟩
      exact i.property.1
    have h := Set.ncard_le_ncard sub
    rwa [Set.ncard_image_of_injective _ inj,Set.ncard_univ,Nat.card_coe_set_eq] at h
  have h := Set.ncard_le_ncard (Set.subset_union_left : support z ⊆ support z ∪ m.used)
  rw [← Set.ncard_sdiff_add_ncard] at h
  exact h.trans ((Nat.add_le_add rem m.used_card).trans_eq (Nat.add_comm _ _))

def read (z : Bits M) : Bits M →ₗ[ZMod 2] Bits ↥(support (m.merge z))ᶜ :=
  (restrictCoords (ZMod 2) (support (m.merge z))ᶜ).comp m.merge

theorem outside {z : Bits M} (usedz : m.used ⊆ support z) (x : Bits M) :
    (support x \ support z).ncard ≤ wt (m.read z x) := by
  change _ ≤ wt (restrictCoords (ZMod 2) _ (m.merge x))
  rw [wt_restrict,compl_compl]
  let T := support x \ support z
  let f : T → m.Nodes := fun i ↦ Sum.inr ⟨i.val,fun h ↦ i.property.2 (usedz h)⟩
  have inj : Injective f := by
    intro i j hij
    exact Subtype.ext (by simpa [f] using hij)
  have sub : f '' Set.univ ⊆ support (m.merge x) \ support (m.merge z) := by
    rintro _ ⟨i,_,rfl⟩
    exact ⟨i.property.1,i.property.2⟩
  have h := Set.ncard_le_ncard sub
  rwa [Set.ncard_image_of_injective _ inj,Set.ncard_univ,Nat.card_coe_set_eq] at h

theorem crossings {z : Bits M} (usedz : m.used ⊆ support z) (x : Bits M)
    (f : Fin 5 → I) (inj : Injective f)
    (left : ∀ j, m.a (f j) ∈ support x) (right : ∀ j, m.b (f j) ∉ support x) :
    5 ≤ wt (m.read z x) := by
  change _ ≤ wt (restrictCoords (ZMod 2) _ (m.merge x))
  rw [wt_restrict,compl_compl]
  let g : Fin 5 → m.Nodes := Sum.inl ∘ f
  have sub : g '' Set.univ ⊆ support (m.merge x) \ support (m.merge z) := by
    rintro _ ⟨j,_,rfl⟩
    have hx : x (m.b (f j)) = 0 := not_not.mp (right j)
    have ha : z (m.a (f j)) ≠ 0 := usedz (Or.inl ⟨_,rfl⟩)
    have hb : z (m.b (f j)) ≠ 0 := usedz (Or.inr ⟨_,rfl⟩)
    constructor
    · change x (m.a (f j)) + x (m.b (f j)) ≠ 0
      rw [hx,add_zero]
      exact left j
    exact not_not.mpr ((by decide : ∀ a b : ZMod 2, a ≠ 0 → b ≠ 0 → a+b=0) _ _ ha hb)
  have h := Set.ncard_le_ncard sub
  rwa [Set.ncard_image_of_injective _ (Sum.inl_injective.comp inj),
    Set.ncard_univ,Nat.card_fin] at h

end Matching

end Kp

end GroupOptimization.GeneralDeltaIP.Paper.S3
