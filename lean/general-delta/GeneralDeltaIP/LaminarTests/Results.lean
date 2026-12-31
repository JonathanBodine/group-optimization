import GeneralDeltaChallenges.LaminarTests
import GeneralDeltaIP.InterpolationCounts.Results

/-! # Small sets of tests for rows and columns -/

namespace GroupOptimization.GeneralDeltaIP.Laminar

open Relations
open scoped Classical

/-- The ends of one distinguished pair suffice, since a point distinguished
from both ends would give a distinguished triple. -/
theorem twoTests : TwoTests := by
  intro I _ A d sym _ no
  by_cases pair : ∃ x ∈ A, ∃ y ∈ A, d x y
  · obtain ⟨x,hx,y,hy,xy⟩ := pair
    refine ⟨{x,y},Set.insert_subset hx (Set.singleton_subset_iff.mpr hy),
      (Set.ncard_insert_le _ _).trans (by simp),?_⟩
    intro z hz
    by_cases zx : d z x
    · by_cases zy : d z y
      · exfalso
        refine no ⟨![x,y,z],?_,?_⟩
        · intro a
          fin_cases a <;> first | exact hx | exact hy | exact hz
        intro a b ne
        fin_cases a <;> fin_cases b <;>
          first | exact (ne rfl).elim | exact xy | exact sym _ _ xy | exact zx |
            exact sym _ _ zx | exact zy | exact sym _ _ zy
      exact ⟨y,by simp,zy⟩
    exact ⟨x,by simp,zx⟩
  rcases A.eq_empty_or_nonempty with rfl|⟨x,hx⟩
  · exact ⟨∅,Set.Subset.rfl,by simp,by simp⟩
  exact ⟨{x},Set.singleton_subset_iff.mpr hx,by simp,
    fun z hz ↦ ⟨x,rfl,fun h ↦ pair ⟨z,hz,x,hx,h⟩⟩⟩

private theorem gather {I J : Type} [Fintype I] [Fintype J] (A : Set I)
    (test : I → Set J → Prop)
    (pick : ∀ i ∈ A, ∃ F : Set J, F.ncard ≤ 2 ∧ test i F) :
    ∃ U : Set J, U.ncard ≤ 2 * A.ncard ∧ ∀ i ∈ A, ∃ F ⊆ U, test i F := by
  choose! F small works using pick
  exact ⟨⋃ i ∈ A, F i,(Interpolation.unionBound A F 2 small).trans_eq (Nat.mul_comm ..),
    fun i hi ↦ ⟨F i,Set.subset_iUnion₂_of_subset i hi Set.Subset.rfl,works i hi⟩⟩

private theorem sep_symm {I J : Type} (f : J → Bits I) (A B : Set I)
    (i j : J) (h : separated f A B i j) : separated f A B j i := by
  have rev (S : Set I) (hc : constant (f j - f i) S) : constant (f i - f j) S := by
    rw [← neg_sub]
    exact fun x hx y hy ↦ congrArg Neg.neg (hc x hx y hy)
  exact ⟨fun c ↦ h.1 (rev A c),fun c ↦ h.2 (rev B c)⟩

/-- On an unlinked pair, store at most two rows against which every
shared row fails separation on at least one side. -/
theorem pickRows : PickRows := by
  intro I J _ _ f R P
  let test (t : Set I × Set I) (F : Set J) :=
    ¬linked f R t.1 t.2 → ∀ i ∈ group f R t.1 t.2, ∃ j ∈ F, ¬separated f t.1 t.2 i j
  have pick : ∀ t ∈ P ×ˢ P, ∃ F : Set J, F.ncard ≤ 2 ∧ test t F := by
    rintro ⟨A,B⟩ _
    by_cases h : linked f R A B
    · exact ⟨∅,by simp,fun no ↦ (no h).elim⟩
    obtain ⟨F,_,small,hit⟩ := twoTests (group f R A B) (separated f A B)
      (sep_symm f A B) (fun i _ sep ↦ sep.1 (by rw [sub_self]; exact fun _ _ _ _ ↦ rfl)) h
    exact ⟨F,small,fun _ ↦ hit⟩
  obtain ⟨U,small,cover⟩ := gather _ test pick
  refine ⟨U,by simpa [Set.ncard_prod,pow_two] using small,?_⟩
  intro A ha B hb i hi la lb
  by_contra no
  obtain ⟨F,sub,hit⟩ := cover (A,B) ⟨ha,hb⟩
  obtain ⟨j,hj,fail⟩ := hit no i ⟨hi,la.1,lb.1⟩
  exact fail ⟨la.2 j (sub hj),lb.2 j (sub hj)⟩

private theorem dist_symm {I J : Type} {f : J → Bits I} {S : Set J} {x y : I}
    (h : distinguish f S x y) : distinguish f S y x := by
  obtain ⟨i,hi,ne⟩ := h
  exact ⟨i,hi,ne.symm⟩

/-- Apply the two-test bound to simultaneous distinction by the two
incident groups of each ordered triple of distinct parts. -/
theorem pickCols_of_incident (inc : Incident) : PickCols := by
  intro I J _ _ f R P tw fit
  let test (t : Set I × Set I × Set I) (F : Set I) :=
    t.1 ≠ t.2.1 → t.1 ≠ t.2.2 → t.2.1 ≠ t.2.2 → ∀ x ∈ t.1,
      special f R F t.1 t.2.1 x ∨ special f R F t.1 t.2.2 x
  have pick : ∀ t ∈ P ×ˢ P ×ˢ P, ∃ F : Set I, F.ncard ≤ 2 ∧ test t F := by
    rintro ⟨A,B,C⟩ ⟨ha,hb,hc⟩
    by_cases good : A ≠ B ∧ A ≠ C ∧ B ≠ C
    · let d := fun x y ↦ distinguish f (group f R A B) x y ∧ distinguish f (group f R A C) x y
      have no : ¬∃ u : Fin 3 → I, (∀ a, u a ∈ A) ∧ Pairwise (fun a b ↦ d (u a) (u b)) := by
        rintro ⟨u,mem,pair⟩
        exact inc f R P tw fit A ha B hb C hc good.1 good.2.1 good.2.2 u mem
          (fun _ _ ne ↦ (pair ne).1) (fun _ _ ne ↦ (pair ne).2)
      obtain ⟨F,sub,small,hit⟩ := twoTests A d
        (fun _ _ h ↦ ⟨dist_symm h.1,dist_symm h.2⟩)
        (fun _ _ h ↦ by obtain ⟨_,_,ne⟩ := h.1; exact ne rfl) no
      refine ⟨F,small,?_⟩
      intro _ _ _ x hx
      obtain ⟨y,hy,fail⟩ := hit x hx
      by_cases b : distinguish f (group f R A B) x y
      · exact .inr ⟨y,⟨hy,sub hy⟩,fun c ↦ fail ⟨b,c⟩⟩
      exact .inl ⟨y,⟨hy,sub hy⟩,b⟩
    exact ⟨∅,by simp,fun ab ac bc ↦ (good ⟨ab,ac,bc⟩).elim⟩
  obtain ⟨K,small,cover⟩ := gather _ test pick
  refine ⟨K,by simpa [Set.ncard_prod,pow_succ,Nat.mul_assoc] using small,?_⟩
  intro A ha B hb C hc ab ac bc x hx
  obtain ⟨F,sub,hit⟩ := cover (A,B,C) ⟨ha,hb,hc⟩
  rcases hit ab ac bc x hx with ⟨y,⟨hy,ya⟩,eq⟩|⟨y,⟨hy,ya⟩,eq⟩
  · exact .inl ⟨y,⟨sub hy,ya⟩,eq⟩
  exact .inr ⟨y,⟨sub hy,ya⟩,eq⟩

end GroupOptimization.GeneralDeltaIP.Laminar
