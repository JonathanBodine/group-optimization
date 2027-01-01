import GeneralDeltaChallenges.Paper6Exchange
import GroupOptimization.GroupConstrainedIP.Lemmas.Columns.Expanding
import GroupOptimization.Graphic.GridProgram

/-! # Deleting equal-prefix intervals

Work on at most n|G| slots. The stopping bound uses the size of the
subgroup containing the labels. In particular it applies to the image
without computing that subgroup. -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Prune

open Matrix Polyhedra IP GroupSFM GroupSFM.Machine Finset
open scoped Classical

variable {G : Type} [AddCommGroup G] {k : ℕ} (a : Fin k → G)

def upto (S : Finset (Fin k)) (i : Fin k) := S.filter (· ≤ i)

def clip (S : Finset (Fin k)) (i j : Fin k) :=
  if i < j then upto S j \ upto S i else upto S j

theorem clip_subset (S : Finset (Fin k)) (i j : Fin k) : clip S i j ⊆ S := by
  rw [clip]
  split
  · exact sdiff_subset.trans (filter_subset ..)
  exact filter_subset ..

theorem endpoint {S : Finset (Fin k)} (i : Fin k) {j : Fin k} (hj : j ∈ S) :
    j ∈ clip S i j := by
  rw [clip]
  split
  · rename_i h
    simp [upto,hj,h.not_ge]
  simp [upto,hj]

def free (S : Finset (Fin k)) (i j : Fin k) : Prop :=
  j ∈ S ∧ ∑ t ∈ clip S i j, a t = 0

def trial (S : Finset (Fin k)) :=
  if h : ∃ i j, free a S i j then S \ clip S (pick h) (pick (pick_spec h)) else S

def slim (S : Finset (Fin k)) : ℕ → Finset (Fin k)
  | 0 => S
  | n+1 => trial a (slim S n)

theorem trial_ok (S : Finset (Fin k)) :
    trial a S ⊆ S ∧ ∑ i ∈ trial a S, a i = ∑ i ∈ S, a i := by
  rw [trial]
  split
  · rename_i h
    refine ⟨sdiff_subset,?_⟩
    rw [sum_sdiff_eq_sub (clip_subset _ _ _),(pick_spec (pick_spec h)).2,sub_zero]
  exact ⟨Subset.rfl,rfl⟩

theorem trial_drop (S : Finset (Fin k)) (h : ∃ i j, free a S i j) :
    (trial a S).card < S.card := by
  have e := pick_spec (pick_spec h)
  rw [trial,dite_eq_left h]
  apply card_lt_card
  exact ⟨sdiff_subset,fun bad ↦ (mem_sdiff.mp (bad e.1)).2 (endpoint _ e.1)⟩

theorem slim_ok (S : Finset (Fin k)) (n : ℕ) :
    slim a S n ⊆ S ∧ ∑ i ∈ slim a S n, a i = ∑ i ∈ S, a i := by
  induction n with
  | zero => exact ⟨Subset.rfl,rfl⟩
  | succ n ih =>
    have t := trial_ok a (slim a S n)
    exact ⟨t.1.trans ih.1,t.2.trans ih.2⟩

theorem slack (S : Finset (Fin k)) (n : ℕ)
    (h : ∃ i j, free a (slim a S n) i j) :
    (slim a S n).card + n ≤ k := by
  induction n with
  | zero => simpa [slim] using card_le_univ S
  | succ n ih =>
    rw [slim] at h ⊢
    by_cases h' : ∃ i j, free a (slim a S n) i j
    · have t := trial_drop a _ h'
      have p := ih h'
      omega
    rw [trial,dite_eq_right h'] at h
    exact (h' h).elim

theorem final (S : Finset (Fin k)) : ¬ ∃ i j, free a (slim a S k) i j := by
  intro h
  have t := slack a S k h
  obtain ⟨i,j,h⟩ := h
  have p := card_pos.mpr (show (slim a S k).Nonempty from ⟨j,h.1⟩)
  omega

theorem short [Finite G] (H : AddSubgroup G) (ha : ∀ i, a i ∈ H)
    (S : Finset (Fin k)) : (slim a S k).card < Nat.card H := by
  let _ := Fintype.ofFinite G
  let T := slim a S k
  let f (i : Fin k) := ∑ t ∈ upto T i, a t
  have ne (i) (hi : i ∈ T) : f i ≠ 0 := by
    intro e
    exact final a S ⟨i,i,hi,by simpa [clip] using e⟩
  have neq (i j : Fin k) (hj : j ∈ T) (h : i < j) : f i ≠ f j := by
    intro e
    have sub : upto T i ⊆ upto T j := fun t ht ↦ mem_filter.mpr
      ⟨(mem_filter.mp ht).1, ((mem_filter.mp ht).2).trans h.le⟩
    apply final a S
    refine ⟨i,j,hj,?_⟩
    rw [clip,ite_eq_left h,sum_sdiff_eq_sub sub]
    exact sub_eq_zero.mpr e.symm
  have inj : Set.InjOn f T := by
    intro i hi j hj e
    exact le_antisymm (le_of_not_gt (fun h ↦ neq j i hi h e.symm))
      (le_of_not_gt (fun h ↦ neq i j hj h e))
  have sub : T.image f ⊂ (H : Set G).toFinset := by
    constructor
    · intro x hx
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      exact Set.mem_toFinset.mpr (H.sum_mem fun j _ ↦ ha j)
    intro hsub
    obtain ⟨i,hi,eq⟩ := mem_image.mp (hsub (Set.mem_toFinset.mpr H.zero_mem))
    exact ne i hi eq
  have c := card_lt_card sub
  rw [card_image_of_injOn inj, Set.toFinset_card] at c
  rw [← Nat.card_eq_fintype_card] at c
  exact c

end GroupOptimization.GeneralDeltaIP.Paper.S6.Prune
