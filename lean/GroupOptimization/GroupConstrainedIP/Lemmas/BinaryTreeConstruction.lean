import GroupOptimization.GroupConstrainedIP.Programs.MatrixSeed
import GroupOptimization.Tape.Slices
import GroupOptimization.TU.LaminarTreeAlg
import GroupOptimization.Minimization.AppendArrays
import GroupOptimization.GroupConstrainedIP.Lemmas.BasisMinors
import GroupOptimization.GroupConstrainedIP.Lemmas.Signing.SignProgram

noncomputable section

/-!
# Binary separation and decomposition

## A.1. Searching for a separation

A pair of words prescribes at most three columns per side. The search minimizes
connectivity on unions of atoms, with each marked triangle forming one atom.
The triangle exchange argument shows that these restrictions preserve existence.
-/

namespace GroupOptimization.IP.Near

open Finset

abbrev findingSeparation_aux_Marks (n h : ℕ) := Fin h → Option (Fin n)

variable {n h : ℕ}

/-- Fixed-length words over n indices and one blank symbol. -/
def findingSeparation_aux_words (n : ℕ) : (h : ℕ) → List (findingSeparation_aux_Marks n h)
  | 0 => [Fin.elim0]
  | h + 1 =>
    ((none :: (List.finRange n).map some) ×ˢ findingSeparation_aux_words n h).map
      fun t ↦ Fin.cons t.1 t.2

theorem findingSeparation_aux_mem_words (M : findingSeparation_aux_Marks n h) : M ∈ findingSeparation_aux_words n h := by
  induction h with
  | zero =>
    rw [findingSeparation_aux_words, List.mem_singleton]
    exact Subsingleton.elim _ _
  | succ h ih =>
    rw [findingSeparation_aux_words]
    refine List.mem_map.mpr ⟨(M 0, Fin.tail M), List.mem_product.mpr
      ⟨?_, ih (Fin.tail M)⟩, Fin.cons_self_tail M⟩
    cases M 0 <;> simp

end GroupOptimization.IP.Near

namespace GroupOptimization.IP.Greedy

open Near Finset
variable {p h : ℕ}

/-- Index set encoded by a padded word, ignoring duplicate indices. -/
def findingSeparation_aux_marked (M : findingSeparation_aux_Marks p h) : Finset (Fin p) :=
  univ.filter fun i ↦ ∃ j, M j = some i

theorem findingSeparation_aux_exact_word (T : Finset (Fin p)) (ht : T.card ≤ h) :
    ∃ M ∈ findingSeparation_aux_words p h, findingSeparation_aux_marked M = T := by
  let f := T.orderEmbOfFin rfl
  let M : findingSeparation_aux_Marks p h := fun j ↦ if hj : j.val < T.card then some (f ⟨j.val, hj⟩) else none
  refine ⟨M, findingSeparation_aux_mem_words M, ?_⟩
  ext i
  rw [findingSeparation_aux_marked, mem_filter, and_iff_right (mem_univ _)]
  constructor
  · rintro ⟨j, he⟩
    unfold M at he
    split at he
    · obtain rfl := Option.some.inj he
      exact T.orderEmbOfFin_mem _ _
    contradiction
  intro hi
  have hm : i ∈ Set.range f := by rw [show Set.range f = _ from range_orderEmbOfFin T rfl]; exact hi
  obtain ⟨j, rfl⟩ := hm
  exact ⟨Fin.castLE ht j, by simp [M, j.isLt]⟩

end GroupOptimization.IP.Greedy

namespace GroupOptimization.GroupSFM.Machine

open IP IP.Near

namespace Value

variable {p h : ℕ}

def findingSeparation_aux_slot (a : Option (Fin p)) := (a.map Fin.val).getD p

def findingSeparation_aux_mark (a : Option (Fin p)) := idx (findingSeparation_aux_slot a)

def findingSeparation_aux_marks (M : findingSeparation_aux_Marks p h) := vec h fun j ↦ findingSeparation_aux_mark (M j)

theorem findingSeparation_aux_slot_iff (a : Option (Fin p)) (i : Fin p) : findingSeparation_aux_slot a = i.val ↔ a = some i := by
  cases a with
  | none => simp [findingSeparation_aux_slot, i.isLt.ne']
  | some j => simp [findingSeparation_aux_slot, Fin.ext_iff]

end Value

namespace Run

variable {Ω : Type*} {E : Env Ω} {p : Ω → ℕ} {h : ℕ}
  {a : ∀ u, Option (Fin (p u))} {M : ∀ u, findingSeparation_aux_Marks (p u) h}

theorem findingSeparation_aux_prependMark (ha : SP E (fun u ↦ .findingSeparation_aux_mark (a u)))
    (hm : SP E (fun u ↦ .findingSeparation_aux_marks (M u))) :
    SP E (fun u ↦ .findingSeparation_aux_marks (Fin.cons (a u) (M u))) := by
  have ht := hm.congr fun u ↦ (Value.list_fn Value.findingSeparation_aux_mark (M u)).symm
  exact (ht.cons ha).congr fun u ↦ by rw [← List.ofFn_cons, Value.list_fn]; rfl

theorem findingSeparation_aux_optionalIndices (hp : SP E (fun u ↦ .idx (p u))) :
    SP E (fun u ↦ .list Value.findingSeparation_aux_mark (none :: (List.finRange (p u)).map some)) := by
  have h : SP E (fun u ↦ .list Value.findingSeparation_aux_mark ((List.finRange (p u)).map some)) :=
    hp.finRange.listMap (f := fun _ ↦ some) (d := fun _ ↦ Value.findingSeparation_aux_mark) fun _ _ ha ↦ ha
  exact h.cons hp

theorem findingSeparation_aux_guessWords (hp : SP E (fun u ↦ .idx (p u))) (h : ℕ) :
    SP E (fun u ↦ .list Value.findingSeparation_aux_marks (Near.findingSeparation_aux_words (p u) h)) := by
  induction h with
  | zero =>
    have hz : SP E (fun u ↦ .findingSeparation_aux_marks (Fin.elim0 : findingSeparation_aux_Marks (p u) 0)) :=
      (zero E).vec fun F _ _ ↦ (arg F).congr fun j ↦ Fin.elim0 j.2
    exact hz.singleton (a := fun u ↦ (Fin.elim0 : findingSeparation_aux_Marks (p u) 0))
      (e := fun _ ↦ Value.findingSeparation_aux_marks)
  | succ h ih =>
    exact (hp.findingSeparation_aux_optionalIndices.product ih).listMap (B := fun u ↦ findingSeparation_aux_Marks (p u) (h+1))
      (f := fun _ t ↦ Fin.cons t.1 t.2) (d := fun _ ↦ Value.findingSeparation_aux_marks)
      fun _ _ ht ↦ ht.fst.findingSeparation_aux_prependMark ht.snd

theorem findingSeparation_aux_markedRows (hp : SP E (fun u ↦ .idx (p u))) (hm : SP E (fun u ↦ .findingSeparation_aux_marks (M u))) :
    SP E (fun u ↦ .mask (Greedy.findingSeparation_aux_marked (M u))) := by
  refine hp.mask fun D l hi ↦ ?_
  have hx := (hm.len.pull l).any (R := fun i j ↦ M i.1 j = some i.2) (by
    intro F r hj
    have hv := (hm.pull (r.trans l)).get (i := fun j ↦ j.2) hj
    exact (hv.eq (hi.pull r)).iff fun _ ↦ Value.findingSeparation_aux_slot_iff _ _)
  exact hx.iff fun _ ↦ by simp [Greedy.findingSeparation_aux_marked]

end Run
end GroupOptimization.GroupSFM.Machine

namespace GroupOptimization.findingSeparation_aux_search

open BinaryMatroids TriangleSums Set
open private TriangleSums.Cut TriangleSums.Cut.swap TriangleSums.Cut.move TriangleSums.Stable TriangleSums.Settled
  TriangleSums.settle TriangleSums.unsplit_one TriangleSums.rank_le_card from GroupOptimization.TU.TriangleUnsplitting

variable {α : Type} [Fintype α] {M : Matroid α} {X Y : Set α} {k : ℕ}

/-- Rank is unrestricted for the first stage, including singleton loops. -/
def Side (M : Matroid α) (k : ℕ) (X : Set α) :=
  X.Nonempty ∧ (0 < k → k < rank M X)

def Split (M : Matroid α) (k : ℕ) (X : Set α) :=
  X ⊆ M.E ∧ Side M k X ∧ Side M k (M.E \ X) ∧ connectivity M X = k

def Earlier (M : Matroid α) (k : ℕ) :=
  ∀ j < k, ∀ X, ¬ Split M j X

omit [Fintype α] in
theorem Side.findingSeparation_aux_weaken (h : Side M k X) {j : ℕ} (hj : j ≤ k) : Side M j X :=
  ⟨h.1,fun hp ↦ hj.trans_lt (h.2 (hp.trans_le hj))⟩

theorem Side.findingSeparation_aux_mono (h : Side M k X) (he : X ⊆ Y) : Side M k Y :=
  ⟨h.1.mono he,fun hk ↦ (h.2 hk).trans_le (rank_mono M he)⟩

theorem Side.findingSeparation_aux_of_rank (h : k < rank M X) : Side M k X :=
  ⟨(ncard_pos X.toFinite).mp (by have := TriangleSums.rank_le_card M X; omega),fun _ ↦ h⟩

omit [Fintype α] in
theorem Earlier.findingSeparation_aux_floor (h : Earlier M k) (hx : X ⊆ M.E) (hl : Side M k X)
    (hr : Side M k (M.E \ X)) : k ≤ connectivity M X := by
  by_contra! hc
  exact h _ hc _ ⟨hx,hl.findingSeparation_aux_weaken hc.le,hr.findingSeparation_aux_weaken hc.le,rfl⟩

theorem Split.findingSeparation_aux_swap (h : Split M k X) : Split M k (M.E \ X) := by
  refine ⟨sdiff_subset,h.2.2.1,?_,?_⟩
  · rw [sdiff_sdiff_cancel_left h.1]; exact h.2.1
  exact (connectivityLaws M X h.1).1.trans h.2.2.2

private def Good (M : Matroid α) (k : ℕ) (X Y : Set α) :=
  rank M X + rank M Y = rank M M.E + k ∧ k < rank M X ∧ k < rank M Y

omit [Fintype α] in
private theorem Good.findingSeparation_aux_swap (h : Good M k X Y) : Good M k Y X :=
  ⟨(Nat.add_comm ..).trans h.1,h.2.2,h.2.1⟩

private theorem findingSeparation_aux_stable (hk : 0 < k) (h : Earlier M k) : TriangleSums.Stable M (Good M k) := by
  intro X Y hc hg a ha he
  have hn := TriangleSums.Cut.move hc ha
  have hm := rank_mono M (sdiff_subset : Y \ {a} ⊆ Y)
  have hr : rank M Y ≤ rank M (Y \ {a}) + 1 := by
    have hs := rank_submod M (Y \ {a}) {a}
    rw [sdiff_union_of_subset (singleton_subset_iff.mpr ha)] at hs
    have hu := TriangleSums.rank_le_card M {a}
    rw [ncard_singleton] at hu
    omega
  obtain ⟨hs,hl,hy⟩ := hg
  have hv : k ≤ connectivity M (insert a X) := by
    by_contra! hm'
    refine h _ hm' _ ⟨hn.1,.findingSeparation_aux_of_rank (by omega),?_,rfl⟩
    rw [← hn.2]
    exact .findingSeparation_aux_of_rank (by omega)
  rw [connectivity,← hn.2,he] at hv
  unfold Good
  omega

/-- Unrestricted and marked searches have the same existence criterion. -/
theorem findingSeparation_aux_settled {S : Set (Set α)} (h : Earlier M k) (hs : IsVirtualSeparatorFamily M S)
    (hx : Split M k X) : ∃ U, Split M k U ∧ Unsplit M S U := by
  by_cases hk : 0 < k
  · have hg : Good M k X (M.E \ X) := by
      refine ⟨?_,hx.2.1.2 hk,hx.2.2.1.2 hk⟩
      have hc := hx.2.2.2
      unfold connectivity at hc
      omega
    have hm := findingSeparation_aux_stable hk h
    obtain ⟨U,V,⟨hu,rfl⟩,⟨e,l,r⟩,hv⟩ := TriangleSums.settle (Good M k) hm
      (fun U V hUV hp a ha he ↦ (hm U V hUV hp.findingSeparation_aux_swap a ha he).findingSeparation_aux_swap)
      ⟨hx.1,rfl⟩ hg hs
    exact ⟨U,⟨hu,.findingSeparation_aux_of_rank l,.findingSeparation_aux_of_rank r,by rw [connectivity,e]; omega⟩,hu,hv⟩
  refine ⟨X,hx,TriangleSums.unsplit_one hs ⟨hx.1,(ncard_pos X.toFinite).mpr hx.2.1.1,
    (ncard_pos (M.E \ X).toFinite).mpr hx.2.2.1.1,?_⟩⟩
  rw [hx.2.2.2]
  omega

end GroupOptimization.findingSeparation_aux_search

namespace GroupOptimization.findingSeparation_aux_search

open BinaryMatroids TriangleSums Set

variable {n k : ℕ} {M : Matroid (Fin n)} {a : Fin n → Fin n} {X : Set (Fin n)}

def Whole (a : Fin n → Fin n) (X : Set (Fin n)) :=
  ∀ i j, a i = a j → i ∈ X → j ∈ X

def Marked (M : Matroid (Fin n)) (a : Fin n → Fin n) :=
  ∀ i j, a i = a j → i ≠ j →
    (a ⁻¹' {a i}).ncard = 3 ∧ M.IsCircuit (a ⁻¹' {a i})

def triangles (a : Fin n → Fin n) : Set (Set (Fin n)) :=
  {T | ∃ i j, a i = a j ∧ i ≠ j ∧ T = a ⁻¹' {a i}}

theorem findingSeparation_aux_family (h : Marked M a) : IsVirtualSeparatorFamily M (triangles a) := by
  constructor
  · rintro _ ⟨i,j,_,_,rfl⟩ _ ⟨u,v,_,_,rfl⟩ hne
    apply disjoint_left.mpr
    intro w hi hu
    have he := (show a w = a i from hi).symm.trans (show a w = a u from hu)
    exact hne (he ▸ rfl)
  · rintro _ ⟨i,j,he,hn,rfl⟩
    exact ⟨(h i j he hn).2.subset_ground,.inr (h i j he hn)⟩

theorem findingSeparation_aux_unrestricted (hp : Earlier M k) (h : Marked M a) (hx : Split M k X) :
    ∃ U, Split M k U ∧ Whole a U := by
  obtain ⟨U,hu,_,hs⟩ := findingSeparation_aux_settled hp (findingSeparation_aux_family h) hx
  refine ⟨U,hu,fun i j e hi ↦ ?_⟩
  by_cases hij : i = j
  · exact hij ▸ hi
  rcases hs _ ⟨i,j,e,hij,rfl⟩ (h i j e hij).1 with hl | hr
  · exact hl e.symm
  exact False.elim ((hr (show i ∈ a ⁻¹' {a i} from rfl)).2 hi)

end GroupOptimization.findingSeparation_aux_search

namespace GroupOptimization.findingSeparation_aux_search

open BinaryMatroids Set

variable {n k : ℕ} {M : Matroid (Fin n)} {a : Fin n → Fin n}
  {X : Set (Fin n)} {L R : Finset (Fin n)}

theorem findingSeparation_aux_anchor (a : Fin n → Fin n) (hk : k ≤ 2) (hs : X ⊆ M.E) (h : Side M k X) :
    ∃ D : Finset (Fin n), D.card ≤ 3 ∧ (D : Set (Fin n)) ⊆ a '' X ∧
      Side M k (a ⁻¹' (D : Set (Fin n))) := by
  classical
  by_cases hp : 0 < k
  · obtain ⟨I,hI⟩ := M.exists_isBasis X hs
    have hle : k+1 ≤ I.ncard := (h.2 hp).trans_eq (congrArg ENat.toNat hI.eRk_eq_encard)
    obtain ⟨J,hj,_,he⟩ := exists_subset_ncard_eq hle
    have hr := indep_iff_rank.mp (hI.indep.subset hj)
    refine ⟨(a '' J).toFinset,?_,?_,?_⟩
    · rw [← ncard_eq_toFinset_card']
      exact ((ncard_image_le (toFinite J)).trans_eq he).trans (by omega)
    · rw [coe_toFinset]
      exact image_mono (hj.trans hI.subset)
    · rw [coe_toFinset]
      exact (Side.findingSeparation_aux_of_rank (by omega : k < rank M J)).findingSeparation_aux_mono (subset_preimage_image a J)
  obtain ⟨i,hi⟩ := h.1
  exact ⟨{a i},by simp,by simpa using mem_image_of_mem a hi,⟨i,by simp⟩,fun h ↦ (hp h).elim⟩

def shore (a : Fin n → Fin n) (L R D : Finset (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ a i ∈ L ∨ (a i ∈ D ∧ a i ∉ R)

@[simp] theorem findingSeparation_aux_mem_shore (a : Fin n → Fin n) (L R D : Finset (Fin n)) (i) :
    i ∈ shore a L R D ↔ a i ∈ L ∨ (a i ∈ D ∧ a i ∉ R) := by simp [shore]

theorem findingSeparation_aux_whole (D : Finset (Fin n)) : Whole a ↑(shore a L R D) := by
  intro i j e
  simp [e]

theorem findingSeparation_aux_inter (D E : Finset (Fin n)) :
    shore a L R (D ∩ E) = shore a L R D ∩ shore a L R E := by
  ext
  simp only [findingSeparation_aux_mem_shore,Finset.mem_inter]
  tauto

theorem findingSeparation_aux_union (D E : Finset (Fin n)) :
    shore a L R (D ∪ E) = shore a L R D ∪ shore a L R E := by
  ext
  simp only [findingSeparation_aux_mem_shore,Finset.mem_union]
  tauto

theorem findingSeparation_aux_anchors (hE : M.E = univ) (hk : k ≤ 2) (hx : Split M k X) (hw : Whole a X) :
    ∃ L R : Finset (Fin n), L.card ≤ 3 ∧ R.card ≤ 3 ∧
      (∃ D, ↑(shore a L R D) = X) ∧ ∀ D,
        Side M k ↑(shore a L R D) ∧ Side M k (M.E \ ↑(shore a L R D)) := by
  classical
  obtain ⟨L,hl,hi,hs⟩ := findingSeparation_aux_anchor a hk hx.1 hx.2.1
  obtain ⟨R,hr,hj,ht⟩ := findingSeparation_aux_anchor a hk sdiff_subset hx.2.2.1
  have dc : Disjoint (a '' X) (a '' (M.E \ X)) := by
    rw [Set.disjoint_left]
    rintro _ ⟨i,hx,rfl⟩ ⟨j,hy,e⟩
    exact hy.2 (hw i j e.symm hx)
  refine ⟨L,R,hl,hr,⟨(a '' X).toFinset,?_⟩,fun D ↦
    ⟨hs.findingSeparation_aux_mono (fun i h ↦ (findingSeparation_aux_mem_shore ..).mpr (.inl h)),ht.findingSeparation_aux_mono ?_⟩⟩
  · ext i
    simp only [Finset.mem_coe,findingSeparation_aux_mem_shore,mem_toFinset]
    constructor
    · rintro (hl|⟨he,_⟩)
      · obtain ⟨j,hj,e⟩ := hi hl
        exact hw j i e hj
      obtain ⟨j,hj,e⟩ := he
      exact hw j i e hj
    · intro hx
      have h := mem_image_of_mem a hx
      exact .inr ⟨h,fun hc ↦ Set.disjoint_left.mp dc h (hj hc)⟩
  intro i h
  refine ⟨hE ▸ mem_univ _,fun e ↦ ?_⟩
  rcases (findingSeparation_aux_mem_shore ..).mp e with h' | ⟨_,h'⟩
  · exact Set.disjoint_left.mp dc (hi h') (hj h)
  exact h' h

end GroupOptimization.findingSeparation_aux_search

namespace GroupOptimization.findingSeparation_aux_search

open BinaryMatroids GroupSFM IP.Greedy IP.Near
open scoped Classical

noncomputable section

variable {n k : ℕ} {M : Matroid (Fin n)} {a : Fin n → Fin n}
  {X : Set (Fin n)} {L R : Finset (Fin n)}

def score (M : Matroid (Fin n)) (a : Fin n → Fin n) (L R D : Finset (Fin n)) : ℚ :=
  connectivity M ↑(shore a L R D)

theorem findingSeparation_aux_submodular (hE : M.E = Set.univ) (D F : Finset (Fin n)) :
    score M a L R (D ∩ F) + score M a L R (D ∪ F) ≤
      score M a L R D + score M a L R F := by
  simp only [score,findingSeparation_aux_inter,findingSeparation_aux_union,Finset.coe_inter,Finset.coe_union]
  rw [add_comm]
  have findingSeparation_aux_full (U : Set (Fin n)) : U ⊆ M.E := hE.symm ▸ Set.subset_univ _
  have h := (connectivityLaws M _ (findingSeparation_aux_full ↑(shore a L R D))).2.2 _ (findingSeparation_aux_full ↑(shore a L R F))
  exact_mod_cast h

abbrev Pair (n : ℕ) := findingSeparation_aux_Marks n 3 × findingSeparation_aux_Marks n 3

def pairs (n : ℕ) : List (Pair n) := findingSeparation_aux_words n 3 ×ˢ findingSeparation_aux_words n 3

def trial (M : Matroid (Fin n)) (a : Fin n → Fin n) (p : Pair n) : Finset (Fin n) :=
  let L := findingSeparation_aux_marked p.1
  let R := findingSeparation_aux_marked p.2
  shore a L R (Schrijver.solve n (score M a L R))

def list (M : Matroid (Fin n)) (a : Fin n → Fin n) :=
  (pairs n).map (trial M a)

theorem findingSeparation_aux_complete (hE : M.E = Set.univ) (hk : k ≤ 2) (hp : Earlier M k)
    (ha : Marked M a) (hx : Split M k X) : ∃ U ∈ list M a, Split M k U := by
  obtain ⟨Y,hy,hw⟩ := findingSeparation_aux_unrestricted hp ha hx
  obtain ⟨L,R,hl,hr,⟨D,hd⟩,hs⟩ := findingSeparation_aux_anchors hE hk hy hw
  obtain ⟨l,ht,rfl⟩ := findingSeparation_aux_exact_word L hl
  obtain ⟨r,hu,rfl⟩ := findingSeparation_aux_exact_word R hr
  let F := Schrijver.solve n (score M a (findingSeparation_aux_marked l) (findingSeparation_aux_marked r))
  let U := shore a (findingSeparation_aux_marked l) (findingSeparation_aux_marked r) F
  have hi := Schrijver.correct n (score M a (findingSeparation_aux_marked l) (findingSeparation_aux_marked r))
    (findingSeparation_aux_submodular hE) D
  unfold score at hi
  rw [hd,hy.2.2.2] at hi
  have hv : connectivity M U ≤ k := by exact_mod_cast hi
  have hm : (U : Set (Fin n)) ⊆ M.E := hE.symm ▸ Set.subset_univ _
  exact ⟨U,List.mem_map.mpr ⟨(l,r),List.mem_product.mpr ⟨ht,hu⟩,rfl⟩,
    hm,(hs F).1,(hs F).2,hv.antisymm (hp.findingSeparation_aux_floor hm (hs F).1 (hs F).2)⟩

def first (M : Matroid (Fin n)) (k : ℕ) (xs : List (Finset (Fin n))) : Finset (Fin n) :=
  (xs.find? fun X : Finset (Fin n) ↦ decide (Split M k X)).getD ∅

def search (M : Matroid (Fin n)) (a : Fin n → Fin n) (k : ℕ) := first M k (list M a)

def Answer (M : Matroid (Fin n)) (a : Fin n → Fin n) (k : ℕ) (X : Finset (Fin n)) :=
  (Split M k X ∧ Whole a X) ∨ X = ∅ ∧ ∀ U, ¬ Split M k U

theorem findingSeparation_aux_answer (hE : M.E = Set.univ) (hk : k ≤ 2) (hp : Earlier M k)
    (ha : Marked M a) : Answer M a k (search M a k) := by
  unfold search first
  cases h : (list M a).find? fun X : Finset (Fin n) ↦ decide (Split M k X) with
  | some D =>
    have he := List.find?_some h
    refine Or.inl ⟨of_decide_eq_true he,?_⟩
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some h)
    exact findingSeparation_aux_whole _
  | none =>
    refine Or.inr ⟨rfl,fun U hu ↦ ?_⟩
    obtain ⟨Y,hy,he⟩ := findingSeparation_aux_complete hE hk hp ha hu
    exact (List.find?_eq_none.mp h _ hy) (decide_eq_true he)

end

end GroupOptimization.findingSeparation_aux_search

namespace GroupOptimization

open Polyhedra Matrix

namespace findingSeparation_aux_search

variable {p n : ℕ} {A : Mat ℤ p n}

abbrev binary (A : Mat ℤ p n) := A.map (Int.castRingHom (ZMod 2))

noncomputable def columnMatroid (A : Mat ℤ p n) :=
  (BinaryMatroids.exists_column_matroid (binary A) Set.univ).exists.choose

@[simp] theorem findingSeparation_aux_ground (A : Mat ℤ p n) : (columnMatroid A).E = Set.univ :=
  (BinaryMatroids.exists_column_matroid (binary A) Set.univ).exists.choose_spec.1

theorem findingSeparation_aux_rep (A : Mat ℤ p n) : BinaryMatroids.Represents (binary A) (columnMatroid A) :=
  (BinaryMatroids.exists_column_matroid (binary A) Set.univ).exists.choose_spec.2

theorem findingSeparation_aux_rational_rep (hu : TotallyUnimodular A) :
    BinaryMatroids.Represents (overQ A) (columnMatroid A) :=
  (BinaryMatroids.tuReduction _ A hu _).mpr (findingSeparation_aux_rep A)

theorem findingSeparation_aux_selected_rank (hu : TotallyUnimodular A) (X : Finset (Fin n)) :
    ((overQ A).submatrix id (X.orderEmbOfFin rfl)).rank = BinaryMatroids.rank (columnMatroid A) X := by
  rw [rank_eq_finrank_span_cols,BinaryMatroids.rank_columns (findingSeparation_aux_rational_rep hu) (by simp)]
  have he : Set.range ((overQ A).submatrix id (X.orderEmbOfFin rfl)).col =
      (overQ A).col '' (X : Set (Fin n)) := by
    change Set.range ((overQ A).col ∘ X.orderEmbOfFin rfl) = _
    rw [Set.range_comp,Finset.range_orderEmbOfFin]
  rw [he]

theorem findingSeparation_aux_other (A : Mat ℤ p n) (X : Finset (Fin n)) :
    (columnMatroid A).E \ (X : Set (Fin n)) = (↑Xᶜ : Set (Fin n)) := by
  ext
  simp

end findingSeparation_aux_search

namespace GroupSFM.Machine.Run

open GroupOptimization.findingSeparation_aux_search BinaryMatroids
open scoped Classical

variable {Ω : Type*} {E : Env Ω} {p n k : Ω → ℕ}
  {A : ∀ u, Mat ℤ (p u) (n u)} {X : ∀ u, Finset (Fin (n u))}

theorem findingSeparation_aux_otherShore (hx : SP E (fun u ↦ .mask (X u))) :
    SP E (fun u ↦ .mask (X u)ᶜ) :=
  hx.len.mask fun _ l hi ↦ ((hx.pull l).mem hi).neg.iff fun _ ↦ Finset.mem_compl.symm

variable (ha : SP E (fun u ↦ .mat (overQ (A u)))) (hu : ∀ u, TotallyUnimodular (A u))
  (hx : SP E (fun u ↦ .mask (X u)))

include ha hu hx

theorem findingSeparation_aux_cutRank : SP E (fun u ↦ .idx (BinaryMatroids.rank (columnMatroid (A u)) (X u))) :=
  (ha.pickColumns (hx.orderedIndices (fun _ ↦ rfl))).matrixRank.congr
    fun u ↦ congrArg Value.idx (findingSeparation_aux_selected_rank (hu u) _)

theorem findingSeparation_aux_cutValue : SP E (fun u ↦ .idx (connectivity (columnMatroid (A u)) (X u))) := by
  have h := (ha.findingSeparation_aux_cutRank hu hx).add (ha.findingSeparation_aux_cutRank hu hx.findingSeparation_aux_otherShore)
  exact (h.sub (ha.findingSeparation_aux_cutRank hu hx.len.univ)).congr fun u ↦ by
    rw [connectivity,findingSeparation_aux_other,findingSeparation_aux_ground,Finset.coe_univ]

theorem findingSeparation_aux_stageSide (hk : SP E (fun u ↦ .idx (k u))) :
    SP E (fun u ↦ .bit (decide (Side (columnMatroid (A u)) (k u) (X u)))) :=
  (((zero E).lt hx.card).conj (((zero E).lt hk).imp (hk.lt (ha.findingSeparation_aux_cutRank hu hx)))).iff
    fun _ ↦ by simp [Side,Finset.card_pos]

theorem findingSeparation_aux_stageSplit (hk : SP E (fun u ↦ .idx (k u))) :
    SP E (fun u ↦ .bit (decide (Split (columnMatroid (A u)) (k u) (X u)))) :=
  ((ha.findingSeparation_aux_stageSide hu hx hk).conj
    ((ha.findingSeparation_aux_stageSide hu hx.findingSeparation_aux_otherShore hk).conj
    ((ha.findingSeparation_aux_cutValue hu hx).eq hk))).iff fun _ ↦ by
      rw [Split,findingSeparation_aux_other,findingSeparation_aux_ground,and_iff_right (Set.subset_univ _)]

end GroupSFM.Machine.Run
end GroupOptimization

namespace GroupOptimization.GroupSFM.Machine.Run

open GroupOptimization.findingSeparation_aux_search Polyhedra IP.Greedy
open scoped Classical

variable {Ω : Type*} {E : Env Ω} {p n k : Ω → ℕ}
  {A : ∀ u, Mat ℤ (p u) (n u)} {a : ∀ u, Fin (n u) → Fin (n u)}
  {L R D : ∀ u, Finset (Fin (n u))}

theorem findingSeparation_aux_stageShore (ha : SP E (fun u ↦ .indices fun i ↦ (a u i).val))
    (hl : SP E (fun u ↦ .mask (L u))) (hr : SP E (fun u ↦ .mask (R u)))
    (hd : SP E (fun u ↦ .mask (D u))) :
    SP E (fun u ↦ .mask (shore (a u) (L u) (R u) (D u))) := by
  refine ha.len.mask fun _ l hi ↦ ?_
  have hj := (ha.pull l).indexAt hi
  exact (((hl.pull l).mem hj).disj (((hd.pull l).mem hj).conj
    ((hr.pull l).mem hj).neg)).iff fun _ ↦ (findingSeparation_aux_mem_shore ..).symm

variable (hA : SP E (fun u ↦ .mat (overQ (A u)))) (hu : ∀ u, TotallyUnimodular (A u))
  (ha : SP E (fun u ↦ .indices fun i ↦ (a u i).val))

include hA hu ha

theorem findingSeparation_aux_stageOptimum (hl : SP E (fun u ↦ .mask (L u))) (hr : SP E (fun u ↦ .mask (R u))) :
    SP E (fun u ↦ .mask (Schrijver.solve (n u) (score (columnMatroid (A u)) (a u) (L u) (R u)))) := by
  obtain ⟨_,he⟩ := Evaluates.build (f := fun u ↦ score (columnMatroid (A u)) (a u) (L u) (R u))
    ha.len fun l _ hx ↦ ((hA.pull l).findingSeparation_aux_cutValue (fun _ ↦ hu _)
      ((ha.pull l).findingSeparation_aux_stageShore (hl.pull l) (hr.pull l) hx)).castQ
  exact Schrijver.program ha.len he fun _ ↦ findingSeparation_aux_submodular (findingSeparation_aux_ground _)

theorem findingSeparation_aux_stageTrials :
    SP E (fun u ↦ .list .mask (list (columnMatroid (A u)) (a u))) := by
  have ht := ha.len.findingSeparation_aux_guessWords 3
  refine (ht.product ht).listMap (f := fun u ↦ trial (columnMatroid (A u)) (a u))
    (d := fun _ ↦ Value.mask) ?_
  intro F l hp
  have h := ha.pull l
  have hl := h.len.findingSeparation_aux_markedRows hp.fst
  have hr := h.len.findingSeparation_aux_markedRows hp.snd
  exact h.findingSeparation_aux_stageShore hl hr ((hA.pull l).findingSeparation_aux_stageOptimum (fun _ ↦ hu _) h hl hr)

theorem findingSeparation_aux_stageSearch (hk : SP E (fun u ↦ .idx (k u))) :
    SP E (fun u ↦ .mask (search (columnMatroid (A u)) (a u) (k u))) := by
  refine (hA.findingSeparation_aux_stageTrials hu ha).select
    (g := fun u xs ↦ .mask (first (columnMatroid (A u)) (k u) xs)) ha.len.empty ?_ ?_
  · intro u x xs
    simp only [first,List.find?_cons]
    split
    · exact .inr ⟨le_rfl,le_rfl⟩
    exact .inl rfl
  intro D l x xs hx hy
  have h := (hA.pull l).findingSeparation_aux_stageSplit (fun _ ↦ hu _) hx (hk.pull l)
  refine (h.ite hx hy).congr fun i ↦ ?_
  simp only [first,List.find?_cons]
  split <;> rename_i h <;> simp [h]

end GroupOptimization.GroupSFM.Machine.Run

/-!
## A.2. Representing the two sides

Normalize on a basis that starts in the retained side. The remaining rows
describe the quotient by that side. The support graph in these rows supplies
the third direction in a separation of connectivity two.
-/

namespace GroupOptimization.findingSeparation_aux_search

open Matrix Polyhedra IP GroupConstrainedIP

structure Chart {p n : ℕ} (A : Mat ℤ p n) (r : ℕ) where
  I : Fin r → Fin n
  basis : Resign.Basis A I
  size : (overQ A).rank = r

namespace Pivots

variable {p n r : ℕ} {A : Mat ℤ p n} (F : Chart A r)

def normalized := F.basis.table

def basis := A.submatrix id F.I

def project := F.basis.block⁻¹ * (1 : Mat ℤ p p).submatrix F.basis.row id

def choose (A : Mat ℤ p n) (X : Finset (Fin n)) (hr : (overQ A).rank = r) : Chart A r :=
  ⟨Greedy.order (overQ A)ᵀ X ((rank_transpose _).trans hr),
    (Greedy.order_spec _ _ ((rank_transpose _).trans hr)).2,hr⟩

theorem representingSeparation_aux_tu (hu : TotallyUnimodular A) : TotallyUnimodular (normalized F) :=
  F.basis.tu hu

theorem representingSeparation_aux_reconstruct (hu : TotallyUnimodular A) : basis F * normalized F = A :=
  F.basis.reconstruct hu F.size

theorem representingSeparation_aux_left : project F * A = normalized F := by
  rw [project, Matrix.mul_assoc]
  have he : (1 : Mat ℤ p p).submatrix F.basis.row id * A = F.basis.rows := by
    simpa [Resign.Basis.rows] using
      (Matrix.submatrix_mul (1 : Mat ℤ p p) A F.basis.row id id Function.bijective_id).symm
  rw [he]
  rfl

theorem representingSeparation_aux_picked (hu : TotallyUnimodular A) : (normalized F).submatrix id F.I = 1 := by
  exact nonsing_inv_mul _ (F.basis.invert hu)

theorem representingSeparation_aux_kernel (K : Type) [CommRing K] (hu : TotallyUnimodular A) (x : Vec K n) :
    (A.map (Int.castRingHom K)) *ᵥ x = 0 ↔
    ((normalized F).map (Int.castRingHom K)) *ᵥ x = 0 := by
  constructor
  · intro hx
    rw [← representingSeparation_aux_left, Matrix.map_mul, ← mulVec_mulVec,hx,mulVec_zero]
  · intro hx
    conv => lhs; rw [← representingSeparation_aux_reconstruct F hu]
    rw [Matrix.map_mul, ← mulVec_mulVec,hx,mulVec_zero]

theorem representingSeparation_aux_independence {q : ℕ} {B : Mat ℤ q n}
    (ha : TotallyUnimodular A) (hb : TotallyUnimodular B)
    (h : ∀ x, binary A *ᵥ x = 0 ↔ binary B *ᵥ x = 0) (S : Finset (Fin n)) :
    LinearIndepOn ℚ (overQ Aᵀ) (S : Set (Fin n)) ↔
    LinearIndepOn ℚ (overQ Bᵀ) (S : Set (Fin n)) := by
  let J : S → Fin n := Subtype.val
  let W := (1 : Mat (ZMod 2) n n).submatrix id J
  have he (x : S → ZMod 2) :
      ((binary A).submatrix id J) *ᵥ x = 0 ↔ ((binary B).submatrix id J) *ᵥ x = 0 := by
    have e := h (W *ᵥ x)
    rw [mulVec_mulVec,mulVec_mulVec,show binary A * W = _ from
      mul_submatrix_one (Equiv.refl _) J (binary A),show binary B * W = _ from
      mul_submatrix_one (Equiv.refl _) J (binary B)] at e
    exact e
  change LinearIndependent ℚ ((A.submatrix id J).map (Int.castRingHom ℚ)).col ↔
    LinearIndependent ℚ ((B.submatrix id J).map (Int.castRingHom ℚ)).col
  rw [BinaryMatroids.tu_indep_iff _ (ha.submatrix _ _),BinaryMatroids.tu_indep_iff _ (hb.submatrix _ _)]
  rw [← mulVec_injective_iff,← mulVec_injective_iff]
  change Function.Injective ((binary A).submatrix id J).mulVecLin ↔
    Function.Injective ((binary B).submatrix id J).mulVecLin
  rw [← LinearMap.ker_eq_bot,← LinearMap.ker_eq_bot,
    LinearMap.ker_eq_bot',LinearMap.ker_eq_bot']
  exact forall_congr' fun x ↦ imp_congr_left (he x)

end Pivots
end GroupOptimization.findingSeparation_aux_search

namespace GroupOptimization.findingSeparation_aux_search

open Matrix Polyhedra SignedSums IP
open private SignedSums.rank_with_units from GroupOptimization.TU.SignedFactorization

variable {p n : ℕ} {A : Mat ℤ p n} {X : Finset (Fin n)}

abbrev frame (A : Mat ℤ p n) (X : Finset (Fin n)) := Pivots.choose A X rfl

def table (A : Mat ℤ p n) (X : Finset (Fin n)) := Pivots.normalized (frame A X)

theorem representingSeparation_aux_table_full (X : Finset (Fin n)) (hu : TotallyUnimodular A) :
    FullRowRankTU (table A X) := by
  refine ⟨Pivots.representingSeparation_aux_tu _ hu,SignedSums.rank_with_units _ (frame A X).I ?_⟩
  have h := congrArg (fun M ↦ M.map (Int.castRingHom ℚ)) (Pivots.representingSeparation_aux_picked (frame A X) hu)
  exact h.trans (by simp)

theorem representingSeparation_aux_table_rep (X : Finset (Fin n)) (hu : TotallyUnimodular A) :
    RepresentsAll (table A X) (columnMatroid A) := by
  classical
  refine ⟨findingSeparation_aux_ground A,fun Z hz ↦ ((findingSeparation_aux_rational_rep hu) Z hz).trans ?_⟩
  have hi := Pivots.representingSeparation_aux_independence hu (representingSeparation_aux_table_full X hu).1
    (Pivots.representingSeparation_aux_kernel (frame A X) (ZMod 2) hu) Z.toFinset
  rw [Set.coe_toFinset] at hi
  exact hi

theorem representingSeparation_aux_table_zero (hu : TotallyUnimodular A) (i) (hi : (frame A X).I i ∉ X)
    (j) (hj : j ∈ X) : table A X i j = 0 := by
  let P := overQ (Pivots.project (frame A X))
  let f := dotProductBilin ℚ ℚ (P i)
  have he (c) : f (overQ Aᵀ c) = (table A X i c : ℚ) := by
    have hm : P * overQ A = overQ (table A X) := by
      unfold P table
      rw [← Pivots.representingSeparation_aux_left]
      exact (Matrix.map_mul ..).symm
    exact congrFun (congrFun hm i) c
  have hs : Greedy.span (overQ Aᵀ) X ≤ LinearMap.ker f := by
    rw [← (Greedy.basis_spec _ X).2.2]
    apply Greedy.span_le
    intro c hc
    have hmem := (Greedy.basis_spec (overQ Aᵀ) X).1 hc
    have hr : c ∈ Set.range (frame A X).I := by
      unfold frame Pivots.choose
      dsimp only
      rw [(Greedy.order_spec ..).1]
      exact (Greedy.extend_spec _ _).1 hc
    obtain ⟨d,rfl⟩ := hr
    have hid : i ≠ d := fun h ↦ hi (h.symm ▸ hmem)
    have hzero : table A X i ((frame A X).I d) = 0 := by
      simpa only [table,submatrix_apply,id_eq,Matrix.one_apply,hid,ite_false] using
        congrFun (congrFun (Pivots.representingSeparation_aux_picked (frame A X) hu) i) d
    rw [LinearMap.mem_ker,he,hzero,Int.cast_zero]
  have h := LinearMap.mem_ker.mp (hs (Greedy.subset_span _ hj))
  exact Int.cast_eq_zero.mp ((he j).symm.trans h)

def tableau (X : Finset (Fin n)) (hu : TotallyUnimodular A) :
    ShoreTableau (table A X) (columnMatroid A) X where
  basisLabel := ⟨(frame A X).I,
    (Greedy.extend (overQ Aᵀ) X).orderEmbOfFin
      (((Greedy.extend_spec _ X).2.2).trans (rank_transpose (overQ A))) |>.injective⟩
  table := table A X
  units := Pivots.representingSeparation_aux_picked (frame A X) hu
  lower_zero := representingSeparation_aux_table_zero hu
  tu := (representingSeparation_aux_table_full X hu).1
  represents := (representingSeparation_aux_table_rep X hu).2
  kernel _ := Iff.rfl
  binary_kernel _ := Iff.rfl

noncomputable def blocks (X : Finset (Fin n)) (hu : TotallyUnimodular A) :
    CutBlocks (table A X) (columnMatroid A) X :=
  blocksFromTableau (representingSeparation_aux_table_full X hu) (representingSeparation_aux_table_rep X hu) (tableau X hu)

end GroupOptimization.findingSeparation_aux_search

namespace GroupOptimization.findingSeparation_aux_search

open Polyhedra SignedSums Matrix Set
open private SignedSums.right_piece_bound SignedSums.no_shore_split SignedSums.parent_column SignedSums.tu_entry_unit
  SignedSums.signedColumns SignedSums.oriented_left from GroupOptimization.TU.SignedFactorization

variable {n r : ℕ} {M : Matroid (Fin n)} {A : Mat ℤ r n} {X : Finset (Fin n)}
  (B : CutBlocks A M X) (hE : M.E = univ) (hp : Earlier M 2) (hs : Split M 2 X)
  {U : Mat ℤ B.topSize 2} {V : Matrix (Fin 2) ↥(Xᶜ) ℤ}
  (he : B.C = U * V)

include hE hp hs in
private theorem representingSeparation_aux_forbidden {red blue : Set ↥(Xᶜ)} (T : SupportSplit B.E red blue)
    (hR : ∀ j ∉ blue, ∀ i, B.C i j = U i 0 * V 0 j)
    (hB : ∀ j ∉ red, ∀ i, B.C i j = U i 1 * V 1 j) : False := by
  have hv : VirtualSeparators M ∅ := ⟨by simp,by simp⟩
  have hy : M.E \ (X : Set _) = ↑(Xᶜ : Finset _) := by ext; simp [hE]
  have hw : Split M 2 ↑Xᶜ := hy ▸ hs.findingSeparation_aux_swap
  refine SignedSums.no_shore_split T.cols hv ⟨hw.1,by simp⟩ hw.2.2.2
    (hw.2.1.2 (by decide)) (hw.2.2.1.2 (by decide)) ?_ ?_ ?_
  · rintro Z ⟨h,h₁,h₂⟩ _
    exact hp 1 (by decide) Z ⟨h.1.1,.findingSeparation_aux_of_rank h₁,.findingSeparation_aux_of_rank h₂,by have := h.2; omega⟩
  · apply SignedSums.right_piece_bound B hE T.rows T.cols T.incidence (U.col 0) (V 0)
    exact fun j hj ↦ hR j (fun h ↦ T.blue_outside h hj)
  apply SignedSums.right_piece_bound B hE T.rowsᶜ T.colsᶜ
    (fun i j h ↦ not_congr (T.incidence i j h)) (U.col 1) (V 1)
  exact fun j hj ↦ hB j (fun h ↦ hj (T.red_subset h))

include hE hp hs he in
theorem representingSeparation_aux_third_column (hv : TotallyUnimodular V) :
    ∃ a b : ℤˣ, ColumnExtension B.D (fun i ↦ (a : ℤ) * U i 0 + (b : ℤ) * U i 1) := by
  classical
  let red : Set ↥(Xᶜ) := {j | V 0 j ≠ 0}
  let blue : Set ↥(Xᶜ) := {j | V 1 j ≠ 0}
  have form (i j) : B.C i j = U i 0 * V 0 j + U i 1 * V 1 j := by
    rw [he,Matrix.mul_apply,Fin.sum_univ_two]
  by_cases hd : Disjoint red blue
  · have hR (j) (hj : j ∉ blue) (i) : B.C i j = U i 0 * V 0 j := by
      simpa [show V 1 j = 0 from not_not.mp hj] using form i j
    have hB (j) (hj : j ∉ red) (i) : B.C i j = U i 1 * V 1 j := by
      simpa [show V 0 j = 0 from not_not.mp hj] using form i j
    rcases path_or_split B.E (B.tu.submatrix Sum.inr Sum.inr) red blue hd with
      ⟨P,hl,hr,hm⟩ | hT
    · obtain ⟨u,hu⟩ := P.contract
      have h := hu B.D B.C B.tu (fun j h₀ h₁ ↦ by
        obtain ⟨l,r⟩ := hm j h₀ h₁
        ext i
        change B.C i _ = 0
        rw [hR _ r,show V 0 (P.col j) = 0 from not_not.mp l,mul_zero])
      let a := SignedSums.tu_entry_unit hv hl
      let b := SignedSums.tu_entry_unit hv hr
      refine ⟨u * a.unit,b.unit,?_⟩
      change ColumnExtension B.D _ at h
      convert h using 1
      funext i
      simp [Units.val_mul,hR _ (Set.disjoint_left.mp hd hl) i,
        hB _ (Set.disjoint_right.mp hd hr) i,mul_comm,mul_left_comm]
    obtain ⟨T⟩ := hT
    exact (representingSeparation_aux_forbidden B hE hp hs T hR hB).elim
  obtain ⟨j,hl,hr⟩ := Set.not_disjoint_iff.mp hd
  let a := SignedSums.tu_entry_unit hv hl
  let b := SignedSums.tu_entry_unit hv hr
  refine ⟨a.unit,b.unit,?_⟩
  convert SignedSums.parent_column B j using 1
  funext i
  simp [Matrix.col,form,mul_comm]

end GroupOptimization.findingSeparation_aux_search

namespace GroupOptimization.findingSeparation_aux_search

open Matrix Polyhedra IP

variable {p n k : ℕ} {A : Mat ℤ p n} {X : Finset (Fin n)}

abbrev order (X : Finset (Fin n)) : Fin X.card ≃ ↥X := (X.orderIsoOfFin rfl).toEquiv

def top (A : Mat ℤ p n) (X : Finset (Fin n)) :=
  Finset.univ.filter (fun i ↦ (frame A X).I i ∈ X)

def old (A : Mat ℤ p n) (X : Finset (Fin n)) : Mat ℤ (top A X).card X.card :=
  (table A X).submatrix ((top A X).orderEmbOfFin rfl) (X.orderEmbOfFin rfl)

def mixed (A : Mat ℤ p n) (X : Finset (Fin n)) : Mat ℤ (top A X).card Xᶜ.card :=
  (table A X).submatrix ((top A X).orderEmbOfFin rfl) (Xᶜ.orderEmbOfFin rfl)

theorem representingSeparation_aux_mixed_tu (X : Finset (Fin n)) (hu : TotallyUnimodular A) :
    TotallyUnimodular (mixed A X) :=
  (representingSeparation_aux_table_full X hu).1.submatrix _ _

theorem representingSeparation_aux_mixed_dim (X : Finset (Fin n)) (hu : TotallyUnimodular A) :
    (overQ (mixed A X)).rank = BinaryMatroids.connectivity (columnMatroid A) X := by
  exact (rank_submatrix ((blocks X hu).C.map (Int.castRingHom ℚ))
    (Equiv.refl _) (order Xᶜ)).trans (blocks X hu).cutRank

def factors (hu : TotallyUnimodular A) (hs : Split (columnMatroid A) k X) :
    Chart (mixed A X) k :=
  Pivots.choose _ ∅ ((representingSeparation_aux_mixed_dim X hu).trans hs.2.2.2)

variable (hu : TotallyUnimodular A) (F : Chart (mixed A X) k)

theorem representingSeparation_aux_coordinates :
    (blocks X hu).C = Pivots.basis F * ((Pivots.normalized F).submatrix id (order Xᶜ).symm) := by
  ext i j
  change Fin (top A X).card at i
  obtain ⟨j,rfl⟩ := (order Xᶜ).surjective j
  have h := congrFun (congrFun (Pivots.representingSeparation_aux_reconstruct F (representingSeparation_aux_mixed_tu X hu)) i) j
  refine h.symm.trans ?_
  rw [Matrix.mul_apply,Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro d _
  rw [submatrix_apply,id_eq,Equiv.symm_apply_apply]

end GroupOptimization.findingSeparation_aux_search

/-!
### Choosing signs

The cyclic differences give a TU signing. To select a signing, compare the
Gram determinants for the four possible pairs of relative signs after adjoining
identity columns. The sum of squared minors certifies the minimum.
-/

namespace GroupOptimization.findingSeparation_aux_search

open Matrix Polyhedra IP SignedSums
open private SignedSums.oriented_left SignedSums.signedColumns from GroupOptimization.TU.SignedFactorization

variable {p n r k : ℕ} {A : Mat ℤ p n} {X : Finset (Fin n)}

def arity (k : ℕ) := 2 ^ k - 1

def template : (k : ℕ) → Mat ℤ k (arity k)
  | 0 => 0
  | 1 => (1 : Mat ℤ 1 1)
  | 2 => triangleMatrix
  | _ + 3 => 0

abbrev Choice := Bool × Bool

def unit (b : Bool) : ℤˣ := if b then -1 else 1

def signs (t : Choice) (i : Fin k) : ℤˣ :=
  if i.val = 0 then unit t.1 else unit t.2

def scaled (U : Mat ℤ r k) (t : Choice) : Mat ℤ r k :=
  fun i j ↦ U i j * (signs t j : ℤ)

def fresh (U : Mat ℤ r k) (t : Choice) := scaled U t * template k

def append {s : ℕ} (D : Mat ℤ r n) (T : Mat ℤ r s) : Mat ℤ r (n+s) :=
  fun i ↦ Fin.append (D i) (T i)

theorem representingSeparation_aux_append_tu {s : ℕ} {D : Mat ℤ r n} {T : Mat ℤ r s}
    (h : TotallyUnimodular (D.fromCols T)) : TotallyUnimodular (append D T) := by
  have he : append D T = (D.fromCols T).submatrix id finSumFinEquiv.symm := by
    ext i j
    induction j using Fin.addCases <;> simp [append,fromCols]
  rw [he]
  exact h.submatrix _ _

private theorem representingSeparation_aux_reorder {D : Matrix (Fin r) ↥X ℤ} {s : ℕ} {T : Mat ℤ r s}
    (h : TotallyUnimodular (D.fromCols T)) :
    TotallyUnimodular (append (D.submatrix id (order X)) T) := by
  apply representingSeparation_aux_append_tu
  have he : (D.submatrix id (order X)).fromCols T =
      (D.fromCols T).submatrix id (Sum.map (order X) id) := by
    ext i (j|j) <;> rfl
  rw [he]
  exact h.submatrix _ _

private theorem representingSeparation_aux_selected_tu {M : Matroid (Fin n)} {A : Mat ℤ p n}
    (B : CutBlocks A M X) (c : Fin k → ↥(Xᶜ)) :
    TotallyUnimodular (append (B.D.submatrix id (order X)) (B.C.submatrix id c)) := by
  have h : TotallyUnimodular (B.D.fromCols (B.C.submatrix id c)) := by
    have he : B.D.fromCols (B.C.submatrix id c) =
        (fromBlocks B.D B.C 0 B.E).submatrix Sum.inl (Sum.map id c) := by
      ext i (j|j) <;> rfl
    rw [he]
    exact B.tu.submatrix _ _
  exact representingSeparation_aux_reorder h

private theorem representingSeparation_aux_choice_exists (a b : ℤˣ) :
    ∃ t : Choice, (signs t : Fin 2 → ℤˣ) = ![a,b] := by
  have h (z : ℤˣ) : ∃ x, unit x = z := by
    rcases Int.units_eq_one_or z with rfl|rfl
    · exact ⟨false,rfl⟩
    exact ⟨true,rfl⟩
  obtain ⟨x,rfl⟩ := h a
  obtain ⟨y,rfl⟩ := h b
  refine ⟨(x,y),?_⟩
  funext i
  fin_cases i <;> rfl

private theorem representingSeparation_aux_pair {M : Matroid (Fin n)} {A : Mat ℤ p n} (B : CutBlocks A M X)
    (c : Fin 2 → ↥(Xᶜ)) (V : Matrix (Fin 2) ↥(Xᶜ) ℤ) (he : M.E = Set.univ)
    (hp : Earlier M 2) (hs : Split M 2 X)
    (hc : B.C = B.C.submatrix id c * V) (hv : TotallyUnimodular V) :
    ∃ t, TotallyUnimodular
      (append (B.D.submatrix id (order X)) (fresh (B.C.submatrix id c) t)) := by
  obtain ⟨a,b,h⟩ := representingSeparation_aux_third_column B he hp hs hc hv
  obtain ⟨t,ht⟩ := representingSeparation_aux_choice_exists a b
  have hz := SignedSums.oriented_left B c a b h
  rw [← ht] at hz
  exact ⟨t,representingSeparation_aux_reorder hz⟩

theorem representingSeparation_aux_orientation (hu : TotallyUnimodular A) (hp : Earlier (columnMatroid A) k)
    (hs : Split (columnMatroid A) k X) (hk : k ≤ 2) (F : Chart (mixed A X) k) :
    ∃ t, TotallyUnimodular (append (old A X) (fresh (Pivots.basis F) t)) := by
  have hscale (U : Mat ℤ (top A X).card k) : scaled U (false,false) = U := by
    ext
    simp [scaled,signs,unit]
  interval_cases k
  · refine ⟨(false,false),?_⟩
    have h : fresh (Pivots.basis F) (false,false) = Pivots.basis F := by
      ext i j
      exact Fin.elim0 j
    rw [h]
    exact representingSeparation_aux_selected_tu (blocks X hu) (order Xᶜ ∘ F.I)
  · refine ⟨(false,false),?_⟩
    have h : fresh (Pivots.basis F) (false,false) = Pivots.basis F := by
      exact (Matrix.mul_one (scaled (Pivots.basis F) (false,false))).trans (hscale _)
    rw [h]
    exact representingSeparation_aux_selected_tu (blocks X hu) (order Xᶜ ∘ F.I)
  exact representingSeparation_aux_pair (blocks X hu) (order Xᶜ ∘ F.I) _
    (findingSeparation_aux_ground A) hp hs (representingSeparation_aux_coordinates hu F)
    ((Pivots.representingSeparation_aux_tu F (representingSeparation_aux_mixed_tu X hu)).submatrix _ _)

open scoped Classical

/-- The sum over ordered choices counts each nonzero square minor once
for every permutation. Multilinearity gives the same sum by a Gram determinant. -/
theorem representingSeparation_aux_squares (A : Mat ℤ r n) :
    (∑ f : Fin r → Fin n, (A.submatrix id f).det ^ 2) =
      Fintype.card (Equiv.Perm (Fin r)) * (A * Aᵀ).det := by
  let w := fun f : Fin r → Fin n ↦ (∏ i, A i (f i)) * (A.submatrix id f).det
  have he : (A * Aᵀ).det = ∑ f, w f := by
    let d := (detRowAlternating (R := ℤ) (n := Fin r)).toMultilinearMap
    have hr : (A * Aᵀ) = (fun i ↦ ∑ j, A i j • A.col j) := by
      ext i k
      simp [Matrix.mul_apply,Finset.sum_apply,Matrix.col]
    change d (A * Aᵀ) = _
    rw [hr, d.map_sum (α := fun _ ↦ Fin n) (fun i j ↦ A i j • A.col j)]
    apply Finset.sum_congr rfl
    intro f _
    rw [d.map_smul_univ (fun i ↦ A i (f i)) (fun i ↦ A.col (f i))]
    change (∏ i, A i (f i)) * (A.submatrix id f)ᵀ.det = _
    rw [det_transpose]
  have h (f : Fin r → Fin n) : (A.submatrix id f).det ^ 2 =
      ∑ σ : Equiv.Perm (Fin r), w (f ∘ σ) := by
    rw [sq,← det_transpose (A.submatrix id f),det_apply' (A.submatrix id f)ᵀ,
      Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro σ _
    unfold w
    change _ * _ * _ = _ * ((A.submatrix id f).submatrix id σ).det
    rw [det_permute',← det_apply',det_transpose]
    simp only [Function.comp_apply,submatrix_apply,transpose_apply,id_eq]
    ring
  simp_rw [h]
  rw [Finset.sum_comm]
  have hσ (σ : Equiv.Perm (Fin r)) : (∑ f, w (f ∘ σ)) = (A * Aᵀ).det := by
    rw [he]
    exact (σ.symm.arrowCongr (Equiv.refl (Fin n))).sum_comp w
  simp [hσ]

def padded (A : Mat ℤ r n) : Mat ℤ r (n+r) := append A 1

def mass (A : Mat ℤ r n) := (padded A * (padded A)ᵀ).det

theorem representingSeparation_aux_pad_tu (A : Mat ℤ r n) (h : TotallyUnimodular A) :
    TotallyUnimodular (padded A) :=
  representingSeparation_aux_append_tu ((fromCols_one_isTotallyUnimodular_iff A).mpr h)

theorem representingSeparation_aux_pad_binary {A B : Mat ℤ r n} (h : binary A = binary B) :
    binary (padded A) = binary (padded B) := by
  ext i j
  induction j using Fin.addCases with
  | left j =>
    simpa [binary,padded,append] using congrFun (congrFun h i) j
  | right j => simp [binary,padded,append]

/-- Among lifts with a given binary reduction, a TU lift minimizes
every squared minor. Equality of the sums forces all minor bounds. -/
theorem representingSeparation_aux_min_tu {A B : Mat ℤ r n} (ha : TotallyUnimodular A)
    (he : binary A = binary B) (hm : mass B ≤ mass A) : TotallyUnimodular B := by
  have hs (f : Fin r → Fin (n+r)) :
      ( (padded A).submatrix id f).det ^ 2 ≤ ((padded B).submatrix id f).det ^ 2 := by
    have hc : (((padded A).submatrix id f).det : ZMod 2) =
        (((padded B).submatrix id f).det : ZMod 2) := by
      rw [Int.cast_det,Int.cast_det]
      exact congrArg (fun M ↦ (M.submatrix id f).det) (representingSeparation_aux_pad_binary he)
    obtain ⟨u,hu⟩ := (isTotallyUnimodular_iff _).mp (representingSeparation_aux_pad_tu A ha) r id f
    rw [← hu] at hc ⊢
    by_cases hz : ((padded B).submatrix id f).det = 0
    · rw [hz] at hc ⊢
      cases u <;> revert hc <;> decide
    have hn : 1 ≤ ((padded B).submatrix id f).det ^ 2 := by
      have := sq_pos_of_ne_zero hz
      omega
    exact le_trans (by cases u <;> decide) hn
  have hall (f : Fin r → Fin (n+r)) :
      ((padded B).submatrix id f).det ∈ Set.range SignType.cast := by
    have hle : ((padded B).submatrix id f).det ^ 2 ≤ ((padded A).submatrix id f).det ^ 2 := by
      by_contra! hh
      have hlt := Finset.sum_lt_sum (s := Finset.univ) (fun g _ ↦ hs g)
        ⟨f,Finset.mem_univ _,hh⟩
      rw [representingSeparation_aux_squares,representingSeparation_aux_squares] at hlt
      exact (not_lt.mpr (mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg _))) hlt
    obtain ⟨u,hu⟩ := (isTotallyUnimodular_iff _).mp (representingSeparation_aux_pad_tu A ha) r id f
    have hb : ((padded A).submatrix id f).det ^ 2 ≤ 1 := by
      rw [← hu]
      cases u <;> decide
    apply (GroupConstrainedIP.Affine.sign_iff_abs_le _).mpr
    rw [abs_le]
    constructor <;> nlinarith
  have hid : (padded B)ᵀ.submatrix (Fin.natAdd n) id = 1 := by
    ext i j
    simp [padded,append,Matrix.one_apply,eq_comm]
  have ht : TotallyUnimodular (padded B)ᵀ := by
    rw [TotallyUnimodular,isTotallyUnimodular_iff]
    intro k f g
    by_cases hg : Function.Injective g
    · obtain ⟨J,hJ⟩ := GroupConstrainedIP.Affine.complete_minor hid f g hg
      rw [← hJ]
      change ((padded B).submatrix id J)ᵀ.det ∈ _
      rw [det_transpose]
      exact hall J
    obtain ⟨i,j,he',hne⟩ := Function.not_injective_iff.mp hg
    rw [det_zero_of_column_eq hne (fun a ↦ by simp [he'])]
    exact ⟨0,rfl⟩
  have hB : (padded B).submatrix id (Fin.castAdd r) = B := by
    ext
    simp [padded,append]
  exact hB ▸ ht.transpose.submatrix id (Fin.castAdd r)

abbrev GF := ZMod 2

theorem representingSeparation_aux_reduce_scaled (U : Mat ℤ r k) (t : Choice) :
    binary (scaled U t) = binary U := by
  have h (z : ℤˣ) : ((z : ℤ) : GF) = 1 := by
    rcases Int.units_eq_one_or z with rfl|rfl <;> decide
  ext i j
  change ((U i j * (signs t j : ℤ) : ℤ) : GF) = (U i j : GF)
  rw [Int.cast_mul,h,mul_one]

def better (D : Mat ℤ r n) (U : Mat ℤ r k) (a b : Choice) :=
  if mass (append D (fresh U a)) ≤ mass (append D (fresh U b)) then a else b

def preferred (D : Mat ℤ r n) (U : Mat ℤ r k) :=
  better D U (better D U (false,false) (false,true))
    (better D U (true,false) (true,true))

theorem representingSeparation_aux_preferred_tu {D : Mat ℤ r n} {U : Mat ℤ r k}
    (h : ∃ t, TotallyUnimodular (append D (fresh U t))) :
    TotallyUnimodular (append D (fresh U (preferred D U))) := by
  obtain ⟨t,ht⟩ := h
  apply representingSeparation_aux_min_tu ht
  · have he (a b : Choice) : binary (fresh U a) = binary (fresh U b) := by
      unfold fresh binary
      rw [Matrix.map_mul,Matrix.map_mul]
      exact congrArg (· * binary (template k))
        ((representingSeparation_aux_reduce_scaled U a).trans (representingSeparation_aux_reduce_scaled U b).symm)
    ext i j
    induction j using Fin.addCases with
    | left j => simp [binary,append]
    | right j =>
      simpa [binary,append] using congrFun (congrFun (he t (preferred D U)) i) j
  · let w := fun a ↦ mass (append D (fresh U a))
    have hb (a b) : w (better D U a b) ≤ w a ∧ w (better D U a b) ≤ w b := by
      unfold better w
      split <;> omega
    have l := hb (false,false) (false,true)
    have r := hb (true,false) (true,true)
    have c := hb (better D U (false,false) (false,true)) (better D U (true,false) (true,true))
    rcases t with ⟨_|_,_|_⟩
    · exact c.1.trans l.1
    · exact c.1.trans l.2
    · exact c.2.trans r.1
    · exact c.2.trans r.2

end GroupOptimization.findingSeparation_aux_search

namespace GroupOptimization.findingSeparation_aux_search

open Matrix Polyhedra IP

variable {p n r k : ℕ} {A : Mat ℤ p n} {X : Finset (Fin n)}

theorem representingSeparation_aux_order_sum {G : Type*} [AddCommMonoid G] (X : Finset (Fin n)) (f : Fin n → G) :
    ∑ i, f (X.orderEmbOfFin rfl i) = ∑ j ∈ X, f j := by
  exact ((order X).sum_comp (fun j ↦ f j.val)).trans (Finset.sum_attach X f)

theorem representingSeparation_aux_pivots_inverse (hu : TotallyUnimodular A) (F : Chart A k) :
    Pivots.project F * Pivots.basis F = 1 := by
  have h := ((Pivots.project F).submatrix_mul A id id F.I Function.bijective_id).symm
  rw [Pivots.representingSeparation_aux_left,Pivots.representingSeparation_aux_picked F hu] at h
  exact h

def lift (A : Mat ℤ p n) (X : Finset (Fin n)) : Mat ℤ p (top A X).card :=
  (Pivots.basis (frame A X)).submatrix id ((top A X).orderEmbOfFin rfl)

def reduce (A : Mat ℤ p n) (X : Finset (Fin n)) : Mat ℤ (top A X).card p :=
  (Pivots.project (frame A X)).submatrix ((top A X).orderEmbOfFin rfl) id

theorem representingSeparation_aux_reduce_lift (X : Finset (Fin n)) (hu : TotallyUnimodular A) :
    reduce A X * lift A X = 1 := by
  unfold reduce lift
  rw [← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id,representingSeparation_aux_pivots_inverse hu]
  exact submatrix_one _ ((top A X).orderEmbOfFin rfl).injective

private theorem representingSeparation_aux_lift_product (A : Mat ℤ p n) (X : Finset (Fin n)) (f : Fin r → Fin n)
    (i : Fin p) (j : Fin r) :
    (lift A X * (table A X).submatrix ((top A X).orderEmbOfFin rfl) f) i j =
      ∑ b ∈ top A X, A i ((frame A X).I b) * table A X b (f j) :=
  representingSeparation_aux_order_sum _ (fun b ↦ A i ((frame A X).I b) * table A X b (f j))

theorem representingSeparation_aux_lift_old (X : Finset (Fin n)) (hu : TotallyUnimodular A) :
    lift A X * old A X = A.submatrix id (X.orderEmbOfFin rfl) := by
  ext i j
  rw [old,representingSeparation_aux_lift_product]
  refine (Finset.sum_subset (Finset.subset_univ _) ?_).trans ?_
  · intro b _ hb
    have h : (frame A X).I b ∉ X := fun h ↦ hb (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
    rw [representingSeparation_aux_table_zero hu b h _ (X.orderEmbOfFin_mem rfl j),mul_zero]
  exact congrFun (congrFun (Pivots.representingSeparation_aux_reconstruct (frame A X) hu) i) (X.orderEmbOfFin rfl j)

/-- The complementary pivots account for the entire error when
lifting a remainder back to the original column coordinates. -/
theorem representingSeparation_aux_lift_mixed (X : Finset (Fin n)) (hu : TotallyUnimodular A) (j : Fin Xᶜ.card) :
    (lift A X * mixed A X).col j = A.col (Xᶜ.orderEmbOfFin rfl j) -
      ∑ b ∈ (top A X)ᶜ, table A X b (Xᶜ.orderEmbOfFin rfl j) •
        A.col ((frame A X).I b) := by
  ext i
  rw [Pi.sub_apply,Finset.sum_apply,eq_sub_iff_add_eq]
  change (lift A X * mixed A X) i j + _ = _
  rw [mixed,representingSeparation_aux_lift_product]
  let y := Xᶜ.orderEmbOfFin rfl j
  have he := (top A X).sum_add_sum_compl (fun b ↦ A i ((frame A X).I b) * table A X b y)
  refine Eq.trans ?_ (he.trans (congrFun (congrFun (Pivots.representingSeparation_aux_reconstruct (frame A X) hu) i) y))
  congr 1
  apply Finset.sum_congr rfl
  intro b _
  exact mul_comm _ _

end GroupOptimization.findingSeparation_aux_search

namespace GroupOptimization.findingSeparation_aux_search

open Polyhedra IP Matrix

variable {p n r k : ℕ} {A : Mat ℤ p n} {X : Finset (Fin n)}

def space (A : Mat ℤ p n) (X : Finset (Fin n)) :=
  Submodule.span GF ((binary A).col '' (X : Set (Fin n)))

def common (A : Mat ℤ p n) (X : Finset (Fin n)) := space A X ⊓ space A Xᶜ

theorem representingSeparation_aux_belongs (A : Mat ℤ p n) {j} (h : j ∈ X) :
    (binary A).col j ∈ space A X :=
  Submodule.subset_span ⟨j,h,rfl⟩

theorem representingSeparation_aux_common_dim (A : Mat ℤ p n) (X : Finset (Fin n)) :
    Module.finrank GF (common A X) = BinaryMatroids.connectivity (columnMatroid A) X := by
  have h := SignedSums.finrank_intersection (findingSeparation_aux_rep A) (X := (↑X : Set _)) (by simp)
  rw [findingSeparation_aux_other] at h
  exact h

theorem representingSeparation_aux_injective_binary {B : Mat ℤ n p} (h : B * A = 1) :
    Function.Injective (binary A).mulVecLin := by
  have he : binary B * binary A = 1 := by
    unfold binary
    rw [← Matrix.map_mul,h]
    simp
  apply Function.LeftInverse.injective (g := (binary B).mulVecLin)
  intro x
  rw [mulVecLin_apply,mulVecLin_apply,mulVec_mulVec,he,one_mulVec]

theorem representingSeparation_aux_lift_injective (X : Finset (Fin n)) (hu : TotallyUnimodular A) :
    Function.Injective (binary (lift A X)).mulVecLin :=
  representingSeparation_aux_injective_binary (representingSeparation_aux_reduce_lift X hu)

theorem representingSeparation_aux_lift_range (A : Mat ℤ p n) (X : Finset (Fin n)) :
    LinearMap.range (binary (lift A X)).mulVecLin ≤ space A X := by
  rw [range_mulVecLin,Submodule.span_le]
  rintro _ ⟨i,rfl⟩
  have hi := (top A X).orderEmbOfFin_mem rfl i
  exact representingSeparation_aux_belongs A (Finset.mem_filter.mp hi).2

theorem representingSeparation_aux_remainder (X : Finset (Fin n)) (hu : TotallyUnimodular A) (j : Fin Xᶜ.card) :
    (binary (lift A X * mixed A X)).col j ∈ space A Xᶜ := by
  let y := Xᶜ.orderEmbOfFin rfl j
  have he : (binary (lift A X * mixed A X)).col j = (binary A).col y -
      ∑ b ∈ (top A X)ᶜ, (table A X b y : GF) • (binary A).col ((frame A X).I b) := by
    ext i
    have h := congrArg (fun f ↦ (f i : GF)) (representingSeparation_aux_lift_mixed X hu j)
    simpa [Pi.sub_apply, Finset.sum_apply, Matrix.col,binary,y] using h
  rw [he]
  refine (space A Xᶜ).sub_mem (representingSeparation_aux_belongs A (Xᶜ.orderEmbOfFin_mem rfl j)) ?_
  refine (space A Xᶜ).sum_mem fun b hb ↦ (space A Xᶜ).smul_mem _ (representingSeparation_aux_belongs A ?_)
  simpa [top] using hb

def ambient (F : Chart (mixed A X) k) := lift A X * Pivots.basis F

variable (hu : TotallyUnimodular A) (hs : Split (columnMatroid A) k X) (F : Chart (mixed A X) k)

include hu in
theorem representingSeparation_aux_ambient_inverse : (Pivots.project F * reduce A X) * ambient F = 1 := by
  rw [ambient,← Matrix.mul_assoc,Matrix.mul_assoc (Pivots.project F),representingSeparation_aux_reduce_lift X hu,
    Matrix.mul_one,representingSeparation_aux_pivots_inverse (representingSeparation_aux_mixed_tu X hu)]

include hu hs in
theorem representingSeparation_aux_common_eq : LinearMap.range (binary (ambient F)).mulVecLin = common A X := by
  apply Submodule.eq_of_le_of_finrank_le
  · rw [range_mulVecLin,Submodule.span_le]
    rintro _ ⟨i,rfl⟩
    refine ⟨representingSeparation_aux_lift_range A X ?_,representingSeparation_aux_remainder X hu (F.I i)⟩
    unfold ambient binary
    rw [Matrix.map_mul,col_mul_eq_mulVec_col]
    exact ⟨_,rfl⟩
  rw [representingSeparation_aux_common_dim,hs.2.2.2,range_mulVecLin,← rank_eq_finrank_span_cols]
  have h := rank_mul_le_right (binary (Pivots.project F * reduce A X)) (binary (ambient F))
  unfold binary at h
  rw [← Matrix.map_mul,representingSeparation_aux_ambient_inverse hu] at h
  simpa [binary] using h

end GroupOptimization.findingSeparation_aux_search

namespace GroupOptimization.findingSeparation_aux_search

open Polyhedra IP Matrix

variable {p n r k : ℕ} {A : Mat ℤ p n} {X : Finset (Fin n)}

theorem representingSeparation_aux_distinct (hk : k ≤ 2) :
    (∀ i j, (binary (template k)).col i = (binary (template k)).col j → i = j) ∧
    ∀ i, (binary (template k)).col i ≠ 0 := by
  interval_cases k <;> decide

theorem representingSeparation_aux_all_directions (hk : k ≤ 2) (x : Vec GF k) (hx : x ≠ 0) :
    ∃ j, (binary (template k)).col j = x := by
  let f : Fin (arity k) → {x : Vec GF k // x ≠ 0} := fun i ↦
    ⟨_,(representingSeparation_aux_distinct hk).2 i⟩
  have h : Function.Bijective f := by
    apply (Fintype.bijective_iff_injective_and_card f).mpr
    refine ⟨fun i j e ↦ (representingSeparation_aux_distinct hk).1 i j (congrArg Subtype.val e),?_⟩
    rw [Fintype.card_fin,Fintype.card_subtype_compl (· = (0 : Vec GF k))]
    simp [GF,arity,ZMod.card]
  obtain ⟨j,hj⟩ := h.2 ⟨x,hx⟩
  exact ⟨j,congrArg Subtype.val hj⟩

abbrev ListOf (A : Mat ℤ p n) (X : Finset (Fin n)) (k : ℕ) :=
  Mat ℤ (top A X).card (arity k)

def images (A : Mat ℤ p n) (X : Finset (Fin n)) {s : ℕ}
    (T : Mat ℤ (top A X).card s) := binary (lift A X * T)

structure Piece (A : Mat ℤ p n) (X : Finset (Fin n)) (k : ℕ) (T : ListOf A X k) : Prop where
  tu : TotallyUnimodular (append (old A X) T)
  distinct : Function.Injective (images A X T).col
  range : ∀ x, (∃ i, (images A X T).col i = x) ↔ x ∈ common A X ∧ x ≠ 0

theorem representingSeparation_aux_images_eq (F : Chart (mixed A X) k) (t : Choice) (i : Fin (arity k)) :
    (images A X (fresh (Pivots.basis F) t)).col i =
      (binary (ambient F)).mulVecLin ((binary (template k)).col i) := by
  have he : binary (lift A X * fresh (Pivots.basis F) t) =
      binary (ambient F) * binary (template k) := by
    have h := representingSeparation_aux_reduce_scaled (Pivots.basis F) t
    unfold binary at h
    unfold fresh ambient binary
    rw [← Matrix.mul_assoc,Matrix.map_mul,Matrix.map_mul,Matrix.map_mul,h]
  rw [images,he,col_mul_eq_mulVec_col,mulVecLin_apply]

noncomputable def directions (hu : TotallyUnimodular A) (hs : Split (columnMatroid A) k X) :
    ListOf A X k :=
  let U := Pivots.basis (factors hu hs)
  fresh U (preferred (old A X) U)

theorem representingSeparation_aux_piece (hu : TotallyUnimodular A) (hp : Earlier (columnMatroid A) k)
    (hs : Split (columnMatroid A) k X) (hk : k ≤ 2) :
    Piece A X k (directions hu hs) := by
  let F := factors hu hs
  let g := (binary (ambient F)).mulVecLin
  have hi : Function.Injective g := representingSeparation_aux_injective_binary (representingSeparation_aux_ambient_inverse hu F)
  have he (i) : (images A X (directions hu hs)).col i = g ((binary (template k)).col i) :=
    representingSeparation_aux_images_eq F _ i
  refine ⟨representingSeparation_aux_preferred_tu (representingSeparation_aux_orientation hu hp hs hk F),?_,?_⟩
  · intro i j e
    rw [he,he] at e
    exact (representingSeparation_aux_distinct hk).1 i j (hi e)
  intro x
  rw [← representingSeparation_aux_common_eq hu hs F]
  constructor
  · rintro ⟨i,rfl⟩
    rw [he]
    exact ⟨⟨_,rfl⟩,fun h ↦ (representingSeparation_aux_distinct hk).2 i (hi (h.trans (map_zero g).symm))⟩
  rintro ⟨⟨y,rfl⟩,hn⟩
  have hy : y ≠ 0 := by rintro rfl; exact hn (map_zero g)
  obtain ⟨i,rfl⟩ := representingSeparation_aux_all_directions hk y hy
  exact ⟨i,he i⟩

end GroupOptimization.findingSeparation_aux_search

namespace GroupOptimization.findingSeparation_aux_search

open Polyhedra Matrix Set

variable {p n s : ℕ} {A : Mat ℤ p n} {X : Finset (Fin n)}

abbrev restriction (A : Mat ℤ p n) (X : Finset (Fin n)) :=
  (binary A).submatrix id (X.orderEmbOfFin rfl)

theorem representingSeparation_aux_range_restriction (A : Mat ℤ p n) (X : Finset (Fin n)) :
    LinearMap.range (restriction A X).mulVecLin = space A X := by
  rw [range_mulVecLin]
  have he : Set.range (restriction A X).col = (binary A).col '' (X : Set (Fin n)) := by
    change Set.range ((binary A).col ∘ X.orderEmbOfFin rfl) = _
    rw [Set.range_comp,Finset.range_orderEmbOfFin]
  rw [he]
  rfl

def child (A : Mat ℤ p n) (X : Finset (Fin n)) (S : Mat ℤ (top A X).card s) :=
  append (old A X) S

def display (A : Mat ℤ p n) (X : Finset (Fin n)) (S : Mat ℤ (top A X).card s) :=
  binary (lift A X) * binary (child A X S)

variable (hu : TotallyUnimodular A) (S : Mat ℤ (top A X).card s)

include hu in
theorem representingSeparation_aux_display_rep : BinaryMatroids.Represents (display A X S) (columnMatroid (child A X S)) := by
  intro Y hY
  rw [findingSeparation_aux_rep _ _ hY]
  let f := (binary (lift A X)).mulVecLin
  have he : (display A X S).col = f ∘ (binary (child A X S)).col :=
    funext fun _ ↦ col_mul_eq_mulVec_col
  rw [he]
  exact ⟨fun h ↦ LinearIndependent.map' h f (LinearMap.ker_eq_bot.mpr (representingSeparation_aux_lift_injective X hu)),
    LinearIndepOn.of_comp _⟩

include hu in
theorem representingSeparation_aux_display_old (i : Fin X.card) :
    (display A X S).col (Fin.castAdd s i) = (binary A).col (X.orderEmbOfFin rfl i) := by
  have h : (binary (child A X S)).col (Fin.castAdd s i) = (binary (old A X)).col i := by
    ext j
    simp [child,binary,append,Matrix.col]
  rw [display,col_mul_eq_mulVec_col,h,← col_mul_eq_mulVec_col]
  unfold binary
  rw [← Matrix.map_mul,representingSeparation_aux_lift_old X hu]
  rfl

theorem representingSeparation_aux_display_new (j : Fin s) :
    (display A X S).col (Fin.natAdd X.card j) = (images A X S).col j := by
  have h : (binary (child A X S)).col (Fin.natAdd X.card j) = (binary S).col j := by
    ext
    simp [child,binary,append,Matrix.col]
  rw [display,col_mul_eq_mulVec_col,h,← col_mul_eq_mulVec_col]
  unfold binary images
  rw [← Matrix.map_mul]

include hu in
theorem representingSeparation_aux_child_kernel (x : Vec GF X.card) (z : Vec GF s) :
    binary (child A X S) *ᵥ Fin.append x z = 0 ↔
      restriction A X *ᵥ x + images A X S *ᵥ z = 0 := by
  have h (v : Vec GF (top A X).card) : v = 0 ↔ binary (lift A X) *ᵥ v = 0 :=
    ⟨fun hv ↦ by rw [hv,mulVec_zero],fun hv ↦ (representingSeparation_aux_lift_injective X hu)
      (hv.trans (map_zero _).symm)⟩
  rw [h,mulVec_mulVec]
  have he : display A X S *ᵥ Fin.append x z = restriction A X *ᵥ x + images A X S *ᵥ z := by
    ext a
    simp only [mulVec,dotProduct,Pi.add_apply,Fin.sum_univ_add,Fin.append_left,Fin.append_right]
    exact congrArg₂ (· + ·)
      (Finset.sum_congr rfl fun i _ ↦ congrArg (· * x i) (congrFun (representingSeparation_aux_display_old hu S i) a))
      (Finset.sum_congr rfl fun j _ ↦ congrArg (· * z j) (congrFun (representingSeparation_aux_display_new S j) a))
  exact Iff.of_eq (congrArg (· = 0) he)

end GroupOptimization.findingSeparation_aux_search

namespace GroupOptimization.GroupSFM.Machine.Run

open Matrix Polyhedra IP GroupOptimization.findingSeparation_aux_search

variable {Ω : Type*} {E : Env Ω} {p q n s : Ω → ℕ}
  {A : ∀ u, Mat ℤ (p u) (n u)} {C : ∀ u, Mat ℤ (n u) (s u)}
  {M : ∀ u, Mat ℤ (p u) (s u)}

theorem representingSeparation_aux_identityZ (hn : SP E (fun u ↦ .idx (n u))) :
    SP E (fun u ↦ .mat (overQ (1 : Mat ℤ (n u) (n u)))) := by
  refine hn.identityMatrix.congr fun u ↦ congrArg Value.mat ?_
  ext i j
  simp [overQ, Matrix.one_apply]

theorem representingSeparation_aux_matrixMulZ (ha : SP E (fun u ↦ .mat (overQ (A u))))
    (hc : SP E (fun u ↦ .mat (overQ (C u)))) (hs : SP E (fun u ↦ .idx (s u))) :
    SP E (fun u ↦ .mat (overQ (A u * C u))) :=
  (ha.matrixMul hc hs).congr fun u ↦ congrArg Value.mat (by unfold overQ; rw [Matrix.map_mul])

theorem representingSeparation_aux_appendColumnsZ (ha : SP E (fun u ↦ .mat (overQ (A u))))
    (hm : SP E (fun u ↦ .mat (overQ (M u)))) :
    SP E (fun u ↦ .mat (overQ fun i ↦ Fin.append (A u i) (M u i))) := by
  refine ha.len.vec fun D l hi ↦ ?_
  have hx := (ha.pull l).line hi
  have hy := (hm.pull l).line hi
  refine (hx.appendArray hy).congr fun i ↦ congrArg (Value.vec _) ?_
  funext j
  induction j using Fin.addCases <;> simp [overQ, Matrix.map]

theorem representingSeparation_aux_rowsZ {I : ∀ u, Fin (s u) → Fin (p u)}
    (ha : SP E (fun u ↦ .mat (overQ (A u))))
    (hi : SP E (fun u ↦ .indices (fun i ↦ (I u i).val))) :
    SP E (fun u ↦ .mat (overQ ((A u).submatrix (I u) id))) :=
  ha.pickRows hi

theorem representingSeparation_aux_columnsZ {J : ∀ u, Fin (s u) → Fin (n u)}
    (ha : SP E (fun u ↦ .mat (overQ (A u))))
    (hj : SP E (fun u ↦ .indices (fun i ↦ (J u i).val))) :
    SP E (fun u ↦ .mat (overQ ((A u).submatrix id (J u)))) :=
  ha.pickColumns hj

theorem representingSeparation_aux_massProgram (ha : SP E (fun u ↦ .mat (overQ (A u)))) (hn : SP E (fun u ↦ .idx (n u))) :
    SP E (fun u ↦ .rat (mass (A u))) := by
  have h : SP E (fun u ↦ .mat (overQ (padded (A u)))) :=
    ha.representingSeparation_aux_appendColumnsZ ha.len.representingSeparation_aux_identityZ
  have ht : SP E (fun u ↦ .mat (overQ (padded (A u))ᵀ)) :=
    h.transposed (hn.add ha.len)
  exact (h.representingSeparation_aux_matrixMulZ ht h.len).determinant.congr fun u ↦ congrArg Value.rat (Int.cast_det _).symm

end GroupOptimization.GroupSFM.Machine.Run

namespace GroupOptimization.GroupSFM.Machine.Run

open Matrix Polyhedra IP GroupOptimization.findingSeparation_aux_search
open scoped Classical

variable {Ω : Type*} {E : Env Ω} {p n r : Ω → ℕ} {k : ℕ}
  {D : ∀ u, Mat ℤ (r u) (n u)} {U : ∀ u, Mat ℤ (r u) k}

theorem representingSeparation_aux_interfaceColumns (hu : SP E (fun u ↦ .mat (overQ (U u)))) (t : Choice) :
    SP E (fun u ↦ .mat (overQ (fresh (U u) t))) := by
  have ht : SP E (fun _ ↦ .mat (overQ (template k))) :=
    fixedVector fun _ ↦ fixedVector fun _ ↦ literalInt E _
  have hs : SP E (fun u ↦ .mat (overQ (scaled (U u) t))) := by
    refine hu.len.vec fun F l hi ↦ fixedVector fun j ↦ ?_
    have h := ((hu.pull l).line hi).entry (j := fun _ ↦ j) (const F j.val)
    exact (h.mulQ (literalInt F (signs t j))).congr fun _ ↦ by simp [overQ,scaled]
  exact hs.representingSeparation_aux_matrixMulZ ht (const E _)

theorem representingSeparation_aux_orientedColumns (hn : SP E (fun u ↦ .idx (n u)))
    (hd : SP E (fun u ↦ .mat (overQ (D u)))) (hu : SP E (fun u ↦ .mat (overQ (U u)))) :
    SP E (fun u ↦ .mat (overQ (fresh (U u) (preferred (D u) (U u))))) := by
  have next {a b : Ω → Choice}
      (x : SP E (fun u ↦ .mat (overQ (fresh (U u) (a u)))))
      (y : SP E (fun u ↦ .mat (overQ (fresh (U u) (b u))))) :
      SP E (fun u ↦ .mat (overQ (fresh (U u) (better (D u) (U u) (a u) (b u))))) := by
    have l : SP E (fun u ↦ .rat (mass (findingSeparation_aux_search.append (D u)
        (fresh (U u) (a u))))) :=
      (hd.representingSeparation_aux_appendColumnsZ x).representingSeparation_aux_massProgram (hn.add (const E (arity k)))
    have r : SP E (fun u ↦ .rat (mass (findingSeparation_aux_search.append (D u)
        (fresh (U u) (b u))))) :=
      (hd.representingSeparation_aux_appendColumnsZ y).representingSeparation_aux_massProgram (hn.add (const E (arity k)))
    refine ((l.leQ r).ite x y).congr fun u ↦ ?_
    simp only [better, Int.cast_le]
    split <;> rfl
  exact next (next (hu.representingSeparation_aux_interfaceColumns (false,false))
    (hu.representingSeparation_aux_interfaceColumns (false,true)))
    (next (hu.representingSeparation_aux_interfaceColumns (true,false)) (hu.representingSeparation_aux_interfaceColumns (true,true)))

variable {A : ∀ u, Mat ℤ (p u) (n u)} {X : ∀ u, Finset (Fin (n u))}
  (ha : SP E (fun u ↦ .mat (overQ (A u)))) (hx : SP E (fun u ↦ .mask (X u)))

include ha hx

theorem representingSeparation_aux_shoreChart : SP E (fun u ↦ .indices (fun i ↦ ((frame (A u) (X u)).I i).val)) :=
  (ha.transposed hx.len).greedyOrder hx fun _ ↦ rank_transpose _

theorem representingSeparation_aux_topMask : SP E (fun u ↦ .mask (top (A u) (X u))) := by
  have h := ha.representingSeparation_aux_shoreChart hx
  refine h.len.mask fun _ l hi ↦ ?_
  exact ((hx.pull l).mem ((h.pull l).indexAt hi)).iff fun _ ↦ by simp [top]

variable (hu : ∀ u, TotallyUnimodular (A u))
include hu

theorem representingSeparation_aux_upperRows : SP E (fun u ↦ .mat (overQ
    ((table (A u) (X u)).submatrix ((top (A u) (X u)).orderEmbOfFin rfl) id))) :=
  (GroupConstrainedIP.Resign.chartProgram (A := A) ha hx.len (ha.representingSeparation_aux_shoreChart hx)
    hu (fun u ↦ (frame (A u) (X u)).basis)).representingSeparation_aux_rowsZ
    ((ha.representingSeparation_aux_topMask hx).orderedIndices (fun _ ↦ rfl))

theorem representingSeparation_aux_shoreOld : SP E (fun u ↦ .mat (overQ (old (A u) (X u)))) :=
  (ha.representingSeparation_aux_upperRows hx hu).representingSeparation_aux_columnsZ (hx.orderedIndices (fun _ ↦ rfl))

theorem representingSeparation_aux_shoreMixed : SP E (fun u ↦ .mat (overQ (mixed (A u) (X u)))) :=
  (ha.representingSeparation_aux_upperRows hx hu).representingSeparation_aux_columnsZ
    (hx.findingSeparation_aux_otherShore.orderedIndices (fun _ ↦ rfl))

theorem representingSeparation_aux_shoreBasis
    (hs : ∀ u, Split (columnMatroid (A u)) k (X u)) :
    SP E (fun u ↦ .mat (overQ (Pivots.basis (factors (hu u) (hs u))))) := by
  have hc := ha.representingSeparation_aux_shoreMixed hx hu
  have hf := (hc.transposed hx.findingSeparation_aux_otherShore.card).greedyOrder hx.findingSeparation_aux_otherShore.card.empty
    (r := fun _ ↦ k) (fun u ↦ (rank_transpose _).trans
      ((representingSeparation_aux_mixed_dim (X u) (hu u)).trans (hs u).2.2.2))
  exact hc.representingSeparation_aux_columnsZ hf

end GroupOptimization.GroupSFM.Machine.Run

/-!
### Aligning the markers

The two sides enumerate the same nonzero vectors in the parent space.
Match these vectors and apply the resulting permutation to the second matrix.
-/

namespace GroupOptimization.findingSeparation_aux_search

open Polyhedra Matrix GroupSFM.Machine

variable {p n k : ℕ} {A : Mat ℤ p n} {X : Finset (Fin n)}
  {S : ListOf A X k} {T : ListOf A Xᶜ k}

theorem Piece.representingSeparation_aux_interface_tu (h : Piece A X k S) : TotallyUnimodular S := by
  have he : (append (old A X) S).submatrix id (Fin.natAdd X.card) = S := by
    ext
    exact Fin.append_right _ _ _
  rw [← he]
  exact h.tu.submatrix _ _

theorem Piece.representingSeparation_aux_permute (h : Piece A X k S) (f : Fin (arity k) → Fin (arity k))
    (hf : Function.Bijective f) : Piece A X k (S.submatrix id f) := by
  have he (i) : (images A X (S.submatrix id f)).col i = (images A X S).col (f i) := rfl
  refine ⟨?_,?_,?_⟩
  · let g := Fin.append (Fin.castAdd (arity k)) (Fin.natAdd X.card ∘ f)
    have e : append (old A X) (S.submatrix id f) = (append (old A X) S).submatrix id g := by
      ext i j
      induction j using Fin.addCases <;> simp [append,g]
    rw [e]
    exact h.tu.submatrix _ _
  · intro i j e
    rw [he,he] at e
    exact hf.1 (h.distinct e)
  intro x
  rw [← h.range]
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨f i,rfl⟩
  rintro ⟨i,rfl⟩
  obtain ⟨j,rfl⟩ := hf.2 i
  exact ⟨j,rfl⟩

variable (h : Piece A X k S) (g : Piece A Xᶜ k T)

include h g in
theorem representingSeparation_aux_corresponding (i : Fin (arity k)) :
    ∃ j, (images A Xᶜ T).col j = (images A X S).col i := by
  rw [g.range,common,compl_compl,inf_comm]
  exact (h.range _).mp ⟨i,rfl⟩

noncomputable def matching (i : Fin (arity k)) := pick (representingSeparation_aux_corresponding h g i)

theorem representingSeparation_aux_matching_eq (i : Fin (arity k)) :
    (images A Xᶜ T).col (matching h g i) = (images A X S).col i :=
  pick_spec (representingSeparation_aux_corresponding h g i)

theorem representingSeparation_aux_bijective : Function.Bijective (matching h g) := by
  apply Finite.injective_iff_bijective.mp
  intro i j e
  apply h.distinct
  rw [← representingSeparation_aux_matching_eq h g i,← representingSeparation_aux_matching_eq h g j,e]

noncomputable def permuted : ListOf A Xᶜ k := T.submatrix id (matching h g)

structure Aligned (A : Mat ℤ p n) (X : Finset (Fin n)) (k : ℕ)
    (S : ListOf A X k) (T : ListOf A Xᶜ k) : Prop where
  left : Piece A X k S
  right : Piece A Xᶜ k T
  equal : images A X S = images A Xᶜ T

theorem representingSeparation_aux_aligned : Aligned A X k S (permuted h g) := by
  refine ⟨h,g.representingSeparation_aux_permute _ (representingSeparation_aux_bijective h g),?_⟩
  ext i j
  exact congrFun (representingSeparation_aux_matching_eq h g j).symm i

end GroupOptimization.findingSeparation_aux_search

namespace GroupOptimization.GroupSFM.Machine.Run

open Matrix Polyhedra IP GroupOptimization.findingSeparation_aux_search
open scoped Classical

variable {Ω : Type*} {E : Env Ω} {p n r s : Ω → ℕ}

def representingSeparation_aux_parity (x : GF) := decide (x ≠ 0)

theorem representingSeparation_aux_xorBit {a c : Ω → Bool} (ha : SP E (fun u ↦ .bit (a u)))
    (hc : SP E (fun u ↦ .bit (c u))) : SP E (fun u ↦ .bit (a u ^^ c u)) := by
  refine (ha.holds.ite hc.not hc).congr fun u ↦ ?_
  cases a u <;> cases c u <;> rfl

theorem representingSeparation_aux_parityArray {x : ∀ u, Fin (s u) → GF}
    (h : SP E (fun u ↦ .vec (s u) fun j ↦ .bit (representingSeparation_aux_parity (x u j)))) :
    SP E (fun u ↦ .bit (representingSeparation_aux_parity (∑ j, x u j))) := by
  refine h.sumArray (G := fun _ ↦ GF) (x := x) (enc := fun _ i ↦ .bit (representingSeparation_aux_parity i))
    (no E) ⟨.const 1,.const 0⟩ ?_
  exact fun _ _ a c ↦ (a.representingSeparation_aux_xorBit c).congr fun _ ↦
    congrArg Value.bit ((by decide : ∀ a b : GF,
      (representingSeparation_aux_parity a ^^ representingSeparation_aux_parity b) =
        representingSeparation_aux_parity (a+b)) _ _)

private theorem representingSeparation_aux_ternaryBit {z : Ω → ℤ}
    (hz : SP E (fun u ↦ .rat (z u))) (ht : ∀ u, z u ∈ Set.range SignType.cast) :
    SP E (fun u ↦ .bit (representingSeparation_aux_parity (z u : GF))) := by
  refine (hz.eqQ (zeroQ E)).not.congr fun u ↦ ?_
  have h : ∀ x : SignType, Value.bit (!decide (((x.cast : ℤ) : ℚ) = 0)) =
      Value.bit (representingSeparation_aux_parity ((x.cast : ℤ) : GF)) := by
    intro x
    cases x <;> rfl
  obtain ⟨x,hx⟩ := ht u
  rw [← hx]
  exact h x

theorem representingSeparation_aux_binaryEntry {M : ∀ u, Mat ℤ (p u) (r u)} {N : ∀ u, Mat ℤ (r u) (s u)}
    (hm : SP E (fun u ↦ .mat (overQ (M u)))) (hn : SP E (fun u ↦ .mat (overQ (N u))))
    (hm' : ∀ u, TotallyUnimodular (M u)) (hn' : ∀ u, TotallyUnimodular (N u))
    {i : ∀ u, Fin (p u)} {j : ∀ u, Fin (s u)}
    (hi : SP E (fun u ↦ .idx (i u).val)) (hj : SP E (fun u ↦ .idx (j u).val)) :
    SP E (fun u ↦ .bit (representingSeparation_aux_parity (binary (M u * N u) (i u) (j u)))) := by
  have h : ∀ x y : GF, (representingSeparation_aux_parity x && representingSeparation_aux_parity y)
      = representingSeparation_aux_parity (x*y) := by decide
  have b : SP E (fun u ↦ .bit (representingSeparation_aux_parity (∑ d, binary (M u) (i u) d * binary (N u) d (j u)))) := by
    refine representingSeparation_aux_parityArray (x := fun u d ↦ binary (M u) (i u) d * binary (N u) d (j u)) ?_
    refine hn.len.vec fun _ l hd ↦ ?_
    have hx := representingSeparation_aux_ternaryBit (((hm.line hi).pull l).entry hd) fun t ↦ (hm' t.1).apply _ _
    have hy := representingSeparation_aux_ternaryBit (((hn.pull l).line hd).entry (hj.pull l)) fun t ↦ (hn' t.1).apply _ _
    exact (hx.and hy).congr fun _ ↦ congrArg Value.bit (h _ _)
  exact b.congr fun _ ↦ by unfold binary; rw [Matrix.map_mul,Matrix.mul_apply]

variable {A : ∀ u, Mat ℤ (p u) (n u)} {X : ∀ u, Finset (Fin (n u))}

theorem representingSeparation_aux_liftEntries (ha : SP E (fun u ↦ .mat (overQ (A u))))
    (hx : SP E (fun u ↦ .mask (X u))) :
    SP E (fun u ↦ .mat (overQ (findingSeparation_aux_search.lift (A u) (X u)))) :=
  (ha.representingSeparation_aux_columnsZ (ha.representingSeparation_aux_shoreChart hx)).representingSeparation_aux_columnsZ
    ((ha.representingSeparation_aux_topMask hx).orderedIndices (fun _ ↦ rfl))

theorem representingSeparation_aux_commonEntry {k : ℕ} {S : ∀ u, ListOf (A u) (X u) k}
    (ha : SP E (fun u ↦ .mat (overQ (A u)))) (hx : SP E (fun u ↦ .mask (X u)))
    (hs : SP E (fun u ↦ .mat (overQ (S u))))
    (hu : ∀ u, TotallyUnimodular (A u)) (h : ∀ u, Piece (A u) (X u) k (S u))
    {i : ∀ u, Fin (p u)} {j : Ω → Fin (arity k)}
    (hi : SP E (fun u ↦ .idx (i u).val)) (hj : SP E (fun u ↦ .idx (j u).val)) :
    SP E (fun u ↦ .bit (representingSeparation_aux_parity (images (A u) (X u) (S u) (i u) (j u)))) :=
  (ha.representingSeparation_aux_liftEntries hx).representingSeparation_aux_binaryEntry hs (fun u ↦ (hu u).submatrix id
    ((frame (A u) (X u)).I ∘ (top (A u) (X u)).orderEmbOfFin rfl))
    (fun u ↦ (h u).representingSeparation_aux_interface_tu) hi hj

theorem representingSeparation_aux_alignedIndices {k : ℕ} {S : ∀ u, ListOf (A u) (X u) k}
    {T : ∀ u, ListOf (A u) (X u)ᶜ k}
    (ha : SP E (fun u ↦ .mat (overQ (A u)))) (hx : SP E (fun u ↦ .mask (X u)))
    (hs : SP E (fun u ↦ .mat (overQ (S u)))) (ht : SP E (fun u ↦ .mat (overQ (T u))))
    (hu : ∀ u, TotallyUnimodular (A u)) (h : ∀ u, Piece (A u) (X u) k (S u))
    (g : ∀ u, Piece (A u) (X u)ᶜ k (T u)) :
    SP E (fun u ↦ .indices fun i ↦ (findingSeparation_aux_search.matching (h u) (g u) i).val) := by
  refine (const E (arity k)).vec fun D l hi ↦ ?_
  refine (const D (arity k)).selectIndex (fun t ↦ representingSeparation_aux_corresponding (h t.1) (g t.1) t.2)
    fun F m hj ↦ ?_
  let a := fun t : Steps (fun _ : Steps (fun _ : Ω ↦ arity k) ↦ arity k) ↦
    (images (A t.1.1) (X t.1.1)ᶜ (T t.1.1)).col t.2
  let b := fun t : Steps (fun _ : Steps (fun _ : Ω ↦ arity k) ↦ arity k) ↦
    (images (A t.1.1) (X t.1.1) (S t.1.1)).col t.1.2
  refine ((ha.len.pull (m.trans l)).all (R := fun t i ↦ a t i = b t i) ?_).iff
    fun _ ↦ funext_iff.symm
  intro _ v hr
  have q := v.trans (m.trans l)
  have hx' := hx.pull q
  have x := (ha.pull q).representingSeparation_aux_commonEntry hx'.findingSeparation_aux_otherShore (ht.pull q) (fun _ ↦ hu _)
    (fun _ ↦ g _) hr (hj.pull v)
  have y := (ha.pull q).representingSeparation_aux_commonEntry hx' (hs.pull q) (fun _ ↦ hu _)
    (fun _ ↦ h _) hr (hi.pull (v.trans m))
  have e : ∀ x y : GF, (!(representingSeparation_aux_parity x ^^ representingSeparation_aux_parity y)) = decide (x = y) := by decide
  exact (x.representingSeparation_aux_xorBit y).not.congr fun _ ↦ congrArg Value.bit (e _ _)

end GroupOptimization.GroupSFM.Machine.Run

namespace GroupOptimization

open Polyhedra GroupOptimization.findingSeparation_aux_search

namespace findingSeparation_aux_search

variable {p n k : ℕ} {A : Mat ℤ p n} {X : Finset (Fin n)}

structure Children (A : Mat ℤ p n) (X : Finset (Fin n)) (k : ℕ) where
  S : ListOf A X k
  T : ListOf A Xᶜ k
  spec : Aligned A X k S T

namespace Children

def left (C : Children A X k) := append (old A X) C.S
def right (C : Children A X k) := append (old A Xᶜ) C.T

def bits (C : Children A X k) :=
  GroupSFM.Machine.Value.vec (arity k) fun j ↦ .vec p fun i ↦
    .bit (decide ((images A X C.S).col j i ≠ 0))

def output (C : Children A X k) :=
  GroupSFM.Machine.Value.pair (.pair C.bits (.mat (overQ C.left)))
    (.pair C.bits (.mat (overQ C.right)))

end Children

theorem representingSeparation_aux_opposite (hs : Split (columnMatroid A) k X) : Split (columnMatroid A) k ↑(Xᶜ : Finset _) :=
  findingSeparation_aux_other A X ▸ hs.findingSeparation_aux_swap

noncomputable def divide (hu : TotallyUnimodular A) (hp : Earlier (columnMatroid A) k)
    (hs : Split (columnMatroid A) k X) (hk : k ≤ 2) : Children A X k :=
  ⟨_,_,representingSeparation_aux_aligned (representingSeparation_aux_piece hu hp hs hk)
    (representingSeparation_aux_piece hu hp (representingSeparation_aux_opposite hs) hk)⟩

end findingSeparation_aux_search

namespace GroupSFM.Machine.Run

open Polyhedra

variable {Ω : Type*} {E : Env Ω} {p n : Ω → ℕ} {k : ℕ}
  {A : ∀ u, Mat ℤ (p u) (n u)} {X : ∀ u, Finset (Fin (n u))}
  (ha : SP E (fun u ↦ .mat (overQ (A u)))) (hx : SP E (fun u ↦ .mask (X u)))
  (hu : ∀ u, TotallyUnimodular (A u)) (hp : ∀ u, Earlier (columnMatroid (A u)) k)
  (hs : ∀ u, Split (columnMatroid (A u)) k (X u)) (hk : k ≤ 2)

include ha hx

theorem representingSeparation_aux_shoreDirections :
    SP E (fun u ↦ .mat (overQ (directions (hu u) (hs u)))) := by
  exact hx.card.representingSeparation_aux_orientedColumns
    (ha.representingSeparation_aux_shoreOld hx hu) (ha.representingSeparation_aux_shoreBasis hx hu hs)

theorem representingSeparation_aux_splitMatrices :
    SP E (fun u ↦ (findingSeparation_aux_search.divide (hu u) (hp u) (hs u) hk).output) := by
  have hs' := fun u ↦ representingSeparation_aux_opposite (hs u)
  have a := ha.representingSeparation_aux_shoreDirections hx hu hs
  have b := ha.representingSeparation_aux_shoreDirections hx.findingSeparation_aux_otherShore hu hs'
  have c := ha.representingSeparation_aux_alignedIndices hx a b hu (fun u ↦ representingSeparation_aux_piece (hu u) (hp u) (hs u) hk)
    (fun u ↦ representingSeparation_aux_piece (hu u) (hp u) (hs' u) hk)
  have hbits : SP E (fun u ↦ (findingSeparation_aux_search.divide (hu u) (hp u) (hs u) hk).bits) := by
    refine (const E (arity k)).vec fun D l hj ↦ (ha.len.pull l).vec fun F m hi ↦ ?_
    have q := m.trans l
    exact (ha.pull q).representingSeparation_aux_commonEntry (hx.pull q) (a.pull q) (fun _ ↦ hu _)
      (fun _ ↦ representingSeparation_aux_piece (hu _) (hp _) (hs _) hk) hi (hj.pull m)
  exact (hbits.both ((ha.representingSeparation_aux_shoreOld hx hu).representingSeparation_aux_appendColumnsZ a)).both
    (hbits.both ((ha.representingSeparation_aux_shoreOld hx.findingSeparation_aux_otherShore hu).representingSeparation_aux_appendColumnsZ
      (b.representingSeparation_aux_columnsZ c)))

end GroupSFM.Machine.Run
end GroupOptimization

namespace GroupOptimization

open Polyhedra GroupOptimization.findingSeparation_aux_search GroupSFM.Machine

namespace GroupSFM.Machine.Run

universe w

theorem representingSeparation_aux_representSplit {Ω : Type w} {E : Env Ω} {p n k : Ω → ℕ}
    {A : ∀ u, Mat ℤ (p u) (n u)} {X : ∀ u, Finset (Fin (n u))}
    (ha : SP E (fun u ↦ .mat (overQ (A u)))) (hx : SP E (fun u ↦ .mask (X u)))
    (hd : SP E (fun u ↦ .idx (k u))) (hu : ∀ u, TotallyUnimodular (A u))
    (hp : ∀ u, Earlier (columnMatroid (A u)) (k u)) (hs : ∀ u, Split (columnMatroid (A u)) (k u) (X u))
    (hk : ∀ u, k u ≤ 2) :
    SP E (fun u ↦ (findingSeparation_aux_search.divide (hu u) (hp u) (hs u) (hk u)).output) := by
  have single {Ω' : Type w} {D : Env Ω'} {f : Ω' → Ω} (l : Lift D E f)
      (j : ℕ) (hj : j ≤ 2) (he : ∀ t, k (f t) = j) :
      SP D (fun t ↦ (findingSeparation_aux_search.divide (hu (f t)) (hp (f t)) (hs (f t)) (hk (f t))).output) := by
    refine ((ha.pull l).representingSeparation_aux_splitMatrices (hx.pull l) (fun _ ↦ hu _)
      (fun t ↦ he t ▸ hp (f t)) (fun t ↦ he t ▸ hs (f t)) hj).congr fun t ↦ ?_
    generalize_proofs
    cases he t
    rfl
  refine (hd.eq (const E 0)).branchOn (fun _ l ↦ single l 0 (by decide) (fun t ↦ t.2)) ?_
  intro D l
  refine ((hd.pull l).eq (const D 1)).branchOn
    (fun _ m ↦ single (m.trans l) 1 (by decide) (fun t ↦ t.2)) ?_
  intro _ m
  exact single (m.trans l) 2 (by decide) fun t ↦ by
    have h := hk t.1.1
    have h₀ := t.1.2
    have h₁ := t.2
    omega

end GroupSFM.Machine.Run

end GroupOptimization

/-!
## A.3. Effect of one split

Two local dependences glue precisely when their marker values agree.
To check that completed stages stay complete, lift cuts avoiding the new
marker to the parent. A divided triangle can first be moved to one side.
-/

namespace GroupOptimization.findingSeparation_aux_search

open Polyhedra Matrix Set

variable {p n k : ℕ} {A : Mat ℤ p n} {X : Finset (Fin n)}
  {S : ListOf A X k} {T : ListOf A Xᶜ k}

theorem Piece.binaryDecomposition_aux_range_images (h : Piece A X k S) :
    LinearMap.range (images A X S).mulVecLin = common A X := by
  apply le_antisymm
  · rw [range_mulVecLin,Submodule.span_le]
    exact fun _ hv ↦ ((h.range _).mp hv).1
  intro v hv
  by_cases e : v = 0
  · exact e ▸ Submodule.zero_mem _
  obtain ⟨i,rfl⟩ := (h.range _).mpr ⟨hv,e⟩
  exact ⟨Pi.single i 1,mulVec_single_one _ i⟩

theorem Piece.binaryDecomposition_aux_extend (h : Piece A X k S) (hu : TotallyUnimodular A) (z : Vec GF (arity k)) :
    ∃ x : Vec GF X.card, binary (child A X S) *ᵥ Fin.append x z = 0 := by
  have hv : images A X S *ᵥ z ∈ common A X := h.binaryDecomposition_aux_range_images ▸ ⟨z,rfl⟩
  have hm : -(images A X S *ᵥ z) ∈ LinearMap.range (restriction A X).mulVecLin := by
    rw [representingSeparation_aux_range_restriction]
    exact (space A X).neg_mem hv.1
  obtain ⟨x,hx⟩ := hm
  refine ⟨x,(representingSeparation_aux_child_kernel hu S _ _).mpr ?_⟩
  rw [mulVecLin_apply] at hx
  rw [hx,neg_add_cancel]

def project (X : Finset (Fin n)) (x : Vec GF n) : Vec GF X.card := x ∘ X.orderEmbOfFin rfl

def joined (X : Finset (Fin n)) (x : Vec GF n) {s : ℕ} (z : Vec GF s) :=
  Fin.append (project X x) z

theorem binaryDecomposition_aux_old_sums (A : Mat ℤ p n) (X : Finset (Fin n)) (x : Vec GF n) :
    binary A *ᵥ x =
      restriction A X *ᵥ project X x + restriction A Xᶜ *ᵥ project Xᶜ x := by
  ext i
  let f (j : Fin n) := binary A i j * x j
  exact ((X.sum_add_sum_compl f).symm.trans
    (congrArg₂ (· + ·) (representingSeparation_aux_order_sum X f).symm (representingSeparation_aux_order_sum Xᶜ f).symm))

theorem binaryDecomposition_aux_zero_iff (x y : Vec GF p) : x + y = 0 ↔ x = y := by
  have h : ∀ z : GF, -z = z := by decide
  rw [add_eq_zero_iff_eq_neg,show -y = y from funext fun _ ↦ h _]

theorem Aligned.binaryDecomposition_aux_glue (hc : Aligned A X k S T) (hu : TotallyUnimodular A) (x : Vec GF n) :
    binary A *ᵥ x = 0 ↔ ∃ z : Vec GF (arity k),
      binary (child A X S) *ᵥ joined X x z = 0 ∧
      binary (child A Xᶜ T) *ᵥ joined Xᶜ x z = 0 := by
  rw [binaryDecomposition_aux_old_sums A X,binaryDecomposition_aux_zero_iff]
  simp only [joined,representingSeparation_aux_child_kernel hu,binaryDecomposition_aux_zero_iff,← hc.equal]
  constructor
  · intro he
    have hv : restriction A X *ᵥ project X x ∈ common A X := by
      constructor
      · rw [← representingSeparation_aux_range_restriction]
        exact ⟨_,rfl⟩
      rw [← representingSeparation_aux_range_restriction,he]
      exact ⟨_,rfl⟩
    rw [← hc.left.binaryDecomposition_aux_range_images] at hv
    obtain ⟨z,hz⟩ := hv
    exact ⟨z,hz.symm,he.symm.trans hz.symm⟩
  rintro ⟨z,h,g⟩
  exact h.trans g.symm

end GroupOptimization.findingSeparation_aux_search

namespace GroupOptimization.findingSeparation_aux_search

open Polyhedra Set BinaryMatroids

variable {p n k s : ℕ} {A : Mat ℤ p n} {X : Finset (Fin n)} {S : ListOf A X k}

def extract (X : Finset (Fin n)) (B : Set (Fin (X.card+s))) : Set (Fin n) :=
  X.orderEmbOfFin rfl '' (Fin.castAdd s ⁻¹' B)

def OnlyOld (B : Set (Fin (n+s))) := ∀ i : Fin s, Fin.natAdd n i ∉ B

variable {B : Set (Fin (X.card+s))}

theorem binaryDecomposition_aux_extract_sub (X : Finset (Fin n)) (B : Set (Fin (X.card+s))) :
    extract X B ⊆ (X : Set (Fin n)) := by
  rintro _ ⟨i,_,rfl⟩
  exact X.orderEmbOfFin_mem rfl i

theorem binaryDecomposition_aux_forward (i : Fin X.card) :
    X.orderEmbOfFin rfl i ∈ extract X B ↔ Fin.castAdd s i ∈ B :=
  (X.orderEmbOfFin rfl).injective.mem_set_image

theorem binaryDecomposition_aux_extract_nonempty (ho : OnlyOld B) (hb : B.Nonempty) :
    (extract X B).Nonempty := by
  obtain ⟨i,hi⟩ := hb
  induction i using Fin.addCases with
  | left i => exact ⟨_,(binaryDecomposition_aux_forward i).mpr hi⟩
  | right j => exact (ho j hi).elim

theorem binaryDecomposition_aux_old_columns (hu : TotallyUnimodular A) (Z : Mat ℤ (top A X).card s)
    (ho : OnlyOld B) :
    (display A X Z).col '' B = (binary A).col '' extract X B := by
  ext x
  constructor
  · rintro ⟨i,hi,rfl⟩
    induction i using Fin.addCases with
    | left i => exact ⟨_,(binaryDecomposition_aux_forward i).mpr hi,(representingSeparation_aux_display_old hu Z i).symm⟩
    | right j => exact (ho j hi).elim
  rintro ⟨_,⟨i,hi,rfl⟩,rfl⟩
  exact ⟨_,hi,representingSeparation_aux_display_old hu Z i⟩

variable (h : Piece A X k S) (hu : TotallyUnimodular A)
include h hu

theorem Piece.binaryDecomposition_aux_within :
    Submodule.span GF (Set.range (display A X S).col) ≤ space A X := by
  rw [Submodule.span_le]
  rintro _ ⟨i,rfl⟩
  induction i using Fin.addCases with
  | left i =>
    rw [representingSeparation_aux_display_old hu]
    exact representingSeparation_aux_belongs A (X.orderEmbOfFin_mem rfl i)
  | right j =>
    rw [representingSeparation_aux_display_new]
    exact ((h.range _).mp ⟨_,rfl⟩).1.1

theorem Piece.binaryDecomposition_aux_ground_rank :
    rank (columnMatroid (child A X S)) (columnMatroid (child A X S)).E = rank (columnMatroid A) X := by
  rw [rank_columns (representingSeparation_aux_display_rep hu S) Subset.rfl,findingSeparation_aux_ground,image_univ,
    rank_columns (findingSeparation_aux_rep A) (by simp)]
  have he : Submodule.span GF (Set.range (display A X S).col) = space A X := by
    refine le_antisymm (h.binaryDecomposition_aux_within hu) (Submodule.span_mono ?_)
    rintro _ ⟨i,hi,rfl⟩
    obtain ⟨u,rfl⟩ : i ∈ Set.range (X.orderEmbOfFin rfl) :=
      by rw [Finset.range_orderEmbOfFin]; exact hi
    exact ⟨_,representingSeparation_aux_display_old hu S u⟩
  rw [he]
  rfl

variable {B : Set (Fin (X.card+arity k))}

theorem Piece.binaryDecomposition_aux_opposite_span (ho : OnlyOld B) :
    Submodule.span GF ((display A X S).col '' ((columnMatroid (child A X S)).E \ B)) =
      space A X ⊓ Submodule.span GF ((binary A).col '' ((columnMatroid A).E \ extract X B)) := by
  rw [findingSeparation_aux_ground,findingSeparation_aux_ground]
  let U := Submodule.span GF ((display A X S).col '' (univ \ B))
  let V := Submodule.span GF ((binary A).col '' (univ \ extract X B))
  have hU : U ≤ space A X :=
    (Submodule.span_mono (image_subset_range _ _)).trans (h.binaryDecomposition_aux_within hu)
  have hy : space A Xᶜ ≤ V := by
    apply Submodule.span_mono
    exact image_mono fun _ hi ↦ ⟨mem_univ _,fun hc ↦ Finset.mem_compl.mp hi (binaryDecomposition_aux_extract_sub X B hc)⟩
  have hc : common A X ≤ U := by
    rw [← h.binaryDecomposition_aux_range_images,Matrix.range_mulVecLin]
    apply Submodule.span_mono
    rintro _ ⟨i,rfl⟩
    exact ⟨_,⟨mem_univ _,ho i⟩,representingSeparation_aux_display_new S i⟩
  have hl : U ≤ V := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    induction i using Fin.addCases with
    | left i =>
      rw [representingSeparation_aux_display_old hu]
      exact Submodule.subset_span ⟨_,⟨mem_univ _,fun he ↦ hi.2 ((binaryDecomposition_aux_forward i).mp he)⟩,rfl⟩
    | right j =>
      rw [representingSeparation_aux_display_new]
      exact hy ((h.range _).mp ⟨_,rfl⟩).1.2
  have hr : V ≤ U ⊔ space A Xᶜ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    by_cases hmem : i ∈ X
    · obtain ⟨u,rfl⟩ : i ∈ Set.range (X.orderEmbOfFin rfl) :=
        by rw [Finset.range_orderEmbOfFin]; exact hmem
      exact Submodule.mem_sup_left (Submodule.subset_span
        ⟨_,⟨mem_univ _,fun he ↦ hi.2 ((binaryDecomposition_aux_forward u).mpr he)⟩,representingSeparation_aux_display_old hu S u⟩)
    exact Submodule.mem_sup_right (representingSeparation_aux_belongs A (Finset.mem_compl.mpr hmem))
  refine le_antisymm (le_inf hU hl) ?_
  intro x hx
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp (hr hx.2)
  refine U.add_mem ha (hc ⟨?_,hb⟩)
  simpa using (space A X).sub_mem hx.1 (hU ha)

end GroupOptimization.findingSeparation_aux_search

namespace GroupOptimization.findingSeparation_aux_search

open Polyhedra BinaryMatroids Set

variable {p n k j s : ℕ} {A : Mat ℤ p n} {X : Finset (Fin n)}
  {S : ListOf A X k} {B : Set (Fin (X.card+s))}

theorem binaryDecomposition_aux_extract_card (ho : OnlyOld B) : (extract X B).ncard = B.ncard := by
  have he : Fin.castAdd s '' (Fin.castAdd s ⁻¹' B) = B := by
    rw [image_preimage_eq_of_subset]
    intro i hi
    induction i using Fin.addCases with
    | left i => exact mem_range_self _
    | right j => exact (ho j hi).elim
  have hi : Function.Injective (Fin.castAdd s : Fin X.card → _) := Fin.castAdd_injective _ _
  rw [extract,ncard_image_of_injective _ (X.orderEmbOfFin rfl).injective,
    ← ncard_image_of_injective (Fin.castAdd s ⁻¹' B) hi,he]

theorem binaryDecomposition_aux_extract_rank (hu : TotallyUnimodular A) (Z : Mat ℤ (top A X).card s)
    (ho : OnlyOld B) :
    rank (columnMatroid (child A X Z)) B = rank (columnMatroid A) (extract X B) := by
  rw [rank_columns (representingSeparation_aux_display_rep hu Z) (by simp),
    rank_columns (findingSeparation_aux_rep A) (by simp),binaryDecomposition_aux_old_columns hu Z ho]

theorem binaryDecomposition_aux_extract_indep (hu : TotallyUnimodular A) (Z : Mat ℤ (top A X).card s)
    (ho : OnlyOld B) :
    (columnMatroid (child A X Z)).Indep B ↔ (columnMatroid A).Indep (extract X B) := by
  rw [indep_iff_rank,indep_iff_rank,binaryDecomposition_aux_extract_rank hu Z ho,binaryDecomposition_aux_extract_card ho]

theorem binaryDecomposition_aux_inherit (hu : TotallyUnimodular A) (Z : Mat ℤ (top A X).card s)
    (ho : OnlyOld B) (hc : (columnMatroid A).IsCircuit (extract X B)) :
    (columnMatroid (child A X Z)).IsCircuit B := by
  refine Matroid.isCircuit_iff_forall_ssubset.mpr
    ⟨⟨fun h ↦ hc.not_indep ((binaryDecomposition_aux_extract_indep hu Z ho).mp h),by simp⟩,?_⟩
  intro I hi
  have ho' : OnlyOld I := fun j hj ↦ ho j (hi.1 hj)
  apply (binaryDecomposition_aux_extract_indep hu Z ho').mpr
  apply (Matroid.isCircuit_iff_forall_ssubset.mp hc).2
  refine ⟨image_mono (preimage_mono hi.1),fun he ↦ ?_⟩
  have hm := ncard_le_ncard he
  rw [binaryDecomposition_aux_extract_card ho,binaryDecomposition_aux_extract_card ho'] at hm
  exact (ncard_lt_ncard hi).not_ge hm

variable (h : Piece A X k S) (hu : TotallyUnimodular A) {B : Set (Fin (X.card+arity k))}
include h hu

theorem Piece.binaryDecomposition_aux_connectivity (ho : OnlyOld B) :
    BinaryMatroids.connectivity (columnMatroid (child A X S)) B = BinaryMatroids.connectivity (columnMatroid A) (extract X B) := by
  have sub : Submodule.span GF ((binary A).col '' extract X B) ≤ space A X :=
    Submodule.span_mono (image_mono (binaryDecomposition_aux_extract_sub _ _))
  rw [← SignedSums.finrank_intersection (representingSeparation_aux_display_rep hu S) (by simp),
    ← SignedSums.finrank_intersection (findingSeparation_aux_rep A) (by simp),
    binaryDecomposition_aux_old_columns hu S ho,h.binaryDecomposition_aux_opposite_span hu ho,
    ← inf_assoc,inf_eq_left.mpr sub]

theorem Piece.binaryDecomposition_aux_opposite_rank (ho : OnlyOld B) :
    rank (columnMatroid (child A X S)) ((columnMatroid (child A X S)).E \ B) ≤
      rank (columnMatroid A) ((columnMatroid A).E \ extract X B) := by
  rw [rank_columns (representingSeparation_aux_display_rep hu S) sdiff_subset,rank_columns (findingSeparation_aux_rep A) sdiff_subset,
    h.binaryDecomposition_aux_opposite_span hu ho]
  exact Submodule.finrank_mono inf_le_right

theorem Piece.binaryDecomposition_aux_lift_split (hs : Split (columnMatroid A) k X)
    (ho : OnlyOld B) (hb : Split (columnMatroid (child A X S)) j B) :
    Split (columnMatroid A) j (extract X B) := by
  have sub : (columnMatroid A).E \ ↑X ⊆ (columnMatroid A).E \ extract X B :=
    fun _ hi ↦ ⟨hi.1,fun he ↦ hi.2 (binaryDecomposition_aux_extract_sub X B he)⟩
  refine ⟨by simp,⟨binaryDecomposition_aux_extract_nonempty ho hb.2.1.1,fun hj ↦ ?_⟩,
    ⟨hs.2.2.1.1.mono sub,fun hj ↦ ?_⟩,
    (h.binaryDecomposition_aux_connectivity hu ho).symm.trans hb.2.2.2⟩
  · rw [← binaryDecomposition_aux_extract_rank hu S ho]
    exact hb.2.1.2 hj
  exact (hb.2.2.1.2 hj).trans_le (h.binaryDecomposition_aux_opposite_rank hu ho)

end GroupOptimization.findingSeparation_aux_search

namespace GroupOptimization.findingSeparation_aux_search

open Polyhedra BinaryMatroids Set TriangleSums

def tail (n s : ℕ) := Set.range (Fin.natAdd n : Fin s → Fin (n+s))

@[simp] theorem binaryDecomposition_aux_tail_card (n s : ℕ) : (tail n s).ncard = s := by
  rw [tail,ncard_range_of_injective (Fin.natAdd_injective s n)]
  simp

variable {p n k j s : ℕ} {A : Mat ℤ p n} {X : Finset (Fin n)}
  {S : ListOf A X k} {M : Matroid (Fin (n+s))}

private theorem binaryDecomposition_aux_triangle {p n : ℕ} {Y : Set (Fin n)} {M : Matroid (Fin n)}
    (D : Mat GF p n) (hr : Represents D M) (he : M.E = univ)
    (hc : Y.ncard = 3) (hd : rank M Y ≤ 2)
    (hn : ∀ i ∈ Y, D.col i ≠ 0) (hi : Y.InjOn D.col) : M.IsCircuit Y := by
  apply Matroid.isCircuit_iff_dep_forall_sdiff_singleton_indep.mpr
  refine ⟨⟨fun h ↦ ?_,by simp [he]⟩,?_⟩
  · rw [indep_iff_rank,hc] at h
    omega
  intro j hj
  obtain ⟨a,b,hab,h⟩ := ncard_eq_two.mp (show (Y \ {j}).ncard = 2 by
    rw [ncard_sdiff_singleton_of_mem hj,hc])
  have ht : ({a,b} : Set _) ⊆ Y := h ▸ sdiff_subset
  have ha := ht (mem_insert a _)
  have hb := ht (mem_insert_of_mem _ (mem_singleton b))
  rw [h,hr _ (by simp [he]),linearIndepOn_pair_iff _ hab (hn a ha)]
  intro c
  have hz : ∀ t : GF, t = 0 ∨ t = 1 := by decide
  rcases hz c with rfl|rfl
  · rw [zero_smul]
    exact (hn b hb).symm
  rw [one_smul]
  exact fun e ↦ hab (hi ha hb e)

theorem Piece.binaryDecomposition_aux_triangle (h : Piece A X k S) (hu : TotallyUnimodular A)
    (hs : Split (columnMatroid A) k X) (hk : k ≤ 2) (h₃ : arity k = 3) :
    (columnMatroid (child A X S)).IsCircuit (tail X.card (arity k)) := by
  apply findingSeparation_aux_search.binaryDecomposition_aux_triangle _
    (representingSeparation_aux_display_rep hu S) (findingSeparation_aux_ground _)
    ((binaryDecomposition_aux_tail_card ..).trans h₃)
  · rw [rank_columns (representingSeparation_aux_display_rep hu S) (by simp)]
    have he : Submodule.span GF ((display A X S).col '' tail X.card (arity k)) ≤ common A X := by
      apply Submodule.span_le.mpr
      rintro _ ⟨_,⟨i,rfl⟩,rfl⟩
      rw [representingSeparation_aux_display_new]
      exact ((h.range _).mp ⟨_,rfl⟩).1
    exact (Submodule.finrank_mono he).trans ((representingSeparation_aux_common_dim A X).trans hs.2.2.2 ▸ hk)
  · rintro _ ⟨i,rfl⟩
    rw [representingSeparation_aux_display_new]
    exact ((h.range _).mp ⟨_,rfl⟩).2
  rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ he
  rw [representingSeparation_aux_display_new,representingSeparation_aux_display_new] at he
  exact congrArg _ (h.distinct he)

private theorem binaryDecomposition_aux_old_cut (hs : s ≤ 1 ∨ s = 3 ∧ M.IsCircuit (tail n s))
    (hp : Earlier M j) {Y} (hy : Split M j Y) :
    ∃ I, Split M j I ∧ OnlyOld (n := n) (s := s) I := by
  rcases hs with hs|⟨hs,hc⟩
  · by_cases h : OnlyOld (n := n) (s := s) Y
    · exact ⟨_,hy,h⟩
    unfold OnlyOld at h
    push Not at h
    obtain ⟨i,hi⟩ := h
    refine ⟨_,hy.findingSeparation_aux_swap,fun j hj ↦ hj.2 ?_⟩
    rwa [show j = i by omega]
  have ht : (tail n s).ncard = 3 := (binaryDecomposition_aux_tail_card ..).trans hs
  have hf : IsVirtualSeparatorFamily M {tail n s} := by
    refine ⟨Set.pairwise_singleton ..,?_⟩
    rintro _ (rfl : _ = _)
    exact ⟨hc.subset_ground,.inr ⟨ht,hc⟩⟩
  obtain ⟨I,hi,_,hw⟩ := findingSeparation_aux_settled hp hf hy
  rcases hw _ (mem_singleton _) ht with h | h
  · exact ⟨_,hi.findingSeparation_aux_swap,fun i hi ↦ hi.2 (h ⟨i,rfl⟩)⟩
  exact ⟨_,hi,fun i hi ↦ (h ⟨i,rfl⟩).2 hi⟩

theorem Piece.binaryDecomposition_aux_persistent (h : Piece A X k S) (hu : TotallyUnimodular A)
    (hp : Earlier (columnMatroid A) k) (hs : Split (columnMatroid A) k X) (hk : k ≤ 2) :
    Earlier (columnMatroid (child A X S)) k := by
  have hw : arity k ≤ 1 ∨ arity k = 3 := by interval_cases k <;> decide
  have hm : arity k ≤ 1 ∨ arity k = 3 ∧
      (columnMatroid (child A X S)).IsCircuit (tail X.card (arity k)) :=
    hw.imp_right fun h₃ ↦ ⟨h₃,h.binaryDecomposition_aux_triangle hu hs hk h₃⟩
  intro j hj
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro Y hy
    obtain ⟨I,hi,ho⟩ := binaryDecomposition_aux_old_cut hm (fun u hu ↦ ih u hu (hu.trans hj)) hy
    exact hp j hj _ (h.binaryDecomposition_aux_lift_split hu hs ho hi)

end GroupOptimization.findingSeparation_aux_search

/-!
### Bounding the number of splits

At stage zero use the number of columns minus one. At each positive stage
use the rank minus the stage minus one. The sum over the two children is
one less than the parent's value.
-/

namespace GroupOptimization.findingSeparation_aux_search

open Polyhedra IP BinaryMatroids Set
open scoped Matrix

variable {p n k : ℕ} {A : Mat ℤ p n} {X : Finset (Fin n)}
  {S : ListOf A X k} {T : ListOf A Xᶜ k}

noncomputable def credit (A : Mat ℤ p n) (k : ℕ) :=
  (if k = 0 then n else rank (columnMatroid A) (columnMatroid A).E - k) - 1

theorem binaryDecomposition_aux_credit_le (A : Mat ℤ p n) (k : ℕ) : credit A k ≤ n := by
  have hr : rank (columnMatroid A) (columnMatroid A).E ≤ n := by
    rw [rank_columns (findingSeparation_aux_rep A) Subset.rfl,findingSeparation_aux_ground,
      Set.image_univ,← Matrix.rank_eq_finrank_span_cols]
    simpa using Matrix.rank_le_card_width (binary A)
  unfold credit
  split <;> omega

theorem binaryDecomposition_aux_rows_le (A : Mat ℤ p n) (X : Finset (Fin n)) : (top A X).card ≤ p := by
  refine (Finset.card_le_univ _).trans ?_
  rw [Fintype.card_fin]
  simpa using Matrix.rank_le_card_height (overQ A)

theorem Aligned.binaryDecomposition_aux_decrease (h : Aligned A X k S T) (hu : TotallyUnimodular A)
    (hs : Split (columnMatroid A) k X) :
    credit (child A X S) k + credit (child A Xᶜ T) k + 1 = credit A k := by
  have hy := hs.2.2.1
  rw [findingSeparation_aux_other] at hy
  by_cases hk : k = 0
  · subst k
    have hl : 0 < X.card := Finset.card_pos.mpr (Finset.coe_nonempty.mp hs.2.1.1)
    have hr : 0 < Xᶜ.card := Finset.card_pos.mpr (Finset.coe_nonempty.mp hy.1)
    simp only [credit,arity,pow_zero,Nat.sub_self,ite_true,add_zero,Finset.card_compl,
      Fintype.card_fin] at *
    omega
  have hp : 0 < k := Nat.pos_of_ne_zero hk
  have hc := hs.2.2.2
  rw [connectivity,findingSeparation_aux_other] at hc
  have hl := hs.2.1.2 hp
  have hr := hy.2 hp
  simp only [credit,hk,ite_false,h.left.binaryDecomposition_aux_ground_rank hu,h.right.binaryDecomposition_aux_ground_rank hu]
  omega

theorem binaryDecomposition_aux_arity_bound (hk : k ≤ 2) : arity k ≤ 3 := by interval_cases k <;> decide

end GroupOptimization.findingSeparation_aux_search

/-!
### Routing the old edges

Each physical column and each virtual column has a numerical label.
The two copies of a virtual column share a label. Empty markers have
no labels, so the link identifiers also record which endpoints to route.
-/

open private key_owner joined_invariant label_preimage_size from GroupOptimization.TU.StarRefinement
open private keysApart topology_perm from GroupOptimization.TU.LaminarTreeAlg

namespace GroupOptimization.binaryDecomposition_aux_data

export GroupOptimization.StarRefinement (Bag Link SumTree joined)
export GroupOptimization.LaminarTrees (Node slots keep link_eq nextLabel nextLabel_gt keys
  newLink goes send route before after Routing plug fork Follows)

end GroupOptimization.binaryDecomposition_aux_data

/-!
### Maintaining the decomposition

The state stores a list of matrices and a list of links. Its invariants
include the tree structure, the rank conditions on each bag, extension
on each incident marker, and the global projection of the glued kernel.
-/

namespace GroupOptimization.findingSeparation_aux_search

open Polyhedra binaryDecomposition_aux_data Matrix

structure BagData where
  id : ℕ
  p : ℕ
  n : ℕ
  A : Mat ℤ p n
  label : Fin n → ℕ

namespace BagData

variable (b : BagData)

/-- Address information for routing. A binary bag uses one block of columns. -/
def header : binaryDecomposition_aux_data.Node := ⟨b.id,b.n,0,0,b.label,fun _ ↦ false⟩

def display : Bag := ⟨b.id,b.n,.matrix b.p b.A,b.label,fun _ ↦ false⟩

def kernel (y : ℕ → GF) := binary b.A *ᵥ (y ∘ b.label) = 0

def slot (l : Link) := b.label ⁻¹' l.labels

def Extends (l : Link) :=
  ∀ t : ℕ → GF, ∃ x, binary b.A *ᵥ x = 0 ∧ ∀ i ∈ b.slot l, x i = t (b.label i)

def Proper (l : Link) :=
  (l.keys.length = 3 → (columnMatroid b.A).IsCircuit (b.slot l)) ∧ b.Extends l

def Ready (ls : List Link) (k : ℕ) : Prop :=
  TotallyUnimodular b.A ∧ Earlier (columnMatroid b.A) k ∧
  ∀ l ∈ ls, l.incident b.id → b.Proper l

end BagData

structure State where
  nodes : List BagData
  links : List Link

variable {p n k : ℕ} {A : Mat ℤ p n}

namespace State

variable (T : State)

def addresses : SumTree := ⟨T.nodes.map (fun b ↦ b.header.bag),T.links⟩
def tree : SumTree := ⟨T.nodes.map BagData.display,T.links⟩
def total := (T.nodes.map BagData.n).sum
noncomputable def budget (k : ℕ) := (T.nodes.map fun b ↦ credit b.A k).sum

def glued (z : Vec GF n) :=
  ∃ y : ℕ → GF, (∀ i : Fin n, y i.val = z i) ∧ ∀ b ∈ T.nodes, b.kernel y

def Short (p n : ℕ) :=
  (∀ b ∈ T.nodes, b.p ≤ p ∧ b.id ≤ T.links.length) ∧
    ∀ l ∈ T.links, l.id ≤ T.links.length ∧ ∀ i ∈ l.keys, i < n + 3*T.links.length

structure Good (A : Mat ℤ p n) (k : ℕ) : Prop where
  pos : 1 ≤ n
  topology : T.addresses.topology
  names : T.addresses.labelling n
  count : T.nodes.length = T.links.length+1
  short : T.Short p n
  arity : ∀ l ∈ T.links, l.keys.length = 0 ∨ l.keys.length = 1 ∨ l.keys.length = 3
  bags : ∀ b ∈ T.nodes, b.Ready T.links k
  projection : ∀ z : Vec GF n, T.glued z ↔ binary A *ᵥ z = 0

variable {T}

theorem Good.binaryDecomposition_aux_ids (h : T.Good A k) : (T.nodes.map BagData.id).Nodup := by
  have hx := h.topology.2.1
  rw [addresses,List.map_map] at hx
  exact hx

theorem Good.binaryDecomposition_aux_unique (h : T.Good A k) {b c : BagData} (hb : b ∈ T.nodes) (hc : c ∈ T.nodes)
    (he : b.id = c.id) : b = c :=
  List.inj_on_of_nodup_map h.binaryDecomposition_aux_ids hb hc he

theorem Good.binaryDecomposition_aux_actual_tree (h : T.Good A k) : T.tree.topology ∧ T.tree.labelling n := by
  constructor
  · have hx := h.topology
    simp only [GroupOptimization.StarRefinement.SumTree.topology,addresses,tree,List.map_map] at hx ⊢
    exact hx
  refine ⟨?_,?_,h.names.2.2.1,h.names.2.2.2.1,?_⟩
  · intro b hb
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hb
    exact h.names.1 u.header.bag (List.mem_map_of_mem (f := fun t ↦ t.header.bag) hu)
  · intro a
    obtain ⟨b,⟨hb,ha⟩,he⟩ := h.names.2.1 a
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hb
    refine ⟨u.display,⟨List.mem_map_of_mem hu,ha⟩,?_⟩
    rintro c ⟨hc,hd⟩
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hc
    have e := he v.header.bag ⟨List.mem_map_of_mem hv,hd⟩
    exact congrArg BagData.display (h.binaryDecomposition_aux_unique hv hu (congrArg GroupOptimization.StarRefinement.Bag.id e))
  intro b hb
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hb
  exact h.names.2.2.2.2 u.header.bag (List.mem_map_of_mem hu)

end State

end GroupOptimization.findingSeparation_aux_search

namespace GroupOptimization.findingSeparation_aux_search

open Polyhedra binaryDecomposition_aux_data Matrix

variable {p n : ℕ} {A : Mat ℤ p n}

def root (A : Mat ℤ p n) : BagData := ⟨0,p,n,A,Fin.val⟩
def initial (A : Mat ℤ p n) : State := ⟨[root A],[]⟩

theorem binaryDecomposition_aux_count_initial : (initial A).total = n := by simp [initial,State.total,root]

theorem binaryDecomposition_aux_initial_good (hu : TotallyUnimodular A) (hn : 1 ≤ n) :
    (initial A).Good A 0 := by
  let b := (root A).header.bag
  refine ⟨hn,?_,?_,rfl,?_,by simp [initial],?_,?_⟩
  · change (GroupOptimization.StarRefinement.SumTree.mk [b] []).topology
    simp only [GroupOptimization.StarRefinement.SumTree.topology,List.map_singleton,List.map_nil,
      List.nodup_singleton,List.nodup_nil,List.not_mem_nil,false_implies,implies_true,
      List.mem_singleton,true_and]
    refine ⟨by simp,?_⟩
    rintro _ rfl _ rfl
    exact Relation.EqvGen.refl _
  · change (GroupOptimization.StarRefinement.SumTree.mk [b] []).labelling n
    refine ⟨?_,?_,by simp,by simp,?_⟩
    · intro c hc
      obtain rfl := List.mem_singleton.mp hc
      exact ⟨Fin.val_injective,fun _ _ ↦ rfl⟩
    · intro i
      exact ⟨b,⟨List.mem_cons_self,i,rfl⟩,fun _ h ↦ List.mem_singleton.mp h.1⟩
    intro c hc a ha
    obtain rfl := List.mem_singleton.mp hc
    refine ⟨fun ⟨i,hi⟩ ↦ ?_,by simp⟩
    rw [← hi] at ha
    exact (i.isLt.not_ge ha).elim
  · simp [State.Short,initial,root]
  · intro c hc
    obtain rfl : c = root A := List.mem_singleton.mp hc
    exact ⟨hu,fun j hj ↦ (Nat.not_lt_zero j hj).elim,by simp [initial]⟩
  intro z
  constructor
  · rintro ⟨y,he,hb⟩
    have hy : y ∘ (Fin.val : Fin n → ℕ) = z := funext he
    rw [← hy]
    exact hb _ List.mem_cons_self
  intro hz
  let y := Function.extend Fin.val z 0
  have hy : y ∘ (Fin.val : Fin n → ℕ) = z := funext (Fin.val_injective.extend_apply _ _)
  refine ⟨y,congrFun hy,?_⟩
  intro c hc
  obtain rfl : c = root A := List.mem_singleton.mp hc
  change binary A *ᵥ (y ∘ (Fin.val : Fin n → ℕ)) = 0
  rwa [hy]

end GroupOptimization.findingSeparation_aux_search

namespace GroupOptimization.findingSeparation_aux_search

open Polyhedra binaryDecomposition_aux_data Set GroupSFM.Machine

variable {p n k : ℕ} {A : Mat ℤ p n} {T : State} {l : Link}

namespace BagData

variable (b : BagData) (ls : List Link)

def shares (i j : Fin b.n) :=
  i = j ∨ ∃ l ∈ ls, l.incident b.id ∧ i ∈ b.slot l ∧ j ∈ b.slot l

theorem binaryDecomposition_aux_shares_self (i : Fin b.n) : ∃ j, b.shares ls i j := ⟨i,Or.inl rfl⟩

noncomputable def atom (i : Fin b.n) := pick (b.binaryDecomposition_aux_shares_self ls i)

noncomputable def cut (k : ℕ) := search (columnMatroid b.A) (b.atom ls) k

end BagData

namespace State.Good

variable (h : T.Good A k) {b : BagData} (hb : b ∈ T.nodes) {i j : Fin b.n}
include h hb

theorem binaryDecomposition_aux_slot_card (hl : l ∈ T.links) (hi : l.incident b.id) :
    (b.slot l).ncard = l.keys.length :=
  label_preimage_size h.names (b := b.header.bag) (List.mem_map_of_mem hb) hl hi

omit hb in
private theorem binaryDecomposition_aux_owns {m : Link} (hl : l ∈ T.links) (hm : m ∈ T.links)
    (hi : i ∈ b.slot l) (hj : i ∈ b.slot m) : l = m :=
  key_owner h.names.2.2.1 hl hm hi hj

omit hb in
theorem binaryDecomposition_aux_atom_eq : b.atom T.links i = b.atom T.links j ↔ b.shares T.links i j := by
  have hi : b.shares T.links i (b.atom T.links i) := pick_spec (b.binaryDecomposition_aux_shares_self _ i)
  have hj : b.shares T.links j (b.atom T.links j) := pick_spec (b.binaryDecomposition_aux_shares_self _ j)
  have sym {i j} : b.shares T.links i j → b.shares T.links j i := by
    rintro (h | ⟨l,hl,hb,hi,hj⟩)
    · exact Or.inl h.symm
    exact Or.inr ⟨l,hl,hb,hj,hi⟩
  have trans {i j r} : b.shares T.links i j → b.shares T.links j r → b.shares T.links i r := by
    rintro (rfl|⟨l,hl,hi,ha,hj⟩) hb'
    · exact hb'
    rcases hb' with rfl|⟨m,hm,_,hj',hr⟩
    · exact .inr ⟨l,hl,hi,ha,hj⟩
    obtain rfl := h.binaryDecomposition_aux_owns hl hm hj hj'
    exact .inr ⟨l,hl,hi,ha,hr⟩
  constructor
  · intro he
    rw [he] at hi
    exact trans hi (sym hj)
  intro hij
  exact le_antisymm (le_pick _ (trans (sym hij) hi)) (le_pick _ (trans hij hj))

theorem binaryDecomposition_aux_marked : Marked (columnMatroid b.A) (b.atom T.links) := by
  intro i j e hn
  obtain ⟨l,hl,hb',hi,hj⟩ := ((h.binaryDecomposition_aux_atom_eq).mp e).resolve_left hn
  have hf : b.atom T.links ⁻¹' {b.atom T.links i} = b.slot l := by
    ext u
    change b.atom _ u = b.atom _ i ↔ _
    rw [h.binaryDecomposition_aux_atom_eq]
    constructor
    · rintro (rfl | ⟨m,hm,_,hu,hi'⟩)
      · exact hi
      obtain rfl := h.binaryDecomposition_aux_owns hl hm hi hi'
      exact hu
    exact fun hu ↦ .inr ⟨l,hl,hb',hu,hi⟩
  have hc := h.binaryDecomposition_aux_slot_card hb hl hb'
  have hgt : 1 < (b.slot l).ncard := lt_of_not_ge fun he ↦
    hn (((ncard_le_one_iff (s := b.slot l)).mp he) hi hj)
  have h₃ : l.keys.length = 3 := by have := h.arity l hl; omega
  rw [hf]
  exact ⟨hc.trans h₃,((h.bags b hb).2.2 l hl hb').1 h₃⟩

theorem binaryDecomposition_aux_cut_answer (hk : k ≤ 2) :
    Answer (columnMatroid b.A) (b.atom T.links) k (b.cut T.links k) :=
  findingSeparation_aux_answer (findingSeparation_aux_ground _) hk (h.bags b hb).2.1 (h.binaryDecomposition_aux_marked hb)

omit hb in
theorem binaryDecomposition_aux_fits {X : Finset (Fin b.n)} (hw : Whole (b.atom T.links) X)
    (l : Link) (hl : l ∈ T.links) (hi : l.incident b.id) (hn : ¬ binaryDecomposition_aux_data.goes b.header X l) :
    b.slot l ⊆ (↑(Xᶜ : Finset _) : Set (Fin b.n)) := by
  obtain ⟨i,hi',hn'⟩ := not_subset.mp hn
  intro j hj
  exact Finset.mem_compl.mpr fun hx ↦ hn' (hw j i
    ((h.binaryDecomposition_aux_atom_eq).mpr (.inr ⟨l,hl,hi,hj,hi'⟩)) hx)

end State.Good
end GroupOptimization.findingSeparation_aux_search

namespace GroupOptimization.findingSeparation_aux_search

open Polyhedra binaryDecomposition_aux_data Set

namespace BagData

variable (b : BagData) {s : ℕ} (X : Finset (Fin b.n)) (g : Fin s ↪ ℕ)

def branch (i : ℕ) (D : Mat ℤ (top b.A X).card s) : BagData :=
  ⟨i,_,_,child b.A X D,Fin.append (b.label ∘ X.orderEmbOfFin rfl) g⟩

variable (i : ℕ) (D : Mat ℤ (top b.A X).card s)

theorem binaryDecomposition_aux_branch_labels :
    (b.branch X g i D).header.bag.labels = b.label '' (X : Set _) ∪ Set.range g := by
  change Set.range (Fin.append (b.label ∘ X.orderEmbOfFin rfl) g) = _
  rw [← Finset.range_orderEmbOfFin X rfl,← Set.range_comp]
  ext t
  constructor
  · rintro ⟨u,rfl⟩
    induction u using Fin.addCases
    · rw [Fin.append_left]
      exact .inl (mem_range_self _)
    rw [Fin.append_right]
    exact .inr (mem_range_self _)
  rintro (⟨j,rfl⟩|⟨j,rfl⟩)
  · exact ⟨_,Fin.append_left _ _ j⟩
  exact ⟨_,Fin.append_right _ _ j⟩

theorem binaryDecomposition_aux_branch_inj (hi : Function.Injective b.label) (hd : Disjoint (Set.range b.label) (Set.range g)) :
    Function.Injective (b.branch X g i D).label := by
  change Function.Injective (Fin.append (b.label ∘ X.orderEmbOfFin rfl) g)
  intro a c
  induction a using Fin.addCases <;> induction c using Fin.addCases <;>
    simp only [Fin.append_left,Fin.append_right,Function.comp_apply]
  · exact fun e ↦ congrArg _ ((X.orderEmbOfFin rfl).injective (hi e))
  · exact fun e ↦ (Set.disjoint_left.mp hd (mem_range_self _) ⟨_,e.symm⟩).elim
  · exact fun e ↦ (Set.disjoint_left.mp hd (mem_range_self _) ⟨_,e⟩).elim
  exact fun e ↦ congrArg _ (g.injective e)

end BagData

structure Fork (n k : ℕ) where
  b : BagData
  bs : List BagData
  ls : List Link
  X : Finset (Fin b.n)
  S : ListOf b.A X k
  T : ListOf b.A Xᶜ k
  spec : Aligned b.A X k S T
  split : Split (columnMatroid b.A) k X
  keep : Whole (b.atom ls) X

namespace Fork

variable {p n k : ℕ} {A : Mat ℤ p n} (F : Fork n k)

def before : State := ⟨F.b :: F.bs,F.ls⟩
def keys := binaryDecomposition_aux_data.keys n F.ls (arity k)
def left := F.b.branch F.X F.keys F.b.id F.S
def right := F.b.branch F.Xᶜ F.keys (F.ls.length+1) F.T
def edge := binaryDecomposition_aux_data.newLink F.ls F.left.id F.right.id F.keys

noncomputable def after : State :=
  ⟨F.left :: F.right :: F.bs,F.edge :: F.ls.map (binaryDecomposition_aux_data.route F.b.header F.X F.right.id)⟩

theorem binaryDecomposition_aux_routing (h : F.before.Good A k) :
    binaryDecomposition_aux_data.Routing n F.b.header F.left.header F.right.header
      (F.bs.map fun u ↦ u.header.bag) F.ls F.X F.keys := by
  have hi : Function.Injective F.b.label :=
    (h.names.1 F.b.header.bag (List.mem_map_of_mem List.mem_cons_self)).1
  have hd : Disjoint (Set.range F.b.label) (Set.range F.keys) :=
    keysApart (b := F.b.header) (n := n) (s := arity k)
      (bs := F.bs.map fun (u : BagData) ↦ u.header.bag)
      (ls := F.ls) h.names (a := F.b.header.bag) List.mem_cons_self
  refine ⟨h.topology,h.names,rfl,?_,rfl,h.binaryDecomposition_aux_fits F.keep,
    BagData.binaryDecomposition_aux_branch_labels ..,BagData.binaryDecomposition_aux_branch_labels ..,
    ⟨BagData.binaryDecomposition_aux_branch_inj _ _ _ F.b.id F.S hi hd,fun _ _ ↦ rfl⟩,
    ⟨BagData.binaryDecomposition_aux_branch_inj _ _ _ (F.ls.length+1) F.T hi hd,fun _ _ ↦ rfl⟩⟩
  change F.ls.length+1 ∉ F.before.addresses.bags.map GroupOptimization.StarRefinement.Bag.id
  intro ht
  obtain ⟨b,hb,he⟩ := List.mem_map.mp ht
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hb
  exact (Nat.ne_of_lt (Nat.lt_succ_of_le (h.short.1 u hu).2)) he

end Fork

end GroupOptimization.findingSeparation_aux_search

namespace GroupOptimization.findingSeparation_aux_search.BagData

open Polyhedra binaryDecomposition_aux_data Matrix Set

variable {k : ℕ} {b : BagData} {X : Finset (Fin b.n)} {g : Fin (arity k) ↪ ℕ}
    {i : ℕ} {D : ListOf b.A X k} {m l : Link}

theorem Proper.binaryDecomposition_aux_rekey (h : b.Proper l) (he : m.keys = l.keys) : b.Proper m := by
  unfold Proper Extends slot
  rw [he,GroupOptimization.LaminarTrees.link_eq he]
  exact h

theorem binaryDecomposition_aux_slot_new (hd : Disjoint (range b.label) (range g)) (hm : m.keys = List.ofFn g) :
    (b.branch X g i D).slot m = tail X.card (arity k) := by
  ext j
  change Fin.append (b.label ∘ X.orderEmbOfFin rfl) g j ∈ m.keys ↔ _
  rw [hm,List.mem_ofFn]
  induction j using Fin.addCases with
  | left j =>
    rw [Fin.append_left]
    exact iff_of_false (Set.disjoint_left.mp hd (mem_range_self _))
      (by rintro ⟨t,e⟩; have := congrArg Fin.val e; simp at this; omega)
  | right j =>
    rw [Fin.append_right]
    exact iff_of_true (mem_range_self _) (mem_range_self _)

theorem binaryDecomposition_aux_proper_new (h : Piece b.A X k D) (hu : TotallyUnimodular b.A)
    (hs : Split (columnMatroid b.A) k X) (hk : k ≤ 2) (hd : Disjoint (range b.label) (range g))
    (hm : m.keys = List.ofFn g) : (b.branch X g i D).Proper m := by
  constructor
  · rw [binaryDecomposition_aux_slot_new hd hm,hm,List.length_ofFn]
    exact h.binaryDecomposition_aux_triangle hu hs hk
  intro t
  obtain ⟨x,hx⟩ := h.binaryDecomposition_aux_extend hu (t ∘ g)
  refine ⟨_,hx,?_⟩
  rw [binaryDecomposition_aux_slot_new hd hm]
  rintro _ ⟨j,rfl⟩
  change Fin.append x _ _ = t (Fin.append _ g _)
  rw [Fin.append_right,Fin.append_right]
  rfl

theorem binaryDecomposition_aux_slot_old (hd : Disjoint l.labels (range g)) :
    OnlyOld ((b.branch X g i D).slot l) := by
  intro j
  change Fin.append (b.label ∘ X.orderEmbOfFin rfl) g (Fin.natAdd _ j) ∉ l.labels
  rw [Fin.append_right]
  exact Set.disjoint_right.mp hd (mem_range_self _)

theorem binaryDecomposition_aux_extract_slot (hx : b.slot l ⊆ (↑X : Set _)) :
    extract X ((b.branch X g i D).slot l) = b.slot l := by
  have hi (j : Fin X.card) :
      Fin.castAdd (arity k) j ∈ (b.branch X g i D).slot l ↔ X.orderEmbOfFin rfl j ∈ b.slot l := by
    change Fin.append (b.label ∘ X.orderEmbOfFin rfl) g _ ∈ l.labels ↔ _
    rw [Fin.append_left]
    rfl
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨j,hj,rfl⟩
    exact (hi j).mp hj
  intro t ht
  obtain ⟨j,rfl⟩ := (Finset.range_orderEmbOfFin X rfl).symm ▸ hx ht
  exact ⟨j,(hi j).mpr ht,rfl⟩

theorem binaryDecomposition_aux_proper_old (hu : TotallyUnimodular b.A) (hl : b.Proper l)
    (hx : b.slot l ⊆ (↑X : Set _)) (hd : Disjoint l.labels (range g))
    (join : ∀ x, binary b.A *ᵥ x = 0 → ∃ z, binary (child b.A X D) *ᵥ joined X x z = 0) :
    (b.branch X g i D).Proper l := by
  constructor
  · intro h₃
    apply binaryDecomposition_aux_inherit hu D (binaryDecomposition_aux_slot_old (i := i) hd)
    rw [binaryDecomposition_aux_extract_slot hx]
    exact hl.1 h₃
  intro t
  obtain ⟨x,hx',he⟩ := hl.2 t
  obtain ⟨z,hz⟩ := join x hx'
  refine ⟨_,hz,?_⟩
  intro j hj
  induction j using Fin.addCases with
  | right j => exact (binaryDecomposition_aux_slot_old hd j hj).elim
  | left j =>
    change Fin.append (b.label ∘ X.orderEmbOfFin rfl) g _ ∈ l.labels at hj
    change Fin.append _ z _ = t (Fin.append _ g _)
    rw [Fin.append_left] at hj
    rw [Fin.append_left,Fin.append_left]
    exact he _ hj

theorem binaryDecomposition_aux_ready_branch {ls ks : List Link}
    (h : Piece b.A X k D) (hb : b.Ready ls k)
    (hs : Split (columnMatroid b.A) k X) (hk : k ≤ 2)
    (hd : Disjoint (range b.label) (range g)) (hm : m.keys = List.ofFn g)
    (ho : ∀ l ∈ ls, Disjoint l.labels (range g))
    (hf : binaryDecomposition_aux_data.Follows b.header (b.branch X g i D).header ls ks X m)
    (join : ∀ x, binary b.A *ᵥ x = 0 → ∃ z, binary (child b.A X D) *ᵥ joined X x z = 0) :
    (b.branch X g i D).Ready ks k := by
  refine ⟨h.tu,h.binaryDecomposition_aux_persistent hb.1 hb.2.1 hs hk,?_⟩
  intro j hj hi
  rcases hf _ hj hi with rfl|⟨l,hl,hi,hx,he⟩
  · exact binaryDecomposition_aux_proper_new h hb.1 hs hk hd hm
  exact (binaryDecomposition_aux_proper_old hb.1 (hb.2.2 _ hl hi) hx (ho l hl) join).binaryDecomposition_aux_rekey he

end GroupOptimization.findingSeparation_aux_search.BagData

namespace GroupOptimization.findingSeparation_aux_search

open Polyhedra binaryDecomposition_aux_data Matrix Set

theorem BagData.binaryDecomposition_aux_branch_read (b : BagData) {s : ℕ} (X : Finset (Fin b.n))
    (g : Fin s ↪ ℕ) (i : ℕ) (D : Mat ℤ (top b.A X).card s) (y : ℕ → GF) :
    y ∘ (b.branch X g i D).label = joined X (y ∘ b.label) (y ∘ g) := by
  funext j
  induction j using Fin.addCases <;> simp [branch,joined,project]

namespace Fork

variable {p n k : ℕ} {A : Mat ℤ p n} {F : Fork n k} (h : F.before.Good A k)
include h

theorem binaryDecomposition_aux_source : F.b.Ready F.ls k := h.bags _ List.mem_cons_self

theorem binaryDecomposition_aux_ready (hk : k ≤ 2) : ∀ b ∈ F.after.nodes, b.Ready F.after.links k := by
  have hr := F.binaryDecomposition_aux_routing h
  have hd : Disjoint (range F.b.label) (range F.keys) :=
    hr.apart (a := F.b.header.bag) List.mem_cons_self
  intro b hb
  rcases List.mem_cons.mp hb with rfl|hb
  · refine BagData.binaryDecomposition_aux_ready_branch F.spec.left (binaryDecomposition_aux_source h) F.split hk hd (m := F.edge)
      rfl (fun _ ha ↦ hr.old ha) hr.follows.1 ?_
    intro x hx
    obtain ⟨z,hz,_⟩ := (F.spec.binaryDecomposition_aux_glue (binaryDecomposition_aux_source h).1 x).mp hx
    exact ⟨z,hz⟩
  rcases List.mem_cons.mp hb with rfl|hb
  · refine BagData.binaryDecomposition_aux_ready_branch F.spec.right (binaryDecomposition_aux_source h)
      (representingSeparation_aux_opposite F.split) hk hd
      (m := F.edge) rfl (fun _ ha ↦ hr.old ha) hr.follows.2 ?_
    intro x hx
    obtain ⟨z,_,hz⟩ := (F.spec.binaryDecomposition_aux_glue (binaryDecomposition_aux_source h).1 x).mp hx
    exact ⟨z,hz⟩
  have hu := h.bags b (List.mem_cons_of_mem _ hb)
  refine ⟨hu.1,hu.2.1,?_⟩
  intro l hl hi
  obtain ⟨m,hm,hi',he⟩ := hr.copies (u := b.header.bag) (List.mem_map_of_mem hb) l hl hi
  exact (hu.2.2 m hm hi').binaryDecomposition_aux_rekey he

theorem binaryDecomposition_aux_projection (x : Vec GF n) : F.after.glued x ↔ binary A *ᵥ x = 0 := by
  rw [← h.projection]
  simp only [State.glued,before,after,List.forall_mem_cons]
  constructor
  · rintro ⟨y,hy,hl,hr,hb⟩
    refine ⟨y,hy,(F.spec.binaryDecomposition_aux_glue (binaryDecomposition_aux_source h).1 (y ∘ F.b.label)).mpr ⟨y ∘ F.keys,?_,?_⟩,hb⟩
    · unfold BagData.kernel left at hl
      rwa [BagData.binaryDecomposition_aux_branch_read] at hl
    unfold BagData.kernel right at hr
    rwa [BagData.binaryDecomposition_aux_branch_read] at hr
  rintro ⟨y,hy,hc,hb⟩
  obtain ⟨z,hl,hr⟩ := (F.spec.binaryDecomposition_aux_glue (binaryDecomposition_aux_source h).1 (y ∘ F.b.label)).mp hc
  let w := Function.extend F.keys z y
  have hw : w ∘ F.keys = z := funext (F.keys.injective.extend_apply z y)
  have ho (b : BagData) (hm : b ∈ F.b :: F.bs) : w ∘ b.label = y ∘ b.label := by
    have hd : Disjoint (range b.label) (range F.keys) :=
      (F.binaryDecomposition_aux_routing h).apart (a := b.header.bag)
        (List.mem_map_of_mem (f := fun u ↦ u.header.bag) hm)
    exact funext fun i ↦ Function.extend_apply' _ _ _ (Set.disjoint_left.mp hd (mem_range_self _))
  refine ⟨w,?_,?_,?_,?_⟩
  · intro i
    exact (Function.extend_apply' _ _ _ (fun hi ↦ i.isLt.not_ge
      ((F.binaryDecomposition_aux_routing h).high hi))).trans (hy i)
  · unfold BagData.kernel left
    rw [BagData.binaryDecomposition_aux_branch_read,hw,ho _ List.mem_cons_self]
    exact hl
  · unfold BagData.kernel right
    rw [BagData.binaryDecomposition_aux_branch_read,hw,ho _ List.mem_cons_self]
    exact hr
  intro b hm
  unfold BagData.kernel
  rw [ho b (List.mem_cons_of_mem _ hm)]
  exact hb b hm

end Fork
end GroupOptimization.findingSeparation_aux_search

namespace GroupOptimization.findingSeparation_aux_search

open Polyhedra binaryDecomposition_aux_data

theorem binaryDecomposition_aux_next_le {xs : List ℕ} {m : ℕ} (h : ∀ i ∈ xs, i ≤ m) :
    binaryDecomposition_aux_data.nextLabel xs ≤ m + 1 := by
  suffices ∀ i ≤ m, xs.foldl max i ≤ m from Nat.add_le_add_right (this 0 (Nat.zero_le m)) 1
  induction xs with
  | nil => exact fun _ he ↦ he
  | cons j xs ih =>
    intro i hi
    exact ih (fun a ha ↦ h a (List.mem_cons_of_mem _ ha)) _ (max_le hi (h _ List.mem_cons_self))

namespace Fork

variable {p n k : ℕ} {A : Mat ℤ p n} (F : Fork n k)

theorem binaryDecomposition_aux_links : F.after.links.length = F.ls.length+1 := by simp [after]

theorem binaryDecomposition_aux_total : F.after.total = F.before.total + 2 * arity k := by
  simp only [State.total,after,before,left,right,BagData.branch,List.map_cons,List.sum_cons,
    Finset.card_compl,Fintype.card_fin]
  have hx := F.X.card_le_univ
  rw [Fintype.card_fin] at hx
  omega

variable {F} (h : F.before.Good A k)
include h

theorem binaryDecomposition_aux_budget : F.after.budget k + 1 = F.before.budget k := by
  have he : credit F.left.A k + credit F.right.A k + 1 = credit F.b.A k :=
    F.spec.binaryDecomposition_aux_decrease (binaryDecomposition_aux_source h).1 F.split
  simp only [State.budget,after,before,List.map_cons,List.sum_cons]
  omega

theorem binaryDecomposition_aux_key_limit :
    max n (binaryDecomposition_aux_data.nextLabel (F.ls.flatMap GroupOptimization.StarRefinement.Link.keys)) ≤ n + 3 * F.ls.length := by
  refine max_le (Nat.le_add_right ..) ?_
  have hs : 1 ≤ n + 3 * F.ls.length := h.pos.trans (Nat.le_add_right ..)
  refine le_trans (binaryDecomposition_aux_next_le (m := n + 3 * F.ls.length - 1) ?_) (by omega)
  intro a ha
  obtain ⟨l,hl,he⟩ := List.mem_flatMap.mp ha
  exact Nat.le_sub_one_of_lt ((h.short.2 l hl).2 a he)

theorem binaryDecomposition_aux_short (hk : k ≤ 2) : F.after.Short p n := by
  unfold State.Short
  rw [F.binaryDecomposition_aux_links]
  constructor
  · intro b hb
    have hu : F.b.p ≤ p ∧ F.b.id ≤ F.ls.length := h.short.1 _ List.mem_cons_self
    rcases List.mem_cons.mp hb with rfl|hb
    · exact ⟨(binaryDecomposition_aux_rows_le ..).trans hu.1,hu.2.trans (Nat.le_succ _)⟩
    rcases List.mem_cons.mp hb with rfl|hb
    · exact ⟨(binaryDecomposition_aux_rows_le ..).trans hu.1,le_rfl⟩
    have hv := h.short.1 b (List.mem_cons_of_mem _ hb)
    exact ⟨hv.1,hv.2.trans (Nat.le_succ _)⟩
  intro l hl
  rcases List.mem_cons.mp hl with rfl|hl
  · constructor
    · apply binaryDecomposition_aux_next_le
      intro i hi
      obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hi
      exact (h.short.2 l hl).1
    intro i hi
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hi
    change max n (binaryDecomposition_aux_data.nextLabel (F.ls.flatMap GroupOptimization.StarRefinement.Link.keys)) + j.val < _
    have := binaryDecomposition_aux_key_limit h
    have := binaryDecomposition_aux_arity_bound hk
    omega
  obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hl
  have ht : m.id ≤ F.ls.length ∧ ∀ i ∈ m.keys, i < n + 3*F.ls.length := h.short.2 m hm
  exact ⟨ht.1.trans (Nat.le_succ _),fun i hi ↦ (ht.2 i hi).trans_le (by omega)⟩

theorem binaryDecomposition_aux_good (hk : k ≤ 2) : F.after.Good A k := by
  refine ⟨h.pos,(F.binaryDecomposition_aux_routing h).topology,
    (F.binaryDecomposition_aux_routing h).labelling,?_,
    binaryDecomposition_aux_short h hk,?_,
    binaryDecomposition_aux_ready h hk,binaryDecomposition_aux_projection h⟩
  · have he := h.count
    simp only [after,before,List.length_cons,List.length_map] at *
    omega
  intro l hl
  rcases List.mem_cons.mp hl with rfl|hl
  · change (List.ofFn F.keys).length = 0 ∨ (List.ofFn F.keys).length = 1 ∨
      (List.ofFn F.keys).length = 3
    rw [List.length_ofFn]
    interval_cases k <;> decide
  obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hl
  exact h.arity m hm

end Fork
end GroupOptimization.findingSeparation_aux_search

namespace GroupOptimization.findingSeparation_aux_search.State

open Polyhedra binaryDecomposition_aux_data GroupSFM.Machine

variable {p n k : ℕ} {A : Mat ℤ p n} {T : State}

theorem Good.binaryDecomposition_aux_reorder {U : State} (h : T.Good A k) (hp : U.nodes.Perm T.nodes)
    (hl : U.links = T.links) : U.Good A k := by
  have hm : U.addresses.bags.Perm T.addresses.bags := hp.map _
  have ha : U.addresses.links = T.addresses.links := hl
  refine ⟨h.pos,topology_perm (hm.map _) ha h.topology,?_,?_,?_,?_,?_,?_⟩
  · unfold GroupOptimization.StarRefinement.SumTree.labelling
    simp only [ha,hm.mem_iff]
    exact h.names
  · rw [hl,hp.length_eq,h.count]
  · unfold Short
    simp only [hl,hp.mem_iff]
    exact h.short
  · rw [hl]; exact h.arity
  · rw [hl]; exact fun b hb ↦ h.bags b (hp.mem_iff.mp hb)
  intro z
  rw [← h.projection]
  simp only [glued,hp.mem_iff]

def success (T : State) (k : ℕ) (i : Fin T.nodes.length) :=
  ((T.nodes.get i).cut T.links k).Nonempty

def Active (T : State) (k : ℕ) := ∃ i, T.success k i

noncomputable def chosen (ha : T.Active k) := pick ha
noncomputable def source (ha : T.Active k) := T.nodes.get (chosen ha)
noncomputable def rest (ha : T.Active k) :=
  T.nodes.take (chosen ha).val ++ T.nodes.drop ((chosen ha).val+1)

theorem binaryDecomposition_aux_rearrange (ha : T.Active k) : (source ha :: rest ha).Perm T.nodes := by
  unfold source rest
  rw [List.get_eq_getElem]
  refine List.perm_middle.symm.trans ?_
  rw [← List.drop_eq_getElem_cons, List.take_append_drop]

theorem binaryDecomposition_aux_found (ha : T.Active k) : ((source ha).cut T.links k).Nonempty := pick_spec ha

theorem binaryDecomposition_aux_listed (ha : T.Active k) : source ha ∈ T.nodes := List.get_mem ..

variable (h : T.Good A k) (hk : k ≤ 2)

theorem Good.binaryDecomposition_aux_marked_split (h : T.Good A k) (hk : k ≤ 2) (ha : T.Active k) :
    Split (columnMatroid (source ha).A) k ((source ha).cut T.links k) ∧
    Whole ((source ha).atom T.links) ((source ha).cut T.links k) :=
  (h.binaryDecomposition_aux_cut_answer (binaryDecomposition_aux_listed ha) hk).resolve_right fun he ↦
    (binaryDecomposition_aux_found ha).ne_empty he.1

noncomputable def Good.fork (h : T.Good A k) (hk : k ≤ 2) (ha : T.Active k) : Fork n k :=
  let d := h.bags _ (binaryDecomposition_aux_listed ha)
  let hs := h.binaryDecomposition_aux_marked_split hk ha
  let c := divide d.1 d.2.1 hs.1 hk
  ⟨source ha,rest ha,T.links,_,c.S,c.T,c.spec,hs.1,hs.2⟩

theorem Good.binaryDecomposition_aux_before (h : T.Good A k) (hk : k ≤ 2) (ha : T.Active k) :
    (h.fork hk ha).before.Good A k := h.binaryDecomposition_aux_reorder (binaryDecomposition_aux_rearrange ha) rfl

theorem Good.binaryDecomposition_aux_advance (h : T.Good A k) (hk : k ≤ 2) (ha : ¬ T.Active k) :
    T.Good A (k+1) := by
  refine ⟨h.pos,h.topology,h.names,h.count,h.short,h.arity,?_,h.projection⟩
  intro b hb
  have hb' := h.bags b hb
  refine ⟨hb'.1,?_,hb'.2.2⟩
  intro j hj X
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with he|rfl
  · exact hb'.2.1 j he X
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hb
  rcases h.binaryDecomposition_aux_cut_answer hb hk with ⟨hs,_⟩|⟨_,hn⟩
  · exact (ha ⟨i,Finset.coe_nonempty.mp hs.2.1.1⟩).elim
  exact hn X

end GroupOptimization.findingSeparation_aux_search.State

namespace GroupOptimization.findingSeparation_aux_search.State

open Polyhedra
open scoped Classical

variable {p n k : ℕ} {A : Mat ℤ p n} {T : State}

theorem binaryDecomposition_aux_budget_le (T : State) (k : ℕ) : T.budget k ≤ T.total :=
  List.sum_le_sum fun _ _ ↦ binaryDecomposition_aux_credit_le ..

theorem binaryDecomposition_aux_equal_budget {U : State} (hp : U.nodes.Perm T.nodes) (k : ℕ) :
    U.budget k = T.budget k := by
  unfold budget
  let f : BagData → ℕ := fun b ↦ credit b.A k
  exact List.Perm.sum_eq (hp.map f)

theorem binaryDecomposition_aux_equal_total {U : State} (hp : U.nodes.Perm T.nodes) :
    U.total = T.total := (hp.map BagData.n).sum_eq

namespace Good

variable (h : T.Good A k) (hk : k ≤ 2)

noncomputable def step (h : T.Good A k) (hk : k ≤ 2) : {U : State // U.Good A k} :=
  if ha : T.Active k then
    ⟨(h.fork hk ha).after,Fork.binaryDecomposition_aux_good (h.binaryDecomposition_aux_before hk ha) hk⟩
  else ⟨T,h⟩

theorem binaryDecomposition_aux_size_step :
    (h.step hk).val.links.length ≤ T.links.length+1 ∧
    (h.step hk).val.total ≤ T.total + 2 * findingSeparation_aux_search.arity k := by
  unfold step
  split
  next ha =>
    have he : (h.fork hk ha).before.total = T.total :=
      binaryDecomposition_aux_equal_total (binaryDecomposition_aux_rearrange ha)
    exact ⟨(Fork.binaryDecomposition_aux_links (h.fork hk ha)).le,
      ((Fork.binaryDecomposition_aux_total (h.fork hk ha)).trans (by rw [he])).le⟩
  exact ⟨Nat.le_succ _,Nat.le_add_right ..⟩

theorem binaryDecomposition_aux_consumes (hs : (h.step hk).val.Active k) :
    T.Active k ∧ (h.step hk).val.budget k + 1 = T.budget k := by
  unfold step at hs ⊢
  split at hs
  next ha =>
    have he : (h.fork hk ha).before.budget k = T.budget k :=
      binaryDecomposition_aux_equal_budget (binaryDecomposition_aux_rearrange ha) k
    rw [dite_eq_left ha]
    exact ⟨ha,(Fork.binaryDecomposition_aux_budget (h.binaryDecomposition_aux_before hk ha)).trans he⟩
  next ha => exact (ha hs).elim

noncomputable def steps (h : T.Good A k) (hk : k ≤ 2) :
    ℕ → {U : State // U.Good A k}
  | 0 => ⟨T,h⟩
  | j+1 => (steps h hk j).property.step hk

theorem binaryDecomposition_aux_size_steps (j : ℕ) :
    (h.steps hk j).val.links.length ≤ T.links.length + j ∧
    (h.steps hk j).val.total ≤ T.total + 2 * findingSeparation_aux_search.arity k * j := by
  induction j with
  | zero => simp [steps]
  | succ j ih =>
    have he := (h.steps hk j).property.binaryDecomposition_aux_size_step hk
    rw [steps,Nat.mul_succ]
    omega

theorem binaryDecomposition_aux_count_steps (j : ℕ) (ha : (h.steps hk j).val.Active k) :
    (h.steps hk j).val.budget k + j ≤ T.budget k := by
  induction j with
  | zero => simp [steps]
  | succ j ih =>
    rw [steps] at ha ⊢
    obtain ⟨ht,he⟩ := (h.steps hk j).property.binaryDecomposition_aux_consumes hk ha
    have := ih ht
    omega

theorem binaryDecomposition_aux_finished (j : ℕ) (hj : T.total ≤ j) : (h.steps hk j).val.Good A (k+1) := by
  refine (h.steps hk j).property.binaryDecomposition_aux_advance hk ?_
  intro ha
  have he := h.binaryDecomposition_aux_count_steps hk j ha
  have hl := binaryDecomposition_aux_budget_le T k
  have hp := Fork.binaryDecomposition_aux_budget ((h.steps hk j).property.binaryDecomposition_aux_before hk ha)
  have hm : ((h.steps hk j).property.fork hk ha).before.budget k =
      (h.steps hk j).val.budget k :=
    binaryDecomposition_aux_equal_budget (binaryDecomposition_aux_rearrange ha) k
  omega

end Good
end GroupOptimization.findingSeparation_aux_search.State

namespace GroupOptimization.findingSeparation_aux_search

open Polyhedra Matrix

variable {p n k l c : ℕ} {A : Mat ℤ p n}

/-- Completed earlier stages and two explicit size bounds. -/
structure Stage (A : Mat ℤ p n) (k l c : ℕ) where
  tree : State
  good : tree.Good A k
  links : tree.links.length ≤ l
  total : tree.total ≤ c

def start (hu : TotallyUnimodular A) (hn : 1 ≤ n) : Stage A 0 0 n :=
  ⟨initial A,binaryDecomposition_aux_initial_good hu hn,le_rfl,binaryDecomposition_aux_count_initial.le⟩

noncomputable def Stage.run (S : Stage A k l c) (hk : k ≤ 2) :
    Stage A (k+1) (l+c) (c+2 * arity k * c) where
  tree := (S.good.steps hk c).val
  good := S.good.binaryDecomposition_aux_finished hk c S.total
  links := (S.good.binaryDecomposition_aux_size_steps hk c).1.trans (Nat.add_le_add_right S.links c)
  total := (S.good.binaryDecomposition_aux_size_steps hk c).2.trans (Nat.add_le_add_right S.total _)

noncomputable def decompose (hu : TotallyUnimodular A) (hn : 1 ≤ n) :=
  ((((start hu hn).run (by decide)).run (by decide)).run (by decide)).tree

/-- The conditions of Lemma A.3 on the returned arrays. In particular
the exclusion of lower-order partitions is unmarked. -/
structure Result (A : Mat ℤ p n) (T : State) : Prop where
  topology : T.tree.topology
  labels : T.tree.labelling n
  count : T.nodes.length = T.links.length+1
  nodes : T.nodes.length ≤ 6*n
  occurrences : T.total ≤ 21*n
  arities : ∀ l ∈ T.links, l.keys.length = 0 ∨ l.keys.length = 1 ∨ l.keys.length = 3
  bags : ∀ b ∈ T.nodes, b.Ready T.links 3
  projection : ∀ z, T.glued z ↔ binary A *ᵥ z = 0

theorem Stage.binaryDecomposition_aux_correct (S : Stage A 3 l c) (hl : l ≤ 5*n) (hc : c ≤ 21*n) :
    Result A S.tree := by
  have ht := S.good.binaryDecomposition_aux_actual_tree
  refine ⟨ht.1,ht.2,S.good.count,?_,S.total.trans hc,S.good.arity,S.good.bags,S.good.projection⟩
  rw [S.good.count]
  have := S.good.pos
  have := S.links
  omega

theorem binaryDecomposition_aux_correct (hu : TotallyUnimodular A) (hn : 1 ≤ n) :
    Result A (decompose hu hn) := by
  unfold decompose
  apply Stage.binaryDecomposition_aux_correct <;> norm_num [arity] <;> omega

end GroupOptimization.findingSeparation_aux_search

/-!
### Computing the three stages

A successful search replaces one bag by two. Each stage uses a bounded
loop, with the state unchanged once no search succeeds.
-/

namespace GroupOptimization.GroupSFM.Machine

open Polyhedra binaryDecomposition_aux_data GroupOptimization.findingSeparation_aux_search
open scoped Classical

namespace Value

def binaryDecomposition_aux_binaryBag (b : BagData) :=
  pair (.idx b.id) (.pair (.indices b.label) (.mat (overQ b.A)))

def binaryDecomposition_aux_binaryEdge (l : Link) :=
  pair (.idx l.id) (.pair (.idx l.left) (.pair (.idx l.right) (.list .idx l.keys)))

def binaryDecomposition_aux_binaryTree (T : findingSeparation_aux_search.State) :=
  pair (.list binaryDecomposition_aux_binaryBag T.nodes) (.list binaryDecomposition_aux_binaryEdge T.links)

end Value

namespace Run

variable {Ω : Type*} {E : Env Ω} {b : Ω → BagData} {l : Ω → Link} {ls : Ω → List Link}
    {i j : ∀ u, Fin (b u).n} {T : Ω → findingSeparation_aux_search.State} {k : ℕ}

theorem binaryDecomposition_aux_onEdge (h : SP E (fun u ↦ .binaryDecomposition_aux_binaryBag (b u)))
    (he : SP E (fun u ↦ .binaryDecomposition_aux_binaryEdge (l u)))
    (hi : SP E (fun u ↦ .idx (i u).val)) :
    SP E (fun u ↦ .bit (decide (i u ∈ (b u).slot (l u)))) := by
  have ha := h.snd.fst.indexAt hi
  have hx := he.snd.snd.snd
  refine (hx.len.any (R := fun u j ↦ (l u).keys.get j = (b u).label (i u))
    (fun _ r hj ↦ ((hx.pull r).listGet (i := Sigma.snd) hj).eq (ha.pull r))).iff ?_
  exact fun _ ↦ List.mem_iff_get.symm

theorem binaryDecomposition_aux_sharedEdge (h : SP E (fun u ↦ .binaryDecomposition_aux_binaryBag (b u)))
    (he : SP E (fun u ↦ .list .binaryDecomposition_aux_binaryEdge (ls u)))
    (hi : SP E (fun u ↦ .idx (i u).val)) (hj : SP E (fun u ↦ .idx (j u).val)) :
    SP E (fun u ↦ .bit (decide ((b u).shares (ls u) (i u) (j u)))) := by
  let p := fun u (l : Link) ↦ l.incident (b u).id ∧
    i u ∈ (b u).slot l ∧ j u ∈ (b u).slot l
  have ha := he.len.any (R := fun u t ↦ p u ((ls u).get t)) (by
    intro D r ht
    have hv := (he.pull r).listGet (i := Sigma.snd) ht
    have hw := h.pull r
    have hb := (hw.fst.eq hv.snd.fst).disj (hw.fst.eq hv.snd.snd.fst)
    exact (hb.conj ((hw.binaryDecomposition_aux_onEdge hv (hi.pull r)).conj
      (hw.binaryDecomposition_aux_onEdge hv (hj.pull r)))).iff fun _ ↦ Iff.rfl)
  refine ((hi.eqFin hj).disj ha).iff fun u ↦ or_congr_right ?_
  constructor
  · rintro ⟨t,ht⟩
    exact ⟨_,List.get_mem _ t,ht⟩
  rintro ⟨l,hl,hp⟩
  obtain ⟨t,rfl⟩ := List.mem_iff_get.mp hl
  exact ⟨t,hp⟩

theorem binaryDecomposition_aux_binaryAtoms (h : SP E (fun u ↦ .binaryDecomposition_aux_binaryBag (b u)))
    (he : SP E (fun u ↦ .list .binaryDecomposition_aux_binaryEdge (ls u))) :
    SP E (fun u ↦ .indices fun i ↦ ((b u).atom (ls u) i).val) := by
  refine h.snd.fst.len.vec fun D r hi ↦ ?_
  refine (h.snd.fst.len.pull r).selectIndex
    (fun i ↦ (b i.1).binaryDecomposition_aux_shares_self (ls i.1) i.2) ?_
  exact fun _ s hj ↦ (h.pull (s.trans r)).binaryDecomposition_aux_sharedEdge (he.pull (s.trans r)) (hi.pull s) hj

theorem binaryDecomposition_aux_bagCut (h : SP E (fun u ↦ .binaryDecomposition_aux_binaryBag (b u)))
    (he : SP E (fun u ↦ .list .binaryDecomposition_aux_binaryEdge (ls u))) (hu : ∀ u, TotallyUnimodular (b u).A)
    (k : ℕ) :
    SP E (fun u ↦ .mask ((b u).cut (ls u) k)) :=
  h.snd.snd.findingSeparation_aux_stageSearch hu (h.binaryDecomposition_aux_binaryAtoms he) (const E k)

variable {p n : Ω → ℕ} {A : ∀ u, Mat ℤ (p u) (n u)}
    (hT : SP E (fun u ↦ .binaryDecomposition_aux_binaryTree (T u))) (h : ∀ u, (T u).Good (A u) k)

include hT h

theorem binaryDecomposition_aux_bagSuccess {j : ∀ u, Fin (T u).nodes.length}
    (hj : SP E (fun u ↦ .idx (j u).val)) :
    SP E (fun u ↦ .bit (decide ((T u).success k (j u)))) := by
  have hx := (hT.fst.listGet (i := j) hj).binaryDecomposition_aux_bagCut hT.snd
    (fun u ↦ ((h u).bags _ (List.get_mem ..)).1) k
  exact (hx.len.any (R := fun u t ↦ t ∈ ((T u).nodes.get (j u)).cut (T u).links k)
    fun _ l ht ↦ (hx.pull l).mem ht).iff fun _ ↦ Iff.rfl

theorem binaryDecomposition_aux_treeActive : SP E (fun u ↦ .bit (decide ((T u).Active k))) :=
  (hT.fst.len.any (R := fun u ↦ (T u).success k)
    fun _ r hi ↦ (hT.pull r).binaryDecomposition_aux_bagSuccess (fun _ ↦ h _) hi).iff fun _ ↦ Iff.rfl

theorem binaryDecomposition_aux_chosenBag (ha : ∀ u, (T u).Active k) :
    SP E (fun u ↦ .idx (findingSeparation_aux_search.State.chosen (ha u)).val) :=
  hT.fst.len.selectIndex (R := fun u ↦ (T u).success k) ha
    fun _ r hi ↦ (hT.pull r).binaryDecomposition_aux_bagSuccess (fun _ ↦ h _) hi

end Run
end GroupOptimization.GroupSFM.Machine

namespace GroupOptimization.findingSeparation_aux_search.State.Good

open Polyhedra binaryDecomposition_aux_data GroupSFM.Machine

variable {p n k : ℕ} {A : Mat ℤ p n} {T : State} {b : BagData} {l : Link}
    (h : T.Good A k)

include h

theorem binaryDecomposition_aux_labels (hb : b ∈ T.nodes) (i : Fin b.n) :
    b.label i < n + 3*T.links.length := by
  rcases lt_or_ge (b.label i) n with hi|hi
  · exact hi.trans_le (Nat.le_add_right ..)
  obtain ⟨l,hl,_,he⟩ := (h.names.2.2.2.2 b.header.bag
    (List.mem_map_of_mem hb) _ hi).mp ⟨i,rfl⟩
  exact (h.short.2 l hl).2 _ he

theorem binaryDecomposition_aux_endpoints (hl : l ∈ T.links) : l.left ≤ T.links.length ∧ l.right ≤ T.links.length := by
  have lim (j) (hj : j ∈ T.addresses.bags.map GroupOptimization.StarRefinement.Bag.id) : j ≤ T.links.length := by
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hj
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hd
    exact (h.short.1 b hb).2
  obtain ⟨hi,hj,_⟩ := h.topology.2.2.2.1 _ hl
  exact ⟨lim _ hi,lim _ hj⟩

theorem binaryDecomposition_aux_width : (Value.binaryDecomposition_aux_binaryTree T).width ≤ 3 := by
  refine max_le (Value.list_width fun b hb ↦ ?_) (Value.list_width fun _ _ ↦ ?_)
  · refine max_le (Nat.zero_le _) (max_le (Finset.sup_le fun _ _ ↦ Nat.zero_le _) ?_)
    apply Value.mat_width
    intro i j
    obtain ⟨s,he⟩ := (h.bags b hb).1.apply i j
    change RationalTape.ratSize (b.A i j : ℚ) ≤ 3
    rw [← he]
    cases s <;> decide
  exact max_le (Nat.zero_le _) (max_le (Nat.zero_le _)
    (max_le (Nat.zero_le _) (Value.list_width fun _ _ ↦ Nat.zero_le _)))

variable {m : ℕ} (hm : p + n + T.total + 3*T.links.length + 4 ≤ m)
include hm

theorem binaryDecomposition_aux_bag_words (hb : b ∈ T.nodes) :
    (Value.binaryDecomposition_aux_binaryBag b).words ≤ 4*m*m + 8*m + 8 := by
  have hn : b.n ≤ T.total :=
    List.single_le_sum (fun _ _ ↦ Nat.zero_le _) _ (List.mem_map_of_mem hb)
  have hu := h.short.1 b hb
  have hc : (∑ i, (b.label i + 1)) ≤ b.n * m := by
    simpa using Finset.sum_le_sum (s := Finset.univ) (f := fun i ↦ b.label i + 1)
      (g := fun _ ↦ m) fun i _ ↦ by have := h.binaryDecomposition_aux_labels hb i; omega
  have h₁ := Nat.mul_le_mul_right m (show b.n ≤ m by omega)
  have h₂ := Nat.mul_le_mul (show b.p ≤ m by omega)
    (show b.n + b.n + 1 ≤ 2*m+1 by omega)
  simp only [Value.binaryDecomposition_aux_binaryBag,Value.words,Value.indices,Value.mat_words]
  nlinarith

theorem binaryDecomposition_aux_edge_words (hl : l ∈ T.links) :
    (Value.binaryDecomposition_aux_binaryEdge l).words ≤ 4*m*m + 8*m + 8 := by
  have hu := h.short.2 l hl
  have hv := h.binaryDecomposition_aux_endpoints hl
  have hk := h.arity l hl
  have hw : (Value.list .idx l.keys).words ≤ 3*m + 4 := by
    refine (Value.list_words (w := m) (enc := .idx) (xs := l.keys)
      (fun a ha ↦ show a+1 ≤ m by have := hu.2 _ ha; omega)).trans ?_
    have := Nat.mul_le_mul_right m (show l.keys.length ≤ 3 by omega)
    omega
  simp only [Value.binaryDecomposition_aux_binaryEdge,Value.words]
  omega

theorem binaryDecomposition_aux_words :
    (Value.binaryDecomposition_aux_binaryTree T).words ≤ 2 * (m * (4*m*m + 8*m + 8) + m + 1) + 1 := by
  have hx : T.nodes.length ≤ m := by have := h.count; omega
  have hy : T.links.length ≤ m := by omega
  have hb := Value.list_words (xs := T.nodes) (enc := Value.binaryDecomposition_aux_binaryBag) (w := 4*m*m + 8*m + 8)
    (fun _ hy ↦ h.binaryDecomposition_aux_bag_words hm hy)
  have he := Value.list_words (xs := T.links) (enc := Value.binaryDecomposition_aux_binaryEdge) (w := 4*m*m + 8*m + 8)
    (fun _ hy ↦ h.binaryDecomposition_aux_edge_words hm hy)
  simp only [Value.binaryDecomposition_aux_binaryTree,Value.words,two_mul]
  exact Nat.add_le_add_right (Nat.add_le_add (hb.trans (by gcongr)) (he.trans (by gcongr))) _

end GroupOptimization.findingSeparation_aux_search.State.Good

namespace GroupOptimization.GroupSFM.Machine.Run

open binaryDecomposition_aux_data GroupOptimization.findingSeparation_aux_search

private def binaryDecomposition_aux_peak (xs : List ℕ) := xs.foldl max 0

private theorem binaryDecomposition_aux_peak_start (xs : List ℕ) (a : ℕ) :
    xs.foldl max a = max a (binaryDecomposition_aux_peak xs) := by
  induction xs generalizing a with
  | nil => simp [binaryDecomposition_aux_peak]
  | cons b xs ih =>
    change xs.foldl max (max a b) = max a (xs.foldl max (max 0 b))
    rw [ih,ih (max 0 b),max_assoc,Nat.zero_max]

private theorem binaryDecomposition_aux_peak_cons (a : ℕ) (xs : List ℕ) :
    binaryDecomposition_aux_peak (a::xs) = max a (binaryDecomposition_aux_peak xs) := by
  change xs.foldl max (max 0 a) = _
  rw [Nat.zero_max,binaryDecomposition_aux_peak_start]

private theorem binaryDecomposition_aux_peak_links (ls : List Link) :
    binaryDecomposition_aux_peak (ls.flatMap GroupOptimization.StarRefinement.Link.keys) =
      binaryDecomposition_aux_peak (ls.map fun l ↦ binaryDecomposition_aux_peak l.keys) := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    rw [List.map_cons,binaryDecomposition_aux_peak_cons,← ih,List.flatMap_cons]
    change (l.keys ++ _).foldl max 0 = _
    rw [List.foldl_append,binaryDecomposition_aux_peak_start]
    rfl

variable {Ω : Type*} {E : Env Ω} {a b n : Ω → ℕ} {ls : Ω → List Link}

theorem binaryDecomposition_aux_biggerIdx (ha : SP E (fun u ↦ .idx (a u))) (hb : SP E (fun u ↦ .idx (b u))) :
    SP E (fun u ↦ .idx (max (a u) (b u))) :=
  ((ha.le hb).ite hb ha).congr fun _ ↦ by rw [max_def]; split <;> rfl

private theorem binaryDecomposition_aux_highestIdx {xs : Ω → List ℕ} (h : SP E (fun u ↦ .list .idx (xs u))) :
    SP E (fun u ↦ .idx (binaryDecomposition_aux_peak (xs u))) := by
  refine h.select (g := fun _ ys ↦ .idx (binaryDecomposition_aux_peak ys)) (zero E) ?_ ?_
  · intro _ a ys
    simp only [binaryDecomposition_aux_peak_cons]
    rcases le_total a (binaryDecomposition_aux_peak ys) with h|h
    · exact .inl (by rw [max_eq_right h])
    rw [max_eq_left h]
    exact .inr ⟨le_rfl,le_rfl⟩
  exact fun _ _ _ _ ha hb ↦ (ha.binaryDecomposition_aux_biggerIdx hb).congr fun _ ↦ by simp only [binaryDecomposition_aux_peak_cons]

theorem binaryDecomposition_aux_freshLink (h : SP E (fun u ↦ .list .binaryDecomposition_aux_binaryEdge (ls u))) :
    SP E (fun u ↦ .idx (binaryDecomposition_aux_data.nextLabel ((ls u).map GroupOptimization.StarRefinement.Link.id))) :=
  (h.listMap (f := fun _ ↦ GroupOptimization.StarRefinement.Link.id) (d := fun _ ↦ .idx) fun _ _ hl ↦ hl.fst).binaryDecomposition_aux_highestIdx.add (one E)

theorem binaryDecomposition_aux_freshKeys (h : SP E (fun u ↦ .list .binaryDecomposition_aux_binaryEdge (ls u)))
    (hn : SP E (fun u ↦ .idx (n u))) (s : ℕ) :
    SP E (fun u ↦ .indices (binaryDecomposition_aux_data.keys (n u) (ls u) s)) := by
  have hm := (h.listMap (f := fun _ l ↦ binaryDecomposition_aux_peak l.keys) (d := fun _ ↦ .idx)
    fun _ _ hl ↦ hl.snd.snd.snd.binaryDecomposition_aux_highestIdx).binaryDecomposition_aux_highestIdx
  have ht : SP E (fun u ↦ .idx (binaryDecomposition_aux_data.nextLabel ((ls u).flatMap GroupOptimization.StarRefinement.Link.keys))) :=
    (hm.add (one E)).congr fun u ↦ by
      change Value.idx (binaryDecomposition_aux_peak _ + 1) = .idx (binaryDecomposition_aux_peak _ + 1)
      rw [binaryDecomposition_aux_peak_links]
  refine (const E s).vec fun _ l hi ↦ ?_
  exact ((hn.binaryDecomposition_aux_biggerIdx ht).pull l).add hi

theorem binaryDecomposition_aux_keysList {s : Ω → ℕ} {g : ∀ u, Fin (s u) → ℕ}
    (h : SP E (fun u ↦ .indices (g u))) :
    SP E (fun u ↦ .list .idx (List.ofFn (g u))) :=
  h.congr fun u ↦ Value.vec_eq List.length_ofFn.symm fun i j he ↦ by
    simp
    exact congrArg _ (Fin.ext he)

end GroupOptimization.GroupSFM.Machine.Run

namespace GroupOptimization.GroupSFM.Machine.Run

open Polyhedra binaryDecomposition_aux_data GroupOptimization.findingSeparation_aux_search
open scoped Classical

variable {Ω : Type*} {E : Env Ω} {b : Ω → BagData} {l : Ω → Link} {ls : Ω → List Link}
    {X : ∀ u, Finset (Fin (b u).n)} {r i n s : Ω → ℕ}

theorem binaryDecomposition_aux_firstShore (h : SP E (fun u ↦ .binaryDecomposition_aux_binaryBag (b u)))
    (hx : SP E (fun u ↦ .mask (X u))) (he : SP E (fun u ↦ .binaryDecomposition_aux_binaryEdge (l u))) :
    SP E (fun u ↦ .bit (decide (binaryDecomposition_aux_data.goes (b u).header (X u) (l u)))) := by
  have hg := hx.len.all (R := fun u j ↦ j ∈ (b u).slot (l u) → j ∈ X u)
    fun _ t hj ↦ ((h.pull t).binaryDecomposition_aux_onEdge (he.pull t) hj).imp ((hx.pull t).mem hj)
  exact hg.iff fun _ ↦ ⟨fun hg _ ↦ hg _,fun hg _ hj ↦ hg hj⟩

theorem binaryDecomposition_aux_sendEndpoint (h : SP E (fun u ↦ .binaryDecomposition_aux_binaryBag (b u)))
    (hx : SP E (fun u ↦ .mask (X u))) (hr : SP E (fun u ↦ .idx (r u)))
    (he : SP E (fun u ↦ .binaryDecomposition_aux_binaryEdge (l u))) (hi : SP E (fun u ↦ .idx (i u))) :
    SP E (fun u ↦ .idx (binaryDecomposition_aux_data.send (b u).header (X u) (r u) (l u) (i u))) :=
  ((hi.eq h.fst).conj (h.binaryDecomposition_aux_firstShore hx he).neg).iteIdx hr hi

theorem binaryDecomposition_aux_sendLinks (h : SP E (fun u ↦ .binaryDecomposition_aux_binaryBag (b u)))
    (hx : SP E (fun u ↦ .mask (X u))) (hr : SP E (fun u ↦ .idx (r u)))
    (he : SP E (fun u ↦ .list .binaryDecomposition_aux_binaryEdge (ls u))) :
    SP E (fun u ↦ .list .binaryDecomposition_aux_binaryEdge
      ((ls u).map (binaryDecomposition_aux_data.route (b u).header (X u) (r u)))) := by
  refine he.listMap (d := fun _ ↦ Value.binaryDecomposition_aux_binaryEdge)
    (f := fun u ↦ binaryDecomposition_aux_data.route (b u).header (X u) (r u)) ?_
  intro D t hl
  have hf := (h.pull t).binaryDecomposition_aux_sendEndpoint (hx.pull t) (hr.pull t) hl hl.snd.fst
  have hg := (h.pull t).binaryDecomposition_aux_sendEndpoint (hx.pull t) (hr.pull t) hl hl.snd.snd.fst
  exact hl.fst.both (hf.both (hg.both hl.snd.snd.snd))

theorem binaryDecomposition_aux_shoreNames (h : SP E (fun u ↦ .binaryDecomposition_aux_binaryBag (b u)))
    (hx : SP E (fun u ↦ .mask (X u))) :
    SP E (fun u ↦ .indices ((b u).label ∘ (X u).orderEmbOfFin rfl)) := by
  have hv := hx.orderedIndices (fun _ ↦ rfl)
  refine hv.len.vec fun _ r hj ↦ ?_
  exact (h.snd.fst.pull r).indexAt ((hv.pull r).indexAt hj)

theorem binaryDecomposition_aux_branchBag {g : ∀ u, Fin (s u) ↪ ℕ}
    {D : ∀ u, Mat ℤ (top (b u).A (X u)).card (s u)}
    (h : SP E (fun u ↦ .binaryDecomposition_aux_binaryBag (b u))) (hx : SP E (fun u ↦ .mask (X u)))
    (hg : SP E (fun u ↦ .indices (g u))) (hi : SP E (fun u ↦ .idx (i u)))
    (hd : SP E (fun u ↦ .mat (overQ (child (b u).A (X u) (D u))))) :
    SP E (fun u ↦ .binaryDecomposition_aux_binaryBag ((b u).branch (X u) (g u) (i u) (D u))) := by
  refine hi.both (Run.both (P := fun _ _ ↦ True) ?_ hd)
  refine ((h.binaryDecomposition_aux_shoreNames hx).appendArray hg).congr fun u ↦ congrArg (Value.vec _) ?_
  funext j
  induction j using Fin.addCases <;> simp [BagData.branch]

theorem binaryDecomposition_aux_addEdge {g : ∀ u, Fin (s u) ↪ ℕ}
    (he : SP E (fun u ↦ .list .binaryDecomposition_aux_binaryEdge (ls u))) (hi : SP E (fun u ↦ .idx (i u)))
    (hr : SP E (fun u ↦ .idx (r u))) (hg : SP E (fun u ↦ .indices (g u))) :
    SP E (fun u ↦ .binaryDecomposition_aux_binaryEdge (binaryDecomposition_aux_data.newLink (ls u) (i u) (r u) (g u))) :=
  he.binaryDecomposition_aux_freshLink.both (hi.both (hr.both hg.binaryDecomposition_aux_keysList))

end GroupOptimization.GroupSFM.Machine.Run

namespace GroupOptimization.GroupSFM.Machine.Run

open Polyhedra binaryDecomposition_aux_data GroupOptimization.findingSeparation_aux_search
open scoped Classical

variable {Ω : Type*} {E : Env Ω} {p n : Ω → ℕ} {k : ℕ}
    {A : ∀ u, Mat ℤ (p u) (n u)} {F : ∀ u, Fork (n u) k} {T : Ω → findingSeparation_aux_search.State}

theorem binaryDecomposition_aux_spliceFork (hn : SP E (fun u ↦ .idx (n u)))
    (hb : SP E (fun u ↦ .binaryDecomposition_aux_binaryBag (F u).b))
    (hs : SP E (fun u ↦ .list .binaryDecomposition_aux_binaryBag (F u).bs))
    (he : SP E (fun u ↦ .list .binaryDecomposition_aux_binaryEdge (F u).ls))
    (hx : SP E (fun u ↦ .mask (F u).X))
    (hl : SP E (fun u ↦ .mat (overQ (F u).left.A)))
    (hr : SP E (fun u ↦ .mat (overQ (F u).right.A))) :
    SP E (fun u ↦ .binaryDecomposition_aux_binaryTree (F u).after) := by
  have hg : SP E (fun u ↦ .indices (F u).keys) := he.binaryDecomposition_aux_freshKeys hn (arity k)
  have hi := he.len.add (one E)
  have h₁ : SP E (fun u ↦ .binaryDecomposition_aux_binaryBag (F u).left) :=
    hb.binaryDecomposition_aux_branchBag hx hg hb.fst (D := fun u ↦ (F u).S) hl
  have h₂ : SP E (fun u ↦ .binaryDecomposition_aux_binaryBag (F u).right) :=
    hb.binaryDecomposition_aux_branchBag hx.findingSeparation_aux_otherShore hg hi (D := fun u ↦ (F u).T) hr
  have h₃ : SP E (fun u ↦ .binaryDecomposition_aux_binaryEdge (F u).edge) := he.binaryDecomposition_aux_addEdge hb.fst hi hg
  exact ((hs.cons h₂).cons h₁).both ((hb.binaryDecomposition_aux_sendLinks hx hi he).cons h₃)

private theorem binaryDecomposition_aux_spliceShown {b : Ω → BagData} {bs : Ω → List BagData} {ls : Ω → List Link}
    {X : ∀ u, Finset (Fin (b u).n)}
    (hn : SP E (fun u ↦ .idx (n u)))
    (hb : SP E (fun u ↦ .binaryDecomposition_aux_binaryBag (b u)))
    (hr : SP E (fun u ↦ .list .binaryDecomposition_aux_binaryBag (bs u)))
    (he : SP E (fun u ↦ .list .binaryDecomposition_aux_binaryEdge (ls u)))
    (hx : SP E (fun u ↦ .mask (X u))) (hu : ∀ u, TotallyUnimodular (b u).A)
    (hp : ∀ u, Earlier (columnMatroid (b u).A) k)
    (hs : ∀ u, Split (columnMatroid (b u).A) k (X u))
    (hw : ∀ u, Whole ((b u).atom (ls u)) (X u)) (hk : k ≤ 2) :
    SP E (fun u ↦
      let c := findingSeparation_aux_search.divide (hu u) (hp u) (hs u) hk
      let f : Fork (n u) k := ⟨b u,bs u,ls u,X u,c.S,c.T,c.spec,hs u,hw u⟩
      .binaryDecomposition_aux_binaryTree f.after) := by
  have hc := hb.snd.snd.representingSeparation_aux_splitMatrices hx hu hp hs hk
  let c := fun u ↦ findingSeparation_aux_search.divide (hu u) (hp u) (hs u) hk
  let f : ∀ u, Fork (n u) k :=
    fun u ↦ ⟨b u,bs u,ls u,X u,(c u).S,(c u).T,(c u).spec,hs u,hw u⟩
  exact binaryDecomposition_aux_spliceFork (F := f) hn hb hr he hx hc.fst.snd hc.snd.snd

variable (hT : SP E (fun u ↦ .binaryDecomposition_aux_binaryTree (T u))) (h : ∀ u, (T u).Good (A u) k)
    (hn : SP E (fun u ↦ .idx (n u))) (hk : k ≤ 2)

include hT

theorem binaryDecomposition_aux_leftover (ha : ∀ u, (T u).Active k)
    (hj : SP E (fun u ↦ .idx (findingSeparation_aux_search.State.chosen (ha u)).val)) :
    SP E (fun u ↦ .list .binaryDecomposition_aux_binaryBag (findingSeparation_aux_search.State.rest (ha u))) :=
  (hT.fst.listTake hj).append (hT.fst.listDrop (hj.add (one E)))

include hn

theorem binaryDecomposition_aux_chosenFork (ha : ∀ u, (T u).Active k) :
    SP E (fun u ↦ .binaryDecomposition_aux_binaryTree ((h u).fork hk (ha u)).after) := by
  have hj := hT.binaryDecomposition_aux_chosenBag h ha
  have hb : SP E (fun u ↦ .binaryDecomposition_aux_binaryBag (findingSeparation_aux_search.State.source (ha u))) :=
    hT.fst.listGet (i := fun u ↦ findingSeparation_aux_search.State.chosen (ha u)) hj
  have hu := fun u ↦ (h u).bags _ (findingSeparation_aux_search.State.binaryDecomposition_aux_listed (ha u))
  have hx := hb.binaryDecomposition_aux_bagCut hT.snd (fun u ↦ (hu u).1) k
  exact binaryDecomposition_aux_spliceShown hn hb (hT.binaryDecomposition_aux_leftover ha hj) hT.snd hx
    (fun u ↦ (hu u).1) (fun u ↦ (hu u).2.1)
    (fun u ↦ ((h u).binaryDecomposition_aux_marked_split hk (ha u)).1)
    (fun u ↦ ((h u).binaryDecomposition_aux_marked_split hk (ha u)).2) hk

theorem binaryDecomposition_aux_binaryStep :
    SP E (fun u ↦ .binaryDecomposition_aux_binaryTree ((h u).step hk).val) := by
  refine (hT.binaryDecomposition_aux_treeActive h).branchOn ?_ ?_
  · intro D r
    refine ((hT.pull r).binaryDecomposition_aux_chosenFork (fun i ↦ h i.1) (hn.pull r) hk Subtype.property).congr ?_
    exact fun i ↦ by rw [findingSeparation_aux_search.State.Good.step,dite_eq_left i.2]
  intro D r
  exact (hT.pull r).congr fun i ↦ by rw [findingSeparation_aux_search.State.Good.step,dite_eq_right i.2]

end GroupOptimization.GroupSFM.Machine.Run

namespace GroupOptimization.GroupSFM.Machine.Run

open Polyhedra binaryDecomposition_aux_data GroupOptimization.findingSeparation_aux_search

variable {Ω : Type*} {E : Env Ω} {p n l c : Ω → ℕ} {k : ℕ}
    {A : ∀ u, Mat ℤ (p u) (n u)}
    {S : ∀ u, Stage (A u) k (l u) (c u)}

theorem binaryDecomposition_aux_primaryTree (hn : SP E (fun u ↦ .idx (n u)))
    (hA : SP E (fun u ↦ .mat (overQ (A u)))) :
    SP E (fun u ↦ .binaryDecomposition_aux_binaryTree (initial (A u))) := by
  have hb : SP E (fun u ↦ .binaryDecomposition_aux_binaryBag (root (A u))) :=
    (zero E).both ((hn.vec (x := fun _ i ↦ .idx i.val) (fun _ _ hi ↦ hi)).both hA)
  exact (hb.singleton (e := fun _ ↦ .binaryDecomposition_aux_binaryBag) (a := fun u ↦ root (A u))).both
    (nil E (fun _ ↦ .binaryDecomposition_aux_binaryEdge))

theorem binaryDecomposition_aux_splitStage (hp : Time E.N p) (hn : SP E (fun u ↦ .idx (n u)))
    (ht : SP E (fun u ↦ .binaryDecomposition_aux_binaryTree (S u).tree)) (hc : SP E (fun u ↦ .idx (c u)))
    (hk : k ≤ 2) :
    SP E (fun u ↦ .binaryDecomposition_aux_binaryTree ((S u).run hk).tree) := by
  let s := fun u j ↦ Value.binaryDecomposition_aux_binaryTree (((S u).good.steps hk j).val)
  have hs : Storage E c s (fun _ _ _ ↦ True) := by
    have hd := hc.idx_time
    have hl := ht.snd.len.idx_time
    have hm := ((((hp.add hn.idx_time).add hd).add ((Small.const 6).mul hd)).add
      ((Small.const 3).mul (hl.add hd))).add (.const 4)
    have hb := ((((Small.const 4).mul hm).mul hm).add ((Small.const 8).mul hm)).add (.const 8)
    constructor
    · refine ((((Small.const 2).mul (((hm.mul hb).add hm).add (.const 1))).add (.const 1)).pull Sigma.fst).mono fun i ↦ ?_
      apply ((S i.1).good.steps hk i.2.val).property.binaryDecomposition_aux_words
      have h := (S i.1).good.binaryDecomposition_aux_size_steps hk i.2.val
      have h₁ := (S i.1).total
      have h₂ := Nat.mul_le_mul
        (show 2 * arity k ≤ 6 by have := binaryDecomposition_aux_arity_bound hk; omega) i.2.isLt.le
      omega
    exact (Small.const 3).mono fun i ↦ ((S i.1).good.steps hk i.2.val).property.binaryDecomposition_aux_width
  refine hc.fold (s := s) ht hs ?_
  intro _ t _ hu
  exact hu.binaryDecomposition_aux_binaryStep (fun i ↦ ((S i.1).good.steps hk i.2.val).property) (hn.pull t) hk

theorem binaryDecomposition_aux_binaryDecompose (hn : SP E (fun u ↦ .idx (n u)))
    (hA : SP E (fun u ↦ .mat (overQ (A u))))
    (hu : ∀ u, TotallyUnimodular (A u)) (hpos : ∀ u, 1 ≤ n u) :
    SP E (fun u ↦ .binaryDecomposition_aux_binaryTree (findingSeparation_aux_search.decompose (hu u) (hpos u))) := by
  let a := fun u ↦ findingSeparation_aux_search.start (hu u) (hpos u)
  let b := fun u ↦ (a u).run (by decide)
  let d := fun u ↦ (b u).run (by decide)
  have hp := hA.len.idx_time
  have hb := binaryDecomposition_aux_splitStage (S := a) hp hn (hn.binaryDecomposition_aux_primaryTree hA) hn (by decide)
  have hc := hn.add ((const E (2 * arity 0)).mul hn)
  have hd := binaryDecomposition_aux_splitStage (S := b) hp hn hb hc (by decide)
  exact binaryDecomposition_aux_splitStage (S := d) hp hn hd (hc.add ((const E (2 * arity 1)).mul hc)) (by decide)

end GroupOptimization.GroupSFM.Machine.Run

/-!
## Input and output for A.1 and A.2

Translate the matroid predicates to binary column spans. The programs
handle an all-zero input separately because they recover a rational unit
from a nonzero entry in the other case.
-/

namespace GroupOptimization.GroupConstrainedIP

open Polyhedra Matrix IP GroupSFM GroupSFM.Machine
open scoped Classical

open StarRefinement Assembly

/-- Lemma A.1. Read the column count, connectivity stage, TU matrix and one mask
per marked triangle. -/
def separationInput {p n k : ℕ} (A : Mat ℤ p n) (s : ℕ) (T : Fin k → Finset (Fin n)) : Value :=
  .pair (.pair (.idx n) (.idx s)) (.pair (.integerMatrix A) (.vec k fun i ↦ .mask (T i)))

/-- Lemma A.1. A false bit reports that no separation exists. Otherwise the mask
specifies one side, leaving every marked triangle entirely on one side. -/
def SeparationReply {p n k : ℕ} (A : Mat ℤ p n) (s : ℕ) (T : Fin k → Finset (Fin n))
    (out : Value) :=
  (out = noResult ∧ ∀ X, ¬Separation A s X) ∨
  ∃ X, out = withResult (.mask X) ∧ Separation A s X ∧ ∀ i, T i ⊆ X ∨ T i ⊆ Xᶜ

namespace findingSeparation_aux_bridge

open GroupOptimization.findingSeparation_aux_search

variable {p n k s : ℕ} {A : Mat ℤ p n} {T : Fin k → Finset (Fin n)}

theorem findingSeparation_aux_split_iff (A : Mat ℤ p n) (s : ℕ) (X : Finset (Fin n)) :
    findingSeparation_aux_search.Split (columnMatroid A) s X ↔ Separation A s X := by
  have he := SignedSums.finrank_intersection (findingSeparation_aux_rep A) (X := (↑X : Set _)) (by simp)
  rw [findingSeparation_aux_other] at he
  have hr (Y : Finset (Fin n)) :
      BinaryMatroids.rank (columnMatroid A) Y = Module.finrank Binary (binarySpan A Y) :=
    BinaryMatroids.rank_columns (findingSeparation_aux_rep A) (by simp)
  change Module.finrank Binary ↥(binarySpan A X ⊓ binarySpan A Xᶜ) = _ at he
  rw [findingSeparation_aux_search.Split,findingSeparation_aux_other,findingSeparation_aux_ground,
    and_iff_right (Set.subset_univ _),← he,Separation]
  simp only [Side,hr,Finset.coe_nonempty,Nat.pos_iff_ne_zero]
  tauto

theorem findingSeparation_aux_earlier (h : CompleteBelow A s) : Earlier (columnMatroid A) s := by
  intro j hj X hx
  exact h j hj X.toFinset ((findingSeparation_aux_split_iff ..).mp (by simpa))

theorem findingSeparation_aux_triangle_iff (A : Mat ℤ p n) (U : Finset (Fin n)) :
    Triangle A U ↔ (U : Set (Fin n)).ncard = 3 ∧ (columnMatroid A).IsCircuit U := by
  have hh (X : Set (Fin n)) := findingSeparation_aux_rep A X (by simp)
  rw [Triangle,Set.ncard_coe_finset,Matroid.isCircuit_iff_forall_ssubset]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · rintro ⟨hd,hi⟩
    refine ⟨⟨fun h ↦ hd ((hh _).mp h),by simp⟩,fun Y hy ↦ (hh Y).mpr ?_⟩
    simpa only [Set.coe_toFinset] using hi Y.toFinset (by simpa only [← Finset.coe_ssubset, Set.coe_toFinset])
  rintro ⟨hd,hi⟩
  exact ⟨fun h ↦ hd.1 ((hh _).mpr h),fun Y hy ↦
    (hh _).mp (hi (Finset.coe_ssubset.mpr hy))⟩

def shares (T : Fin k → Finset (Fin n)) (i j : Fin n) : Prop :=
  i = j ∨ ∃ t, i ∈ T t ∧ j ∈ T t

theorem findingSeparation_aux_shared (T : Fin k → Finset (Fin n)) (i : Fin n) : ∃ j, shares T i j :=
  ⟨i,.inl rfl⟩

def atom (T : Fin k → Finset (Fin n)) (i : Fin n) := Machine.pick (findingSeparation_aux_shared T i)

theorem findingSeparation_aux_atom_eq (hd : Pairwise (fun i j ↦ Disjoint (T i) (T j))) (i j : Fin n) :
    atom T i = atom T j ↔ shares T i j := by
  have hi : shares T i (atom T i) := pick_spec _
  have hj : shares T j (atom T j) := pick_spec _
  have sym {x y} : shares T x y → shares T y x := by
    rintro (e|⟨t,hx,hy⟩)
    · exact .inl e.symm
    exact .inr ⟨t,hy,hx⟩
  have trans {x y z} : shares T x y → shares T y z → shares T x z := by
    rintro (rfl|⟨t,hx,hy⟩) h
    · exact h
    rcases h with rfl|⟨t',hy',hz⟩
    · exact .inr ⟨t,hx,hy⟩
    obtain rfl : t = t' := by
      by_contra hn
      exact Finset.disjoint_left.mp (hd hn) hy hy'
    exact .inr ⟨t,hx,hz⟩
  constructor
  · intro e
    rw [e] at hi
    exact trans hi (sym hj)
  intro hij
  exact le_antisymm (le_pick _ (trans (sym hij) hi)) (le_pick _ (trans hij hj))

theorem findingSeparation_aux_marked (ht : ∀ i, Triangle A (T i))
    (hd : Pairwise (fun i j ↦ Disjoint (T i) (T j))) :
    Marked (columnMatroid A) (atom T) := by
  intro i j e hn
  obtain ⟨t,hi,hj⟩ := ((findingSeparation_aux_atom_eq hd i j).mp e).resolve_left hn
  have he : atom T ⁻¹' {atom T i} = (T t : Set (Fin n)) := by
    ext u
    change atom T u = atom T i ↔ u ∈ T t
    rw [findingSeparation_aux_atom_eq hd]
    constructor
    · rintro (rfl|⟨t',hu,hi'⟩)
      · exact hi
      obtain rfl : t = t' := by
        by_contra h
        exact Finset.disjoint_left.mp (hd h) hi hi'
      exact hu
    exact fun hu ↦ .inr ⟨t,hu,hi⟩
  rw [he]
  exact (findingSeparation_aux_triangle_iff ..).mp (ht t)

def result (A : Mat ℤ p n) (s : ℕ) (T : Fin k → Finset (Fin n)) :=
  let X := search (columnMatroid A) (atom T) s
  if 0 < X.card then withResult (.mask X) else noResult

theorem findingSeparation_aux_correct (hs : s ≤ 2) (hp : CompleteBelow A s) (ht : ∀ i, Triangle A (T i))
    (hd : Pairwise (fun i j ↦ Disjoint (T i) (T j))) :
    SeparationReply A s T (result A s T) := by
  unfold result
  generalize hx : search (columnMatroid A) (atom T) s = X
  have h := findingSeparation_aux_answer (findingSeparation_aux_ground A) hs
    (findingSeparation_aux_earlier hp) (findingSeparation_aux_marked ht hd)
  rw [hx] at h
  rcases h with ⟨hc,hw⟩|⟨rfl,he⟩
  · have hx' := (findingSeparation_aux_split_iff ..).mp hc
    refine .inr ⟨X,ite_eq_left (Finset.card_pos.mpr hx'.1),hx',fun t ↦ ?_⟩
    by_cases h : ∃ i ∈ T t, i ∈ X
    · obtain ⟨i,hi,hi'⟩ := h
      exact .inl fun j hj ↦ hw i j ((findingSeparation_aux_atom_eq hd i j).mpr (.inr ⟨t,hi,hj⟩)) hi'
    exact .inr fun i hi ↦ Finset.mem_compl.mpr fun hi' ↦ h ⟨i,hi,hi'⟩
  exact .inl ⟨ite_eq_right (by simp),fun Y hy ↦ he _ ((findingSeparation_aux_split_iff ..).mpr hy)⟩

theorem findingSeparation_aux_program {Ω : Type} {E : Env Ω} {p n k s : Ω → ℕ}
    {A : ∀ u, Mat ℤ (p u) (n u)} {T : ∀ u, Fin (k u) → Finset (Fin (n u))}
    (h : SP E (fun u ↦ separationInput (A u) (s u) (T u))) (hu : ∀ u, TotallyUnimodular (A u)) :
    SP E (fun u ↦ result (A u) (s u) (T u)) := by
  have hn := h.fst.fst
  have hm := h.snd.snd
  have ha : SP E (fun u ↦ .indices fun i ↦ (atom (T u) i).val) := by
    refine hn.vec fun D l hi ↦ (hn.pull l).selectIndex (fun i ↦ findingSeparation_aux_shared (T i.1) i.2) ?_
    intro F r hj
    have ht := hm.pull (r.trans l)
    refine (((hi.pull r).eqFin hj).disj (ht.len.any (R := fun i t ↦
      i.1.2 ∈ T i.1.1 t ∧ i.2 ∈ T i.1.1 t) ?_)).iff fun _ ↦ Iff.rfl
    intro G m ht'
    have hw := (ht.pull m).get (i := Sigma.snd) ht'
    exact (hw.mem ((hi.pull r).pull m)).conj (hw.mem (hj.pull m))
  have hm' : SP E (fun u ↦ .mat (overQ (A u))) := h.snd.fst
  have hx := hm'.findingSeparation_aux_stageSearch hu ha h.fst.snd
  exact ((Run.zero E).lt hx.card).ite ((Run.yes E).both hx) ((Run.no E).both (Run.no E))

end findingSeparation_aux_bridge

namespace findingSeparation_aux_init

variable {Ω : Type} {E : Env Ω} {p n : Ω → ℕ}
    {A : ∀ u, Mat ℤ (p u) (n u)} {y : Ω → Value}

theorem findingSeparation_aux_compute (hs : ∀ u, E.oracle u = silent)
    (hn : Seed.SP E (fun u ↦ .idx (n u)))
    (ha : Seed.SP E (fun u ↦ .integerMatrix (A u)))
    (hz : Seed.SP (E.on fun u ↦ A u = 0) (fun u ↦ y u.1))
    (hp : SP (E.on fun u ↦ A u ≠ 0) (fun u ↦ y u.1)) :
    ∃ q, Seed.Integral.Runs E.N E.pre (fun u ↦ .pair (Seed.seed false) (E.src u)) q y := by
  obtain ⟨_,ht⟩ := Seed.Integral.discrete hs (matrixIsZero hn ha)
  refine Seed.Integral.split (E := E) ht (Seed.Integral.discrete (fun u ↦ hs u.1) hz) ?_
  have l := Seed.liftOn E (fun u ↦ A u ≠ 0)
  obtain ⟨_,hf⟩ := Seed.Integral.discrete (fun u ↦ hs u.1)
    (seedFromMatrix (hn.pull l) (ha.pull l) (fun u ↦ u.2))
  obtain ⟨_,hg⟩ := Seed.Integral.simulated (hp.integer (fun u ↦ hs u.1))
  exact ⟨_,hf.comp hg⟩

theorem findingSeparation_aux_start {q : ICode} {src : Ω → Value}
    (h : Seed.Integral.Runs E.N E.pre src q (fun u ↦ .idx (n u)))
    (hx : ∃ q, Seed.Integral.Runs E.N E.pre src q E.src)
    (hn : ∀ u, 0 < n u) :
    ∃ q, Seed.Integral.Runs E.N E.pre src q (fun u ↦ .pair (Seed.seed false) (E.src u)) := by
  let z := fun u ↦ Value.pair (.idx (n u)) (.idx (n u))
  have hf := (h.pair h).out
  have ho (u) : Seed.Short silent (z u).words (z u).width (z u)
      (Seed.countUnit Seed.left) (.idx 1) (3*(z u).words+22) := by
    apply Seed.countUnit_short _ (hn u) _ le_rfl le_rfl
    · apply Seed.Short.mono (i := 1) _ (by decide)
      apply Seed.Short.prim rfl <;> simp [z, Value.words, Value.width]; omega
    · simp [z, Value.words]
      omega
  choose t he ht hb _ using ho
  have hu : Seed.Integral.Runs E.N E.pre z (.rational (Seed.countUnit Seed.left))
      (fun _ ↦ .idx 1) :=
    ⟨t,fun u ↦ .rational (he u),
      ((((Small.const 3).mul hf.1).add (.const 22)).mul
        ((((Small.const 8).mul hf.1).add (.const 80)).pow 2)).mono ht,hf.2.mono hb⟩
  have r := (h.pair h).comp hu
  obtain ⟨_,hr⟩ := hx
  exact ⟨_,(r.pair r).pair hr⟩

theorem findingSeparation_aux_zero_span {p n : ℕ} (X : Finset (Fin n)) :
    binarySpan (0 : Mat ℤ p n) X = ⊥ := by
  apply eq_bot_iff.mpr
  apply Submodule.span_le.mpr
  rintro _ ⟨i,_,rfl⟩
  change ((0 : Mat ℤ p n).map (Int.castRingHom Binary)).col i = 0
  funext j
  simp [Matrix.col]

theorem findingSeparation_aux_finish {N : Ω → ℕ} {src : Ω → Value}
    (h : ∃ q, Seed.Integral.Runs N (fun u B ↦ (src u).width ≤ B) src q y)
    {accept : Ω → Value → Prop} (hy : ∀ u, accept u (y u)) :
    ∃ q d e, ∀ u, Runs q d e (N u) (src u) (accept u) := by
  obtain ⟨q,t,he,ht,e,hb⟩ := h
  obtain ⟨d,hd⟩ := ht.bound
  refine ⟨q,d,e,fun u ↦ ⟨_,_,he u,(Seed.Integral.noCalls (he u)).1,?_,?_,hy u⟩⟩
  · simpa using hd u
  · simpa using hb u _ le_rfl

end findingSeparation_aux_init

namespace findingSeparation_aux_bridge

def flatSide (n : ℕ) := Finset.univ.filter fun i : Fin n ↦ i.val = 0

def flat (n s : ℕ) :=
  if s = 0 ∧ 1 < n then withResult (.mask (flatSide n)) else noResult

theorem findingSeparation_aux_flat_correct {p n k s : ℕ} {T : Fin k → Finset (Fin n)}
    (hk : k ≠ 0 → s = 2) :
    SeparationReply (0 : Mat ℤ p n) s T (flat n s) := by
  unfold flat
  split
  · rename_i h
    obtain ⟨rfl,hn⟩ := h
    refine .inr ⟨flatSide n,rfl,⟨⟨⟨0,by omega⟩,by simp [flatSide]⟩,
      ⟨⟨1,hn⟩,by simp [flatSide]⟩,?_,by simp⟩,fun i ↦ ?_⟩
    · simp [findingSeparation_aux_init.findingSeparation_aux_zero_span]
    · have := hk (by have := i.isLt; omega)
      omega
  · rename_i h
    refine .inl ⟨rfl,fun X hX ↦ ?_⟩
    obtain ⟨⟨i,hi⟩,⟨j,hj⟩,hs,_⟩ := hX
    have h0 : s = 0 := hs.symm.trans (by simp [findingSeparation_aux_init.findingSeparation_aux_zero_span])
    have hne : i.val ≠ j.val := fun e ↦ (Finset.mem_compl.mp hj) (Fin.ext e ▸ hi)
    omega

structure Task where
  p : ℕ
  n : ℕ
  k : ℕ
  s : ℕ
  A : Mat ℤ p n
  T : Fin k → Finset (Fin n)
  tu : TotallyUnimodular A
  stage : s ≤ 2
  prior : CompleteBelow A s
  last : k ≠ 0 → s = 2
  tri : ∀ i, Triangle A (T i)
  disj : Pairwise (fun i j ↦ Disjoint (T i) (T j))

namespace Task

def dim (I : Task) := I.p+I.n+I.k
def data (I : Task) := separationInput I.A I.s I.T

def output (I : Task) : Value :=
  if 0 < I.n then
    if I.A = 0 then flat I.n I.s else result I.A I.s I.T
  else noResult

theorem findingSeparation_aux_good (I : Task) : SeparationReply I.A I.s I.T I.output := by
  unfold output
  split
  · split
    · rename_i hz
      rw [hz]
      exact findingSeparation_aux_flat_correct I.last
    exact findingSeparation_aux_correct I.stage I.prior I.tri I.disj
  · rename_i hn
    refine .inl ⟨rfl,fun X h ↦ ?_⟩
    obtain ⟨i,_⟩ := h.1
    exact hn (Nat.zero_le _ |>.trans_lt i.isLt)

theorem findingSeparation_aux_words : Time dim (fun I ↦ I.data.words) := by
  have hp : Time dim p := Small.base.mono fun I ↦ by unfold dim; omega
  have hn : Time dim n := Small.base.mono fun I ↦ by unfold dim; omega
  have hk : Time dim k := Small.base.mono fun I ↦ by unfold dim; omega
  have hw (I : Task) : I.data.words = I.n+1+(I.s+1)+1+
      (I.p*(I.n+I.n+1)+I.p+1+(I.k*(I.n+I.n+1)+I.k+1)+1)+1 := by
    change (Value.pair (.pair (.idx I.n) (.idx I.s))
      (.pair (.mat (overQ I.A)) (.vec I.k fun i ↦ .mask (I.T i)))).words = _
    simp [Value.words,Value.mask]
  have h := (hn.add hn).add (.const 1)
  have ha := ((hp.mul h).add hp).add (.const 1)
  have ht := ((hk.mul h).add hk).add (.const 1)
  refine (((hn.add (.const 5)).add ((ha.add ht).add (.const 1))).add (.const 1)).mono fun I ↦ ?_
  rw [hw]
  have := I.stage
  omega

def env : Env Task :=
  ⟨fun _ ↦ silent,dim,data,fun I B ↦ I.data.width ≤ B,findingSeparation_aux_words,Small.budget fun _ _ h ↦ h⟩

open findingSeparation_aux_init

theorem findingSeparation_aux_run : ∃ q, Seed.Integral.Runs env.N env.pre data q output := by
  have hf : Seed.Integral.Fits env.N env.pre data := ⟨findingSeparation_aux_words,env.width⟩
  have hn := hf.first.comp hf.first.out.first
  have hz := (hn.pair hn).comp ((hn.pair hn).out.prim (b := fun _ ↦ .idx 0) .sub .sub
    (fun _ ↦ by simp [WithLiterals.Prim.eval]) (fun _ ↦ by simp [Prim.eval]))
  have htest := (hz.pair hn).comp ((hz.pair hn).out.prim
    (b := fun I ↦ .bit (decide (0 < I.n))) .lt .lt (fun _ ↦ rfl) (fun _ ↦ rfl))
  refine Seed.Integral.split (E := env) htest ?_ ?_
  · let D := env.on (fun I ↦ 0 < I.n)
    have h : Seed.SP D (fun u ↦ separationInput u.1.A u.1.s u.1.T) := Seed.Run.arg D
    have hf' : Seed.Integral.Fits D.N D.pre D.src := ⟨D.words,D.width⟩
    obtain ⟨_,hstart⟩ := findingSeparation_aux_start (E := D) (n := fun u ↦ u.1.n)
      (hf'.first.comp hf'.first.out.first) ⟨_,hf'.first.pair hf'.second⟩ fun u ↦ u.2
    refine Exists.elim (findingSeparation_aux_compute (E := D) (y := fun u ↦ u.1.output) (A := fun u ↦ u.1.A)
      (fun _ ↦ rfl) h.fst.fst h.snd.fst ?_ ?_) fun _ he ↦ ⟨_,hstart.comp he⟩
    · let F := D.on (fun u ↦ u.1.A = 0)
      have hi : Seed.SP F (fun u ↦ separationInput u.1.1.A u.1.1.s u.1.1.T) := Seed.Run.arg F
      have hx : Seed.SP F (fun u ↦ .mask (flatSide u.1.1.n)) :=
        hi.fst.fst.mask fun G _ hj ↦ (hj.eq (Seed.Run.zero G)).iff fun _ ↦ by simp [flatSide]
      have ht := (hi.fst.snd.eq (Seed.Run.zero F)).conj ((Seed.Run.one F).lt hi.fst.fst)
      refine (ht.ite ((Seed.Run.yes F).both hx) ((Seed.Run.no F).both (Seed.Run.no F))).congr
        fun u ↦ ?_
      simp only [output,ite_eq_left u.1.2,ite_eq_left u.2,flat,withResult,noResult]
    · let F := D.on (fun u ↦ u.1.A ≠ 0)
      have hi : SP F (fun u ↦ separationInput u.1.1.A u.1.1.s u.1.1.T) := Run.arg F
      refine (findingSeparation_aux_program hi fun u ↦ u.1.1.tu).congr fun u ↦ ?_
      simp only [output,ite_eq_left u.1.2,ite_eq_right u.2]
  · let D := env.on (fun I ↦ ¬ 0 < I.n)
    have hf' : Seed.Integral.Fits D.N D.pre D.src := ⟨D.words,D.width⟩
    have hn' := hf'.first.comp hf'.first.out.first
    have hno := (hn'.pair hn').comp ((hn'.pair hn').out.prim
      (b := fun _ ↦ .bit false) .lt .lt (fun _ ↦ by simp [WithLiterals.Prim.eval])
        (fun _ ↦ by simp [Prim.eval]))
    have he (u : {I : Task // ¬ 0 < I.n}) : u.1.output = noResult :=
      ite_eq_right u.2
    simp_rw [he]
    exact ⟨_,hno.pair hno⟩

end Task
end findingSeparation_aux_bridge

/-- Lemma A.1 (Finding a separation). In polynomial time find a separation at the current
stage that keeps every marked triangle intact, or report that no separation exists. -/
theorem findingSeparation :
    ∃ (q : ICode) (d e : ℕ), ∀ (p n k s : ℕ) (A : Mat ℤ p n) (T : Fin k → Finset (Fin n)),
      TotallyUnimodular A → s ≤ 2 → CompleteBelow A s → (k ≠ 0 → s = 2) →
      (∀ i, Triangle A (T i)) → Pairwise (fun i j ↦ Disjoint (T i) (T j)) →
      Runs q d e (p+n+k) (separationInput A s T) (SeparationReply A s T) := by
  obtain ⟨q,d,e,h⟩ := findingSeparation_aux_init.findingSeparation_aux_finish
    (N := findingSeparation_aux_bridge.Task.dim)
    (src := findingSeparation_aux_bridge.Task.data)
    (accept := fun I ↦ SeparationReply I.A I.s I.T)
    findingSeparation_aux_bridge.Task.findingSeparation_aux_run findingSeparation_aux_bridge.Task.findingSeparation_aux_good
  exact ⟨q,d,e,fun p n k s A T hu hs hp hk ht hd ↦ h ⟨p,n,k,s,A,T,hu,hs,hp,hk,ht,hd⟩⟩

/-- Lemma A.2. Keep the selected columns and append the nonzero vectors of the intersection
in any order. The two lists may differ in order. Before the history step of Lemma A.3,
match equal displayed binary vectors and permute the appended columns accordingly.
Each vector occurs once, so this gives a common marker order for both TU matrices. -/
def Piece {p n : ℕ} (A : Mat ℤ p n) (X : Finset (Fin n)) (out : Value) :=
  ∃ (m r : ℕ) (f : Fin m → Vec Binary p) (B : Mat ℤ r (X.card + m)),
    RepresentsPiece A X f B ∧
    out = .pair (.vec m fun i ↦ .vec p fun j ↦ .bit (decide (f i j ≠ 0))) (.integerMatrix B)

namespace representingSeparation_aux_bridge

open GroupOptimization.findingSeparation_aux_search

variable {p n s : ℕ} {A : Mat ℤ p n} {X : Finset (Fin n)}

theorem representingSeparation_aux_represents (hu : TotallyUnimodular A) {S : ListOf A X s}
    (h : findingSeparation_aux_search.Piece A X s S) :
    RepresentsPiece A X (images A X S).col (child A X S) := by
  refine ⟨h.distinct,Set.ext h.range,h.tu,fun z ↦ ?_⟩
  have he : binary (child A X S) *ᵥ z = 0 ↔ display A X S *ᵥ z = 0 := by
    rw [display,← mulVec_mulVec]
    exact ⟨fun hz ↦ by rw [hz,mulVec_zero],
      fun hz ↦ (representingSeparation_aux_lift_injective X hu) (hz.trans (map_zero _).symm)⟩
  refine he.trans (iff_of_eq (congrArg (· = 0) ?_))
  ext j
  simp only [mulVec,dotProduct,Pi.add_apply,Finset.sum_apply,Fin.sum_univ_add,Pi.smul_apply,smul_eq_mul]
  apply congrArg₂ (· + ·)
  · apply Finset.sum_congr rfl
    intro i _
    rw [mul_comm]
    exact congrArg (z (Fin.castAdd (findingSeparation_aux_search.arity s) i) * ·)
      (congrFun (representingSeparation_aux_display_old hu S i) j)
  · apply Finset.sum_congr rfl
    intro i _
    rw [mul_comm]
    exact congrArg (z (Fin.natAdd X.card i) * ·) (congrFun (representingSeparation_aux_display_new S i) j)

theorem representingSeparation_aux_pieces (hu : TotallyUnimodular A) (C : Children A X s) :
    ∃ a b, C.output = .pair a b ∧ Piece A X a ∧ Piece A Xᶜ b := by
  refine ⟨_,_,rfl,⟨_,_,_,_,representingSeparation_aux_represents hu C.spec.left,rfl⟩,
    ⟨_,_,_,_,representingSeparation_aux_represents hu C.spec.right,?_⟩⟩
  unfold Children.bits
  rw [C.spec.equal]
  rfl

structure Task where
  p : ℕ
  n : ℕ
  s : ℕ
  A : Mat ℤ p n
  X : Finset (Fin n)
  tu : TotallyUnimodular A
  stage : s ≤ 2
  prior : CompleteBelow A s
  sep : Separation A s X

namespace Task

def dim (I : Task) := I.p+I.n
def data (I : Task) := Value.pair (.integerMatrix I.A) (.mask I.X)

theorem representingSeparation_aux_cut (I : Task) : findingSeparation_aux_search.Split (columnMatroid I.A) I.s I.X :=
  (findingSeparation_aux_bridge.findingSeparation_aux_split_iff ..).mpr I.sep

def halves (I : Task) :=
  findingSeparation_aux_search.divide I.tu (findingSeparation_aux_bridge.findingSeparation_aux_earlier I.prior)
    I.representingSeparation_aux_cut I.stage

def output (I : Task) := I.halves.output

theorem representingSeparation_aux_words : Time dim (fun I ↦ I.data.words) := by
  have hp : Time dim p := Small.base.mono fun _ ↦ Nat.le_add_right ..
  have hn : Time dim n := Small.base.mono fun _ ↦ Nat.le_add_left ..
  have h := (hn.add hn).add (.const 1)
  refine (((((hp.mul h).add hp).add (.const 1))).add h |>.add (.const 1)).mono fun I ↦ ?_
  change (Value.pair (.mat (overQ I.A)) (.mask I.X)).words ≤ _
  simp [Value.words,Value.mask]

def env : Env Task :=
  ⟨fun _ ↦ silent,dim,data,fun I B ↦ I.data.width ≤ B,representingSeparation_aux_words,Small.budget fun _ _ h ↦ h⟩

theorem representingSeparation_aux_program : SP env output := by
  have h : SP env (fun I ↦ Value.pair (.mat (overQ I.A)) (.mask I.X)) := Run.arg _
  have hs : SP env (fun I ↦ .idx I.s) :=
    (h.fst.findingSeparation_aux_cutValue tu h.snd).congr fun I ↦ congrArg Value.idx I.representingSeparation_aux_cut.2.2.2
  exact h.fst.representingSeparation_aux_representSplit h.snd hs tu
    (fun I ↦ findingSeparation_aux_bridge.findingSeparation_aux_earlier I.prior) representingSeparation_aux_cut stage

def empty := Value.vec 0 Fin.elim0

theorem representingSeparation_aux_empty_vec {m : ℕ} (h : m = 0) (v : Fin m → Value) : Value.vec m v = empty := by
  subst m
  exact congrArg (Value.vec 0) (Subsingleton.elim _ _)

theorem representingSeparation_aux_flat (I : Task) (hz : I.A = 0) :
    I.output = .pair (.pair empty empty) (.pair empty empty) := by
  have hs : I.s = 0 := I.sep.2.2.1.symm.trans (by rw [hz]; simp [findingSeparation_aux_init.findingSeparation_aux_zero_span])
  have hr (Y : Finset (Fin I.n)) : (top I.A Y).card = 0 := by
    have he : (overQ I.A).rank = 0 := by rw [hz]; simp [overQ]
    have h := Finset.card_le_univ (top I.A Y)
    rw [Fintype.card_fin] at h
    exact Nat.eq_zero_of_le_zero (h.trans_eq he)
  have hb : I.halves.bits = empty := representingSeparation_aux_empty_vec (by rw [hs]; rfl) _
  have hl : Value.mat (overQ I.halves.left) = empty := representingSeparation_aux_empty_vec (hr I.X) _
  have hh : Value.mat (overQ I.halves.right) = empty := representingSeparation_aux_empty_vec (hr I.Xᶜ) _
  rw [output,Children.output,hb,hl,hh]

theorem representingSeparation_aux_run : ∃ q, Seed.Integral.Runs env.N env.pre data q output := by
  have hf : Seed.Integral.Fits env.N env.pre data := ⟨representingSeparation_aux_words,env.width⟩
  have hn := hf.second.comp (hf.second.out.prim (b := fun I ↦ .idx I.n)
    .len .len (fun _ ↦ rfl) (fun _ ↦ rfl))
  obtain ⟨_,hstart⟩ := findingSeparation_aux_init.findingSeparation_aux_start (E := env)
    hn ⟨_,hf.first.pair hf.second⟩ (fun I ↦ by
      obtain ⟨i,_⟩ := I.sep.1
      exact (Nat.zero_le _).trans_lt i.isLt)
  have h : Seed.SP env (fun I ↦ Value.pair (.integerMatrix I.A) (.mask I.X)) := Seed.Run.arg _
  refine Exists.elim (findingSeparation_aux_init.findingSeparation_aux_compute (E := env) (y := output) (A := A)
    (fun _ ↦ rfl) h.snd.len h.fst ?_ ?_) fun _ he ↦ ⟨_,hstart.comp he⟩
  · let F := env.on (fun I ↦ I.A = 0)
    have he : Seed.SP F (fun _ ↦ empty) :=
      (Seed.Run.zero F).vec fun D _ _ ↦ (Seed.Run.arg D).congr fun i ↦ i.2.elim0
    exact ((he.both he).both (he.both he)).congr fun u ↦ (representingSeparation_aux_flat u.1 u.2).symm
  exact representingSeparation_aux_program.pull (env.on_lift _)

end Task
end representingSeparation_aux_bridge

/-- Lemma A.2 (Representing a separation). After earlier stages, construct TU
representations for both new binary pieces in polynomial time. -/
theorem representingSeparation :
    ∃ (q : ICode) (d e : ℕ), ∀ (p n s : ℕ) (A : Mat ℤ p n) X,
      TotallyUnimodular A → s ≤ 2 → CompleteBelow A s → Separation A s X →
      Runs q d e (p+n) (.pair (.integerMatrix A) (.mask X)) fun out ↦
        ∃ a b, out = .pair a b ∧ Piece A X a ∧ Piece A Xᶜ b := by
  obtain ⟨q,d,e,h⟩ := findingSeparation_aux_init.findingSeparation_aux_finish
    (N := representingSeparation_aux_bridge.Task.dim)
    (src := representingSeparation_aux_bridge.Task.data)
    (accept := fun I out ↦ ∃ a b, out = .pair a b ∧ Piece I.A I.X a ∧ Piece I.A I.Xᶜ b)
    representingSeparation_aux_bridge.Task.representingSeparation_aux_run
    (fun I ↦ representingSeparation_aux_bridge.representingSeparation_aux_pieces I.tu I.halves)
  exact ⟨q,d,e,fun p n s A X hu hs hp hx ↦ h ⟨p,n,s,A,X,hu,hs,hp,hx⟩⟩

end GroupOptimization.GroupConstrainedIP

/-!
## Directing and displaying the final tree

Orient every link away from the first bag by computing reachability
after removing that link. The key order gives the marker positions
at both endpoints.
-/

namespace GroupOptimization.StarRefinement

def SumTree.binaryShape (T : SumTree) (n : ℕ) := T.topology ∧ T.labelling n ∧
  ∀ l ∈ T.links, l.keys.length = 0 ∨ l.keys.length = 1 ∨ l.keys.length = 3

end GroupOptimization.StarRefinement

namespace GroupOptimization.binaryDecomposition_aux_view
open binaryDecomposition_aux_data Assembly

def Orientation (T : SumTree) (R : Rooted T.bags.length T.links.length) : Prop :=
  ∀ j, let l := T.links.get j
       let a := (T.bags.get (R.parent j)).id
       let d := (T.bags.get (R.child j)).id
       (a = l.left ∧ d = l.right) ∨ (a = l.right ∧ d = l.left)

end GroupOptimization.binaryDecomposition_aux_view

namespace GroupOptimization.binaryDecomposition_aux_view.Orient

open binaryDecomposition_aux_data Assembly GroupSFM.Machine

variable {T : SumTree}

private theorem binaryDecomposition_aux_named {A : Type} {a : List A} {f : A → ℕ} (h : (a.map f).Nodup) :
    Function.Injective (fun i ↦ f (a.get i)) := by
  intro i j he
  let p (k : Fin a.length) : Fin (a.map f).length := ⟨k.val,by simp⟩
  have e : (a.map f).get (p i) = (a.map f).get (p j) := by
    simpa [p] using he
  have hval := congrArg Fin.val (h.get_inj_iff.mp e)
  exact Fin.ext hval

theorem binaryDecomposition_aux_bags_inj (h : T.topology) :
    Function.Injective (fun i ↦ (T.bags.get i).id) := binaryDecomposition_aux_named h.2.1

theorem binaryDecomposition_aux_links_inj (h : T.topology) :
    Function.Injective (fun i ↦ (T.links.get i).id) := binaryDecomposition_aux_named h.2.2.1

theorem binaryDecomposition_aux_named_bag {a : ℕ} (ha : a ∈ T.bags.map GroupOptimization.StarRefinement.Bag.id) :
    ∃ i, (T.bags.get i).id = a := by
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hb
  exact ⟨i,rfl⟩

theorem binaryDecomposition_aux_bag_mem (i : Fin T.bags.length) : (T.bags.get i).id ∈ T.bags.map GroupOptimization.StarRefinement.Bag.id :=
  List.mem_map.mpr ⟨_,List.get_mem _ i,rfl⟩

variable (h : T.topology)

def root : Fin T.bags.length :=
  ⟨0,List.length_pos_iff.mpr (fun he ↦ h.1 (by rw [he]; rfl))⟩

include h in
theorem binaryDecomposition_aux_left_exists (j : Fin T.links.length) :
    ∃ i, (T.bags.get i).id = (T.links.get j).left :=
  binaryDecomposition_aux_named_bag (h.2.2.2.1 _ (List.get_mem _ j)).1

include h in
theorem binaryDecomposition_aux_right_exists (j : Fin T.links.length) :
    ∃ i, (T.bags.get i).id = (T.links.get j).right :=
  binaryDecomposition_aux_named_bag (h.2.2.2.1 _ (List.get_mem _ j)).2.1

noncomputable def left (j : Fin T.links.length) := pick (binaryDecomposition_aux_left_exists h j)

noncomputable def right (j : Fin T.links.length) := pick (binaryDecomposition_aux_right_exists h j)

@[simp] theorem binaryDecomposition_aux_left_id (j : Fin T.links.length) :
    (T.bags.get (left h j)).id = (T.links.get j).left := pick_spec (binaryDecomposition_aux_left_exists h j)

@[simp] theorem binaryDecomposition_aux_right_id (j : Fin T.links.length) :
    (T.bags.get (right h j)).id = (T.links.get j).right := pick_spec (binaryDecomposition_aux_right_exists h j)

/-- Transfer connectivity on sparse identifiers to propagation on bag positions. -/
theorem binaryDecomposition_aux_propagate (P : Fin T.bags.length → Prop) (start : P (root h))
    (step : ∀ j, P (left h j) ↔ P (right h j)) (i : Fin T.bags.length) : P i := by
  let p (a : ℕ) := ∃ b, (T.bags.get b).id = a ∧ P b
  have eq (u : Fin T.bags.length) : p (T.bags.get u).id ↔ P u := by
    constructor
    · rintro ⟨v,he,hv⟩
      rwa [← binaryDecomposition_aux_bags_inj h he]
    · exact fun hu ↦ ⟨u,rfl,hu⟩
  have he (a) (ha : a ∈ T.links) : p a.left ↔ p a.right := by
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp ha
    rw [← binaryDecomposition_aux_left_id h j,← binaryDecomposition_aux_right_id h j,eq,eq]
    exact step j
  have hc := h.2.2.2.2 _ (binaryDecomposition_aux_bag_mem (root h)) _ (binaryDecomposition_aux_bag_mem i)
  exact (eq i).mp ((joined_invariant he hc).mp ((eq _).mpr start))

end GroupOptimization.binaryDecomposition_aux_view.Orient

namespace GroupOptimization.binaryDecomposition_aux_view.Orient

open binaryDecomposition_aux_data Assembly GroupSFM Finset

variable {T : SumTree} (h : T.topology) (j : Fin T.links.length)

noncomputable def arcAt (i : Fin T.links.length) :=
  if i = j then (root h, root h) else (left h i, right h i)

noncomputable def edges := (List.finRange T.links.length).map (arcAt h j)

noncomputable def rules : Presentation (Fin T.bags.length) :=
  ⟨false,∅,∅,edges h j ++ (edges h j).map Prod.swap⟩

noncomputable def shore := (rules h j).closure {root h}

theorem binaryDecomposition_aux_closed (S : Finset (Fin T.bags.length)) :
    (rules h j).Closed S ↔
      ∀ i, i ≠ j → (left h i ∈ S ↔ right h i ∈ S) := by
  constructor
  · intro hs i hi
    have hi' : (left h i,right h i) ∈ edges h j :=
      List.mem_map.mpr ⟨i,List.mem_finRange _,ite_eq_right hi⟩
    exact ⟨hs _ (List.mem_append_left _ hi'),
      hs _ (List.mem_append_right _ (List.mem_map.mpr ⟨_,hi',rfl⟩))⟩
  · intro hs a ha
    rcases List.mem_append.mp ha with hm|hm
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp hm
      by_cases hi : i = j
      · simp [arcAt,hi]
      · simpa [arcAt,hi] using (hs i hi).mp
    · obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hm
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hb
      by_cases hi : i = j
      · simp [arcAt,hi]
      · simpa [arcAt,hi] using (hs i hi).mpr

theorem binaryDecomposition_aux_root_mem : root h ∈ shore h j :=
  (rules h j).le_closure _ (mem_singleton_self _)

theorem binaryDecomposition_aux_other {i} (hi : i ≠ j) :
    left h i ∈ shore h j ↔ right h i ∈ shore h j :=
  (binaryDecomposition_aux_closed h j _).mp ((rules h j).closed_closure _) i hi

def without (T : SumTree) (j : Fin T.links.length) :=
  T.links.filter fun a ↦ a.id != (T.links.get j).id

theorem binaryDecomposition_aux_reaches {a} (ha : a ∈ shore h j) :
    joined (without T j) (T.bags.get (root h)).id (T.bags.get a).id := by
  classical
  let p := joined (without T j) (T.bags.get (root h)).id
  let S := univ.filter fun i ↦ p (T.bags.get i).id
  have hl : {root h} ⊆ S := singleton_subset_iff.mpr
    (mem_filter.mpr ⟨mem_univ _,Relation.EqvGen.refl _⟩)
  have hs : (rules h j).Closed S := by
    apply (binaryDecomposition_aux_closed h j S).mpr
    intro i hi
    have hn : (T.links.get i).id ≠ (T.links.get j).id := (binaryDecomposition_aux_links_inj h).ne hi
    have hm : T.links.get i ∈ without T j :=
      List.mem_filter.mpr ⟨List.get_mem _ i,by simpa using hn⟩
    have step : joined (without T j) (T.links.get i).left (T.links.get i).right :=
      Relation.EqvGen.rel _ _ ⟨_,hm,rfl,rfl⟩
    simp only [S,mem_filter,mem_univ,true_and,binaryDecomposition_aux_left_id,binaryDecomposition_aux_right_id]
    exact ⟨fun hx ↦ Relation.EqvGen.trans _ _ _ hx step,
      fun hy ↦ Relation.EqvGen.trans _ _ _ hy (Relation.EqvGen.symm _ _ step)⟩
  exact (mem_filter.mp ((rules h j).closure_le hl hs ha)).2

theorem binaryDecomposition_aux_one_end : left h j ∈ shore h j ↔ right h j ∉ shore h j := by
  constructor
  · intro hl hr
    have a := binaryDecomposition_aux_reaches h j hl
    have b := binaryDecomposition_aux_reaches h j hr
    rw [binaryDecomposition_aux_left_id] at a
    rw [binaryDecomposition_aux_right_id] at b
    exact (h.2.2.2.1 _ (List.get_mem _ j)).2.2
      (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ a) b)
  · intro hr
    by_contra hn
    have step (i) : left h i ∈ shore h j ↔ right h i ∈ shore h j := by
      by_cases hi : i = j
      · subst i
        exact iff_of_false hn hr
      exact binaryDecomposition_aux_other h j hi
    exact hn (binaryDecomposition_aux_propagate h (fun i ↦ i ∈ shore h j) (binaryDecomposition_aux_root_mem h j) step (left h j))

end GroupOptimization.binaryDecomposition_aux_view.Orient

namespace GroupOptimization.binaryDecomposition_aux_view

open binaryDecomposition_aux_data Assembly Finset

variable {T : SumTree} (h : T.topology)

namespace Orient

noncomputable def parent (j : Fin T.links.length) :=
  if left h j ∈ shore h j then left h j else right h j

noncomputable def child (j : Fin T.links.length) :=
  if left h j ∈ shore h j then right h j else left h j

theorem binaryDecomposition_aux_parent_mem (j) : parent h j ∈ shore h j := by
  unfold parent
  split
  · assumption
  · exact not_not.mp (mt (binaryDecomposition_aux_one_end h j).mpr ‹_›)

theorem binaryDecomposition_aux_child_notMem (j) : child h j ∉ shore h j := by
  unfold child
  split
  · exact (binaryDecomposition_aux_one_end h j).mp ‹_›
  · assumption

theorem binaryDecomposition_aux_agree (j) (P : Fin T.bags.length → Prop) :
    (P (parent h j) ↔ P (child h j)) ↔ (P (left h j) ↔ P (right h j)) := by
  unfold parent child
  split
  · rfl
  · exact iff_comm

end Orient

open Orient

noncomputable def rooted : Rooted T.bags.length T.links.length where
  root := root h
  parent := parent h
  child := child h
  branch j := (shore h j)ᶜ
  inside j := mem_compl.mpr (binaryDecomposition_aux_child_notMem h j)
  outside j := fun a ↦ (mem_compl.mp a) (binaryDecomposition_aux_parent_mem h j)
  start j := fun a ↦ (mem_compl.mp a) (binaryDecomposition_aux_root_mem h j)
  cut i j he := by
    apply (binaryDecomposition_aux_agree h j (fun a ↦ a ∈ (shore h i)ᶜ)).mpr
    simp only [mem_compl]
    exact not_congr (binaryDecomposition_aux_other h i he.symm)
  connected P atRoot alongEdges :=
    binaryDecomposition_aux_propagate h P atRoot fun j ↦ (binaryDecomposition_aux_agree h j P).mp (alongEdges j)

@[simp] theorem binaryDecomposition_aux_rooted_root : (rooted h).root.val = 0 := rfl

theorem binaryDecomposition_aux_oriented : Orientation T (rooted h) := by
  intro j
  change ((T.bags.get (parent h j)).id = (T.links.get j).left ∧
    (T.bags.get (child h j)).id = (T.links.get j).right) ∨
    ((T.bags.get (parent h j)).id = (T.links.get j).right ∧
    (T.bags.get (child h j)).id = (T.links.get j).left)
  unfold parent child
  split
  · exact .inl ⟨binaryDecomposition_aux_left_id h _,binaryDecomposition_aux_right_id h _⟩
  · exact .inr ⟨binaryDecomposition_aux_right_id h _,binaryDecomposition_aux_left_id h _⟩

end GroupOptimization.binaryDecomposition_aux_view

namespace GroupOptimization.binaryDecomposition_aux_view

open binaryDecomposition_aux_data Assembly Polyhedra  Assembly GroupSFM.Machine
open scoped Classical

variable {e n : ℕ} {T : SumTree} {b : Bag} {l : Link}

noncomputable def lookup (f : Fin e → ℕ) (a : ℕ) : Option (Fin e) :=
  if h : ∃ i, f i = a then some (pick h) else none

theorem binaryDecomposition_aux_lookup_eq {f : Fin e → ℕ} (hf : Function.Injective f) {a i} :
    lookup f a = some i ↔ f i = a := by
  unfold lookup
  split
  · next h =>
    rw [Option.some.injEq, ← hf.eq_iff,pick_spec h,eq_comm]
  next h =>
  exact iff_of_false (by simp) (fun he ↦ h ⟨i,he⟩)

theorem binaryDecomposition_aux_lookup_some {f : Fin e → ℕ} {a} :
    (lookup f a).isSome ↔ a ∈ Set.range f := by
  simp [lookup, Set.mem_range]

noncomputable def name (n : ℕ) (b : Bag) (i) := lookup (@Fin.val n) (b.label i)
noncomputable def pos (n : ℕ) (b : Bag) (i : Fin n) := lookup b.label i.val

theorem binaryDecomposition_aux_physical_iff (i : Fin b.edges) : (name n b i).isSome ↔ b.label i < n := by
  rw [name,binaryDecomposition_aux_lookup_some]
  exact ⟨by rintro ⟨a,he⟩; exact he ▸ a.isLt,fun h ↦ ⟨⟨_,h⟩,rfl⟩⟩

theorem binaryDecomposition_aux_inverse (h : Function.Injective b.label) (i) (a : Fin n) :
    name n b i = some a ↔ pos n b a = some i := by
  rw [name,pos,binaryDecomposition_aux_lookup_eq Fin.val_injective,binaryDecomposition_aux_lookup_eq h,eq_comm]

def EndAt (b : Bag) (l : Link) := l.incident b.id ∧ l.labels ⊆ b.labels

theorem binaryDecomposition_aux_end_iff (h : T.labelling n) (hb : b ∈ T.bags) (hl : l ∈ T.links) :
    EndAt b l ↔ l.incident b.id := by
  refine ⟨And.left,fun hi ↦ ⟨hi,fun a ha ↦ ?_⟩⟩
  exact (h.2.2.2.2 b hb a (h.2.2.2.1 _ hl _ ha)).mpr ⟨l,hl,hi,ha⟩

def key {d : ℕ} (hd : l.keys.length = d) (i : Fin d) :=
  l.keys.get (i.cast hd.symm)

theorem binaryDecomposition_aux_key_mem {d : ℕ} (hd : l.keys.length = d) (i) : key hd i ∈ l.keys :=
  List.get_mem ..

noncomputable def leg {d : ℕ} (h : EndAt b l) (hd : l.keys.length = d) (i : Fin d) :
    Fin b.edges := pick (show ∃ t, b.label t = key hd i from h.2 (binaryDecomposition_aux_key_mem hd i))

@[simp] theorem binaryDecomposition_aux_label_leg {d : ℕ} (h : EndAt b l) (hd : l.keys.length = d) (i) :
    b.label (leg h hd i) = key hd i :=
  pick_spec (show ∃ t, b.label t = key hd i from h.2 (binaryDecomposition_aux_key_mem hd i))

theorem binaryDecomposition_aux_leg_inj {d : ℕ} (h : EndAt b l) (hd : l.keys.length = d)
    (hn : l.keys.Nodup) : Function.Injective (leg h hd) := by
  intro i j he
  have h' := congrArg b.label he
  rw [binaryDecomposition_aux_label_leg,binaryDecomposition_aux_label_leg,key,key] at h'
  exact Fin.ext (congrArg (@Fin.val l.keys.length) (hn.injective_get h'))

theorem binaryDecomposition_aux_all_legs {d : ℕ} (h : EndAt b l) (hd : l.keys.length = d)
    (hi : Function.Injective b.label) :
    Set.range (leg h hd) = b.label ⁻¹' l.labels := by
  ext i
  constructor
  · rintro ⟨j,rfl⟩
    change b.label (leg h hd j) ∈ l.keys
    rw [binaryDecomposition_aux_label_leg]
    exact binaryDecomposition_aux_key_mem ..
  intro hm
  obtain ⟨j,hj⟩ := List.mem_iff_get.mp (show b.label i ∈ l.keys from hm)
  exact ⟨j.cast hd,hi ((binaryDecomposition_aux_label_leg h hd _).trans hj)⟩

noncomputable def slot (b : Bag) (l : Link) : Slot b.edges :=
  if h : EndAt b l then
    if h₁ : l.keys.length = 1 then .single (leg h h₁ 0)
    else if h₃ : l.keys.length = 3 then .triple (leg h h₃)
    else .empty
  else .empty

theorem binaryDecomposition_aux_off (h : ¬EndAt b l) : slot b l = .empty := by simp [slot,h]

theorem binaryDecomposition_aux_empty (hl : l.keys.length = 0) : slot b l = .empty := by simp [slot,hl]

theorem binaryDecomposition_aux_single (h : EndAt b l) (hl : l.keys.length = 1) :
    slot b l = .single (leg h hl 0) := by simp [slot,h,hl]

theorem binaryDecomposition_aux_triple (h : EndAt b l) (hl : l.keys.length = 3) :
    slot b l = .triple (leg h hl) := by simp [slot,h,hl]

end GroupOptimization.binaryDecomposition_aux_view

namespace GroupOptimization.binaryDecomposition_aux_view

open binaryDecomposition_aux_data Assembly

variable {n : ℕ} {T : SumTree} {b : Bag} {l : Link}

theorem binaryDecomposition_aux_uses (h : T.binaryShape n) (hb : b ∈ T.bags) (hl : l ∈ T.links)
    (hi : EndAt b l) : (slot b l).uses = b.label ⁻¹' l.labels := by
  have hinj := (h.2.1.1 b hb).1
  rcases h.2.2 l hl with he|he|he
  · rw [binaryDecomposition_aux_empty he]
    ext i
    simp [Slot.uses,GroupOptimization.StarRefinement.Link.labels,List.length_eq_zero_iff.mp he]
  · rw [binaryDecomposition_aux_single hi he,← binaryDecomposition_aux_all_legs hi he hinj]
    ext i
    simp [Slot.uses,Set.mem_range,eq_comm]
  rw [binaryDecomposition_aux_triple hi he]
  exact binaryDecomposition_aux_all_legs hi he hinj

theorem binaryDecomposition_aux_used (h : T.binaryShape n) (hb : b ∈ T.bags) (hl : l ∈ T.links)
    (i) : i ∈ (slot b l).uses ↔ l.incident b.id ∧ b.label i ∈ l.keys := by
  by_cases hi : EndAt b l
  · rw [binaryDecomposition_aux_uses h hb hl hi,and_iff_right hi.1]
    rfl
  rw [binaryDecomposition_aux_off hi]
  exact iff_of_false (by simp [Slot.uses]) fun h' ↦ hi ((binaryDecomposition_aux_end_iff h.2.1 hb hl).mpr h'.1)

theorem binaryDecomposition_aux_distinct (h : T.binaryShape n) (hl : l ∈ T.links) : (slot b l).distinct := by
  by_cases hi : EndAt b l
  · rcases h.2.2 l hl with he|he|he
    · rw [binaryDecomposition_aux_empty he]; trivial
    · rw [binaryDecomposition_aux_single hi he]; trivial
    rw [binaryDecomposition_aux_triple hi he]
    exact binaryDecomposition_aux_leg_inj hi he ((List.nodup_flatMap.mp h.2.1.2.2.1).1 _ hl)
  rw [binaryDecomposition_aux_off hi]
  trivial

theorem binaryDecomposition_aux_partition (h : T.binaryShape n) (hb : b ∈ T.bags) (i) :
    (name n b i).isSome ↔ ∀ j, i ∉ (slot b (T.links.get j)).uses := by
  rw [binaryDecomposition_aux_physical_iff]
  constructor
  · intro hi j hj
    exact hi.not_ge (h.2.1.2.2.2.1 _ (T.links.get_mem j) _ ((binaryDecomposition_aux_used h hb (T.links.get_mem j) i).mp hj).2)
  intro hi
  by_contra! hn
  obtain ⟨l,hl,he,ha⟩ := (h.2.1.2.2.2.2 b hb _ hn).mp ⟨i,rfl⟩
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hl
  exact hi j ((binaryDecomposition_aux_used h hb (T.links.get_mem j) i).mpr ⟨he,ha⟩)

theorem binaryDecomposition_aux_apart (h : T.binaryShape n) (hb : b ∈ T.bags) :
    Pairwise fun i j ↦ Disjoint (slot b (T.links.get i)).uses (slot b (T.links.get j)).uses := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro a hi hj
  have hm := key_owner h.2.1.2.2.1 (T.links.get_mem i) (T.links.get_mem j)
    ((binaryDecomposition_aux_used h hb (T.links.get_mem i) a).mp hi).2
    ((binaryDecomposition_aux_used h hb (T.links.get_mem j) a).mp hj).2
  exact hij (List.Nodup.injective_get (List.Nodup.of_map _ h.1.2.2.1) hm)

end GroupOptimization.binaryDecomposition_aux_view

namespace GroupOptimization.binaryDecomposition_aux_view

open Polyhedra binaryDecomposition_aux_data Assembly  Assembly

variable {p n : ℕ} {T : SumTree} {A : Mat ℤ p n}

theorem binaryDecomposition_aux_endpoints {R : Rooted T.bags.length T.links.length}
    (h : T.binaryShape n) (hr : Orientation T R) (u j) :
    (T.links.get j).incident (T.bags.get u).id ↔ R.parent j = u ∨ R.child j = u := by
  have he (a) : (T.bags.get u).id = (T.bags.get a).id ↔ a = u := by
    refine ⟨fun ha ↦ ?_,by rintro rfl; rfl⟩
    exact (List.Nodup.of_map _ h.1.2.1).injective_get
      (List.inj_on_of_nodup_map h.1.2.1 (T.bags.get_mem _) (T.bags.get_mem _) ha.symm)
  unfold GroupOptimization.StarRefinement.Link.incident
  rw [← he,← he]
  rcases hr j with ⟨hv,hw⟩|⟨hv,hw⟩ <;> rw [hv,hw]
  tauto

theorem binaryDecomposition_aux_unique_owner (h : T.binaryShape n) (a : Fin n) :
    ∃! u, (pos n (T.bags.get u) a).isSome := by
  obtain ⟨b,⟨hb,ha⟩,hu⟩ := h.2.1.2.1 a
  obtain ⟨u,rfl⟩ := List.mem_iff_get.mp hb
  exact ⟨u,binaryDecomposition_aux_lookup_some.mpr ha,fun j hj ↦ (List.Nodup.of_map _ h.1.2.1).injective_get
    (hu _ ⟨T.bags.get_mem _,binaryDecomposition_aux_lookup_some.mp hj⟩)⟩

end GroupOptimization.binaryDecomposition_aux_view

namespace GroupOptimization.binaryDecomposition_aux_view
open binaryDecomposition_aux_data GroupConstrainedIP Assembly GroupSFM.Machine
open scoped Classical

variable {n : ℕ} {T : SumTree} (h : T.binaryShape n)

def view : SignedTree n T.bags.length T.links.length where
  tree := rooted h.1
  cols u := (T.bags.get u).edges
  display u := (T.bags.get u).rep
  name u := name n (T.bags.get u)
  pos u := pos n (T.bags.get u)
  slot u j := slot (T.bags.get u) (T.links.get j)

theorem binaryDecomposition_aux_incidence (u j) :
    (view h).incident u j ↔ EndAt (T.bags.get u) (T.links.get j) :=
  (binaryDecomposition_aux_endpoints h (binaryDecomposition_aux_oriented h.1) u j).symm.trans
    (binaryDecomposition_aux_end_iff h.2.1 (T.bags.get_mem _) (T.links.get_mem _)).symm

include h in
theorem binaryDecomposition_aux_positions_keys {b : Bag} {l : Link} (hl : l ∈ T.links)
    (hb : EndAt b l) :
    (BinaryPiece.positions (slot b l)).map b.label = l.keys := by
  rcases h.2.2 l hl with he|he|he
  · rw [binaryDecomposition_aux_empty he]
    exact (List.length_eq_zero_iff.mp he).symm
  · rw [binaryDecomposition_aux_single hb he,BinaryPiece.positions,List.map_cons,binaryDecomposition_aux_label_leg,List.map_nil]
    exact List.ext_get (by simpa using he.symm) (by
      intro i hi hi'
      have : i = 0 := by simp at hi; omega
      subst i
      rfl)
  rw [binaryDecomposition_aux_triple hb he,BinaryPiece.positions,List.map_ofFn]
  apply List.ext_get (by simpa using he.symm)
  intro i hi hi'
  simp only [List.get_eq_getElem,List.getElem_ofFn,Function.comp_apply,binaryDecomposition_aux_label_leg]
  rfl

theorem binaryDecomposition_aux_placement : (view h).Placement where
  owns := binaryDecomposition_aux_unique_owner h
  inverse u := binaryDecomposition_aux_inverse (h.2.1.1 _ (T.bags.get_mem u)).1
  partition u := binaryDecomposition_aux_partition h (T.bags.get_mem u)
  apart u j j' hj _ hi := Set.disjoint_left.mp (binaryDecomposition_aux_apart h (T.bags.get_mem u) hj) hi
  distinct _ j := binaryDecomposition_aux_distinct h (T.links.get_mem j)
  off u j hj := binaryDecomposition_aux_off (mt (binaryDecomposition_aux_incidence h u j).mpr hj)
  paired j := by
    have ha (u) (hi : (view h).incident u j) :
        Signed.arity ((view h).slot u j) = (T.links.get j).keys.length := by
      have ht := (binaryDecomposition_aux_incidence h u j).mp hi
      change Signed.arity (slot _ _) = _
      rcases h.2.2 _ (T.links.get_mem j) with he|he|he
      · rw [binaryDecomposition_aux_empty he,he]; rfl
      · rw [binaryDecomposition_aux_single ht he,he]; rfl
      rw [binaryDecomposition_aux_triple ht he,he]; rfl
    exact (ha _ (.inl rfl)).trans (ha _ (.inr rfl)).symm

end GroupOptimization.binaryDecomposition_aux_view

namespace GroupOptimization.GroupSFM.Machine
open binaryDecomposition_aux_data binaryDecomposition_aux_view Assembly

def Value.binaryDecomposition_aux_signedBag (b : Bag) :=
  pair (.idx b.id) (.pair (.indices b.label) (.signedDisplay b.rep))

def Value.binaryDecomposition_aux_signedTree (T : SumTree) :=
  pair (.list binaryDecomposition_aux_signedBag T.bags) (.list binaryDecomposition_aux_binaryEdge T.links)

end GroupOptimization.GroupSFM.Machine

namespace GroupOptimization.GroupSFM.Machine.Run

open Assembly binaryDecomposition_aux_data binaryDecomposition_aux_view binaryDecomposition_aux_view.Orient

variable {Ω : Type*} {E : Env Ω} {T : Ω → SumTree} {j : ∀ u, Fin (T u).links.length}

theorem binaryDecomposition_aux_bagIndex {a : Ω → ℕ} (hb : SP E (fun u ↦ .list .binaryDecomposition_aux_signedBag (T u).bags))
    (ha : SP E (fun u ↦ .idx (a u)))
    (hx : ∀ u, ∃ i, ((T u).bags.get i).id = a u) :
    SP E (fun u ↦ .idx (pick (hx u)).val) := by
  refine hb.len.selectIndex (R := fun u i ↦ ((T u).bags.get i).id = a u) hx ?_
  intro _ l hi
  have h := (hb.pull l).listGet (i := fun i ↦ i.2) hi
  exact h.fst.eq (ha.pull l)

variable (ht : SP E (fun u ↦ .binaryDecomposition_aux_signedTree (T u))) (h : ∀ u, (T u).topology)

include ht

theorem binaryDecomposition_aux_linkEnds (hj : SP E (fun u ↦ .idx (j u).val)) :
    SP E (fun u ↦ .pair (.idx (left (h u) (j u)).val) (.idx (right (h u) (j u)).val)) := by
  have hn := (ht.snd.listGet (i := j) hj).snd
  exact (ht.fst.binaryDecomposition_aux_bagIndex hn.fst (fun u ↦ binaryDecomposition_aux_left_exists (h u) (j u))).both
    (ht.fst.binaryDecomposition_aux_bagIndex hn.snd.fst fun u ↦ binaryDecomposition_aux_right_exists (h u) (j u))

theorem binaryDecomposition_aux_orientEdges (hj : SP E (fun u ↦ .idx (j u).val)) :
    SP E (fun u ↦ .list .arc (edges (h u) (j u))) := by
  refine ht.snd.len.finRange.listMap (f := fun u ↦ arcAt (h u) (j u)) ?_
  intro D l hi
  have hw := (ht.pull l).binaryDecomposition_aux_linkEnds (fun i ↦ h i.1) hi
  exact ((hi.eqFin (hj.pull l)).ite ((zero D).both (zero D)) hw).congr fun i ↦ by
    unfold arcAt
    split <;> rfl

theorem binaryDecomposition_aux_orientRules (hj : SP E (fun u ↦ .idx (j u).val)) :
    SP E (fun u ↦ .presentation (rules (h u) (j u))) := by
  have he := ht.binaryDecomposition_aux_orientEdges h hj
  have ha := ht.fst.len.empty
  exact (no E).both ((ha.both ha).both
    (he.append (he.listMap fun _ _ hi ↦ hi.snd.both hi.fst)))

theorem binaryDecomposition_aux_orientSide (hj : SP E (fun u ↦ .idx (j u).val)) :
    SP E (fun u ↦ .mask (shore (h u) (j u))) := by
  have hs := ht.fst.len.empty.insert (i := fun u ↦ root (h u)) (zero E)
  exact (ht.binaryDecomposition_aux_orientRules h hj).closure (hs.congr fun _ ↦ by simp)

theorem binaryDecomposition_aux_branchEnds :
    SP E (fun u ↦ .branchEnds (rooted (h u))) := by
  refine (zero E).both (ht.snd.len.vec fun _ l hj ↦ ?_)
  have hu := (ht.pull l).binaryDecomposition_aux_linkEnds (fun i ↦ h i.1) hj
  have hx := (ht.pull l).binaryDecomposition_aux_orientSide (fun i ↦ h i.1) hj
  have hm := hx.mem hu.fst
  refine ((hm.ite hu.fst hu.snd).both (hm.ite hu.snd hu.fst)).congr fun i ↦ ?_
  simp only [rooted,parent,child]
  split <;> rfl

end GroupOptimization.GroupSFM.Machine.Run

namespace GroupOptimization.GroupSFM.Machine.Run

open Assembly binaryDecomposition_aux_data binaryDecomposition_aux_view binaryDecomposition_aux_view.Orient

variable {Ω : Type*} {E : Env Ω} {e n a : Ω → ℕ} {d : ℕ}
    {f : ∀ u, Fin (e u) → ℕ} {b : Ω → Bag} {l : Ω → Link}

theorem binaryDecomposition_aux_findOccurrence (hf : SP E (fun u ↦ .indices (f u)))
    (ha : SP E (fun u ↦ .idx (a u))) :
    SP E (fun u ↦ .occurrence (binaryDecomposition_aux_view.lookup (f u) (a u))) := by
  have he := hf.len.any (R := fun u i ↦ f u i = a u) fun _ r hi ↦
    ((hf.pull r).indexAt hi).eq (ha.pull r)
  refine he.branchOn ?_ ?_
  · intro D r
    let h (u : {u // ∃ i, f u i = a u}) := u.2
    have hi := (hf.len.pull r).selectIndex h fun _ t hj ↦
      ((hf.pull (t.trans r)).indexAt hj).eq (ha.pull (t.trans r))
    refine ((yes D).both hi).congr fun i ↦ ?_
    rw [binaryDecomposition_aux_view.lookup,dite_eq_left i.2]
    rfl
  intro D _
  exact ((no D).both (zero D)).congr fun i ↦ by rw [binaryDecomposition_aux_view.lookup,dite_eq_right i.2]; rfl

theorem binaryDecomposition_aux_physicalNames (hn : SP E (fun u ↦ .idx (n u)))
    (hb : SP E (fun u ↦ .binaryDecomposition_aux_signedBag (b u))) :
    SP E (fun u ↦ .vec (b u).edges fun i ↦ .occurrence (name (n u) (b u) i)) := by
  have ht : SP E (fun u ↦ .indices (@Fin.val (n u))) :=
    hn.vec fun _ _ hi ↦ hi
  refine hb.snd.fst.len.vec fun _ r hi ↦ ?_
  exact (ht.pull r).binaryDecomposition_aux_findOccurrence ((hb.snd.fst.pull r).indexAt hi)

theorem binaryDecomposition_aux_physicalPositions (hn : SP E (fun u ↦ .idx (n u)))
    (hb : SP E (fun u ↦ .binaryDecomposition_aux_signedBag (b u))) :
    SP E (fun u ↦ .vec (n u) fun i ↦ .occurrence (binaryDecomposition_aux_view.pos (n u) (b u) i)) :=
  hn.vec fun _ r hi ↦ (hb.snd.fst.pull r).binaryDecomposition_aux_findOccurrence hi

theorem binaryDecomposition_aux_virtualLeg (hb : SP E (fun u ↦ .binaryDecomposition_aux_signedBag (b u)))
    (hl : SP E (fun u ↦ .binaryDecomposition_aux_binaryEdge (l u))) (h : ∀ u, EndAt (b u) (l u))
    (he : ∀ u, (l u).keys.length = d) {i : Ω → Fin d}
    (hi : SP E (fun u ↦ .idx (i u))) :
    SP E (fun u ↦ .idx (leg (h u) (he u) (i u))) := by
  have hk : SP E (fun u ↦ .idx (key (he u) (i u))) :=
    hl.snd.snd.snd.listGet (i := fun u ↦ (i u).cast (he u).symm) hi
  have ha (u) : ∃ j, (b u).label j = key (he u) (i u) := (h u).2 (binaryDecomposition_aux_key_mem _ _)
  exact hb.snd.fst.len.selectIndex ha fun _ r hj ↦
    ((hb.snd.fst.pull r).indexAt hj).eq (hk.pull r)

end GroupOptimization.GroupSFM.Machine.Run

namespace GroupOptimization.GroupSFM.Machine.Run

open Assembly binaryDecomposition_aux_data binaryDecomposition_aux_view binaryDecomposition_aux_view.Orient
open scoped Classical

variable {Ω : Type*} {E : Env Ω} {T : Ω → SumTree} {n : Ω → ℕ} {b : Ω → Bag} {l : Ω → Link}

theorem binaryDecomposition_aux_virtualSlot (hb : SP E (fun u ↦ .binaryDecomposition_aux_signedBag (b u)))
    (hl : SP E (fun u ↦ .binaryDecomposition_aux_binaryEdge (l u))) (hp : ∀ u, (T u).binaryShape (n u))
    (h₁ : ∀ u, b u ∈ (T u).bags) (h₂ : ∀ u, l u ∈ (T u).links) :
    SP E (fun u ↦ .bagSlot (binaryDecomposition_aux_view.slot (b u) (l u))) := by
  have ha := ((hb.fst.eq hl.snd.fst).disj
    (hb.fst.eq hl.snd.snd.fst)).iff fun u ↦
      (binaryDecomposition_aux_end_iff (hp u).2.1 (h₁ u) (h₂ u)).symm
  refine ha.branchOn ?_ ?_
  · intro D r
    have ht := hl.snd.snd.snd.len.pull r
    refine (ht.eq (one D)).branchOn ?_ ?_
    · intro H t
      have hv := (hb.pull (t.trans r)).binaryDecomposition_aux_virtualLeg (hl.pull (t.trans r))
        (fun i ↦ i.1.2) (d := 1) (fun i ↦ i.2) (i := fun _ ↦ 0) (zero H)
      refine ((one H).both hv).congr fun i ↦ ?_
      rw [binaryDecomposition_aux_view.binaryDecomposition_aux_single i.1.2 i.2]; rfl
    intro H t
    refine ((ht.pull t).eq (const H 3)).branchOn ?_ ?_
    · intro F k
      let m := k.trans (t.trans r)
      have hv := (const F 3).vec (x := fun i a ↦ .idx (leg i.1.1.2 i.2 a)) (by
        intro _ z hi
        exact (hb.pull (z.trans m)).binaryDecomposition_aux_virtualLeg (hl.pull (z.trans m))
          (fun i ↦ i.1.1.1.2) (fun i ↦ i.1.2) (i := fun i ↦ i.2) hi)
      refine ((const F 3).both hv).congr fun i ↦ ?_
      rw [binaryDecomposition_aux_view.binaryDecomposition_aux_triple i.1.1.2 i.2]; rfl
    intro F _
    refine ((zero F).both (no F)).congr fun i ↦ ?_
    have he := (((hp i.1.1.1).2.2 _ (h₂ i.1.1.1)).resolve_right
      (not_or.mpr ⟨i.1.2,i.2⟩))
    rw [binaryDecomposition_aux_view.binaryDecomposition_aux_empty he]; rfl
  intro D _
  exact ((zero D).both (no D)).congr fun i ↦ by rw [binaryDecomposition_aux_view.binaryDecomposition_aux_off i.2]; rfl

end GroupOptimization.GroupSFM.Machine.Run

namespace GroupOptimization.GroupSFM.Machine.Run
open binaryDecomposition_aux_data binaryDecomposition_aux_view Assembly

variable {Ω : Type*} {E : Env Ω} {n : Ω → ℕ}

theorem binaryDecomposition_aux_treeDisplay {T : Ω → SumTree} (hn : SP E (fun u ↦ .idx (n u)))
    (ht : SP E (fun u ↦ .binaryDecomposition_aux_signedTree (T u))) (h : ∀ u, (T u).binaryShape (n u)) :
    SP E (fun u ↦ (view (h u)).encode) := by
  refine (ht.binaryDecomposition_aux_branchEnds (fun u ↦ (h u).1)).both (ht.fst.len.vec fun D r hi ↦ ?_)
  have hb := (ht.fst.pull r).listGet (i := fun i ↦ i.2) hi
  refine hb.snd.snd.both (((hn.pull r).binaryDecomposition_aux_physicalNames hb).both
    (((hn.pull r).binaryDecomposition_aux_physicalPositions hb).both ((ht.snd.pull r).len.vec fun F t hj ↦ ?_)))
  exact (hb.pull t).binaryDecomposition_aux_virtualSlot (((ht.snd.pull r).pull t).listGet (i := fun i ↦ i.2) hj)
    (fun i ↦ h i.1.1) (fun i ↦ List.get_mem ..) (fun i ↦ List.get_mem ..)

theorem binaryDecomposition_aux_binaryDisplay {T : Ω → findingSeparation_aux_search.State}
    (ht : SP E (fun u ↦ .binaryDecomposition_aux_binaryTree (T u))) :
    SP E (fun u ↦ .binaryDecomposition_aux_signedTree (T u).tree) := by
  have hx := ht.fst.listMap (f := fun _ ↦ findingSeparation_aux_search.BagData.display)
    (d := fun _ ↦ Value.binaryDecomposition_aux_signedBag) fun D _ hb ↦
      hb.fst.both (hb.snd.fst.both ((const D 2).both hb.snd.snd))
  exact hx.both ht.snd

end GroupOptimization.GroupSFM.Machine.Run

namespace GroupOptimization.GroupConstrainedIP
open Polyhedra Matrix IP GroupSFM GroupSFM.Machine StarRefinement Assembly
open scoped Classical

/-!
### Interpreting local solutions

Convert between traces indexed by links and values indexed by labels.
The two occurrences of each virtual label receive the same value.
-/

namespace binaryDecomposition_aux_result

open binaryDecomposition_aux_data binaryDecomposition_aux_view
open findingSeparation_aux_search
open scoped Classical

variable {n p k : ℕ} {A : Mat ℤ p n} {T : SumTree} {U : findingSeparation_aux_search.State}
    {b : Bag} {l : Link}

theorem binaryDecomposition_aux_complete (h : Earlier (columnMatroid A) k) : CompleteBelow A k :=
  fun i hi X hx ↦ h i hi X ((findingSeparation_aux_bridge.findingSeparation_aux_split_iff ..).mpr hx)

def traceKeys (y : ℕ → Binary) (l : Link) : Fin 3 → Binary :=
  if h : l.keys.length = 1 then ![y (key h 0),0,0]
  else if h : l.keys.length = 3 then fun i ↦ y (key h i)
  else 0

theorem binaryDecomposition_aux_marker_keys (y : ℕ → Binary) (hi : EndAt b l) :
    marker (y ∘ b.label) (slot b l) = traceKeys y l := by
  by_cases h : l.keys.length = 1
  · simp [binaryDecomposition_aux_single hi h,marker,traceKeys,h]
  by_cases h' : l.keys.length = 3
  · rw [binaryDecomposition_aux_triple hi h',marker]
    ext i
    simp [traceKeys,h']
  simp [binaryDecomposition_aux_view.slot,hi,h,h',marker,traceKeys]

theorem binaryDecomposition_aux_assign (h : T.binaryShape n) (z : Vec Binary n) (t : Fin T.links.length → Fin 3 → Binary) :
    ∃ y : ℕ → Binary, (∀ i : Fin n, y i.val = z i) ∧
      ∀ j d (hd : (T.links.get j).keys.length = d) (i : Fin d) (hi : i.val < 3),
        y (key hd i) = t j ⟨i,hi⟩ := by
  let L := Σ j : Fin T.links.length, Fin (T.links.get j).keys.length
  let f (i : L) := (T.links.get i.1).keys.get i.2
  have hf : Function.Injective f := by
    rintro ⟨j,i⟩ ⟨j',i'⟩ he
    change (T.links.get j).keys.get i = (T.links.get j').keys.get i' at he
    have hj : j = j' := Orient.binaryDecomposition_aux_links_inj h.1 (congrArg GroupOptimization.StarRefinement.Link.id
      (key_owner h.2.1.2.2.1 (T.links.get_mem j) (T.links.get_mem j')
        (List.get_mem _ i) (he.symm ▸ List.get_mem _ i')))
    subst j'
    have := ((List.nodup_flatMap.mp h.2.1.2.2.1).1 _ (T.links.get_mem j)).injective_get he
    cases this
    rfl
  let v (i : L) := if hi : i.2.val < 3 then t i.1 ⟨_,hi⟩ else 0
  let w := Function.extend Fin.val z 0
  refine ⟨Function.extend f v w,fun i ↦ ?_,fun j d hd i hi ↦ ?_⟩
  · apply Eq.trans (Function.extend_apply' _ _ _ ?_) (Fin.val_injective.extend_apply z 0 _)
    rintro ⟨⟨j,a⟩,he⟩
    exact i.isLt.not_ge ((h.2.1.2.2.2.1 _ (T.links.get_mem j) _ (List.get_mem _ a)).trans_eq he)
  exact (hf.extend_apply v w ⟨j,i.cast hd.symm⟩).trans (dite_eq_left hi)

theorem binaryDecomposition_aux_projection (h : U.tree.binaryShape n) (z : Vec Binary n) :
    BinaryProjection (view h) z ↔ U.glued z := by
  let T := U.tree
  have glue (y : ℕ → Binary) : (∀ b ∈ U.nodes, b.kernel y) ↔
      ∀ u, Kernel (T.bags.get u).rep (y ∘ (T.bags.get u).label) := by
    constructor
    · intro hw u
      have hb := T.bags.get_mem u
      change Kernel (T.bags.get u).rep _
      obtain ⟨b,hb,he⟩ := List.mem_map.mp hb
      rw [← he]
      exact hw b hb
    intro hw b hb
    have hm : b.display ∈ T.bags := List.mem_map_of_mem hb
    obtain ⟨u,he⟩ := List.mem_iff_get.mp hm
    have hu := hw u
    change Kernel (T.bags.get u).rep (y ∘ (T.bags.get u).label) at hu
    rw [he] at hu
    exact hu
  constructor
  · rintro ⟨t,ht⟩
    obtain ⟨y,hy,hj⟩ := binaryDecomposition_aux_assign h z t
    refine ⟨y,hy,(glue y).mpr fun u ↦ ?_⟩
    obtain ⟨w,hw,ha,hk⟩ := ht u
    suffices he : y ∘ (T.bags.get u).label = w by exact (congrArg (Kernel (T.bags.get u).rep) he).mpr hw
    funext i
    let b := T.bags.get u
    change y (b.label i) = w i
    by_cases hi : b.label i < n
    · let a : Fin n := ⟨_,hi⟩
      exact (hy a).trans (ha a i ((binaryDecomposition_aux_lookup_eq (h.2.1.1 _ (T.bags.get_mem u)).1).mpr rfl)).symm
    obtain ⟨l,hl,hb,hk'⟩ := (h.2.1.2.2.2.2 b (T.bags.get_mem u) _ (le_of_not_gt hi)).mp ⟨i,rfl⟩
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hl
    have he := (binaryDecomposition_aux_end_iff h.2.1 (T.bags.get_mem u) (T.links.get_mem j)).mpr hb
    have hx := hk j ((binaryDecomposition_aux_incidence h u j).mpr he)
    change marker w (slot b (T.links.get j)) = _ at hx
    obtain ⟨a,rfl⟩ := (binaryDecomposition_aux_all_legs he rfl (h.2.1.1 _ (T.bags.get_mem u)).1).symm.subset
      (show i ∈ b.label ⁻¹' (T.links.get j).labels from hk')
    rw [binaryDecomposition_aux_label_leg]
    rcases h.2.2 _ (T.links.get_mem j) with hd|hd|hd
    · exact (Nat.not_lt_zero _ (a.isLt.trans_eq hd)).elim
    · rw [binaryDecomposition_aux_single he hd] at hx
      have ha' : a.val = 0 := by have := a.isLt; omega
      have he' : leg he rfl a = leg he hd 0 := by
        apply (h.2.1.1 _ (T.bags.get_mem u)).1
        rw [binaryDecomposition_aux_label_leg,binaryDecomposition_aux_label_leg,key,key]
        exact congrArg _ (Fin.ext ha')
      rw [he']
      exact (hj j _ rfl a (by omega)).trans (by
        convert (congrFun hx 0).symm using 2
        exact Fin.ext ha'
        rfl)
    rw [binaryDecomposition_aux_triple he hd] at hx
    have he' : leg he rfl a = leg he hd (a.cast hd) := by
      apply (h.2.1.1 _ (T.bags.get_mem u)).1
      rw [binaryDecomposition_aux_label_leg,binaryDecomposition_aux_label_leg]
      rfl
    rw [he']
    exact (hj j _ rfl a (a.isLt.trans_eq hd)).trans (congrFun hx (a.cast hd)).symm
  rintro ⟨y,hy,hw⟩
  refine ⟨fun j ↦ traceKeys y (T.links.get j), fun u ↦
    ⟨_,(glue y).mp hw u,fun a i hi ↦ ?_,fun j h' ↦
      binaryDecomposition_aux_marker_keys y ((binaryDecomposition_aux_incidence h u j).mp h')⟩⟩
  exact (congrArg y ((binaryDecomposition_aux_lookup_eq (h.2.1.1 _ (T.bags.get_mem u)).1).mp hi)).trans (hy a)

theorem binaryDecomposition_aux_extend (h : U.tree.binaryShape n) (hr : ∀ b ∈ U.nodes, b.Ready U.links 3)
    (hb : b ∈ U.tree.bags) (hl : l ∈ U.links) (v : Vec Binary b.edges) :
    ∃ y, Kernel b.rep y ∧ marker y (slot b l) = marker v (slot b l) := by
  by_cases he : EndAt b l
  · have hi := (h.2.1.1 _ hb).1
    have hu := binaryDecomposition_aux_uses h hb hl he
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hb
    obtain ⟨y,hy,hw⟩ := (hr c hc).2.2 l hl he.1 |>.2 (Function.extend c.label v 0)
    refine ⟨y,hy,?_⟩
    have hx (i) (hi' : i ∈ (slot c.display l).uses) : y i = v i :=
      (hw i (show i ∈ c.display.label ⁻¹' l.labels from by rw [← hu]; exact hi')).trans (hi.extend_apply v 0 _)
    generalize slot c.display l = s at hx ⊢
    cases s with
    | empty => rfl
    | single i => exact congrArg (fun a ↦ ![a, (0 : Binary), 0]) (hx i (Set.mem_singleton i))
    | triple f => exact funext fun i ↦ hx _ (Set.mem_range_self i)
  rw [binaryDecomposition_aux_off he]
  obtain ⟨c,_,rfl⟩ := List.mem_map.mp hb
  exact ⟨0,Matrix.mulVec_zero _,rfl⟩

theorem binaryDecomposition_aux_shapes (h : U.tree.binaryShape n) (hr : ∀ b ∈ U.nodes, b.Ready U.links 3)
    (hb : b ∈ U.tree.bags) :
    ∃ (r : ℕ) (M : Mat ℤ r b.edges), b.rep = .matrix r M ∧
      TotallyUnimodular M ∧ CompleteBelow M 3 ∧
      ∀ (j : Fin U.links.length) f, slot b (U.links.get j) = .triple f →
        Triangle M (Finset.univ.image f) := by
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hb
  have hw := hr c hc
  refine ⟨_,c.A,rfl,hw.1,binaryDecomposition_aux_complete hw.2.1,fun j f hf ↦ ?_⟩
  have hl := U.links.get_mem j
  have he : EndAt c.display (U.links.get j) := by
    by_contra hn
    rw [binaryDecomposition_aux_off hn] at hf
    contradiction
  have hd : (U.links.get j).keys.length = 3 := by
    rcases h.2.2 _ hl with ha|ha|ha
    · rw [binaryDecomposition_aux_empty ha] at hf; contradiction
    · rw [binaryDecomposition_aux_single he ha] at hf; contradiction
    exact ha
  rw [binaryDecomposition_aux_triple he hd] at hf
  cases hf
  apply (findingSeparation_aux_bridge.findingSeparation_aux_triangle_iff ..).mpr
  rw [Finset.coe_image,Finset.coe_univ,Set.image_univ,binaryDecomposition_aux_all_legs he hd (h.2.1.1 _ hb).1]
  exact ⟨(label_preimage_size h.2.1 hb hl he.1).trans hd,(hw.2.2 _ hl he.1).1 hd⟩

theorem binaryDecomposition_aux_total (U : findingSeparation_aux_search.State) (h : U.tree.binaryShape n) :
    (∑ u, (view h).cols u) = U.total := by
  change (∑ u, (U.tree.bags.get u).edges) = _
  simp only [← List.sum_ofFn,List.get_eq_getElem,List.ofFn_getElem_eq_map]
  simp [findingSeparation_aux_search.State.tree,findingSeparation_aux_search.State.total,
    List.map_map,Function.comp_def,BagData.display]

end binaryDecomposition_aux_result

/-!
### Recovering the history

Start with singleton bags in the final tree and undo the splits in
reverse order. A merged piece inherits its children's addresses.
For each surviving link its endpoints determine the two sides of the
cut, and every current piece stays wholly on one side.
-/

namespace binaryDecomposition_aux_history

open binaryDecomposition_aux_data binaryDecomposition_aux_view
open findingSeparation_aux_search binaryDecomposition_aux_result
open scoped Classical

variable {p n b k s : ℕ} {A : Mat ℤ p n} {S : SignedTree n b k} {U : findingSeparation_aux_search.State}

/-- Areas and column addresses in the final tree, at a possibly earlier stage. -/
structure MapTo (S : SignedTree n b k) where
  area : ℕ → Finset (Fin b)
  atKey : ℕ → ℕ → (Σ u, Fin (S.cols u))

namespace MapTo

variable (R : MapTo S)

def inside (c : BagData) := ∀ i, (R.atKey c.id (c.label i)).1 ∈ R.area c.id

def piece (c : BagData) : BinaryPiece S where
  nodes := if R.inside c then R.area c.id else Finset.univ
  rows := c.p
  cols := c.n
  mat := c.A
  addr i := R.atKey c.id (c.label i)
  inside i := by split; exact ‹R.inside c› i; exact Finset.mem_univ _

def front (U : findingSeparation_aux_search.State) : Multiset (BinaryPiece S) :=
  ↑(U.nodes.map R.piece)

def place (a : ℕ) (j : Fin k) (u : Fin b) (xs : List ℕ) :=
  u ∈ R.area a ∧ xs.map (R.atKey a) =
    (BinaryPiece.positions (S.slot u j)).map (fun i ↦ ⟨u,i⟩)

def uniform (a : ℕ) (j : Fin k) :=
  ∀ x ∈ R.area a, ∀ y ∈ R.area a, x ∈ S.tree.branch j ↔ y ∈ S.tree.branch j

structure Valid (ids : Fin k → ℕ) (U : findingSeparation_aux_search.State) : Prop where
  within : ∀ c ∈ U.nodes, R.inside c
  physical : ∀ c ∈ U.nodes, ∀ a : Fin n, a.val ∈ Set.range c.label →
    S.name (R.atKey c.id a.val).1 (R.atKey c.id a.val).2 = some a
  cover : ∀ u, ∃ c ∈ U.nodes, u ∈ R.area c.id
  links : ∀ l ∈ U.links, ∃ j, ids j = l.id ∧ (∀ c ∈ U.nodes, R.uniform c.id j) ∧
    ((R.place l.left j (S.tree.parent j) l.keys ∧ R.place l.right j (S.tree.child j) l.keys) ∨
     (R.place l.right j (S.tree.parent j) l.keys ∧ R.place l.left j (S.tree.child j) l.keys))

variable {R} {ids : Fin k → ℕ}

theorem binaryDecomposition_aux_nodes (h : R.Valid ids U) {c} (hc : c ∈ U.nodes) :
    (R.piece c).nodes = R.area c.id := ite_eq_left (h.within c hc)

theorem binaryDecomposition_aux_done (h : U.Good A s) : ∀ P ∈ R.front U, CompleteBelow P.mat s := by
  intro P hp
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp (Multiset.mem_coe.mp hp)
  exact binaryDecomposition_aux_complete (h.bags c hc).2.1

theorem binaryDecomposition_aux_terminal (h : U.tree.binaryShape n) (hn : 1 ≤ n) :
    ∃ (ids : Fin U.links.length → ℕ) (R : MapTo (view h)),
      R.Valid ids U ∧ ∀ P ∈ R.front U, P.Final := by
  let T := U.tree
  let D := Σ u : Fin T.bags.length, Fin (T.bags.get u).edges
  obtain ⟨u,hu,_⟩ := binaryDecomposition_aux_unique_owner h ⟨0,hn⟩
  obtain ⟨i,_⟩ := Option.isSome_iff_exists.mp hu
  let d : D := ⟨u,i⟩
  let g (x : D) := ((T.bags.get x.1).id,(T.bags.get x.1).label x.2)
  have hg : Function.Injective g := by
    rintro ⟨v,i⟩ ⟨w,j⟩ he
    have hv : v = w := Orient.binaryDecomposition_aux_bags_inj h.1 (congrArg Prod.fst he)
    subst w
    have hi : i = j := (h.2.1.1 _ (T.bags.get_mem v)).1 (congrArg Prod.snd he)
    cases hi
    rfl
  let R : MapTo (view h) :=
    ⟨fun a ↦ Finset.univ.filter fun v ↦ (T.bags.get v).id = a,
     fun a t ↦ Function.extend g id (fun _ ↦ d) (a,t)⟩
  have at_bag (v : Fin T.bags.length) (i : Fin (T.bags.get v).edges) :
      R.atKey (T.bags.get v).id ((T.bags.get v).label i) = ⟨v,i⟩ :=
    hg.extend_apply id (fun _ ↦ d) ⟨v,i⟩
  have area_bag (v : Fin T.bags.length) : R.area (T.bags.get v).id = {v} := by
    ext w
    exact (Finset.mem_filter.trans (and_iff_right (Finset.mem_univ w))).trans
      ((Orient.binaryDecomposition_aux_bags_inj h.1).eq_iff.trans Finset.mem_singleton.symm)
  have locate (c : BagData) (hc : c ∈ U.nodes) : ∃ v, T.bags.get v = c.display :=
    List.mem_iff_get.mp (List.mem_map_of_mem hc)
  have hin (c : BagData) (hc : c ∈ U.nodes) : R.inside c := by
    obtain ⟨v,hv⟩ := locate c hc
    change ∀ i, (R.atKey c.display.id (c.display.label i)).1 ∈ R.area c.display.id
    rw [← hv]
    intro j
    rw [at_bag,area_bag]
    exact Finset.mem_singleton_self _
  refine ⟨fun j ↦ (T.links.get j).id,R,⟨hin,?_,?_,?_⟩,?_⟩
  · intro c hc a ha
    obtain ⟨v,hv⟩ := locate c hc
    change a.val ∈ Set.range c.display.label at ha
    change (view h).name (R.atKey c.display.id a.val).1 (R.atKey c.display.id a.val).2 = some a
    rw [← hv] at ha ⊢
    obtain ⟨i,hi⟩ := ha
    rw [← hi,at_bag]
    exact (binaryDecomposition_aux_lookup_eq Fin.val_injective).mpr hi.symm
  · intro v
    obtain ⟨c,hc,hv⟩ := List.mem_map.mp (T.bags.get_mem v)
    refine ⟨c,hc,?_⟩
    change v ∈ R.area c.display.id
    rw [hv,area_bag]
    simp
  · intro l hl
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp (show l ∈ T.links from hl)
    refine ⟨j,rfl,?_,?_⟩
    · intro c hc
      obtain ⟨v,hv⟩ := locate c hc
      change R.uniform c.display.id j
      rw [← hv]
      simp only [uniform,area_bag,Finset.mem_singleton,forall_eq]
    have pl (v) (hi : (view h).incident v j) :
        R.place (T.bags.get v).id j v (T.links.get j).keys := by
      refine ⟨by rw [area_bag]; simp,?_⟩
      rw [← binaryDecomposition_aux_positions_keys h (T.links.get_mem j)
        ((binaryDecomposition_aux_incidence h v j).mp hi),List.map_map]
      exact List.map_congr_left fun i _ ↦ at_bag v i
    have hp := pl _ (.inl rfl)
    have hc := pl _ (.inr rfl)
    rcases binaryDecomposition_aux_oriented h.1 j with ⟨he,hf⟩|⟨he,hf⟩
    · exact .inl ⟨he ▸ hp,hf ▸ hc⟩
    exact .inr ⟨he ▸ hp,hf ▸ hc⟩
  intro P hp
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp (Multiset.mem_coe.mp hp)
  obtain ⟨v,hv⟩ := locate c hc
  have hx : (R.piece c).nodes = {v} := by
    rw [show (R.piece c).nodes = R.area c.display.id from ite_eq_left (hin c hc),← hv,area_bag]
  let e : Fin (T.bags.get v).edges ≃ Fin c.display.edges := finCongr (congrArg GroupOptimization.StarRefinement.Bag.edges hv)
  refine ⟨v,e,hx,fun i ↦ ?_,?_⟩
  · have aux (a : Bag) (h : a = c.display) (i : Fin a.edges) :
        R.atKey c.display.id (c.display.label (finCongr (congrArg GroupOptimization.StarRefinement.Bag.edges h) i)) =
        R.atKey a.id (a.label i) := by subst a; rfl
    exact (aux _ hv i).trans (at_bag v i)
  have aux (a : Bag) (h : a = c.display) :
      a.rep = .matrix c.p (c.A.submatrix id (finCongr (congrArg GroupOptimization.StarRefinement.Bag.edges h))) := by
    subst a
    rfl
  exact aux _ hv

variable (F : Fork n s) (R : MapTo S)

def merge : MapTo S where
  area i := if i = F.b.id then R.area F.left.id ∪ R.area F.right.id else R.area i
  atKey i a := if i = F.b.id then
    if a ∈ F.b.label '' (F.X : Set _) then R.atKey F.left.id a else R.atKey F.right.id a
    else R.atKey i a

theorem binaryDecomposition_aux_merged (i : Fin F.b.n) (hb : Function.Injective F.b.label) :
    (R.merge F).atKey F.b.id (F.b.label i) =
    if i ∈ F.X then R.atKey F.left.id (F.b.label i) else R.atKey F.right.id (F.b.label i) := by
  simp [merge,hb.eq_iff]

theorem binaryDecomposition_aux_kept {c : BagData} (hne : c.id ≠ F.b.id) :
    (R.merge F).piece c = R.piece c := by
  simp only [piece,inside,merge,ite_eq_right hne]
  congr 1
  split
  · exact (ite_eq_left ‹_›).symm
  exact (ite_eq_right ‹_›).symm

variable {F R} (h : F.before.Good A s) (v : R.Valid ids F.after)

include h in
theorem binaryDecomposition_aux_kept_ne {c} (hc : c ∈ F.bs) : c.id ≠ F.b.id :=
  ((F.binaryDecomposition_aux_routing h).kept
    (List.mem_map_of_mem (f := fun u : BagData ↦ u.header.bag) hc)).1

include h in
theorem binaryDecomposition_aux_left_mem {i} (hi : i ∈ F.X) : F.b.label i ∈ Set.range F.left.label := by
  change F.b.label i ∈ F.left.header.bag.labels
  rw [(F.binaryDecomposition_aux_routing h).labL]
  exact .inl ⟨i,hi,rfl⟩

include h in
theorem binaryDecomposition_aux_right_mem {i} (hi : i ∉ F.X) : F.b.label i ∈ Set.range F.right.label := by
  change F.b.label i ∈ F.right.header.bag.labels
  rw [(F.binaryDecomposition_aux_routing h).labR]
  exact .inl ⟨i,Finset.mem_compl.mpr hi,rfl⟩

include h in
theorem binaryDecomposition_aux_inj : Function.Injective F.b.label :=
  (h.names.1 F.b.header.bag (List.mem_map_of_mem List.mem_cons_self)).1

include h in
theorem binaryDecomposition_aux_old_place {l : Link} (hl : l ∈ F.ls) {a : ℕ} (ha : l.incident a) {j u}
    (hp : R.place (send F.b.header F.X F.right.id l a) j u l.keys) :
    (R.merge F).place a j u l.keys := by
  by_cases he : a = F.b.id
  · subst a
    change R.place (if F.b.id = F.b.id ∧ ¬ goes F.b.header F.X l then F.right.id else F.b.id)
      j u l.keys at hp
    simp only [true_and] at hp
    have hm (x) (hx : x ∈ l.keys) : ∃ i, F.b.label i = x :=
      (h.names.2.2.2.2 F.b.header.bag (List.mem_map_of_mem List.mem_cons_self) x
        (h.names.2.2.2.1 _ hl _ hx)).mpr ⟨l,hl,ha,hx⟩
    by_cases hg : goes F.b.header F.X l
    · rw [ite_eq_right (not_not.mpr hg)] at hp
      refine ⟨by simp only [merge,ite_true]; exact Finset.mem_union_left _ hp.1,?_⟩
      refine Eq.trans (List.map_congr_left ?_) hp.2
      intro x hx
      obtain ⟨i,rfl⟩ := hm x hx
      rw [binaryDecomposition_aux_merged _ _ _ (binaryDecomposition_aux_inj h),ite_eq_left (show i ∈ F.X from hg hx)]
      rfl
    rw [ite_eq_left hg] at hp
    refine ⟨by simp only [merge,ite_true]; exact Finset.mem_union_right _ hp.1,?_⟩
    refine Eq.trans (List.map_congr_left ?_) hp.2
    intro x hx
    obtain ⟨i,rfl⟩ := hm x hx
    have hi : i ∉ F.X := Finset.mem_compl.mp ((F.binaryDecomposition_aux_routing h).fit _ hl ha hg hx)
    rw [binaryDecomposition_aux_merged _ _ _ (binaryDecomposition_aux_inj h),ite_eq_right hi]
  have ha' : a ≠ F.b.header.id := he
  simp only [send,ha',false_and,ite_false] at hp
  simpa only [place,merge,he,ite_false] using hp

theorem binaryDecomposition_aux_uniform_union {a d j x y} (ha : R.uniform a j) (hd : R.uniform d j)
    (hx : x ∈ R.area a) (hy : y ∈ R.area d) (he : x ∈ S.tree.branch j ↔ y ∈ S.tree.branch j) :
    ∀ u ∈ R.area a ∪ R.area d, ∀ w ∈ R.area a ∪ R.area d,
      u ∈ S.tree.branch j ↔ w ∈ S.tree.branch j := by
  have hx' (u) (hu : u ∈ R.area a ∪ R.area d) : u ∈ S.tree.branch j ↔ x ∈ S.tree.branch j :=
    (Finset.mem_union.mp hu).elim (fun hm ↦ ha u hm _ hx) (fun hm ↦ (hd u hm _ hy).trans he.symm)
  exact fun u hu w hw ↦ (hx' u hu).trans (hx' w hw).symm

theorem binaryDecomposition_aux_on_left : F.left ∈ F.after.nodes := List.mem_cons_self
theorem binaryDecomposition_aux_on_right : F.right ∈ F.after.nodes := List.mem_cons_of_mem _ List.mem_cons_self
theorem binaryDecomposition_aux_on_rest {c} (hc : c ∈ F.bs) : c ∈ F.after.nodes :=
  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hc)

include h v in
theorem binaryDecomposition_aux_unmerge : (R.merge F).Valid ids F.before := by
  refine ⟨?_,?_,?_,?_⟩
  · intro c hc
    rcases List.mem_cons.mp hc with rfl|hc
    · intro i
      rw [binaryDecomposition_aux_merged _ _ _ (binaryDecomposition_aux_inj h)]
      change _ ∈ if F.b.id = F.b.id then _ else _
      rw [ite_eq_left rfl]
      by_cases hi : i ∈ F.X
      · rw [ite_eq_left hi]
        obtain ⟨a,ha⟩ := binaryDecomposition_aux_left_mem h hi
        rw [← ha]
        exact Finset.mem_union_left _ (v.within _ binaryDecomposition_aux_on_left a)
      rw [ite_eq_right hi]
      obtain ⟨a,ha⟩ := binaryDecomposition_aux_right_mem h hi
      rw [← ha]
      exact Finset.mem_union_right _ (v.within _ binaryDecomposition_aux_on_right a)
    simpa only [inside,merge,ite_eq_right (binaryDecomposition_aux_kept_ne h hc)] using
      v.within c (binaryDecomposition_aux_on_rest hc)
  · intro c hc a ha
    rcases List.mem_cons.mp hc with rfl|hc
    · obtain ⟨i,hi⟩ := ha
      have he := binaryDecomposition_aux_merged F R i (binaryDecomposition_aux_inj h)
      by_cases hm : i ∈ F.X
      · rw [ite_eq_left hm,hi] at he
        rw [he]
        exact v.physical _ binaryDecomposition_aux_on_left a (hi ▸ binaryDecomposition_aux_left_mem h hm)
      rw [ite_eq_right hm,hi] at he
      rw [he]
      exact v.physical _ binaryDecomposition_aux_on_right a (hi ▸ binaryDecomposition_aux_right_mem h hm)
    have he : (R.merge F).atKey c.id a.val = R.atKey c.id a.val :=
      ite_eq_right (binaryDecomposition_aux_kept_ne h hc)
    rw [he]
    exact v.physical c (binaryDecomposition_aux_on_rest hc) a ha
  · intro u
    obtain ⟨c,hc,hu⟩ := v.cover u
    rcases List.mem_cons.mp hc with rfl|hc
    · exact ⟨_,List.mem_cons_self,by simp only [merge,ite_true]; exact Finset.mem_union_left _ hu⟩
    rcases List.mem_cons.mp hc with rfl|hc
    · exact ⟨_,List.mem_cons_self,by simp only [merge,ite_true]; exact Finset.mem_union_right _ hu⟩
    exact ⟨c,List.mem_cons_of_mem _ hc,by simpa only [merge,ite_eq_right (binaryDecomposition_aux_kept_ne h hc)] using hu⟩
  intro l hl
  obtain ⟨j,hj,hu,hp⟩ := v.links (route F.b.header F.X F.right.id l)
    (List.mem_cons_of_mem _ (List.mem_map_of_mem hl))
  refine ⟨j,hj,?_,?_⟩
  · intro c hc
    rcases List.mem_cons.mp hc with rfl|hc
    · obtain ⟨i,hi,_,ht⟩ := v.links F.edge List.mem_cons_self
      have hne : j ≠ i := by
        intro he
        have eq : l.id = nextLabel (F.ls.map GroupOptimization.StarRefinement.Link.id) := hj.symm.trans ((congrArg ids he).trans hi)
        exact (GroupOptimization.LaminarTrees.nextLabel_gt (ls := F.ls.map GroupOptimization.StarRefinement.Link.id) (List.mem_map_of_mem hl)).ne eq
      simp only [uniform,merge,ite_true]
      rcases ht with ⟨hx,hy⟩|⟨hx,hy⟩
      · exact binaryDecomposition_aux_uniform_union (hu _ binaryDecomposition_aux_on_left)
          (hu _ binaryDecomposition_aux_on_right) hx.1 hy.1 (S.tree.cut j i hne)
      exact binaryDecomposition_aux_uniform_union (hu _ binaryDecomposition_aux_on_left)
        (hu _ binaryDecomposition_aux_on_right) hy.1 hx.1 (S.tree.cut j i hne).symm
    simpa only [uniform,merge,ite_eq_right (binaryDecomposition_aux_kept_ne h hc)] using hu c (binaryDecomposition_aux_on_rest hc)
  rcases hp with ⟨hx,hy⟩|⟨hx,hy⟩
  · exact .inl ⟨binaryDecomposition_aux_old_place h hl (.inl rfl) hx,binaryDecomposition_aux_old_place h hl (.inr rfl) hy⟩
  exact .inr ⟨binaryDecomposition_aux_old_place h hl (.inr rfl) hx,binaryDecomposition_aux_old_place h hl (.inl rfl) hy⟩

include h in
theorem binaryDecomposition_aux_side (Y : Finset (Fin F.b.n)) (a : ℕ) {j : Fin k} {u : Fin b}
    (D : ListOf F.b.A Y s) (hd : findingSeparation_aux_search.Piece F.b.A Y s D)
    (ha : ∀ i ∈ Y, (R.merge F).atKey F.b.id (F.b.label i) = R.atKey a (F.b.label i))
    (hp : R.place a j u F.edge.keys) :
    ((R.merge F).piece F.b).Side (R.piece (F.b.branch Y F.keys a D)) Y j u (images F.b.A Y D).col := by
  refine ⟨Equiv.refl _,representingSeparation_aux_bridge.representingSeparation_aux_represents
      (Fork.binaryDecomposition_aux_source h).1 hd,
    fun i ↦ ?_,?_⟩
  · change R.atKey a (Fin.append (F.b.label ∘ Y.orderEmbOfFin rfl) F.keys (Fin.castAdd _ i)) = _
    exact (congrArg (R.atKey a) (Fin.append_left (F.b.label ∘ Y.orderEmbOfFin rfl) F.keys i)).trans
      (ha _ (Y.orderEmbOfFin_mem rfl i)).symm
  refine Eq.trans ?_ hp.2
  change List.ofFn (fun i ↦ R.atKey a (Fin.append (F.b.label ∘ Y.orderEmbOfFin rfl) F.keys
    (Fin.natAdd Y.card i))) = (List.ofFn F.keys).map (R.atKey a)
  simp only [List.map_ofFn,Fin.append_right,Function.comp_def]

theorem binaryDecomposition_aux_parts {a d j} (ha : R.uniform a j) (hd : R.uniform d j)
    (hp : S.tree.parent j ∈ R.area a) (hc : S.tree.child j ∈ R.area d) :
    R.area a = (R.area a ∪ R.area d) \ S.tree.branch j ∧
    R.area d = (R.area a ∪ R.area d) ∩ S.tree.branch j := by
  have hx (i) (hi : i ∈ R.area a) := mt (ha i hi _ hp).mp (S.tree.outside j)
  have hy (i) (hi : i ∈ R.area d) := (hd i hi _ hc).mpr (S.tree.inside j)
  constructor <;> ext i <;> simp only [Finset.mem_sdiff,Finset.mem_union,Finset.mem_inter] <;>
    specialize hx i <;> specialize hy i <;> tauto

include h v in
theorem binaryDecomposition_aux_splitStep :
    BinaryPiece.Step s ((R.merge F).front F.before) (R.front F.after) := by
  have hm := binaryDecomposition_aux_unmerge h v
  obtain ⟨j,_,hu,hj⟩ := v.links F.edge List.mem_cons_self
  have he : ((R.merge F).piece F.b).nodes = R.area F.left.id ∪ R.area F.right.id := by
    rw [binaryDecomposition_aux_nodes hm List.mem_cons_self]
    exact ite_eq_left rfl
  have hl := binaryDecomposition_aux_nodes v (binaryDecomposition_aux_on_left (F := F))
  have hr := binaryDecomposition_aux_nodes v (binaryDecomposition_aux_on_right (F := F))
  have rest : F.bs.map (R.merge F).piece = F.bs.map R.piece :=
    List.map_congr_left fun _ hc ↦ binaryDecomposition_aux_kept _ _ (binaryDecomposition_aux_kept_ne h hc)
  have before' : (R.merge F).front F.before =
      (R.merge F).piece F.b ::ₘ (↑(F.bs.map R.piece) : Multiset _) := by
    rw [← rest]; rfl
  have left' (u) (hp : R.place F.left.id j u F.edge.keys) :=
    binaryDecomposition_aux_side h F.X F.left.id F.S F.spec.left (R := R) (fun i hi ↦ by
      rw [binaryDecomposition_aux_merged _ _ _ (binaryDecomposition_aux_inj h),ite_eq_left hi]) hp
  have right' (u) (hp : R.place F.right.id j u F.edge.keys) :
      ((R.merge F).piece F.b).Side (R.piece F.right) F.Xᶜ j u (images F.b.A F.X F.S).col := by
    rw [F.spec.equal]
    exact binaryDecomposition_aux_side h F.Xᶜ F.right.id F.T F.spec.right (R := R) (fun i hi ↦ by
      rw [binaryDecomposition_aux_merged _ _ _ (binaryDecomposition_aux_inj h),ite_eq_right (Finset.mem_compl.mp hi)]) hp
  have hc := binaryDecomposition_aux_complete (Fork.binaryDecomposition_aux_source h).2.1
  rcases hj with ⟨hp,hq⟩|⟨hp,hq⟩
  · have ⟨hx,hy⟩ := binaryDecomposition_aux_parts (hu _ binaryDecomposition_aux_on_left)
      (hu _ binaryDecomposition_aux_on_right) hp.1 hq.1
    refine ⟨↑(F.bs.map R.piece),(R.merge F).piece F.b,R.piece F.left,R.piece F.right,j,F.X,_,(images F.b.A F.X F.S).col,
      before',rfl,hc,(findingSeparation_aux_bridge.findingSeparation_aux_split_iff F.b.A s F.X).mp F.split,
      ?_,?_,?_,?_,left' _ hp,right' _ hq⟩
    · rw [he]; exact Finset.mem_union_left _ hp.1
    · rw [he]; exact Finset.mem_union_right _ hq.1
    · rw [hl,he]; exact hx
    rw [hr,he]; exact hy
  have ⟨hx,hy⟩ := binaryDecomposition_aux_parts (hu _ binaryDecomposition_aux_on_right)
    (hu _ binaryDecomposition_aux_on_left) hp.1 hq.1
  rw [Finset.union_comm] at he
  refine ⟨↑(F.bs.map R.piece),(R.merge F).piece F.b,R.piece F.right,R.piece F.left,j,F.Xᶜ,_,(images F.b.A F.X F.S).col,
    before',Multiset.cons_swap (R.piece F.left) (R.piece F.right) ↑(F.bs.map R.piece),hc,
    (findingSeparation_aux_bridge.findingSeparation_aux_split_iff F.b.A s F.Xᶜ).mp (representingSeparation_aux_opposite F.split),
    ?_,?_,?_,?_,right' _ hp,?_⟩
  · rw [he]; exact Finset.mem_union_left _ hp.1
  · rw [he]; exact Finset.mem_union_right _ hq.1
  · rw [hr,he]; exact hx
  · rw [hl,he]; exact hy
  have aux (Y : Finset (Fin F.b.n)) (hy : Y = F.X) :
      ((R.merge F).piece F.b).Side (R.piece F.left) Y j (S.tree.child j) (images F.b.A F.X F.S).col :=
    by subst Y; exact left' _ hq
  exact aux _ (compl_compl F.X)

theorem binaryDecomposition_aux_rewind (g : U.Good A s) (hs : s ≤ 2)
    (w : R.Valid ids (g.step hs).val) :
    ∃ Q, Valid (S := S) Q ids U ∧
      Relation.ReflTransGen (BinaryPiece.Step s) (Q.front U) (R.front (g.step hs).val) := by
  unfold findingSeparation_aux_search.State.Good.step at w ⊢
  split at w
  next ha =>
    rw [dite_eq_left ha]
    let G := g.fork hs ha
    let Q := R.merge G
    have hx : G.before.nodes.Perm U.nodes := findingSeparation_aux_search.State.binaryDecomposition_aux_rearrange ha
    have hv : Q.Valid ids G.before := binaryDecomposition_aux_unmerge (g.binaryDecomposition_aux_before hs ha) w
    refine ⟨Q,⟨fun c hc ↦ hv.within _ (hx.mem_iff.mpr hc),
      fun c hc ↦ hv.physical _ (hx.mem_iff.mpr hc),?_,?_⟩,?_⟩
    · intro u
      obtain ⟨c,hc,h'⟩ := hv.cover u
      exact ⟨c,hx.mem_iff.mp hc,h'⟩
    · intro l hl
      obtain ⟨j,hj,hu,hp⟩ := hv.links _ hl
      exact ⟨j,hj,fun c hc ↦ hu _ (hx.mem_iff.mpr hc),hp⟩
    have he : Q.front G.before = Q.front U := Multiset.coe_eq_coe.mpr (hx.map _)
    rw [← he]
    exact Relation.ReflTransGen.single (binaryDecomposition_aux_splitStep (g.binaryDecomposition_aux_before hs ha) w)
  next ha =>
    rw [dite_eq_right ha]
    exact ⟨R,w,.refl⟩

theorem binaryDecomposition_aux_rewind_many (g : U.Good A s) (hs : s ≤ 2) (m : ℕ)
    (w : R.Valid ids (g.steps hs m).val) :
    ∃ Q, Valid (S := S) Q ids U ∧
      Relation.ReflTransGen (BinaryPiece.Step s) (Q.front U) (R.front (g.steps hs m).val) := by
  induction m generalizing R with
  | zero => exact ⟨R,w,.refl⟩
  | succ i ih =>
    obtain ⟨Q,hq,hr⟩ := binaryDecomposition_aux_rewind (g.steps hs i).property hs (R := R) (ids := ids) w
    obtain ⟨P,hp,ht⟩ := ih hq
    exact ⟨P,hp,ht.trans hr⟩

theorem binaryDecomposition_aux_rewind_stage {l c : ℕ} (D : Stage A s l c) (hs : s ≤ 2)
    (w : R.Valid ids (D.run hs).tree) :
    ∃ Q, Valid (S := S) Q ids D.tree ∧
      BinaryPiece.Stage s (Q.front D.tree) (R.front (D.run hs).tree) := by
  obtain ⟨Q,hq,hr⟩ := binaryDecomposition_aux_rewind_many D.good hs c (R := R) (ids := ids) w
  exact ⟨Q,hq,hr,binaryDecomposition_aux_done (D.run hs).good⟩

theorem binaryDecomposition_aux_stages (hu : TotallyUnimodular A) (hn : 1 ≤ n)
    (ht : (decompose hu hn).tree.binaryShape n) : ThreeStages A (view ht) := by
  let D := start hu hn
  let E := D.run (by decide)
  let G := E.run (by decide)
  obtain ⟨ids,R,w,hf⟩ := binaryDecomposition_aux_terminal ht hn
  obtain ⟨Q,hq,hr⟩ := binaryDecomposition_aux_rewind_stage G (by decide) w
  obtain ⟨P,hp,hq'⟩ := binaryDecomposition_aux_rewind_stage E (by decide) hq
  obtain ⟨O,ho,hp'⟩ := binaryDecomposition_aux_rewind_stage D (by decide) hp
  have ho' : (O.piece (findingSeparation_aux_search.root A)).nodes = Finset.univ := by
    rw [binaryDecomposition_aux_nodes ho (show findingSeparation_aux_search.root A ∈ D.tree.nodes from List.mem_cons_self)]
    apply Finset.eq_univ_of_forall
    intro u
    obtain ⟨c,hc,hc'⟩ := ho.cover u
    obtain rfl := List.mem_singleton.mp hc
    exact hc'
  let addr := fun i : Fin n ↦ O.atKey 0 i.val
  refine ⟨addr,fun i ↦ ho.physical _ List.mem_cons_self i ⟨i,rfl⟩,
    P.front E.tree,Q.front G.tree,R.front (decompose hu hn),?_,hq',hr,hf⟩
  have he : O.front D.tree =
      {⟨Finset.univ,p,n,A,addr,fun _ ↦ Finset.mem_univ _⟩} := by
    change {O.piece (findingSeparation_aux_search.root A)} = _
    congr 1
    unfold piece at ho' ⊢
    simp only at ho'
    simp only [ho']
    rfl
  rw [← he]
  exact hp'

end MapTo
end binaryDecomposition_aux_history

/-!
### Zero matrices

Separate off one column at a time at connectivity zero. Empty markers
give a star, and keeping the original row count also covers a single
column with no splits.
-/

namespace binaryDecomposition_aux_zero

open scoped Classical
open findingSeparation_aux_init

variable {m d p : ℕ}

def star (m : ℕ) : Rooted (m+1) m where
  root := 0
  parent _ := 0
  child j := j.succ
  branch j := {j.succ}
  inside _ := Finset.mem_singleton_self _
  outside j := by simp [Ne.symm (Fin.succ_ne_zero j)]
  start j := by simp [Ne.symm (Fin.succ_ne_zero j)]
  cut i j hij := by simp [Ne.symm hij,Ne.symm (Fin.succ_ne_zero i)]
  connected P h e := Fin.cases h fun j ↦ (e j).mp h

abbrev tree (p m : ℕ) : SignedTree (m+1) (m+1) m where
  tree := star m
  cols _ := 1
  display _ := .matrix p 0
  name u _ := some u
  pos u a := if a = u then some 0 else none
  slot _ _ := .empty

theorem binaryDecomposition_aux_layout : BinaryTree (tree p m) where
  owns a := ⟨a,by simp [tree],fun u hu ↦ by by_contra h; simp [tree,Ne.symm h] at hu⟩
  inverse u i a := by
    have : i = (0 : Fin 1) := Subsingleton.elim _ _
    subst i
    by_cases h : a = u
    · subst a; simp [tree]
    simp [tree,h,Ne.symm h]
  partition _ _ := ⟨fun _ _ h ↦ False.elim h,fun _ ↦ rfl⟩
  apart _ _ _ _ _ hi := False.elim hi
  distinct _ _ := trivial
  off _ _ _ := rfl
  paired _ := rfl
  surjective u j v := ⟨0,mulVec_zero _,rfl⟩

theorem binaryDecomposition_aux_projected (z : Vec Binary (m+1)) : BinaryProjection (tree p m) z := by
  refine ⟨0,fun u ↦ ⟨fun _ ↦ z u,?_,?_,fun _ _ ↦ rfl⟩⟩
  · simp [tree,Kernel]
  intro a i he
  by_cases ha : a = u
  · exact congrArg z ha.symm
  simp [tree,ha] at he

def bag (p : ℕ) (f : Fin d → Fin (m+1)) : BinaryPiece (tree p m) where
  nodes := Finset.univ.image f
  rows := p
  cols := d
  mat := 0
  addr i := ⟨f i,0⟩
  inside i := Finset.mem_image_of_mem _ (Finset.mem_univ i)

def restrict (f : Fin d → Fin (m+1)) (X : Finset (Fin d)) :=
  f ∘ X.orderEmbOfFin rfl

theorem binaryDecomposition_aux_restricted (f : Fin d → Fin (m+1)) (X : Finset (Fin d)) :
    (bag p (restrict f X)).nodes = X.image f := by
  change Finset.univ.image (f ∘ X.orderEmbOfFin rfl) = _
  rw [← Finset.image_image]
  congr 1
  apply Finset.coe_injective
  rw [Finset.coe_image,Finset.coe_univ,Set.image_univ,Finset.range_orderEmbOfFin]

theorem binaryDecomposition_aux_complete (s : ℕ) : CompleteBelow (0 : Mat ℤ p 1) s := by
  rintro _ _ X ⟨⟨i,hi⟩,⟨j,hj⟩,_⟩
  exact Finset.mem_compl.mp hj (Subsingleton.elim i j ▸ hi)

theorem binaryDecomposition_aux_finished (f : Fin d → Fin (m+1)) (hd : d = 1) :
    (bag p f).Final ∧ CompleteBelow (bag p f).mat 3 := by
  subst d
  refine ⟨⟨f 0,Equiv.refl _,?_,fun i ↦ ?_,rfl⟩,binaryDecomposition_aux_complete _⟩
  · simp [bag]
  have : i = (0 : Fin 1) := Subsingleton.elim _ _
  subst i
  rfl

theorem binaryDecomposition_aux_rep (hu : TotallyUnimodular (0 : Mat ℤ p (m+1))) (X : Finset (Fin d)) :
    RepresentsPiece (0 : Mat ℤ p d) X (Fin.elim0 : Fin 0 → Vec Binary p)
      (0 : Mat ℤ p (X.card+0)) := by
  refine ⟨Function.injective_of_subsingleton _,?_,hu.submatrix id (fun _ ↦ 0),?_⟩
  · ext
    simp [findingSeparation_aux_zero_span]
  intro z
  simp [Matrix.col]
  ext i
  simp [Finset.sum_apply]

theorem binaryDecomposition_aux_side (hu : TotallyUnimodular (0 : Mat ℤ p (m+1))) (f : Fin d → Fin (m+1))
    (X : Finset (Fin d)) (j : Fin m) (u : Fin (m+1)) :
    (bag p f).Side (bag p (restrict f X)) X j u (Fin.elim0 : Fin 0 → Vec Binary p) := by
  refine ⟨Equiv.refl _,binaryDecomposition_aux_rep hu X,fun i ↦ rfl,?_⟩
  rfl

theorem binaryDecomposition_aux_split (hu : TotallyUnimodular (0 : Mat ℤ p (m+1))) (f : Fin d → Fin (m+1))
    (hf : Function.Injective f) (hz : 0 ∈ Set.range f) (i : Fin d) (j : Fin m) (he : f i = j.succ)
    (rest : Multiset (BinaryPiece (tree p m))) :
    let X := (Finset.univ : Finset (Fin d)).erase i
    BinaryPiece.Step 0 (bag p f ::ₘ rest)
      (bag p (restrict f X) ::ₘ bag p (restrict f Xᶜ) ::ₘ rest) := by
  intro X
  obtain ⟨a,ha⟩ := hz
  have ne : a ≠ i := fun h ↦ Fin.succ_ne_zero j (he.symm.trans (h ▸ ha))
  have hx : a ∈ X := Finset.mem_erase.mpr ⟨ne,Finset.mem_univ _⟩
  have hy : i ∈ Xᶜ := Finset.mem_compl.mpr (Finset.notMem_erase _ _)
  refine ⟨rest,bag p f,bag p (restrict f X),bag p (restrict f Xᶜ),j,X,0,
    (Fin.elim0 : Fin 0 → Vec Binary p),rfl,rfl,fun _ h ↦ (Nat.not_lt_zero _ h).elim,
    ⟨⟨a,hx⟩,⟨i,hy⟩,?_,fun h ↦ (h rfl).elim⟩,?_,?_,?_,?_,
    binaryDecomposition_aux_side hu f X j 0,binaryDecomposition_aux_side hu f Xᶜ j j.succ⟩
  · change Module.finrank Binary ↥(binarySpan (0 : Mat ℤ p d) X ⊓ binarySpan 0 Xᶜ) = 0
    simp [findingSeparation_aux_zero_span]
  · exact Finset.mem_image.mpr ⟨a,Finset.mem_univ _,ha⟩
  · exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,he⟩
  · rw [binaryDecomposition_aux_restricted]
    change X.image f = Finset.univ.image f \ {j.succ}
    ext x
    simp only [X,Finset.mem_image,Finset.mem_erase,Finset.mem_univ,and_true,
      Finset.mem_sdiff,Finset.mem_singleton,true_and]
    constructor
    · rintro ⟨a,h,rfl⟩
      exact ⟨⟨a,rfl⟩,fun e ↦ h (hf (e.trans he.symm))⟩
    rintro ⟨⟨a,rfl⟩,h⟩
    exact ⟨a,fun e ↦ h (e ▸ he),rfl⟩
  rw [binaryDecomposition_aux_restricted]
  change (Xᶜ : Finset _).image f = Finset.univ.image f ∩ {j.succ}
  have hc : Xᶜ = ({i} : Finset (Fin d)) := by ext; simp [X]
  rw [hc,Finset.image_singleton,he,Finset.inter_eq_right.mpr]
  exact Finset.singleton_subset_iff.mpr (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,he⟩)

theorem binaryDecomposition_aux_leaves (hu : TotallyUnimodular (0 : Mat ℤ p (m+1))) (f : Fin d → Fin (m+1))
    (hf : Function.Injective f) (hz : 0 ∈ Set.range f)
    (rest : Multiset (BinaryPiece (tree p m)))
    (hr : ∀ P ∈ rest, P.Final ∧ CompleteBelow P.mat 3) :
    ∃ H, Relation.ReflTransGen (BinaryPiece.Step 0) (bag p f ::ₘ rest) H ∧
      ∀ P ∈ H, P.Final ∧ CompleteBelow P.mat 3 := by
  induction d using Nat.strong_induction_on generalizing rest with
  | ind d ih =>
    obtain ⟨a,ha⟩ := hz
    by_cases hd : d = 1
    · refine ⟨_,.refl,fun P hp ↦ ?_⟩
      rcases Multiset.mem_cons.mp hp with rfl|hp
      · exact binaryDecomposition_aux_finished f hd
      exact hr P hp
    have hi : ∃ i, f i ≠ 0 := by
      by_contra! h
      have h' (i : Fin d) := hf ((h i).trans ha.symm)
      have hn := a.isLt
      have he := congrArg Fin.val (h' ⟨0,by omega⟩)
      have he' := congrArg Fin.val (h' ⟨1,by omega⟩)
      simp only at he he'
      omega
    obtain ⟨i,hi⟩ := hi
    obtain ⟨j,hj⟩ := Fin.exists_succ_eq_of_ne_zero hi
    let X := (Finset.univ : Finset (Fin d)).erase i
    have hc : X.card < d := by simpa only [Finset.card_univ,Fintype.card_fin] using Finset.card_erase_lt_of_mem (Finset.mem_univ i)
    have hX : (Xᶜ : Finset _).card = 1 := by
      rw [show Xᶜ = ({i} : Finset _) from by ext; simp [X]]
      simp
    have ha' : 0 ∈ Set.range (restrict f X) := by
      have hx : a ∈ X := Finset.mem_erase.mpr ⟨fun e ↦ hi (e ▸ ha),Finset.mem_univ _⟩
      unfold restrict
      rw [Set.range_comp,Finset.range_orderEmbOfFin]
      exact ⟨a,hx,ha⟩
    obtain ⟨H,hh,he⟩ := ih X.card hc (restrict f X) (hf.comp (X.orderEmbOfFin rfl).injective)
      ha' (bag p (restrict f Xᶜ) ::ₘ rest) (by
        intro P hp
        rcases Multiset.mem_cons.mp hp with rfl|hp
        · exact binaryDecomposition_aux_finished _ hX
        exact hr P hp)
    exact ⟨H,hh.head (binaryDecomposition_aux_split hu f hf ⟨a,ha⟩ i j hj.symm rest),he⟩

theorem binaryDecomposition_aux_stages (hu : TotallyUnimodular (0 : Mat ℤ p (m+1))) :
    ThreeStages (0 : Mat ℤ p (m+1)) (tree p m) := by
  obtain ⟨H,hh,he⟩ := binaryDecomposition_aux_leaves hu id Function.injective_id ⟨0,rfl⟩ 0 (by simp)
  refine ⟨fun i ↦ ⟨i,0⟩,fun i ↦ rfl,H,H,H,⟨?_,?_⟩,⟨.refl,?_⟩,⟨.refl,?_⟩,fun P h ↦ (he P h).1⟩
  · simpa [bag] using hh
  · exact fun P h i hi ↦ (he P h).2 i (by omega)
  · exact fun P h i hi ↦ (he P h).2 i (by omega)
  exact fun P h ↦ (he P h).2

theorem binaryDecomposition_aux_program {Ω : Type} {E : Env Ω} {p m : Ω → ℕ} {A : ∀ u, Mat ℤ (p u) (m u+1)}
    (hn : Seed.SP E (fun u ↦ .idx (m u+1))) (ha : Seed.SP E (fun u ↦ .integerMatrix (A u)))
    (hz : ∀ u, A u = 0) : Seed.SP E (fun u ↦ (tree (p u) (m u)).encode) := by
  have hm : Seed.SP E (fun u ↦ .idx (m u)) :=
    (hn.sub (Seed.Run.one E)).congr fun _ ↦ rfl
  have hd : Seed.SP E (fun u ↦ .signedDisplay (.matrix (p u) (0 : Mat ℤ (p u) 1))) := by
    refine (Seed.Run.const E 2).both (ha.len.vec fun D r hi ↦ ?_)
    have hw := (ha.pull r).get (i := Sigma.snd) hi
    refine (Seed.Run.one D).vec fun F t _ ↦ ?_
    exact ((hw.pull t).get (i := fun _ ↦ 0) (Seed.Run.zero F)).congr fun i ↦ by
      change Value.rat (A i.1.1 i.1.2 0) = Value.rat ((0 : ℤ) : ℚ)
      rw [hz]; rfl
  refine ((Seed.Run.zero E).both (hm.vec fun D _ hj ↦
    (Seed.Run.zero D).both (hj.add (Seed.Run.one D)))).both (hn.vec fun D r hi ↦ ?_)
  refine (hd.pull r).both (((Seed.Run.one D).vec fun F t _ ↦
    (Seed.Run.yes F).both (hi.pull t)).both (((hn.pull r).vec fun F t hj ↦ ?_).both
      ((hm.pull r).vec fun F _ _ ↦ (Seed.Run.zero F).both (Seed.Run.no F))))
  exact ((hj.eqFin (hi.pull t)).both (Seed.Run.zero F)).congr fun i ↦ by
    simp only [tree,Value.occurrence]
    split <;> simp_all only [decide_true,decide_false] <;> rfl

end binaryDecomposition_aux_zero

/-! ### The binary decomposition program -/

namespace binaryDecomposition_aux_program

open findingSeparation_aux_search binaryDecomposition_aux_view binaryDecomposition_aux_result

def accepts {p n : ℕ} (A : Mat ℤ p n) (out : Value) :=
  ∃ (b k : ℕ) (S : SignedTree n b k), out = S.encode ∧ b ≤ 21*n ∧
    (∑ u, S.cols u) ≤ 21*n ∧ ThreeStages A S ∧ BinaryTree S ∧
    (∀ u, ∃ (r : ℕ) (M : Mat ℤ r (S.cols u)), S.display u = .matrix r M ∧
      TotallyUnimodular M ∧ CompleteBelow M 3 ∧
      ∀ j f, S.slot u j = .triple f → Triangle M (Finset.univ.image f)) ∧
    ∀ z, BinaryProjection S z ↔ A.map (Int.castRingHom Binary) *ᵥ z = 0

theorem binaryDecomposition_aux_proper {p n : ℕ} {A : Mat ℤ p n} (hu : TotallyUnimodular A) (hn : 1 ≤ n) :
    (decompose hu hn).tree.binaryShape n :=
  ⟨(binaryDecomposition_aux_correct hu hn).topology,
    (binaryDecomposition_aux_correct hu hn).labels,(binaryDecomposition_aux_correct hu hn).arities⟩

theorem binaryDecomposition_aux_nonzero {p n : ℕ} {A : Mat ℤ p n} (hu : TotallyUnimodular A) (hn : 1 ≤ n) :
    accepts A (view (binaryDecomposition_aux_proper hu hn)).encode := by
  let U := decompose hu hn
  have h := binaryDecomposition_aux_proper hu hn
  have hw := findingSeparation_aux_search.binaryDecomposition_aux_correct hu hn
  refine ⟨_,_,view h,rfl,?_,(binaryDecomposition_aux_total U h).trans_le hw.occurrences,
    binaryDecomposition_aux_history.MapTo.binaryDecomposition_aux_stages hu hn h,⟨binaryDecomposition_aux_placement h,?_⟩,?_,?_⟩
  · rw [findingSeparation_aux_search.State.tree,List.length_map]
    exact hw.nodes.trans (Nat.mul_le_mul_right _ (by decide))
  · exact fun u j ↦ binaryDecomposition_aux_result.binaryDecomposition_aux_extend h hw.bags
      (U.tree.bags.get_mem u) (U.links.get_mem j)
  · exact fun u ↦ binaryDecomposition_aux_shapes h hw.bags (U.tree.bags.get_mem u)
  exact fun z ↦ (binaryDecomposition_aux_projection h z).trans (hw.projection z)

theorem binaryDecomposition_aux_zero {p m : ℕ} (hu : TotallyUnimodular (0 : Mat ℤ p (m+1))) :
    accepts (0 : Mat ℤ p (m+1)) (binaryDecomposition_aux_zero.tree p m).encode := by
  refine ⟨_,_,binaryDecomposition_aux_zero.tree p m,rfl,by omega,?_,
    binaryDecomposition_aux_zero.binaryDecomposition_aux_stages hu,binaryDecomposition_aux_zero.binaryDecomposition_aux_layout,?_,?_⟩
  · simp
  · exact fun _ ↦ ⟨p,0,rfl,hu.submatrix id (fun _ ↦ 0),binaryDecomposition_aux_zero.binaryDecomposition_aux_complete 3,
      fun _ _ h ↦ by cases h⟩
  intro z
  exact iff_of_true (binaryDecomposition_aux_zero.binaryDecomposition_aux_projected z) (by simp)

structure Task where
  p : ℕ
  m : ℕ
  A : Mat ℤ p (m+1)
  tu : TotallyUnimodular A

namespace Task

def dim (I : Task) := I.p+(I.m+1)
def data (I : Task) := Value.pair (.idx (I.m+1)) (.integerMatrix I.A)

def output (I : Task) :=
  if I.A = 0 then (binaryDecomposition_aux_zero.tree I.p I.m).encode
  else (view (binaryDecomposition_aux_proper I.tu (Nat.succ_pos _))).encode

theorem binaryDecomposition_aux_good (I : Task) : accepts I.A I.output := by
  unfold output
  split
  · rename_i he
    rw [he]
    exact binaryDecomposition_aux_zero (he ▸ I.tu)
  exact binaryDecomposition_aux_nonzero I.tu _

theorem binaryDecomposition_aux_words : Time dim (fun I ↦ I.data.words) := by
  have hp : Time dim p := Small.base.mono fun _ ↦ Nat.le_add_right ..
  have hn : Time dim (fun I ↦ I.m + 1) := Small.base.mono fun _ ↦ Nat.le_add_left ..
  have h := (hn.add hn).add (.const 1)
  refine (((hn.add (.const 1)).add (((hp.mul h).add hp).add (.const 1))).add (.const 1)).mono
    fun I ↦ ?_
  change (Value.pair (.idx (I.m+1)) (.mat (overQ I.A))).words ≤ _
  simp [Value.words]

def env : Env Task :=
  ⟨fun _ ↦ silent,dim,data,fun I B ↦ I.data.width ≤ B,binaryDecomposition_aux_words,Small.budget fun _ _ h ↦ h⟩

theorem binaryDecomposition_aux_run : ∃ q, Seed.Integral.Runs env.N env.pre data q output := by
  have hf : Seed.Integral.Fits env.N env.pre data := ⟨binaryDecomposition_aux_words,env.width⟩
  obtain ⟨_,hstart⟩ := findingSeparation_aux_init.findingSeparation_aux_start (E := env)
    hf.first ⟨_,hf.first.pair hf.second⟩ (fun I ↦ Nat.succ_pos _)
  have ha : Seed.SP env (fun I ↦ Value.pair (.idx (I.m+1)) (.integerMatrix I.A)) := Seed.Run.arg _
  refine Exists.elim (findingSeparation_aux_init.findingSeparation_aux_compute (E := env) (y := output) (A := A)
    (fun _ ↦ rfl) ha.fst ha.snd ?_ ?_) fun _ he ↦ ⟨_,hstart.comp he⟩
  · let r := Seed.liftOn env (fun I ↦ I.A = 0)
    exact (binaryDecomposition_aux_zero.binaryDecomposition_aux_program (ha.fst.pull r) (ha.snd.pull r) (fun i ↦ i.2)).congr
      fun i ↦ (ite_eq_left i.2).symm
  have hw : SP env (fun I ↦ Value.pair (.idx (I.m+1)) (.mat (overQ I.A))) := Run.arg _
  have ht := (hw.fst.binaryDecomposition_aux_binaryDecompose hw.snd tu (fun _ ↦ Nat.succ_pos _)).binaryDecomposition_aux_binaryDisplay
  have hs := hw.fst.binaryDecomposition_aux_treeDisplay ht (fun I ↦ binaryDecomposition_aux_proper I.tu (Nat.succ_pos _))
  exact (hs.pull (env.on_lift _)).congr fun i ↦ (ite_eq_right i.2).symm

end Task
end binaryDecomposition_aux_program

open binaryDecomposition_aux_program

/-- Lemma A.3 (Binary decomposition). Separate successively at connectivity 0, 1 and 2
in polynomial time, keeping earlier markers intact. The resulting linear size tree has
irreducible TU pieces, surjective marker restrictions and the exact binary projection. -/
theorem binaryDecomposition :
    ∃ (q : ICode) (d e C : ℕ), ∀ (p n : ℕ) (A : Mat ℤ p n), 1 ≤ n → TotallyUnimodular A →
      Runs q d e (p+n) (.pair (.idx n) (.integerMatrix A)) fun out ↦
        ∃ (b k : ℕ) (S : SignedTree n b k), out = S.encode ∧ b ≤ C*n ∧
          (∑ u, S.cols u) ≤ C*n ∧ ThreeStages A S ∧ BinaryTree S ∧
          (∀ u, ∃ (r : ℕ) (M : Mat ℤ r (S.cols u)), S.display u = .matrix r M ∧
            TotallyUnimodular M ∧ CompleteBelow M 3 ∧
            ∀ j f, S.slot u j = .triple f → Triangle M (Finset.univ.image f)) ∧
          ∀ z, BinaryProjection S z ↔ A.map (Int.castRingHom Binary) *ᵥ z = 0 := by
  obtain ⟨q,d,e,h⟩ := findingSeparation_aux_init.findingSeparation_aux_finish
    (N := Task.dim) (src := Task.data) (accept := fun I ↦ accepts I.A)
    Task.binaryDecomposition_aux_run Task.binaryDecomposition_aux_good
  refine ⟨q,d,e,21,?_⟩
  intro p n A hn hu
  cases n with
  | zero => omega
  | succ m => exact h ⟨p,m,A,hu⟩

end GroupOptimization.GroupConstrainedIP
