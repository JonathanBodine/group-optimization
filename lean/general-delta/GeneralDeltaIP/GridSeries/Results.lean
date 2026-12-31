import GeneralDeltaIP.GridSeries.Basic
import GeneralDeltaIP.GridBundle.Results

/-! # Bundles of long strands

Pin independent labels complementary to the span of the thick labels
in the dual. Every nonzero dependency of the resulting restriction
meets those labels. Thus at most one strand of a bundle can be short.
-/

namespace GroupOptimization.GeneralDeltaIP.Grid

open Binary Relations Mark Block Module
open scoped Classical

namespace Series

variable {E : Type} [Fintype E] {U V : Space E} {P : Set (Set E)} {h l : ℕ}

theorem select (sub : dual U ≤ V) (p : Bundle U P) (many : 3 ≤ P.ncard)
    (size : P.ncard = l+2) (detect : center (dual U) (thick V h) = ⊥) :
    ∃ Q ⊆ P, Q.ncard = l ∧ ∀ C ∈ Q, h ≤ C.ncard := by
  let short := {C : Set E | C.ncard < h}
  have one : (P ∩ short).Subsingleton := by
    rintro C ⟨c,sc⟩ D ⟨d,sd⟩
    by_contra ne
    obtain ⟨i,hit,hi⟩ := meets detect (p.pair C c D d ne)
      ((p.nonempty C c).mono Set.subset_union_left)
    rcases hit with ic | id
    · exact (not_lt.mpr (le_trans hi (Set.ncard_le_ncard (contains sub p many c ic)))) sc
    exact (not_lt.mpr (le_trans hi (Set.ncard_le_ncard (contains sub p many d id)))) sd
  have := Set.ncard_le_one_iff_subsingleton.mpr one
  have := Set.ncard_inter_add_ncard_sdiff_eq_ncard P short
  obtain ⟨Q,inc,num⟩ := Set.exists_subset_card_eq (show l ≤ (P \ short).ncard by omega)
  exact ⟨Q,inc.trans Set.sdiff_subset,num,fun _ m ↦ not_lt.mp (inc m).2⟩

theorem pin (V : Space E) (T : Set E) :
    ∃ I, rk V T ≤ rk (center V I) Set.univ ∧ center (center V I) T = ⊥ := by
  obtain ⟨I,_,_,full,add⟩ := rank_extend V T Set.univ
  rw [Set.union_univ,rank_univ] at full
  have dim := Padded.dimension V I
  have := Capacity.card V I
  have total := Padded.dimension V (T ∪ I)
  refine ⟨I,?_,Submodule.finrank_eq_zero.mp ?_⟩
  · rw [← rank_univ V] at dim full
    rw [← rank_univ (center V I)] at dim
    omega
  rw [← center_union,Set.union_comm]
  omega

theorem lift {D : Set E} (p : Bundle (free U D) P) (many : 3 ≤ P.ncard) : Bundle U P := by
  have dis := avoid p many
  refine ⟨p.toPieces, fun S sub dep ↦ p.whole S sub ((Dep.free_iff (dis.mono_left sub)).mpr dep),
    fun C c B b ne ↦ ?_⟩
  have sub := Set.union_subset (Set.subset_sUnion_of_mem c) (Set.subset_sUnion_of_mem b)
  exact (Dep.free_iff (dis.mono_left sub)).mp (p.pair C c B b ne)

end Series

theorem longBundle : LongBundle := by
  intro n l hn hl
  obtain ⟨d,hd,extract⟩ := bundleExtraction n (l+2) hn (by omega)
  refine ⟨d,hd,?_⟩
  intro E _ U h _ exc fail
  obtain ⟨D,big⟩ := not_forall.mp fail
  let V := center (dual U) D
  obtain ⟨I,keep,detect⟩ := Series.pin V (thick V h)
  let W := free U (D ∪ I)
  have eq : dual W = center V I := by
    unfold W V
    rw [free,dual_dual,center_union]
  have high : d ≤ nullity W Set.univ := by
    rw [nullity_univ,eq]
    exact (lt_of_not_ge big).le.trans keep
  obtain ⟨P,size,p⟩ := extract W (paddedExclusion n U (D ∪ I) exc).2 high
  have many : 3 ≤ P.ncard := by omega
  have sub : dual W ≤ V := eq.trans_le inf_le_left
  rw [← eq] at detect
  obtain ⟨Q,inc,num,long⟩ := Series.select sub p many size detect
  have lifted := Series.lift p many
  exact ⟨Q,num,lifted.subset inc,long⟩

end GroupOptimization.GeneralDeltaIP.Grid
