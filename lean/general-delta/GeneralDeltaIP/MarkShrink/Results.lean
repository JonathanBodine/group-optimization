import GeneralDeltaChallenges.MarkRigid
import GeneralDeltaIP.MarkRead.Results
import GeneralDeltaIP.MarkSimple.Simple
import GeneralDeltaIP.MarkTransfer.Assign
import GeneralDeltaIP.MarkOrder.Results
import GeneralDeltaIP.WingExposure.Results

/-! # Shrinking an order-two shore

Private pins make the exterior determine the entire word. It then
suffices to retain coordinates spanning the two remaining directions.
A large shore supplies a triangle internally. On a triple an exterior
witness supplies the sum of the two labels kept after pinning.
-/

namespace GroupOptimization.GeneralDeltaIP.Mark

open Binary Block Wing Module Majorities
open scoped Classical

namespace Shrinking

variable {ι : Type} {B : Submodule (ZMod 2) (ι → ZMod 2)}
    {X H Q : Set ι}

theorem triangle_sums {e : Fin 3 → ι} (tri : Triangle B e) (sub : Set.range e ⊆ Q) :
    Sums B (Set.range e) Q := by
  rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ ⟨x,hx,ne⟩
  let p : ι → ((ι → ZMod 2) →ₗ[ZMod 2] ZMod 2) := LinearMap.proj
  let g := p (e i) + p (e j)
  have reads (y) (_ : y ∈ B) (hz : ∀ k, y (e k) = 0) : g y = 0 := by
    change y (e i) + y (e j) = 0
    rw [hz,hz,zero_add]
  rcases Port.reads_triangle tri g reads with zero | ⟨k,hk⟩
  · exact (ne ((by decide : ∀ a b : ZMod 2, a + b = 0 → a = b) _ _ (zero x hx))).elim
  exact ⟨e k,sub ⟨k,rfl⟩,fun y hy ↦ (hk y hy).symm⟩

variable [Fintype ι]

theorem active (cut : cutOrder B X = 2) (rank : 2 < rk B X) (size : 3 ≤ Nat.card X) :
    Active B X := by
  have := cutOrder_add_finrank_sectionSpace B X
  unfold rk at rank
  exact ⟨size,cut,by omega⟩

theorem pinned_rank (cut : cutOrder B X = 2) (sub : H ⊆ X) (pin : Private B X H) :
    rk (center B H) X = 2 := by
  obtain ⟨P,rfl⟩ := Chart.of_private sub pin
  exact P.rank.trans cut

theorem holds (cut : cutOrder B X = 2) (sub : H ⊆ X) (pin : Private B X H)
    (knows : Knows (center B H) Q X) : Holds B X Q H 2 := by
  have exterior : Knows B (Xᶜ ∪ H) ((Q ∪ Xᶜ) ∪ H) := by
    intro x hx zero i _
    have supp : Function.support x ⊆ X :=
      fun j hj ↦ by_contra fun h ↦ hj (zero _ (.inl h))
    have eq : x = 0 := (pin 0).unique
      ⟨hx,supp,fun j hj ↦ zero j (.inr hj.2)⟩
      ⟨B.zero_mem,by simp,fun _ _ ↦ rfl⟩
    exact congrFun eq i
  have lo : 2 ≤ rk (center B H) Q := (pinned_rank cut sub pin).symm.trans_le knows.rank
  unfold Holds
  rw [← Outside.pin_rank B H Q]
  exact Nat.add_le_add (Nat.add_le_add_right lo _) exterior.rank

end Shrinking

theorem shrinkLarge : ShrinkLarge := by
  intro ι _ B X hc cut rank size
  have act := Shrinking.active cut rank (by omega)
  obtain ⟨H,sub,pin,shows⟩ := exposure B X hc act size
  obtain ⟨e,all⟩ := Representatives.internal (B := center B H) (D := X)
    (Shrinking.pinned_rank cut sub pin) shows
  refine ⟨Set.range e,H,Set.range_subset_iff.mpr all.1,?_,?_,
    Shrinking.holds cut sub pin ?_,Shrinking.triangle_sums all.2.1 Set.subset_union_left⟩
  · intro cover
    have h := Set.ncard_le_ncard cover
    rw [Set.ncard_range_of_injective all.2.1.1,Nat.card_fin] at h
    rw [Nat.card_coe_set_eq] at size
    omega
  · intro i hi
    refine ⟨sub hi,?_⟩
    rintro ⟨j,rfl⟩
    obtain ⟨x,hx,ne⟩ := Distinct.live all.2.1 j
    exact ne (congrFun (LinearMap.mem_ker.mp hx.2) ⟨_,hi⟩)
  exact fun x hx zero ↦ all.2.2 x hx (fun j ↦ zero _ ⟨j,rfl⟩)

theorem shrinkTriple : ShrinkTriple := by
  rintro ι _ B X hc cut rank size ⟨a,off,reads⟩
  have act := Shrinking.active cut rank size.ge
  have ones : X.indicator (1 : ι → ZMod 2) ∈ B := by
    have mem : (1 : X → ZMod 2) ∈ sectionSpace B X := by
      rw [(triple_section hc act size).2]
      exact Submodule.subset_span (Set.mem_singleton _)
    obtain ⟨x,hx,hz,he⟩ := mem_sectionSpace.mp mem
    suffices X.indicator (1 : ι → ZMod 2) = x by rwa [this]
    funext i
    by_cases hi : i ∈ X
    · rw [Set.indicator_of_mem hi]
      exact (congrFun he ⟨i,hi⟩).symm
    rw [Set.indicator_of_notMem hi]
    exact (congrFun hz ⟨i,hi⟩).symm
  obtain ⟨i,j,k,shape,ij,ik,_,sum⟩ := pair_reading size ones a off reads
    ((simple_connected hc).live a (Set.mem_univ _))
  have hi : i ∈ X := by simp [shape]
  have miss : i ∉ ({j,k} : Set ι) := by simp [ij,ik]
  refine ⟨{j,k},{i},by rw [shape]; exact Set.subset_insert _ _,
    fun h ↦ miss (h hi),Set.singleton_subset_iff.mpr ⟨hi,miss⟩,
    Shrinking.holds cut (Set.singleton_subset_iff.mpr hi) (triple_pin hc act size i hi) ?_,?_⟩
  · intro x hx zero l hl
    rw [shape] at hl
    rcases hl with rfl | hl
    · exact congrFun (LinearMap.mem_ker.mp hx.2) ⟨_,rfl⟩
    exact zero _ hl
  rintro u hu v hv ⟨x,_,ne⟩
  refine ⟨a,.inr off,fun y hy ↦ ?_⟩
  rw [sum y hy.1]
  rcases (show u = j ∨ u = k from hu) with rfl | rfl <;>
    rcases (show v = _ ∨ v = _ from hv) with rfl | rfl
  · exact (ne rfl).elim
  · rfl
  · exact add_comm _ _
  exact (ne rfl).elim

end GroupOptimization.GeneralDeltaIP.Mark
