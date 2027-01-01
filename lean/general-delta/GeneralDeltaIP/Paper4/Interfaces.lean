import GeneralDeltaIP.Paper4.Reading
import GeneralDeltaIP.TraceLocal.Relabel

/-! # Exact port behavior of the signed TU wings -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S4.Center

open PortChart Binary BinaryCode
open Pruning (Tree)
open DisplayTree (Model)
open scoped Classical

open Matrix Module

private theorem map_extended {e r : ℕ} (A : Table (Fin e) r ℤ) :
    A.extended.map (Int.castRingHom Bin) = A.reduce.extended := by
  ext i j
  cases i using Fin.cases with
  | zero =>
    cases j with
    | inl l => rfl
    | inr l => fin_cases l <;> simp [Table.extended]
  | succ i =>
    cases i using Fin.cases with
    | zero =>
      cases j with
      | inl l => rfl
      | inr l => fin_cases l <;> simp [Table.extended]
    | succ i =>
      cases j with
      | inl l => rfl
      | inr l => simp [Table.extended]

private def truncate (d : ℕ) (w : Triple) : Triple := fun i ↦
  if i.val < count d then w i else 0

private theorem trunc_iff (d : ℕ) (w t : Triple) :
    t = truncate d w ↔ (∀ i : Fin 3, count d ≤ i.val → t i = 0) ∧
      ∀ i : Port d, w i = t i := by
  constructor
  · rintro rfl
    exact ⟨fun i hi ↦ ite_eq_right (Nat.not_lt_of_le hi),fun i ↦ (ite_eq_left i.2).symm⟩
  rintro ⟨off,h⟩
  funext i
  by_cases hi : i.val < count d
  · exact (h ⟨i,hi⟩).symm.trans (ite_eq_left hi).symm
  exact (off i (Nat.le_of_not_lt hi)).trans (ite_eq_right hi).symm

namespace Tables

variable {n e : ℕ} (F : Tables e)

private theorem truncate_eq (cert : F.Certified) (s t : Bin) :
    truncate F.d ![s,t,s+t] = F.word s t := by
  have h := F.width cert
  ext i
  fin_cases i <;> simp [truncate,count,word] <;> split_ifs <;> simp_all <;> omega

private theorem copies (cert : F.Certified) :
    Binary.rowSpace F.wing.block =
      Replication.copies (Submodule.span Bin (Set.range F.base.extended.row))
        (Sum.map id (@Subtype.val (Fin 3) (fun i ↦ i.val < count F.d))) := by
  have he := (map_extended F.wing.chart).trans (congrArg Table.extended (F.signs cert).2)
  rw [Binary.rowSpace,Replication.copies,Submodule.map_span,← Set.range_comp]
  erw [← he]
  rfl

private theorem lift (cert : F.Certified) (x : Fin e → Bin) (t : Triple) :
    F.wing.reads x t ↔
      ∃ s b, x - F.pair s b ∈ space F.Q ∧ t = F.word s b := by
  have eq : Submodule.span Bin (Set.range F.base.T.row) = space F.Q :=
    (canonical _ _ cert).2.1.1
  rw [Wing.reads,F.copies cert]
  constructor
  · rintro ⟨off,y,hy,ey⟩
    obtain ⟨par,hw⟩ := (describe _ _).mp hy
    have val : y ∘ Sum.inl = x := funext fun i ↦ congrFun ey (.inl i)
    have h : y ∘ Sum.inr = ![y (.inr 0),y (.inr 1),y (.inr 0)+y (.inr 1)] := by
      funext i
      fin_cases i
      · rfl
      · rfl
      exact par
    rw [eq,val] at hw
    refine ⟨_,_,hw,?_⟩
    rw [← truncate_eq F cert,← h,trunc_iff]
    exact ⟨off,fun i ↦ congrFun ey (.inr i)⟩
  rintro ⟨s,b,hx,rfl⟩
  obtain ⟨off,read⟩ := (trunc_iff F.d _ _).mp (F.truncate_eq cert s b).symm
  refine ⟨off,Sum.elim x ![s,b,s+b],(describe _ _).mpr ⟨rfl,?_⟩,?_⟩
  · rw [eq]
    exact hx
  funext i
  cases i with
  | inl l => rfl
  | inr l => exact read l

theorem reads_iff (cert : F.Certified) (x : Fin e → Bin) (t : Triple) :
    F.wing.reads x t ↔ x ∈ space F.P ∧ F.reading x = t := by
  rw [F.lift cert,F.project_iff cert]
  constructor
  · rintro ⟨s,b,hx,rfl⟩
    exact ⟨⟨_,_,hx⟩,F.read_eq cert hx⟩
  rintro ⟨⟨s,b,hx⟩,rfl⟩
  exact ⟨_,_,hx,F.read_eq cert hx⟩

theorem kernel_iff (cert : F.Certified) (x : Fin e → Bin) :
    x ∈ space F.Q ↔ x ∈ space F.P ∧ F.reading x = 0 := by
  constructor
  · exact fun h ↦ ⟨(taggedRank _ _ cert).1 h,F.zero h⟩
  rintro ⟨hp,zero⟩
  obtain ⟨s,t,hx⟩ := (F.project_iff cert x).mp hp
  have eq := (F.read_eq cert hx).symm.trans zero
  have pairZero : F.pair s t = 0 := by
    rw [← F.normalize,eq]
    simp [pair]
  rwa [pairZero,sub_zero] at hx

theorem range_iff (cert : F.Certified) (t : Triple) :
    (∃ x, F.wing.reads x t) ↔ allowed F.d t := by
  constructor
  · rintro ⟨x,hx⟩
    obtain ⟨s,b,_,rfl⟩ := (F.lift cert _ _).mp hx
    exact F.permitted _ _
  intro good
  exact ⟨_,(F.lift cert _ _).mpr ⟨t 0,t 1,by rw [sub_self]; exact Submodule.zero_mem _,
    (F.permitted_iff t).mp good⟩⟩

variable {X : Finset (Fin n)} {G : Tables X.card} {W : DisplayTree.Space n}

theorem Presents.rank (h : G.Presents (X := X) W) : G.d = cutOrder W (↑X) := by
  have dim := (extra_ok _ _ (taggedRank _ _ h.cert).1).2.2.2
  rw [h.section_eq,h.project_eq] at dim
  change G.d + finrank Bin (Replication.copies (sectionSpace W (↑X))
    (X.orderIsoOfFin rfl).toEquiv) =
    finrank Bin (Replication.copies (Binary.project W (↑X)) (X.orderIsoOfFin rfl).toEquiv) at dim
  rw [finrank_copies_equiv,finrank_copies_equiv] at dim
  exact Nat.add_right_cancel (dim.trans (cutOrder_add_finrank_sectionSpace _ _).symm)

theorem Presents.valid (h : G.Presents (X := X) W) : Valid W X G.wing := by
  have few := G.width h.cert
  refine ⟨h.rank,few,?_,(G.signs h.cert).1.submatrix _ _,?_,?_,?_,G.range_iff h.cert⟩
  · change Fintype.card (Port G.d) ∈ ({0,1,3} : Finset ℕ)
    interval_cases G.d <;> decide
  · intro z
    rw [← h.project_eq]
    simp only [G.reads_iff h.cert,exists_and_left,exists_eq',and_true]
  · intro z
    rw [← h.section_eq,G.reads_iff h.cert,G.kernel_iff h.cert]
  intro z t t' a b
  exact ((G.reads_iff h.cert _ _).mp a).2.symm.trans ((G.reads_iff h.cert _ _).mp b).2

end Tables

end GroupOptimization.GeneralDeltaIP.Paper.S4.Center
