import GeneralDeltaIP.AstraStars.Mask

/-! # The canonical wing readings at matrix nodes are the original singleton readings -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Stars.Classify

open GroupConstrainedIP Polyhedra StarRefinement Assembly Signed Matrix Finset
open PortChart (Bin Triple)
open scoped Classical

variable {n b k p e : ℕ} {S : SignedTree n b k}

open Fabric Binary Packing DisplayTree Replication Paper.S4.Center
open private sectional from GeneralDeltaIP.Paper4.Gluing

variable {home : Fin n → Fin b} {u : Fin b} {j : Fin k} {i : Fin (S.cols u)}
    {x : Words S} {W : Space n} {F : Family (layout S home) u}

def trace (v : S.Valid) (F : Family (layout S home) u) (j : Fin k) :=
  (localRead (layout S home) u F j).comp (Replication.read Bin (location v.toPlacement))

theorem traces (v : S.Valid) (_own : Owns S home) (shown : shows S false W)
    (ok : sound (layout S home) u F W) (inc : S.incident u j) (t : Triple) :
    (∃ x ∈ joined S false, trace v F j x = t) ↔ allowed (F j).d t := by
  have seen := (represents ok).range inc t
  refine Iff.trans ?_ seen
  constructor
  · rintro ⟨w,hw,rfl⟩
    refine ⟨_,⟨w ∘ location v.toPlacement,?_,rfl⟩,observe_port ..⟩
    rw [← shown v.toPlacement]
    exact ⟨_,hw,rfl⟩
  rintro ⟨_,⟨a,ha,rfl⟩,eq⟩
  rw [← shown v.toPlacement] at ha
  obtain ⟨w,hw,rfl⟩ := ha
  exact ⟨w,hw,(observe_port ..).symm.trans eq⟩

theorem trace_zero (v : S.Valid) (_own : Owns S home) (shown : shows S false W)
    (ok : sound (layout S home) u F W) (inc : S.incident u j) (hx : x ∈ joined S false) :
    trace v F j x = 0 ↔
      (↑(shore S home u j) : Set (Fin n)).indicator (x ∘ location v.toPlacement) ∈ W := by
  have hz := ok j inc
  have mem : x ∘ location v.toPlacement ∈ W := by
    rw [← shown v.toPlacement]
    exact ⟨_,hx,rfl⟩
  rw [← wing_eq home inc]
  let X := (layout S home).away u j
  let y := x ∘ location v.toPlacement
  have hp : y ∘ X.orderEmbOfFin rfl ∈ BinaryCode.space (F j).P := by
    rw [hz.project_eq]
    exact (Shore.segment_word ..).mpr ⟨_,mem,by simp,rfl⟩
  have eq : trace v F j x = (F j).reading (y ∘ X.orderEmbOfFin rfl) := by
    simp only [trace,localRead,ite_eq_left (show (layout S home).meets u j from inc)]
    rfl
  rw [eq]
  refine Iff.trans (((F j).kernel_iff hz.cert (y ∘ X.orderEmbOfFin rfl)).trans (and_iff_right hp)).symm ?_
  rw [hz.section_eq]
  refine ⟨sectional,fun h ↦ (Shore.segment_word ..).mpr ⟨_,h,?_,?_⟩⟩
  · exact fun _ a off ↦ Set.indicator_of_notMem off _
  exact funext fun a ↦ Set.indicator_of_mem (X.orderEmbOfFin_mem rfl a) _

theorem raw_eq (v : S.Valid) (bin : BinaryTree S) (own : Owns S home)
    (shown : shows S false W) (ok : sound (layout S home) u F W) (inc : S.incident u j)
    (single : S.slot u j = .single i) (hx : x ∈ joined S false) :
    trace v F j x = 0 ↔ x ⟨u,i⟩ = 0 := by
  rw [trace_zero v own shown ok inc hx]
  constructor
  · intro hs
    by_contra h
    have hit := (by decide : ∀ z : Bin, z ≠ 0 → z = 1) _ h
    exact cannot_split v bin own inc single shown hx hit hs
  intro z
  refine separate v own inc shown x hx ?_
  change sensor (S.slot u j) false (atNode S u x) = 0
  rw [single]
  have zero : atNode S u x i = 0 := z
  funext a
  fin_cases a <;> simp [sensor,zero]

theorem short_reading (v : S.Valid) (bin : BinaryTree S) (live : singletonLive S)
    (own : Owns S home) (shown : shows S false W) (ok : sound (layout S home) u F W)
    (inc : S.incident u j) (size : (S.slot u j).short) :
    (F j).d = arity (S.slot u j) ∧
      ∀ x ∈ joined S false, trace v F j x = marker (atNode S u x) (S.slot u j) := by
  have le := (F j).width (ok j inc).cert
  have hit := traces v own shown ok inc
  cases slot : S.slot u j with
  | triple f => simp [slot,Slot.short] at size
  | empty =>
    have zero (x) (hx : x ∈ joined S false) : trace v F j x = 0 := by
      refine (trace_zero v own shown ok inc hx).mpr (separate v own inc shown x hx ?_)
      change sensor (S.slot u j) false (atNode S u x) = 0
      rw [slot]
      rfl
    refine ⟨?_,zero⟩
    change (F j).d = 0
    by_contra ne
    obtain ⟨x,hx,h⟩ := (hit ((F j).word 1 0)).mpr ((F j).permitted _ _)
    have e := congrFun ((zero _ hx).symm.trans h) 0
    simp [Tables.word, Nat.pos_of_ne_zero ne] at e
  | single i =>
    have one {x} (hx : x ∈ joined S false) := raw_eq v bin own shown ok inc slot hx
    obtain ⟨z,hz,eq⟩ := localLive v live u j i (by rw [slot]; exact rfl)
    obtain ⟨x,hx,here⟩ := extendRow v live u _ hz
    have nz : trace v F j x ≠ 0 := fun h ↦ one_ne_zero
      ((eq.symm.trans (congrFun here i).symm).trans ((one hx).mp h))
    have pos : 0 < (F j).d := by
      by_contra h
      apply nz
      have e := ((F j).permitted_iff _).mp ((hit _).mp ⟨x,hx,rfl⟩)
      rw [e]
      ext a
      fin_cases a <;> simp [Tables.word,show (F j).d = 0 by omega]
    have rank : (F j).d = 1 := by
      by_contra h
      have two : (F j).d = 2 := by omega
      obtain ⟨y,hy,ey⟩ := (hit ![1,0,1]).mpr (by simp [allowed,two])
      obtain ⟨w,hw,ew⟩ := (hit ![0,1,1]).mpr (by simp [allowed,two])
      have zy : y ⟨u,i⟩ ≠ 0 := fun e ↦ one_ne_zero (congrFun (ey.symm.trans ((one hy).mpr e)) 0)
      have zw : w ⟨u,i⟩ ≠ 0 := fun e ↦ one_ne_zero (congrFun (ew.symm.trans ((one hw).mpr e)) 1)
      have diff := (one ((joined S false).sub_mem hy hw)).mpr
        (sub_eq_zero.mpr ((by decide : ∀ a b : Bin, a ≠ 0 → b ≠ 0 → a = b) _ _ zy zw))
      rw [map_sub,sub_eq_zero,ey,ew] at diff
      exact one_ne_zero (congrFun diff 0)
    refine ⟨rank,fun y hy ↦ ?_⟩
    have allowedY := (hit _).mp ⟨y,hy,rfl⟩
    simp only [allowed,rank] at allowedY
    have b := allowedY.2.1 le_rfl
    have c := allowedY.2.2.trans (ite_eq_right (by decide : (1:ℕ) ≠ 2))
    have a : trace v F j y 0 = y ⟨u,i⟩ := by
      by_cases z : y ⟨u,i⟩ = 0
      · exact (congrFun ((one hy).mpr z) 0).trans z.symm
      have ne : trace v F j y 0 ≠ 0 := by
        intro h
        apply z
        apply (one hy).mp
        ext l
        fin_cases l <;> assumption
      exact (by decide : ∀ a b : Bin, a ≠ 0 → b ≠ 0 → a = b) _ _ ne z
    ext l
    fin_cases l
    · exact a
    · exact b
    exact c

end GroupOptimization.GeneralDeltaIP.Astra.Stars.Classify
