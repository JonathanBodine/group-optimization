module

public import GeneralDeltaChallenges.AstraWalksGrid
import all GroupOptimization.Digraph.FenceClosure
import GroupOptimization.Digraph.Menger
import Mathlib.Tactic.Linarith

/-! # H.4. Closing at the smaller threshold.
At a vertex on the fence, exterior walks can only visit their distinct endpoints.
Use all columns and connect directly to their ends when no buffer rows are provided.
-/

namespace GroupOptimization.GeneralDeltaIP.AstraWalks

open DirectedPaths FenceClosure

variable {V : Type} {D : Digraph V} {r c m s : ℕ}

private theorem cleanNine [DecidableEq V] {s : ℕ} (F : AlternatingFence D r c)
    (W : Fin s → DirWalk D) (a b : Fin s → Fin c) (ia : Function.Injective a)
    (ib : Function.Injective b) (cong : CongestionAtMost W 9)
    (extra : ExteriorReturns F W ∨ CongestionAtMost W 1) (X : Finset V)
    (hx : X.card*9 < s) : ∃ i, (W i).Avoids X ∧
      (F.cols.paths (a i)).toDirWalk.Avoids X ∧ (F.cols.paths (b i)).toDirWalk.Avoids X := by
  let w (v : V) := Finset.univ.filter fun i ↦ v ∈ (W i).verts
  let c (f : Fin s → Fin _) (v : V) := Finset.univ.filter fun i ↦ v ∈ (F.cols.paths (f i)).verts
  obtain ⟨i,hi⟩ := missed X (fun v ↦ w v ∪ c a v ∪ c b v) (b := 9) (by
    intro v _
    have hw : (w v).card ≤ 9 := cong v
    have ha : (c a v).card ≤ 1 := onePath F.cols a ia v
    have hb : (c b v).card ≤ 1 := onePath F.cols b ib v
    have := Finset.card_union_le (w v) (c a v)
    have := Finset.card_union_le (w v ∪ c a v) (c b v)
    rcases extra with ex | thin
    · by_cases on : F.cols.UsesVertex v
      · let B := Finset.univ.filter fun i ↦ (W i).start = v
        let T := Finset.univ.filter fun i ↦ (W i).finish = v
        have bs : B.card ≤ 1 := Finset.card_le_one_iff.mpr fun i j ↦
          ex.2.1 ((Finset.mem_filter.mp i).2.trans (Finset.mem_filter.mp j).2.symm)
        have ts : T.card ≤ 1 := Finset.card_le_one_iff.mpr fun i j ↦
          ex.2.2.1 ((Finset.mem_filter.mp i).2.trans (Finset.mem_filter.mp j).2.symm)
        have sub : w v ⊆ B ∪ T := by
          intro i hi
          by_cases h : v = (W i).start
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h.symm⟩)
          by_cases e : v = (W i).finish
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,e.symm⟩)
          exact (ex.2.2.2 i v (interior_mem _ (Finset.mem_filter.mp hi).2 h e) (.inr on)).elim
        have small := (Finset.card_le_card sub).trans (Finset.card_union_le B T)
        omega
      have empty (f : Fin s → Fin _) : c f v = ∅ :=
        Finset.eq_empty_of_forall_notMem fun i hi ↦ on ⟨f i,(Finset.mem_filter.mp hi).2⟩
      simpa [empty] using hw
    have few : (w v).card ≤ 1 := thin v
    omega) hx
  refine ⟨i,?_,?_,?_⟩ <;> intro v hv hh <;> apply hi v hh
  · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv⟩))
  · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv⟩))
  · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv⟩)

private theorem throughEnds [DecidableEq V] (L : Window r c m s) (F : AlternatingFence D r c)
    (hm : 1 < m) (W : Fin s → DirWalk D) (X : Finset V) (b a w : Fin s)
    (start : (W w).start = (F.cols.paths (L.col b)).finish)
    (finish : (W w).finish = (F.cols.paths (L.col a)).start)
    (out : ∀ v ∈ (W w).verts, v ∉ L.core F) (cw : (W w).Avoids X)
    (cb : (F.cols.paths (L.col b)).toDirWalk.Avoids X)
    (ca : (F.cols.paths (L.col a)).toDirWalk.Avoids X) :
    WalkAvoiding (L.exterior F hm (raw F W)) (L.bottom F hm b) (L.top F hm a) X := by
  have bot := (F.onCol (L.row (Window.last hm)) (L.col b)).sublist.subset (finish_mem _)
  have top := (F.onCol (L.row (Window.first hm)) (L.col a)).sublist.subset (start_mem _)
  have e := L.lowerRoute F hm W X cb bot (finish_mem _)
    (by rw [finish_pos]; have := List.idxOf_lt_length_of_mem bot; unfold pos; omega)
    le_rfl (.inr ⟨b,rfl⟩)
  have f : L.safeRoute F hm W X (W w).start (W w).finish :=
    walkRoute _ fun u v huv hu hv ↦ ⟨⟨Or.inr ⟨w,huv⟩,Or.inl (out u hu),Or.inl (out v hv)⟩,cw v hv⟩
  rw [start,finish] at f
  have g := L.upperRoute F hm W X ca (start_mem _) top (by rw [start_pos]; omega)
    le_rfl (.inr ⟨a,rfl⟩)
  exact avoiding_of_route (cb _ bot) (e.trans (f.trans g))

private theorem closeNine [Fintype V] [DecidableEq V] {t : ℕ} (ht : 1 ≤ t)
    (hs : 9*((t-1)*(2*t-1)+1) ≤ s) (F : AlternatingFence D r c) (i₀ j₀ : ℕ) (par : i₀%2=0)
    (room : i₀+2*s ≤ r) (width : j₀+s ≤ c)
    (W : Fin s → DirWalk D)
    (endpoints : ∀ i, (W i).start ∈ F.cols.ends ∧ (W i).finish ∈ F.cols.starts)
    (ib : Function.Injective fun i ↦ (W i).start) (ia : Function.Injective fun i ↦ (W i).finish)
    (cong : CongestionAtMost W 9)
    (avoid : (ExteriorReturns F W ∧ c = s ∧ j₀ = 0) ∨
      (CongestionAtMost W 1 ∧ 2*s+2 ≤ i₀ ∧ i₀+2*s+(2*s+2) ≤ r ∧
        ∀ i, ∀ x ∈ (W i).verts, x ∉ CroppedBox F s i₀ j₀)) :
    HasButterflyMinor (F.withReturns W) (CylindricalGrid t) := by
  let q := returnCount t
  let m := middleHeight t
  have hq : 1 ≤ q := Nat.le_add_left _ _
  have hm : 1 < m := by dsimp [m,middleHeight]; omega
  have many : 9*q ≤ s := hs
  have wide : t ≤ q := by
    unfold q returnCount
    have h := Nat.le_mul_of_pos_right (t-1) (show 0 < 2*t-1 by omega)
    omega
  have height : m+4 ≤ 2*s := by unfold m middleHeight; omega
  let L : Window r c m s := {
    row := shiftEmb (i₀+2) (by omega)
    col := shiftEmb j₀ width
    parity := by intro i; change (i₀+2+i.val)%2=i.val%2; omega }
  have row (i : Fin m) : (L.row i).val = i₀+2+i.val := rfl
  have col (j : Fin s) : (L.col j).val = j₀+j.val := rfl
  have sub := L.core_subset_box F (s := s) (i₀ := i₀) (j₀ := j₀)
    (by intro i; change i₀ ≤ (L.row i).val ∧ (L.row i).val < i₀+2*s
        rw [row]; have := i.isLt; omega)
    (by intro j; change j₀ ≤ (L.col j).val ∧ (L.col j).val < j₀+s
        rw [col]; have := j.isLt; omega)
  have sup : L.core F ⊆ {v | F.UsesVertex v} := by
    rintro v ⟨ij,hh | hv⟩
    · exact Or.inl ⟨_,hh.1⟩
    · exact Or.inr ⟨_,hv.1⟩
  have chooseB (i) : ∃ j, (W i).start = (F.cols.paths j).finish := by
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp (endpoints i).1
    exact ⟨j,hj.symm⟩
  have chooseA (i) : ∃ j, (W i).finish = (F.cols.paths j).start := by
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp (endpoints i).2
    exact ⟨j,hj.symm⟩
  choose b hb using chooseB
  choose a ha using chooseA
  have ib' : Function.Injective b := fun i j h ↦ ib ((hb i).trans ((h ▸ hb j).symm))
  have ia' : Function.Injective a := fun i j h ↦ ia ((ha i).trans ((h ▸ ha j).symm))
  let B := Finset.univ.image (L.bottom F hm)
  let T := Finset.univ.image (L.top F hm)
  obtain ⟨U,ubs,uts⟩ := (setMenger (L.exterior F hm (raw F W)) B T q).2 (by
    intro X hx
    obtain ⟨w,cw,ca,cb⟩ := cleanNine F W a b ia' ib' cong
      (avoid.imp And.left And.left) X (by omega)
    rcases avoid with ⟨ext,e,z⟩ | ⟨_,ll,rr,clean⟩
    · have onto (k : Fin c) : ∃ j : Fin s, L.col j = k :=
        ⟨⟨k.val,by omega⟩,Fin.ext (by rw [col,z,Nat.zero_add])⟩
      obtain ⟨u,hu⟩ := onto (b w)
      obtain ⟨v,hv⟩ := onto (a w)
      let low : Fin r := ⟨i₀+2+m,by omega⟩
      let high : Fin r := ⟨i₀,by omega⟩
      have hl (i : Fin m) : L.row i < low := Fin.mk_lt_mk.mpr (by have := i.isLt; omega)
      have hh (i : Fin m) : high < L.row i := Fin.mk_lt_mk.mpr (by omega)
      refine ⟨_,Finset.mem_image_of_mem _ (Finset.mem_univ u),
        _,Finset.mem_image_of_mem _ (Finset.mem_univ v),
        throughEnds L F hm W X u v w (by rw [hu,hb]) (by rw [hv,ha]) ?_ cw
          (by rwa [hu]) (by rwa [hv])⟩
      intro x mem
      by_cases hs' : x = (W w).start
      · rw [hs',hb]
        apply L.below F hm (finish_mem _)
        have lead := Window.colPrior F (hl (Window.last hm)) (j := b w) (finish_mem _) (finish_mem _)
        apply lt_of_lt_of_le lead
        rw [finish_pos]
        have bound := List.idxOf_lt_length_of_mem ((F.onCol low (b w)).sublist.subset (finish_mem _))
        unfold pos; omega
      by_cases he : x = (W w).finish
      · rw [he,ha]
        apply L.above F hm (start_mem _)
        have lead := Window.colPrior F (hh (Window.first hm)) (j := a w) (finish_mem _) (start_mem _)
        exact lt_of_le_of_lt (by rw [start_pos]; exact Nat.zero_le _) lead
      exact fun h ↦ ext.2.2.2 w x (interior_mem _ mem hs' he) (sup h)
    obtain ⟨j,cj⟩ := cleanPath F.cols L.col L.col.injective X (by omega)
    let pl := if L.col j ≤ b w then 0 else 1
    let ph := if a w ≤ L.col j then 0 else 1
    obtain ⟨high,_,hhi,highpar,ch⟩ := cleanRow F (o := 0) (p := ph) (by omega) rfl
      (by dsimp [ph]; split <;> decide) X hx
    obtain ⟨low,hlo,_,lowpar,cl⟩ := cleanRow F (o := i₀+2*s) (p := pl) (by omega)
      (by omega) (by dsimp [pl]; split <;> decide) X hx
    have hl (i : Fin m) : L.row i < low := Fin.mk_lt_mk.mpr (by have := i.isLt; omega)
    have hh (i : Fin m) : high < L.row i := Fin.mk_lt_mk.mpr (by omega)
    refine ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ j),
      _, Finset.mem_image_of_mem _ (Finset.mem_univ j),
      L.bridge F hm W j (b w) (a w) w (hb w) (ha w) ?_ cw cj cb ca low high cl ch hl hh lowpar highpar⟩
    exact fun x mem h ↦ clean w x mem (sub h))
  obtain ⟨tops,bots,it,ibot,starts,ends⟩ := L.port_maps F hm U ubs uts
  obtain ⟨M⟩ := L.boardOfLinkage F hm W U tops bots starts ends
  obtain ⟨N⟩ := boardModel ht (le_refl (middleHeight t))
    (by dsimp [middleHeight]; omega)
    (fun x y ↦ ∃ i, bots i=x ∧ tops i=y) tops bots it ibot (fun i ↦ ⟨i,rfl,rfl⟩)
    (Nat.lt_succ_self _)
  exact (M.comp N).hasButterflyMinor (grid_loopless t)

public theorem closeFence : CloseFence := by
  intro t s ht size
  have h := le_trans (le_max_left ..) size
  intro V _ _ D
  constructor
  · rintro F W ⟨he,ib,ia,hw⟩ cong
    exact closeNine ht h F 0 0 rfl (by omega) (by omega) W he ib ia cong (.inl ⟨⟨he,ib,ia,hw⟩,rfl,rfl⟩)
  · intro r c F i₀ j₀ U par _hupper hlower hc bs ts clean
    apply closeNine ht h F i₀ j₀ par (by omega) hc (fun i ↦ (U.paths i).toDirWalk)
    · intro i
      exact ⟨bs (Finset.mem_image_of_mem _ (Finset.mem_univ i)),
        ts (Finset.mem_image_of_mem _ (Finset.mem_univ i))⟩
    · intro i j he
      change (U.paths i).start = (U.paths j).start at he
      exact unique_row U (start_mem _) (show (U.paths i).start ∈ _ by rw [he]; exact start_mem _)
    · intro i j he
      change (U.paths i).finish = (U.paths j).finish at he
      exact unique_row U (finish_mem _) (show (U.paths i).finish ∈ _ by rw [he]; exact finish_mem _)
    · intro v
      exact (onePath U id Function.injective_id v).trans (by decide)
    · exact Or.inr ⟨fun v ↦ onePath U id Function.injective_id v,_hupper,hlower,fun i v hv ↦ clean v ⟨i,hv⟩⟩

end GroupOptimization.GeneralDeltaIP.AstraWalks
