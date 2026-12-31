import GeneralDeltaChallenges.RepairLift
import GeneralDeltaIP.RepairBasics.Results

/-! # Transporting short representatives across a basis exchange -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PairRepair

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block

variable {I J E M : Type} {U V W L Q : Space I} {A B C D F G K O P S T : Set I}
    {x y z : Bits I} {m n r s t : ℕ}

variable {i j : I}

theorem bit_one {a : ZMod 2} (h : a ≠ 0) : a = 1 :=
  (by decide : ∀ b : ZMod 2, b ≠ 0 → b = 1) _ h

theorem size_le [Fintype I] (h : support x ∩ O ⊆ A) : size O x ≤ A.ncard :=
  Set.ncard_le_ncard h

theorem size_add [Fintype I] (O : Set I) (x y : Bits I) :
    size O (x + y) ≤ size O x + size O y := by
  refine (size_le ?_).trans (Set.ncard_union_le (support x ∩ O) (support y ∩ O))
  rintro a ⟨live,ha⟩
  by_cases hit : x a = 0
  · exact .inr ⟨fun h ↦ live (by simp [hit,h]),ha⟩
  exact .inl ⟨hit,ha⟩

theorem size_sub [Fintype I] (O : Set I) (x y : Bits I) :
    size O (x - y) ≤ size O x + size O y := by
  refine (size_le ?_).trans (Set.ncard_union_le (support x ∩ O) (support y ∩ O))
  rintro a ⟨live,ha⟩
  by_cases hit : x a = 0
  · exact .inr ⟨fun h ↦ live (by simp [hit,h]),ha⟩
  exact .inl ⟨hit,ha⟩

theorem Lift.atom (l : Lift U K V) (h : Atom V K x) : Atom U K x := by
  refine ⟨l.1 h.1,h.2.1,?_⟩
  intro y hy nz sub
  obtain ⟨z,hz,eq⟩ := l.2.2 y hy
  have nz' : ¬zeroOn K z := fun a ↦ nz (fun i hi ↦ (eq i hi).trans (a i hi))
  have sub' : support z ∩ K ⊆ support x ∩ K :=
    fun a ha ↦ sub ⟨fun e ↦ ha.1 ((eq a ha.2).symm.trans e),ha.2⟩
  exact fun i hi ↦ (eq i hi).trans (h.2.2 z hz nz' sub' i hi)

theorem frame_of_chart (sub : B ⊆ K) (c : chart V B) : Frame V K B := by
  refine ⟨sub,c.2,le_antisymm ?_ (cut_sub le_rfl sub)⟩
  intro x hx
  obtain ⟨hv,hz⟩ := mem_cut.mp hx
  rw [c.1 _ hv hz]
  exact Submodule.zero_mem _

theorem short_of_twice [Fintype I] (s : ShortReps U O K m) (h : Large (center U K) O (3*m))
    (hx : Atom U K x) (small : size O x ≤ 2*m) : size O x ≤ m := by
  obtain ⟨y,hy,eq,le⟩ := s x hx
  have pin : x - y ∈ center U K := mem_cut.mpr
    ⟨U.sub_mem hx.1 hy,fun i hi ↦ sub_eq_zero.mpr (eq i hi)⟩
  have same : x - y = 0 := by
    by_contra ne
    have := size_sub O x y
    have := h _ pin ne
    omega
  rw [sub_eq_zero.mp same]
  exact le

theorem shortFrame_swap [Fintype I] (swap : SwapFrame) (fr : FrameAtom)
    (s : ShortReps U O K m) (h : Large (center U K) O (3*m))
    (l : Lift U K V) (base : ShortFrame V O K m B)
    (hi : i ∈ B) (rx : release V B i x) (hj : j ∈ K) (nj : j ∉ B) (hit : x j ≠ 0) :
    ShortFrame V O K m (insert j (B \ {i})) := by
  obtain ⟨ch,swapunit⟩ := swap V B base.2.1 i hi x rx j nj hit
  have sub := Set.insert_subset hj (Set.sdiff_subset.trans base.1 : B \ {i} ⊆ K)
  refine ⟨sub,ch,?_⟩
  intro k hk y ry
  have small := base.2.2 i hi x rx
  apply short_of_twice s h (l.atom (fr _ _ _ (frame_of_chart sub ch) k hk y ry))
  rcases Set.mem_insert_iff.mp hk with eq | hk'
  · subst k
    have new : release V (insert j (B \ {i})) j x := by
      refine ⟨rx.1,?_⟩
      rintro a (rfl | ha)
      · simp [bit_one hit]
      have diff : a ≠ j := fun e ↦ nj (e ▸ ha.1)
      rw [rx.2 a ha.1,ite_eq_right (show a ≠ i from ha.2),ite_eq_right diff]
    have eq := ch.1.agree ry.1 new.1 (fun a ha ↦ (ry.2 a ha).trans (new.2 a ha).symm)
    rw [eq]
    omega
  rcases swapunit k hk y ry with rfl | old | both
  · omega
  · have := base.2.2 k hk'.1 y old
    omega
  have := base.2.2 k hk'.1 _ both
  have bound := size_sub O (y+x) x
  rw [add_sub_cancel_right] at bound
  omega

end GroupOptimization.GeneralDeltaIP.PairRepair
