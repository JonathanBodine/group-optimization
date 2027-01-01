import GeneralDeltaIP.AstraDisk.Tent

/-! # Boundary-rooted polygonal fans of any finite degree -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Metric
open scoped Classical OnePoint

variable {a b c x y z : Sphere} {A B C D E X P Q R T U V W : Set Sphere}
    {Y F : Sphere → Set Sphere} {G H : Set Sphere → Set Sphere}

lemma pitch (fin : X.Finite) (p : PDomain U)
    (inc : X ⊆ frontier U) (hx : x ∈ frontier U) (off : x ∉ X) :
    ∃ Y, Tent X x U Y := by
  suffices aux : ∀ n : ℕ, ∀ {X U : Set Sphere}, X.Finite → X.ncard < n →
      PDomain U → X ⊆ frontier U → x ∈ frontier U → x ∉ X → ∃ Y, Tent X x U Y from
    aux _ fin (Nat.lt_succ_self _) p inc hx off
  intro n
  induction n with
  | zero => intros; omega
  | succ n ih =>
    intro X U hf lim u sub xu no
    rcases X.eq_empty_or_nonempty with e|⟨z,m⟩
    · exact ⟨fun _ ↦ ∅,by constructor <;> simp [e]⟩
    have ne : x ≠ z := fun e ↦ no (e.symm ▸ m)
    obtain ⟨A,q,a,s⟩ := u.1.crosscut u.2.1 u.2.2 xu (sub m) ne
    obtain ⟨V,W,l,xv,_,xw,_⟩ := u.split xu (sub m) ne a q s
    let B := (X \ {z}) ∩ frontier V
    let D := (X \ {z}) ∩ frontier W
    have miss : Disjoint (X \ {z}) A := by
      apply Set.disjoint_left.mpr
      rintro w ⟨hw,off⟩ wa
      rcases Rib.other u (show Rib x z U A from ⟨q,a,s⟩) (sub hw) wa with e|e
      · exact no (e ▸ hw)
      exact off e
    have union : B ∪ D = X \ {z} := by
      unfold B D
      rw [← inter_union_distrib_left,l.boundary]
      exact inter_eq_left.mpr (fun _ h ↦ .inr (sub h.1))
    have dis : Disjoint B D := by
      apply Set.disjoint_left.mpr
      intro y b d
      exact Set.disjoint_left.mp miss b.1 (l.meet.le ⟨b.2,d.2⟩)
    have less : ∀ T ⊆ X \ {z}, T.ncard < n := by
      intro T st
      exact (ncard_lt_ncard ⟨st.trans sdiff_subset,fun h ↦ (st (h m)).2 rfl⟩ hf).trans_le
        (Nat.le_of_lt_succ lim)
    obtain ⟨Y,g⟩ := ih ((hf.sdiff).inter_of_left _) (less B inter_subset_left)
      l.left inter_subset_right xv (fun b ↦ no b.1.1)
    obtain ⟨F,h⟩ := ih ((hf.sdiff).inter_of_left _) (less D inter_subset_left)
      l.right inter_subset_right xw (fun d ↦ no d.1.1)
    obtain ⟨Z,k,middle⟩ := Tent.merge u g h (union.le.trans (sdiff_subset.trans sub)) dis
      l.subLeft l.subRight l.split.apart
    rw [union] at k middle
    have cover : insert z (X \ {z}) = X := by rw [insert_sdiff_singleton,insert_eq_of_mem m]
    have next := Tent.insert u k (cover.le.trans sub) (fun h ↦ h.2 rfl)
      (show Rib x z U A from ⟨q,a,s⟩) (fun y hy ↦ Set.disjoint_left.mpr
        fun _ hw ↦ (l.split.cover.le (middle y hy hw)).2)
    rwa [cover] at next

end GroupOptimization.GeneralDeltaIP.Astra.Disk
