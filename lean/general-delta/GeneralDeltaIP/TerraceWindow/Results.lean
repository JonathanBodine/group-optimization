import GeneralDeltaChallenges.TerraceWindow

/-! # A strip avoiding the observed edges and the prescribed contacts -/

namespace GroupOptimization.GeneralDeltaIP.Terrace

open WallGraph

theorem clearBand : ClearBand := by
  intro E V _ G S f Q s n w size room
  let r := 2*w+2
  let bucket (x : V) := (f x - 1) / r
  let T := (bucket ∘ G.a) '' Q ∪ (bucket ∘ G.b) '' Q
  have few : T.ncard ≤ 2*s := by
    rw [two_mul]
    exact (Set.ncard_union_le _ _).trans
      (Nat.add_le_add (le_trans Set.ncard_image_le size) (le_trans Set.ncard_image_le size))
  have missing : ¬ Set.range (Fin.val : Fin (2*s+1) → ℕ) ⊆ T := by
    intro sub
    have fin : T.Finite := Set.Finite.union (Q.toFinite.image _) (Q.toFinite.image _)
    have le := (Set.ncard_le_ncard sub fin).trans few
    rw [Set.ncard_range_of_injective Fin.val_injective,Nat.card_fin] at le
    omega
  obtain ⟨_,⟨k,rfl⟩,miss⟩ := Set.not_subset.mp missing
  have pos : 0 < r := by unfold r; omega
  have bound : (k.val+1)*r < n := (Nat.mul_le_mul_right r k.isLt).trans_lt room
  have hit {x} (hx : x ∈ active f (k.val*r+1) ((k.val+1)*r)) : bucket x = k.val := by
    obtain ⟨lo,hi⟩ := hx
    have top : f x - 1 < (k.val+1)*r := by omega
    exact le_antisymm (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul pos).mpr top))
      ((Nat.le_div_iff_mul_le pos).mpr (by omega))
  refine ⟨k.val*r+1,(k.val+1)*r,Nat.succ_pos _,?_,bound,?_,?_⟩
  · rw [Nat.add_mul,one_mul]
    omega
  · rw [Nat.add_mul,one_mul]
    change r ≤ _
    omega
  apply Set.disjoint_left.mpr
  rintro e he ⟨_,ha|hb⟩
  · exact miss (.inl ⟨e,he,hit ha⟩)
  exact miss (.inr ⟨e,he,hit hb⟩)

theorem window : Terrace.Window := by
  intro E V M G S H p U f o i j n margin high pos low A B
  have eq : A ∪ B = touches G S f i j := by
    ext e
    simp only [A,B,horizontal,vertical,Set.mem_union,Set.mem_inter_iff,Set.mem_sdiff]
    tauto
  have ends (e) (he : e ∈ A) : G.a e ∈ active f i j ∧ G.b e ∈ active f i j := by
    have same : G.a e ∈ active f i j ↔ G.b e ∈ active f i j := by
      simp only [active,Set.mem_ofPred_eq,he.2.2]
    exact he.1.2.elim (fun h ↦ ⟨h,same.mp h⟩) (fun h ↦ ⟨same.mpr h,h⟩)
  have inside : vertices G.a G.b A ⊆ active f i j := by
    rintro _ (⟨e,he,rfl⟩|⟨e,he,rfl⟩)
    · exact (ends e he).1
    exact (ends e he).2
  refine ⟨⟨?_,?_,?_⟩,Set.disjoint_left.mpr (fun _ ha hb ↦ hb.2 ha.2),eq⟩
  · rw [eq]
    exact fun _ h ↦ h.1
  · apply Set.disjoint_left.mpr
    intro x hx rim
    obtain ⟨l,r⟩ := inside hx
    rcases margin.border rim with rfl | hz
    · omega
    have := hz.2
    omega
  intro a ha
  have := (inside ha).2
  have := margin.roots a
  omega

end GroupOptimization.GeneralDeltaIP.Terrace
