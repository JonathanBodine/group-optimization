import GroupOptimization.CongruencySubmodular.Offers.Depth
import GroupOptimization.Local.SharpLocal

noncomputable section
namespace GroupOptimization.CongruencySubmodular.Offers.Blocks

open GroupOptimization.Positive Local.Prime GroupSFM Tables Finset
open scoped Classical

variable {G R : Type} [AddCommGroup G] [Zero R] {n d k : ℕ}
variable (v : Fin k × Fin d ≃ Fin n) (g : Fin k → G)

def bits (j : Fin k) (X : Finset (Fin n)) (i : Fin d) : ℕ :=
  (X ∩ ([v (j,i)] : List _).toFinset).card

def row (j : Fin k) (x : Fin d → ℕ) : Row G R d :=
  ⟨x,if x = 0 then 0 else g j,[(g j,0)]⟩

def rows (j : Fin k) : Finset (Fin d → ℕ) :=
  univ.image (bits v j)

def block (j : Fin k) : Tables.Table (Fin n) G R d :=
  ⟨fun i ↦ [v (j,i)], (rows v j).toList.map (row g j)⟩

theorem member (j : Fin k) (X : Finset (Fin n)) :
    row g (R := R) j (bits v j X) ∈ (block v g j).rows :=
  List.mem_map_of_mem (mem_toList.mpr (mem_image_of_mem _ (mem_univ X)))

theorem wellFormed [Preorder R] (j : Fin k) : (block v g (R := R) j).Valid univ := by
  refine ⟨?_,?_,fun X _ ↦ ⟨_,member v g j X,rfl⟩,?_⟩
  · intro i
    refine ⟨by simp [block],fun X _ ↦ ?_⟩
    by_cases hx : v (j,i) ∈ X
    · exact ⟨1,by simp [block,inter_singleton_of_mem hx]⟩
    · exact ⟨0,by simp [block,inter_singleton_of_notMem hx]⟩
  · simpa [block,List.map_map,Function.comp_def,row] using (rows v j).nodup_toList
  · intro r hr
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hr
    obtain ⟨X,_,rfl⟩ := mem_image.mp (mem_toList.mp hx)
    constructor
    · intro i
      simpa [block,row,bits] using card_le_card (inter_subset_right (s₁ := X) (s₂ := {v (j,i)}))
    · intro a ha
      obtain rfl := List.mem_singleton.mp ha
      exact le_rfl

def quiet (j : Fin k) (X : Finset (Fin n)) := ∀ i, v (j,i) ∉ X

theorem zero_iff (j : Fin k) (X : Finset (Fin n)) : bits v j X = 0 ↔ quiet v j X := by
  simp [funext_iff,bits,quiet,inter_singleton]

theorem available (j : Fin k) (X : Finset (Fin n)) (w : G × R) :
    (block v g j).Offers X w ↔ w = (g j,0) ∨ quiet v j X ∧ w = (0,0) := by
  have aux : (block v g j).Offers X w ↔
      w ∈ ((row (R := R) g j (bits v j X)).defaultLabel, (0 : R)) :: [(g j,0)] := by
    constructor
    · rintro ⟨r,hr,he,ho⟩
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp hr
      change x = bits v j X at he
      subst x
      exact ho
    · exact fun h ↦ ⟨_,member v g j X,rfl,h⟩
  rw [aux]
  by_cases h : quiet v j X <;> simp [row,zero_iff,h,or_comm]

theorem defaults : DefaultZero 0 (block v g (R := ℝ)) := by
  refine ⟨fun _ ↦ 0,fun j ↦ ⟨_,member v g j ∅,?_,?_⟩,by simp⟩
  · exact (zero_iff v j ∅).mpr (by simp [quiet])
  · simp [row,zero_iff,quiet]

theorem forced (hf : ZeroFree univ g) (X : Finset (Fin n)) (w : Choices G R k)
    (hw : ∀ j, (block v g j).Offers X (w j)) (hz : total 0 0 X w = 0) :
    X = ∅ ∧ ∀ j, w j = (0,0) := by
  have offer j := (available v g j X (w j)).mp (hw j)
  let T := univ.filter fun j ↦ (w j).1 ≠ 0
  have hT : (∑ j ∈ T, g j) = 0 := by
    have hv : (∑ j, (w j).1) = 0 := by simpa [total] using hz
    rw [← hv]
    trans ∑ j ∈ T, (w j).1
    · apply sum_congr rfl
      intro j hj
      rcases offer j with h|⟨_,h⟩
      · rw [h]
      · exact ((mem_filter.mp hj).2 (by rw [h])).elim
    · exact sum_subset (subset_univ _) fun j hj hn ↦
        of_not_not (fun he ↦ hn (mem_filter.mpr ⟨hj, he⟩))
  have extra (j) : quiet v j X ∧ w j = (0,0) := by
    have h0 : (w j).1 = 0 := by
      by_contra hne
      exact hf _ (subset_univ T) ⟨j, mem_filter.mpr ⟨mem_univ _, hne⟩⟩ hT
    apply (offer j).resolve_left
    intro he
    apply hf _ (subset_univ {j}) (singleton_nonempty j)
    rw [sum_singleton]
    rw [he] at h0
    exact h0
  refine ⟨eq_empty_of_forall_notMem ?_,fun j ↦ (extra j).2⟩
  intro x
  obtain ⟨⟨j,i⟩,rfl⟩ := v.surjective x
  exact (extra j).1 i

end GroupOptimization.CongruencySubmodular.Offers.Blocks
