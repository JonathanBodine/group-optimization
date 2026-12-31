import GeneralDeltaIP.SectorsDraw.Basic

/-! # A circuit following all four sectors in order -/

namespace GroupOptimization.GeneralDeltaIP.Sectors

open WallGraph Rooms DrawingProof

theorem draw_of : Label → Glue → Draw := by
  intro label glue E V a b H Q frame
  obtain ⟨b₀,hb₀,a₁,ha₁,link₀⟩ := frame.link 0
  obtain ⟨b₁,hb₁,a₂,ha₂,link₁⟩ := frame.link 1
  obtain ⟨b₂,hb₂,a₃,ha₃,link₂⟩ := frame.link 2
  obtain ⟨b₃,hb₃,a₀,ha₀,link₃⟩ := frame.link 3
  obtain ⟨k₀,p₀,w₀,s₀,t₀,h₀⟩ := travel a b H (Q 0) (frame.tied 0) a₀ ha₀ b₀ hb₀
  obtain ⟨k₁,p₁,w₁,s₁,t₁,h₁⟩ := travel a b H (Q 1) (frame.tied 1) a₁ ha₁ b₁ hb₁
  obtain ⟨k₂,p₂,w₂,s₂,t₂,h₂⟩ := travel a b H (Q 2) (frame.tied 2) a₂ ha₂ b₂ hb₂
  obtain ⟨k₃,p₃,w₃,s₃,t₃,h₃⟩ := travel a b H (Q 3) (frame.tied 3) a₃ ha₃ b₃ hb₃
  have first := glue (fromWalk w₀ s₀ t₀) (fromWalk w₁ s₁ t₁)
    ((frame.sep (show (0 : Fin 4) ≠ 1 by decide)).mono h₀ h₁) link₀
  have second := glue (fromWalk w₂ s₂ t₂) (fromWalk w₃ s₃ t₃)
    ((frame.sep (show (2 : Fin 4) ≠ 3 by decide)).mono h₂ h₃) link₂
  have dis : Disjoint (Set.range (Fin.append p₀ p₁)) (Set.range (Fin.append p₂ p₃)) := by
    rw [appendRange,appendRange,Set.disjoint_union_left,Set.disjoint_union_right,
      Set.disjoint_union_right]
    exact ⟨⟨(frame.sep (by decide : (0 : Fin 4) ≠ 2)).mono h₀ h₂,
      (frame.sep (by decide : (0 : Fin 4) ≠ 3)).mono h₀ h₃⟩,
      (frame.sep (by decide : (1 : Fin 4) ≠ 2)).mono h₁ h₂,
      (frame.sep (by decide : (1 : Fin 4) ≠ 3)).mono h₁ h₃⟩
  have row := glue first second dis link₁
  let N := (k₀+1+(k₁+1)) + (k₂+1+k₃)
  let z := Fin.append (Fin.append p₀ p₁) (Fin.append p₂ p₃)
  obtain ⟨e,loop⟩ := label (n := N) z (by unfold N; omega) row.inj (close (n := N) row link₃)
  let k : Fin 4 → ℕ := ![k₀,k₁,k₂,k₃]
  let p : ∀ i : Fin 4, Fin (k i + 1) → V :=
    Fin.cons p₀ (Fin.cons p₁ (Fin.cons p₂ (Fin.cons p₃ (fun i ↦ Fin.elim0 i))))
  let d : Fin 4 → ℕ := ![0,k₀+1,k₀+1+(k₁+1),k₀+1+(k₁+1)+(k₂+1)]
  refine ⟨N,z,e,build (p := p) frame ?_ loop ?_ d ?_ ?_⟩
  · intro i
    fin_cases i
    · exact h₀
    · exact h₁
    · exact h₂
    exact h₃
  · unfold z
    rw [appendRange,appendRange,appendRange]
    rintro v ((h|h)|(h|h))
    · exact Set.mem_iUnion.mpr ⟨0,h⟩
    · exact Set.mem_iUnion.mpr ⟨1,h⟩
    · exact Set.mem_iUnion.mpr ⟨2,h⟩
    exact Set.mem_iUnion.mpr ⟨3,h⟩
  · apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    fin_cases i <;> simp [d]
  intro i
  fin_cases i
  · refine ⟨fun j ↦ (j.castAdd (k₁+1)).castAdd (k₂+1+(k₃+1)),?_,?_⟩
    · exact fun j ↦ (zero_add j.val).symm
    intro j
    exact (Fin.append_left ..).trans (Fin.append_left ..)
  · refine ⟨fun j ↦ (j.natAdd (k₀+1)).castAdd (k₂+1+(k₃+1)),fun _ ↦ rfl,?_⟩
    intro j
    exact (Fin.append_left ..).trans (Fin.append_right ..)
  · refine ⟨fun j ↦ (j.castAdd (k₃+1)).natAdd (k₀+1+(k₁+1)),fun _ ↦ rfl,?_⟩
    intro j
    exact (Fin.append_right ..).trans (Fin.append_left ..)
  refine ⟨fun j ↦ (j.natAdd (k₂+1)).natAdd (k₀+1+(k₁+1)),?_,?_⟩
  · exact fun j ↦ (add_assoc (k₀+1+(k₁+1)) (k₂+1) j.val).symm
  intro j
  exact (Fin.append_right ..).trans (Fin.append_right ..)

end GroupOptimization.GeneralDeltaIP.Sectors
