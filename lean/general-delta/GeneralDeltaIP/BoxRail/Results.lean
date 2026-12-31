import GeneralDeltaChallenges.BoxJump
import GeneralDeltaIP.BoxRect.Results

/-! # Connecting each column band across the omitted rows -/

namespace GroupOptimization.GeneralDeltaIP.BoxGrid

open Grid Interior Relations

variable {n p : ℕ} {R C : Bands n p} {h : Fin p → Fin (n+1)}

/-- An interval inside a row band contains no stop other than that band's. -/
private theorem unique_stop (stops : Stops R h) {i : Fin p} {r s : Fin (n+1)}
    (lo : R.In i r) (hi : R.In i s) (l : Fin (n+1)) (hl : l ∈ Set.range h)
    (a : r ≤ l) (b : l ≤ s) : l = h i := by
  obtain ⟨k,rfl⟩ := hl
  rcases lt_trichotomy k i with lt|eq|lt
  · have gap := R.apart _ _ lt
    have := (stops k).2
    have := lo.1
    omega
  · rw [eq]
  have gap := R.apart _ _ lt
  have := (stops k).1
  have := hi.2
  omega

private theorem across_row {j : Fin p} {x : Bits (Vertex n)}
    (cons : Consecutive (rail C h j) x) (c : Fin (n+1)) (hc : C.In j c)
    (v : Vertex n) (hv : v ∈ rail C h j) : x v = x (v.1,c) := by
  apply propagate _ _ cons v (v.1,c) (.inl rfl)
  intro u l r b t
  simp only [min_self,max_self] at l r
  refine ⟨(le_antisymm r l).symm ▸ hv.1,?_⟩
  have col := hv.2
  simp only [Bands.In,Fin.le_def,Fin.val_min,Fin.val_max] at hc col b t ⊢
  omega

theorem railConnected_of_skip (sk : Skip) : RailConnected := by
  intro E n p a z R C h ord stops jumps j x edges v hv w hw
  let c : Fin (n+1) := ⟨C.lo j,Nat.lt_succ_of_le ((C.order j).trans (C.valid j))⟩
  have hc : C.In j c := ⟨le_rfl,C.order j⟩
  have cons := consecutive_of_edges a z (rail C h j) x ord edges
  have row := across_row cons c hc
  let y : Bits (Fin (n+1)) := fun i ↦ x (i,c)
  have same : ∀ i ∉ Set.range h, y i = y 0 := by
    apply sk
    · rintro ⟨i,eq⟩
      have pos := (stops i).1
      rw [eq,Fin.val_zero] at pos
      omega
    · intro r s hr hs adj
      exact cons (r,c) ⟨hr,hc⟩ (s,c) ⟨hs,hc⟩ (.inr ⟨rfl,.inl adj⟩)
    rintro _ ⟨i,rfl⟩
    obtain ⟨u,t,e,join,ru,rt,cu,ct,lt,gt⟩ := jumps i j
    have only := unique_stop stops ru rt
    have ut := lt.le.trans gt.le
    have hu : u ∈ rail C h j := ⟨fun hit ↦ lt.ne (only _ hit le_rfl ut),cu⟩
    have ht : t ∈ rail C h j := ⟨fun hit ↦ gt.ne' (only _ hit ut le_rfl),ct⟩
    refine ⟨u.1,t.1,lt,gt,(row u hu).symm.trans (Eq.trans ?_ (row t ht)),only⟩
    rcases join with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact edges _ hu ht
    exact (edges _ ht hu).symm
  exact ((row v hv).trans (same _ hv.1)).trans ((row w hw).trans (same _ hw.1)).symm

end GroupOptimization.GeneralDeltaIP.BoxGrid
