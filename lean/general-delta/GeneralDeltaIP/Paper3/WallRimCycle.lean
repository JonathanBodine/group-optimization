import GeneralDeltaChallenges.Paper3WallPlacement
import GeneralDeltaIP.Paper3.WallRimScene

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S3.WallRim

open Relations WallGraph Angular Carve Rooms Sectors Rectangle Scenery
open scoped Classical


variable {E V I : Type} {a b : E → V} {H : Set E} {A U : Set V} {n : ℕ}
    {y : Fin (n+1) → V} {e : Fin (n+1) → E}

/-- The graph H labels the open disk, including any edges meeting
the boundary at their ends. Append the actual cycle along the gaps. -/
def WithRim (K : Scene I V) (y : Fin (n+1) → V) :=
  ∃ (G : Scene I V) (g : Fin (n+1) → I),
    total G = total K ∧ G.a = K.a ∧ G.b = K.b ∧ G.rim = Set.range y ∧
    2 ≤ n ∧ Loop G.a G.b G.graph y g ∧
    Tied G.a G.b G.graph (vertices G.a G.b G.graph) ∧ G.graph = K.graph ∪ Set.range g ∧
    Disjoint K.graph (Set.range g)

theorem actual {G K : Scene I V} (loop : Loop a b H y e)
    (large : 2 ≤ n) (sub : closed y A ⊆ U) (apart : Disjoint A (Set.range y))
    (dis : Disjoint U G.rim) (same : Torso.Agrees G.a G.b G.graph U a b H)
    (ka : K.a = G.a) (kb : K.b = G.b) (tot : total K = total G)
    (kg : K.graph = Carve.fringe G.a G.b G.graph A)
    (ends : vertices K.a K.b K.graph ⊆ closed y A)
    (access : Rural.Feeds K.a K.b K.graph (closed y A) (Set.range y)) :
    WithRim K y := by
  have cyclic (i : Fin (n+1)) : Adj G.a G.b G.graph (y i) (y (finRotate _ i)) := by
    have diff : i ≠ finRotate _ i := by
      intro eq
      have h := congrArg Fin.val eq
      cases i using Fin.lastCases <;> simp at h
      omega
    exact (same _ (sub (.inr (Set.mem_range_self _))) _ (loop.points.ne diff)).mpr
      ⟨e i,loop.sub (Set.mem_range_self _),loop.join i⟩
  obtain ⟨g,rim⟩ := label y large loop.points cyclic
  have rimEnds : ∀ i ∈ Set.range g, G.a i ∈ Set.range y ∧ G.b i ∈ Set.range y := by
    rintro _ ⟨i,rfl⟩
    rcases rim.join i with ⟨ha,hb⟩|⟨ha,hb⟩ <;> rw [ha,hb] <;>
      exact ⟨Set.mem_range_self _,Set.mem_range_self _⟩
  have diff : Disjoint K.graph (Set.range g) := by
    rw [kg]
    apply Set.disjoint_left.mpr
    rintro i ⟨_,ha|hb⟩ h
    · exact Set.disjoint_left.mp apart ha (rimEnds i h).1
    exact Set.disjoint_left.mp apart hb (rimEnds i h).2
  have inG : K.graph ⊆ G.graph := by rw [kg]; exact fun _ h ↦ h.1
  rw [ka,kb] at ends access
  have retained : K.graph ∪ Set.range g ⊆ complete G.a G.b G.graph (closed y A) := by
    rintro i (h|h)
    · exact ⟨inG h,ends (.inl ⟨i,h,rfl⟩),ends (.inr ⟨i,h,rfl⟩)⟩
    exact ⟨rim.sub h,.inr (rimEnds i h).1,.inr (rimEnds i h).2⟩
  obtain ⟨J,eq,r,ja,jb,jg⟩ := retain G A (Set.range y) _ (dis.mono_left
    (Set.subset_union_left.trans sub)) (Set.range_nonempty y) (by rw [kg]; exact Set.subset_union_left)
    retained
  refine ⟨J,g,eq.trans tot.symm,ja.trans ka.symm,jb.trans kb.symm,r,large,?_,?_,jg,diff⟩
  · rw [ja,jb,jg]
    exact ⟨rim.points,rim.labels,Set.subset_union_right,rim.join⟩
  rw [ja,jb,jg]
  apply graphTied (y := y) (e := g) ⟨rim.points,rim.labels,Set.subset_union_right,rim.join⟩
    Set.subset_union_left _ access
  rintro _ (⟨i,hi,rfl⟩|⟨i,hi,rfl⟩)
  · exact (retained hi).2.1
  exact (retained hi).2.2

end GroupOptimization.GeneralDeltaIP.Paper.S3.WallRim
