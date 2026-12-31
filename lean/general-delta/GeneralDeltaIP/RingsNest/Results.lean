import GeneralDeltaChallenges.RingsTails
import GeneralDeltaIP.Rings.Results
import GeneralDeltaIP.TerraceInduced.Results

/-! # Intermediate height rings form a nest -/

namespace GroupOptimization.GeneralDeltaIP.Rings

theorem nest : Nest := by
  intro E V I a b H f p Y i j t graded gap outer inner tied
  have level (k : Fin t) (x) (hx : x ∈ list f i k) : f x = 2*(i+k.val+1) := hx
  constructor
  · intro k l ne
    apply Set.disjoint_left.mpr
    intro x hk hl
    have eq := (level k x hk).symm.trans (level l x hl)
    omega
  · intro k
    exact (Terrace.restricted a b H _).mpr (tied (i+k.val+1) (by omega) (by omega))
  · intro k
    apply Set.disjoint_left.mpr
    rintro _ hk ⟨x,rfl⟩
    have hi := level k _ hk
    have lo := outer x
    omega
  · intro k
    apply Set.disjoint_left.mpr
    intro x hk hy
    have lo := level k _ hk
    have hi := inner x hy
    omega
  intro k A connected left right
  have low : ∃ x ∈ A, f x ≤ 2*(i+k.val+1) := by
    rcases left with ⟨_,⟨x,rfl⟩,hx⟩ | ⟨l,lt,x,hl,hx⟩
    · have bound := outer x
      exact ⟨_,hx,by omega⟩
    exact ⟨x,hx,by rw [level l x hl]; omega⟩
  have high : ∃ y ∈ A, 2*(i+k.val+1) ≤ f y := by
    rcases right with ⟨y,hy,ha⟩ | ⟨l,gt,y,hl,ha⟩
    · have bound := inner y hy
      exact ⟨y,ha,by omega⟩
    exact ⟨y,ha,by rw [level l y hl]; omega⟩
  obtain ⟨x,hx,lo⟩ := low
  obtain ⟨y,hy,hi⟩ := high
  exact intermediate a b H f graded A ((Terrace.restricted a b H A).mp connected)
    x hx y hy (i+k.val+1) lo hi

end GroupOptimization.GeneralDeltaIP.Rings
