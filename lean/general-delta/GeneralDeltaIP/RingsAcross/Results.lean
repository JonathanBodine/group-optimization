import GeneralDeltaChallenges.RingsAcross
import GeneralDeltaIP.Rings.Results
import GeneralDeltaIP.TerraceInduced.Results

/-! # Crossing the induced strip and extending its separator -/

namespace GroupOptimization.GeneralDeltaIP.Rings

open WallGraph

theorem upward : Upward := by
  intro E V a b H f U X Y i j w graded live ij start finish B
  rintro ⟨D,K,cut,size,_⟩
  let L := {x | f x < 2*i} \ K
  let R := D ∩ zone f U i j
  have low {x} (lt : f x < 2*i) : x ∈ (L ∪ R) ∪ K := by
    by_cases hk : x ∈ K
    · exact Or.inr hk
    exact Or.inl (Or.inl ⟨lt,hk⟩)
  have middle {x} (hx : x ∈ zone f U i j) (mem : x ∈ D ∪ K) : x ∈ (L ∪ R) ∪ K := by
    rcases mem with hd | hk
    · exact Or.inl (Or.inr ⟨hd,hx⟩)
    exact Or.inr hk
  refine ⟨L ∪ R,K,⟨fun x hx ↦ low (start x hx),?_,?_,?_⟩,size⟩
  · apply Set.disjoint_left.mpr
    rintro x (hl|hr) hy
    · have lt : f x < 2*i := hl.1
      have gt := finish x hy
      omega
    exact (finish x hy).not_ge hr.2.2.2
  · apply Set.disjoint_left.mpr
    rintro x (hl|hr) hk
    · exact hl.2 hk
    exact Set.disjoint_left.mp cut.apart hr.1 hk
  intro x hx y adj
  obtain ⟨e,he,edge⟩ := (Terrace.adjacent a b H x y).mp adj
  have info : y ∈ U ∧ ∀ k, f x < 2*k → f y ≤ 2*k := by
    rcases edge with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨(live e he).2,fun k ↦ (graded e he k).1⟩
    exact ⟨(live e he).1,fun k ↦ (graded e he k).2⟩
  by_cases lt : f y < 2*i
  · exact low lt
  have lo := le_of_not_gt lt
  rcases hx with hl | ⟨hd,hx⟩
  · have eq := le_antisymm (info.2 i hl.1) lo
    exact middle ⟨info.1,lo,by omega⟩ (cut.side ⟨eq,info.1⟩)
  have below : f x < 2*j := lt_of_le_of_ne hx.2.2
    (fun eq ↦ Set.disjoint_left.mp cut.far hd ⟨eq,hx.1⟩)
  have hy : y ∈ zone f U i j := ⟨info.1,lo,info.2 j below⟩
  refine middle hy (cut.stop x hd y ((Terrace.adjacent a b B x y).mpr ⟨e,⟨he,?_⟩,edge⟩))
  rcases edge with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨hx,hy⟩
  exact ⟨hy,hx⟩

theorem across : Across := by
  intro E V a b H f U i j graded rows B
  have eq {x k l} (hk : x ∈ slice f U k) (hl : x ∈ slice f U l) : k = l := by
    have a : f x = 2*k := hk.1
    have b : f x = 2*l := hl.1
    omega
  refine ⟨slice f U '' Set.Icc i j,⟨?_,?_,?_⟩,?_⟩
  · rintro _ ⟨k,_,rfl⟩ _ ⟨l,_,rfl⟩ ne
    exact Set.disjoint_left.mpr fun _ hk hl ↦ ne (congrArg (slice f U) (eq hk hl))
  · rintro _ ⟨k,⟨lo,hi⟩,rfl⟩
    apply (Terrace.restricted a b B _).mpr
    refine Terrace.lift a b H _ _ ?_ (rows k lo hi).2
    rintro x ⟨(level : f x = 2*k),xu⟩
    exact ⟨xu,by omega,by omega⟩
  · rintro S ⟨whole,⟨x,⟨(hx : f x = 2*i),xu⟩,xs⟩,⟨y,⟨(hy : f y = 2*j),_⟩,ys⟩⟩
      _ ⟨k,⟨lo,hi⟩,rfl⟩
    have tied := (Terrace.restricted a b B S).mp whole
    have full := tied.more (show B ⊆ H from fun _ he ↦ he.1)
    obtain ⟨z,hz,zs⟩ := intermediate a b H f graded S full x xs y ys k (by omega) (by omega)
    refine ⟨z,⟨hz,?_⟩,zs⟩
    rcases Terrace.spread a b B S tied with single | sub
    · exact single xs zs ▸ xu
    rcases sub zs with ⟨e,he,rfl⟩ | ⟨e,he,rfl⟩
    · exact he.2.1.1
    exact he.2.2.1
  have inj : Set.InjOn (slice f U) (Set.Icc i j) := by
    intro k hk l _ same
    obtain ⟨x,hx⟩ := (rows k hk.1 hk.2).1
    exact eq hx (same ▸ hx)
  rw [inj.ncard_image,← Finset.coe_Icc,Set.ncard_coe_finset,Nat.card_Icc]

end GroupOptimization.GeneralDeltaIP.Rings
