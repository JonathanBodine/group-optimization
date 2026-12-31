import GeneralDeltaChallenges.Fences
import GeneralDeltaIP.WallGraphSector.Results

/-! # Nested banks and the connected layer between successive banks -/

namespace GroupOptimization.GeneralDeltaIP.Fences

open WallGraph

variable {E V : Type} {a b : E → V} {H : Set E} {U X Y : Set V} {R : ℕ → Set V} {l : ℕ}

private theorem seed_mem (chain : Chain a b H U X Y R l) (i : ℕ) (pos : 0 < i) (hi : i ≤ l) :
    seeds X R i ⊆ bank a b H U X R i := by
  intro x hx
  have hu : x ∈ U := by
    rcases hx with h | ⟨j,p,lt,h⟩
    · exact chain.low h
    exact (chain.body j p (lt.le.trans hi)).1 h
  refine ⟨{x},Set.singleton_subset_iff.mpr ⟨hu,Set.disjoint_left.mp (chain.left i pos hi) hx⟩,
    ?_,⟨x,rfl,hx⟩,rfl⟩
  rintro _ _ _ rfl _ rfl
  rfl

theorem banks : Banks := by
  intro E V a b H U X Y R l chain i pos hi D
  have away (S : Set V) (sub : S ⊆ U \ R i) (tied : Tied a b H S)
      (meet : (S ∩ seeds X R i).Nonempty) : Disjoint S (later Y R l i) :=
    chain.stop i pos hi S (fun _ h ↦ (sub h).1) tied
      (Set.disjoint_left.mpr fun _ h ↦ (sub h).2) meet
  refine ⟨seed_mem chain i pos hi,?_,?_,?_,?_⟩
  · rintro x ⟨S,sub,_,_,hx⟩
    exact sub hx
  · apply Set.disjoint_left.mpr
    rintro x ⟨S,sub,tied,meet,hx⟩
    exact Set.disjoint_left.mp (away S sub tied meet) hx
  · rintro x ⟨S,sub,tied,⟨z,hz,seed⟩,hx⟩ y hy edge
    by_cases h : y ∈ R i
    · exact Or.inr h
    exact Or.inl ⟨insert y S,Set.insert_subset ⟨hy,h⟩ sub,tied.adjoin hx edge,
      ⟨z,Or.inr hz,seed⟩,Set.mem_insert _ _⟩
  rintro lt x (⟨S,sub,tied,⟨z,hz,seed⟩,hx⟩|h)
  · have dis := away S sub tied ⟨z,hz,seed⟩
    refine ⟨S,?_,tied,⟨z,hz,?_⟩,hx⟩
    · intro y hy
      exact ⟨(sub hy).1,fun hit ↦ Set.disjoint_left.mp dis hy
        (Or.inr ⟨i+1,Nat.lt_succ_self i,lt,hit⟩)⟩
    rcases seed with h | ⟨j,p,ji,h⟩
    · exact Or.inl h
    exact Or.inr ⟨j,p,by omega,h⟩
  exact seed_mem chain (i+1) (Nat.succ_pos _) lt (Or.inr ⟨i,pos,Nat.lt_succ_self i,h⟩)

theorem difference : Difference := by
  intro E V a b H U X Y R l chain i pos lt B
  let D := bank a b H U X R i
  obtain ⟨seed,sub,_,step,grow⟩ := banks chain i pos lt.le
  obtain ⟨_,⟨r,hr⟩,ring⟩ := chain.body i pos lt.le
  have incl : R i ⊆ B := fun _ h ↦ ⟨grow lt (Or.inr h),fun inD ↦ (sub inD).2 h⟩
  refine ⟨⟨r,incl hr⟩,?_⟩
  intro w flat
  have base (x) (hx : x ∈ R i) : w x = w r :=
    ring w (fun _ p _ q ↦ flat _ (incl p) _ (incl q)) x hx r hr
  have same (x) (hx : x ∈ B) : w x = w r := by
    obtain ⟨S,within,tied,⟨z,hz,start⟩,hit⟩ := hx.1
    have next (y) (hy : y ∈ S) : y ∈ bank a b H U X R (i+1) :=
      ⟨S,within,tied,⟨z,hz,start⟩,hy⟩
    let K := {y | y ∉ D → w y = w r}
    have init : z ∈ K := by
      intro out
      rcases start with h|⟨j,p,ji,h⟩
      · exact (out (seed (Or.inl h))).elim
      by_cases eq : j = i
      · exact base z (eq ▸ h)
      exact (out (seed (Or.inr ⟨j,p,by omega,h⟩))).elim
    have all : S ⊆ K := by
      apply tied.closed K hz init
      intro u hu good v hv edge off
      by_cases h : u ∈ D
      · exact base v ((step u h v (within hv).1 edge).resolve_left off)
      exact (flat u ⟨next u hu,h⟩ v ⟨next v hv,off⟩ edge).symm.trans (good h)
    exact all hit hx.2
  exact fun x hx y hy ↦ (same x hx).trans (same y hy).symm

end GroupOptimization.GeneralDeltaIP.Fences
