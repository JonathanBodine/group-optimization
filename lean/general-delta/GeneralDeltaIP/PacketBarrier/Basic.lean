import GeneralDeltaChallenges.PacketBarrier

/-! # An interval of gaps containing the two ends of a large family -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Packet

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border Track

variable {I J K L R C S T E F P Q : Type} {A : Chart R C S T}
    {a b k m n r s t h : ℕ}

private def hulls (L : Plan A K n) (p : Fin (m+2) → K) (b : Bool) :
    Set (Fin (n+1) × Fin (n+1)) :=
  {e | e.1 ≤ e.2 ∧ ∃ x : Fin (count m) → Fin (m+1) → C,
    Family L p x b ∧ StrictMono (start L p x) ∧
    ∀ i, e.1 ≤ min (start L p x i) (finish L p x i) ∧
      max (start L p x i) (finish L p x i) ≤ e.2}

private theorem block_hull (sort : Reindex)
    (L : Plan A K n) (p : Fin (m+2) → K) (b : Bool) (H : Set (Fin (n+1)))
    (hit : ∀ e ∈ hulls L p b, ∃ c ∈ H, e.1 ≤ c ∧ c ≤ e.2)
    (x : Fin k → Fin (m+1) → C) (fam : Family L p x b) (large : count m ≤ k) :
    blocked H (start L p x) (finish L p x) := by
  obtain ⟨g,_,fam',mono⟩ := sort L p x b fam large
  let lo := fun i ↦ min (start L p (x ∘ g) i) (finish L p (x ∘ g) i)
  let hi := fun i ↦ max (start L p (x ∘ g) i) (finish L p (x ∘ g) i)
  have pos : 0 < count m := by unfold count; omega
  have ne : (univ : Finset (Fin (count m))).Nonempty := ⟨⟨0,pos⟩,mem_univ _⟩
  obtain ⟨i,_,lower⟩ := exists_min_image univ lo ne
  obtain ⟨j,_,upper⟩ := exists_max_image univ hi ne
  have le : lo i ≤ hi j := min_le_max.trans (upper i (mem_univ _))
  have ok : (lo i, hi j) ∈ hulls L p b := ⟨le,x ∘ g,fam',mono,
    fun v ↦ ⟨lower v (mem_univ _),upper v (mem_univ _)⟩⟩
  obtain ⟨c,hc,l,r⟩ := hit _ ok
  exact ⟨c,hc,⟨g i,l⟩,⟨g j,r⟩⟩

theorem barrier_of_sequence (seqBound : NoSequence) (sort : Reindex) (hit : EndpointHits) :
    Barrier := by
  intro h m
  obtain ⟨t,forbid⟩ := seqBound h m
  refine ⟨t+t,?_⟩
  intro R C S T K _ _ n A L p good hs ht htight agree loop
  have pierce (b : Bool) : ∃ H : Set (Fin (n+1)), H.ncard ≤ t ∧
      ∀ e ∈ hulls L p b, ∃ c ∈ H, e.1 ≤ c ∧ c ≤ e.2 := by
    apply hit (hulls L p b) t (fun _ he ↦ he.1)
    rintro ⟨e,inside,ordered⟩
    choose X fam mono enc using fun i ↦ (inside i).2
    apply forbid L p X b good hs ht htight agree loop le_rfl fam mono
    intro u v uv i j
    exact lt_of_le_of_lt (enc u i).2 (lt_of_lt_of_le (ordered u v uv) (enc v j).1)
  obtain ⟨U,hu,hitu⟩ := pierce true
  obtain ⟨V,hv,hitv⟩ := pierce false
  refine ⟨U ∪ V,(Set.ncard_union_le U V).trans (Nat.add_le_add hu hv),?_⟩
  intro k x b fam big
  apply block_hull sort L p b _ _ x fam big
  intro e he
  cases b with
  | false =>
    obtain ⟨c,hc,le⟩ := hitv e he
    exact ⟨c,Or.inr hc,le⟩
  | true =>
    obtain ⟨c,hc,le⟩ := hitu e he
    exact ⟨c,Or.inl hc,le⟩

end GroupOptimization.GeneralDeltaIP.Packet
