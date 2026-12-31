import GeneralDeltaIP.BlockChain.Entries
import GeneralDeltaIP.FlagChain.Results

/-! # Each step reads a nonregular augmentation -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Block

open Finset Matrix Module Binary Function
open scoped Classical

open GroupOptimization.GeneralDeltaIP.Flag Replication

namespace Chain

variable {ι C : Type} {U : Submodule (ZMod 2) (ι → ZMod 2)}
  {p : ι → C} {T : Finset C} {f : Bits ι T} {I D : Set ι}
variable {E : (↥T → ZMod 2) →ₗ[ZMod 2] (outside p T I → ZMod 2)}
  {n : ℕ} {a : Fin n → ↥T} {b : Fin n → outside p T I} {r : outside p T I}

variable (ht : Table U p T f I E) (hs : Stair E a b r)
    (hb : ∀ c : ↥T, Bit U (fiber p c.val) (f c))

include hb in
theorem read_layer (j : Fin n) :
    copies (grade (U ⊔ Submodule.span (ZMod 2) {extra p T I})
      (level a b r j.val) (level a b r (j.val+1))) (reading ht hs j) =
      U.map (label (fiber p (a j).val) (f (a j))) := by
  ext v
  constructor
  · intro hv
    obtain ⟨w,hw,rfl⟩ := mem_copies.mp hv
    obtain ⟨x,hx,hz,he⟩ := mem_grade.mp hw
    obtain ⟨y,hy,hi,hl⟩ := forward ht hs hb j hx hz
    refine ⟨y,hy,funext fun i ↦ ?_⟩
    rcases i with i | ⟨⟩
    · exact (hi i i.property).symm.trans (he (reading ht hs j (.inl i)))
    exact hl.symm.trans (he (reading ht hs j (.inr ())))
  rintro ⟨x,hx,rfl⟩
  obtain ⟨y,hy,hz,he,hl⟩ := backward ht hs hb j hx
  refine mem_copies.mpr ⟨_,mem_grade.mpr ⟨y,hy,hz,fun _ ↦ rfl⟩,funext fun i ↦ ?_⟩
  rcases i with i | ⟨⟩
  · exact he i i.property
  exact hl

end Chain

theorem tableBound : TableBound := by
  intro ι C _ _ B p T f I E n a b r ht hs hb hn
  refine le_trans ?_ (Flag.adjoin_le B (Chain.extra p T I))
  refine Flag.chain_le _ _ n (Chain.monotone a b r) ?_
  intro j hj hr
  let i : Fin n := ⟨j,hj⟩
  apply hn (a i)
  rw [← Chain.read_layer ht hs hb i]
  exact Replication.regular _ hr

end GroupOptimization.GeneralDeltaIP.Block
