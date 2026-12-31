import GeneralDeltaChallenges.CliqueRegion
import GeneralDeltaIP.SignedPaths.Results
import GeneralDeltaIP.CliqueScalarGraph.Basic

/-! # Contact labels forced by a balanced region -/

namespace GroupOptimization.GeneralDeltaIP.Clique.ClearRegion

open Relations Signed Function

variable {E M : Type} {T : E → Set M} {B : Set (M ⊕ E)} {Y : Set M}
  {σ : E → Bits M} {F : E → Set M} {p : Bits (M ⊕ E)} {i : E} {u v : M}

/-- Both public ends of a two-edge path force its center into the region. -/
theorem center_mem (sub : B ⊆ retained Y) (closed : Closed (stars T) (retained Y) B)
    (hu : u ∈ publicPart B) (hv : v ∈ publicPart B)
    (tu : u ∈ T i) (tv : v ∈ T i) (ne : u ≠ v) : Sum.inr i ∈ B := by
  have left : (stars T).adj (.inl u) (.inr i) 0 := ⟨tu,trivial⟩
  have right : (stars T).adj (.inr i) (.inl v) 0 := ⟨tv,trivial⟩
  have path := Path.step left (by simp [ne]) (Path.edge right)
  have keep : (Sum.inr i : M ⊕ E) ∈ retained Y := by simp [retained]
  have small := Set.insert_subset (sub hu) (Set.insert_subset keep
    (Set.singleton_subset_iff.mpr (sub hv)))
  exact closed _ hu _ hv _ _ path small (by simp)

/-- Inside the region the scalar offer at a contact has exactly one value. -/
theorem forced (bal : Balanced (arms T (offer σ F)) B p)
    (hi : Sum.inr i ∈ B) (hu : u ∈ publicPart B) (tu : u ∈ T i) :
    σ i u = p (.inl u) + p (.inr i) ∧ u ∉ F i := by
  have eq (b : ZMod 2) (h : offer σ F i u b) := bal (.inl u) hu (.inr i) hi b ⟨tu,h⟩
  refine ⟨eq _ (.inl rfl),fun hit ↦ ?_⟩
  exact zero_ne_one ((eq 0 (.inr hit)).trans (eq 1 (.inr hit)).symm)

variable {k : ℕ} {tag : E → E} {A : Space E}
    {f : Bits E →ₗ[ZMod 2] Bits M} {g : Bits E →ₗ[ZMod 2] Bits (Fin k)}
    {β : Fin k} {x : Bits E}

/-- The scalar carried by an elementary traversal is a public potential difference. -/
theorem reading [Fintype M] (sub : B ⊆ retained Y)
    (closed : Closed (stars (boundary A tag f)) (retained Y) B)
    (sys : ScalarSystem A tag f g β σ F)
    (bal : Balanced (arms (boundary A tag f) (offer σ F)) B p)
    (hu : u ∈ publicPart B) (hv : v ∈ publicPart B) (ne : u ≠ v)
    (elem : Pair.Elementary (privateSpace A tag i) x) (eq : f x = pair u v) :
    g x β = f x ⬝ᵥ (p ∘ Sum.inl) := by
  have tu : u ∈ boundary A tag f i := ⟨_,⟨x,elem.1,eq⟩,mem_pair.mpr (.inl ⟨rfl,ne⟩)⟩
  have tv : v ∈ boundary A tag f i := ⟨_,⟨x,elem.1,eq⟩,mem_pair.mpr (.inr ⟨rfl,ne⟩)⟩
  have hi := center_mem sub closed hu hv tu tv ne
  obtain ⟨su,fu⟩ := forced bal hi hu tu
  obtain ⟨sv,fv⟩ := forced bal hi hv tv
  have read := (sys.exactBits i u tu v tv ne (g x β)).mp ⟨x,elem,eq,rfl⟩
  rw [read.resolve_right (not_or.mpr ⟨fu,fv⟩),su,sv,eq,ScalarChoices.pair_dot]
  exact (show ∀ a b c : ZMod 2, a + c + (b + c) = a + b by decide) _ _ _

end GroupOptimization.GeneralDeltaIP.Clique.ClearRegion
