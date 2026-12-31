import GeneralDeltaIP.GraphicTables.Deletion
import GeneralDeltaIP.GraphicTables.Choices

/-!
# Each marked word uses a deleted channel at a low slot

Choose one arc per slot. Their sources are distinct and their
targets are distinct. The lane number avoids all deleted channels.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Packing.Lanes

open Finset Matrix Gain GroupConstrainedIP
open scoped Classical
open Assembly StarRefinement GraphPorts

variable {G I A : Type} [AddCommGroup G] {a k v : ℕ}
  {P : Tables I a G} {D : Graph v a} {N : Network P k A}

variable [Fintype I] {X : Finset (Channel I k)} {p : ℕ}

theorem matching {f : I → A} (slot : ∀ i, N.slot (f i) = i)
    (shape : P.Shape (.graphic v D))
    {z : Fin a → ℤ} (ker : Kernel (.graphic v D) z)
    (trace : ∀ i, root (N.src (f i)) (N.dst (f i)) = P.read z i) :
    (channels N D).Valid (univ.image f) := by
  have inj {g : A → Channel I k} (hg : ∀ x, (g x).1 = N.slot x) :
      Set.InjOn g (univ.image f : Finset A) := by
    intro x hx y hy eq
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    obtain ⟨j, _, rfl⟩ := mem_image.mp hy
    have he := congrArg Prod.fst eq
    rw [hg, hg, slot, slot] at he
    exact congrArg f he
  refine ⟨inj (fun _ ↦ rfl), inj (fun _ ↦ rfl), (kernel_iff N shape _).mpr ⟨z, ker, ?_⟩⟩
  funext i
  have sub : (univ.image f).filter (fun e ↦ N.slot e = i) = {f i} := by
    ext e
    constructor
    · intro h
      obtain ⟨hi,eq⟩ := mem_filter.mp h
      obtain ⟨j,_,rfl⟩ := mem_image.mp hi
      rw [slot] at eq
      exact mem_singleton.mpr (congrArg f eq)
    intro h
    rw [mem_singleton.mp h]
    exact mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ i),slot i⟩
  rw [transfers, sub, sum_singleton, trace]

theorem charged (shape : P.Shape (.graphic v D)) (small : X.card ≤ k) (hits : Hits N D p X)
    {z : Fin a → ℤ} {τ : I → Tag G} (ker : Kernel (.graphic v D) z) (rep : Represents N z τ)
    (mark : ¬ (p : ℤ) ∣ (∑ i, (τ i).2)) :
    ∃ i ∈ X.image Prod.fst, P.read z i ∉ (P.entry i).high := by
  obtain ⟨j, free⟩ := free_lane X small
  obtain ⟨f,hf⟩ := rep j
  have slot (i) := (hf i).1
  have ok := matching slot shape ker (fun i ↦ (hf i).2.1)
  have eq : (∑ e ∈ univ.image f, (N.tag e).2) = ∑ i, (τ i).2 := by
    rw [sum_image (Function.LeftInverse.injective (f := f) (g := N.slot) slot).injOn]
    exact sum_congr rfl fun i _ ↦ congrArg Prod.snd (hf i).2.2.1
  obtain ⟨e,he,hx⟩ := hits _ ok (by rwa [eq])
  obtain ⟨i,_,rfl⟩ := mem_image.mp he
  have hit : ∃ c ∈ X, c.1 = i ∧ c.2.1 = N.lane (f i) := by
    rcases hx with h|h
    · exact ⟨_,h,slot i,rfl⟩
    · exact ⟨_,h,slot i,rfl⟩
  obtain ⟨c,hc,ci,cl⟩ := hit
  refine ⟨i,mem_image.mpr ⟨c,hc,ci⟩,?_⟩
  have low := (N.low (f i)).mp ((hf i).2.2.2.resolve_right fun h ↦ free c hc (cl.trans h))
  rwa [slot, (hf i).2.1] at low

end GroupOptimization.GeneralDeltaIP.Packing.Lanes
