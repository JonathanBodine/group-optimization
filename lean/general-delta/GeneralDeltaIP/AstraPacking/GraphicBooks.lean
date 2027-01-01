import GeneralDeltaIP.AstraPacking.GraphicLanes
import GeneralDeltaIP.BalancedMatchings.Decode
import GeneralDeltaIP.BalancedMatchings.Encode
import GeneralDeltaIP.Paper5.Gains
import GroupOptimization.Corollaries.ErdosPosa

/-! # Graphic sink estimate in Theorem 17.3

The split graph realizes only gains from the given set. After bounded
vertex deletion its packing gains form a subgroup and therefore lie in
the distinguished subgroup. A lane number avoiding the deleted channels
forces every exceptional word to use one of those channels at a low slot.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.AstraPacking.Word.Graphic

open Packing Finset Matrix Gain GroupConstrainedIP
open scoped Classical
open Packing Assembly StarRefinement GraphPorts

variable {G I A : Type} [AddCommGroup G] {a k v : ℕ}
  {P : Book I a G} {D : Graph v a} {N : Network P k A}

variable [Fintype I]

theorem total (N : Network P k A) (S : Finset A) :
    (∑ i, totals N S i) = ∑ e ∈ S, N.tag e := by
  simp_rw [totals, sum_filter]
  rw [sum_comm]
  simp

open GainGraphs PackingTransversals

def Hits (N : Network P k A) (D : Graph v a) (H : AddSubgroup G)
    (X : Finset (Channel I k)) : Prop :=
  ∀ U, (channels N D).Valid U → (∑ e ∈ U, N.tag e) ∉ H →
    ∃ e ∈ U, (channels N D).first e ∈ X ∨ (channels N D).last e ∈ X

theorem deletion (q : ℕ) :
    ∃ k : ℕ, ∀ {G : Type} [AddCommGroup G] [Fintype G], Fintype.card G ≤ q →
      ∀ (S : Set G) (H : AddSubgroup G), ContainsGroups S H →
      ∀ {I A : Type} [Fintype I] [Fintype A]
      {a v : ℕ} {P : Book I a G} {D : Graph v a} (N : Network P k A),
      P.Shape (.graphic v D) → P.Rule (.graphic v D) (3*(k+2)) S →
      ∃ X : Finset (Channel I k), X.card ≤ k ∧ Hits N D H X := by
  obtain ⟨k, _, cut⟩ := Paper.S5.directedGains (max 2 q) (le_max_left ..)
  refine ⟨k, ?_⟩
  intro G _ _ card S H groups I A _ _ a v P D N shape test
  let B := (channels N D).graph N.tag
  have sub : packingGains B ⊆ S := by
    rintro _ ⟨Z,rfl⟩
    obtain ⟨U,valid,eq⟩ := Channels.decode (P := channels N D) (tag := N.tag) Z
    obtain ⟨z,ker,read⟩ := (kernel_iff N shape U).mp valid.2.2
    rw [← eq, ← total]
    apply test z _ ker
    rw [read]
    exact Realization.requests valid
  by_cases all : ∀ g : G, g ∈ H
  · exact ⟨∅,by simp,fun _ _ out ↦ (out (all _)).elim⟩
  have omitted : packingGains B ≠ Set.univ := by
    intro eq
    rw [eq] at sub
    exact all (fun g ↦ groups ⊤ (fun _ _ ↦ sub (Set.mem_univ _))
      (show g ∈ (⊤ : AddSubgroup G) from trivial))
  have lo : 2 ≤ Fintype.card G := by
    by_contra! h
    have := Fintype.card_le_one_iff_subsingleton.mp (show Fintype.card G ≤ 1 by omega)
    exact all (fun g ↦ by rw [Subsingleton.elim g 0]; exact H.zero_mem)
  obtain ⟨X,L,size,_,eq⟩ := cut G lo (card.trans (le_max_right ..)) _ _ B omitted
  have inc : packingGains (B.deleteVerts X) ⊆ packingGains B :=
    spectrum_subset_of_embedding (D := B.deleteVerts X) (D' := B)
      Subtype.val Subtype.val_injective Subtype.val (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
  rw [eq] at inc
  have le := groups L (inc.trans sub)
  refine ⟨X.image Channels.forget, card_image_le.trans size, ?_⟩
  intro U valid out
  by_contra! avoid
  obtain ⟨Z,gain⟩ := valid.route N.tag X (by simpa only [mem_image] using avoid)
  apply out
  apply le
  change _ ∈ (L : Set G)
  rw [← eq]
  exact ⟨Z,gain⟩

variable {X : Finset (Channel I k)} {H : AddSubgroup G}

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

theorem charged (shape : P.Shape (.graphic v D)) (small : X.card ≤ k) (hits : Hits N D H X)
    {z : Fin a → ℤ} {τ : I → G} (ker : Kernel (.graphic v D) z) (rep : Represents N z τ)
    (mark : (∑ i, τ i) ∉ H) :
    ∃ i ∈ X.image Prod.fst, P.read z i ∉ (P.entry i).high := by
  obtain ⟨j, free⟩ := free_lane X small
  obtain ⟨f,hf⟩ := rep j
  have slot (i) := (hf i).1
  have ok := matching slot shape ker (fun i ↦ (hf i).2.1)
  have eq : (∑ e ∈ univ.image f, N.tag e) = ∑ i, τ i := by
    rw [sum_image (Function.LeftInverse.injective (f := f) (g := N.slot) slot).injOn]
    exact sum_congr rfl fun i _ ↦ (hf i).2.2.1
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

end GroupOptimization.GeneralDeltaIP.AstraPacking.Word.Graphic

namespace GroupOptimization.GeneralDeltaIP.AstraPacking.Word

open Packing Finset Matrix Gain GroupConstrainedIP
open scoped Classical
open _root_.GroupOptimization.GeneralDeltaIP.AstraPacking.Word.Graphic

theorem graphicBooks : GraphicBooks := by
  intro q
  obtain ⟨k, cut⟩ := deletion q
  refine ⟨3*(k+2), fun L ↦ ⟨k*L, ?_⟩⟩
  intro G _ _ card S H groups I _ a v P D shape test R _ z τ w ker ok mark nn load
  obtain ⟨N, rep⟩ := present k z τ ok
  obtain ⟨X, small, hits⟩ := cut card S H groups N shape test
  let Y := X.image Prod.fst
  let c h i := if P.read (z h) i ∈ (P.entry i).high then (0 : ℝ) else w h
  calc
    _ ≤ ∑ h, ∑ i ∈ Y, c h i := by
      apply sum_le_sum
      intro h _
      obtain ⟨i,hi,lo⟩ := charged shape small hits (ker h) (rep h) (mark h)
      have nonneg (j) (_ : j ∈ Y) : 0 ≤ c h j := by unfold c; split <;> simp [nn]
      simpa [c, lo] using single_le_sum nonneg hi
    _ ≤ ∑ _i ∈ Y, (L : ℝ) := by rw [sum_comm]; exact sum_le_sum fun i _ ↦ load i
    _ = ((Y.card * L : ℕ) : ℝ) := by simp
    _ ≤ _ := Nat.cast_le.mpr (Nat.mul_le_mul_right L (card_image_le.trans small))

end GroupOptimization.GeneralDeltaIP.AstraPacking.Word
