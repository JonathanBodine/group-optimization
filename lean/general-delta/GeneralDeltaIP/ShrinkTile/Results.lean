import GeneralDeltaIP.ShrinkTile.Costs
import GeneralDeltaIP.ProtectValue.Results
import GeneralDeltaIP.MixedDifference.Results

/-! # Resizing an active tile inside a removable set

Each slot has its own lattice. A subset of that slot is allowed when
removing it together with the common part leaves a lattice member.
-/

namespace GroupOptimization.GeneralDeltaIP.PolyHit

open Finset TileCost

variable {V I K : Type} [DecidableEq V] [DecidableEq I] [Fintype I] [AddCommGroup K]
  {L : Finset (Finset V)} {F : Finset V → ℚ} {f : Finset V → K}
  {M b : ℚ} {B : Finset V} {t : Tile V I}

private theorem protect_slots (r : Reward L F) (bound : ∀ S ∈ L, F S ≤ M)
    (hf : Degree (Fintype.card I) f) (good : t.Good B f)
    (ho : Paid L F B M t.common b) (hd : ∀ i, Paid L F B M (t.common ∪ t.slots i) b) :
    ∃ m : I → V, (∀ i, m i ∈ t.slots i) ∧ ∀ H : I → Finset V, ∀ a : ℚ,
      b ≤ a → (∀ i, H i ⊆ t.slots i) → (∀ i, Paid L F B M (t.common ∪ H i) a) →
      (∀ i, m i ∈ H i) →
      ∃ Z : I → Finset V, (∀ i, Z i ⊆ H i) ∧
        (∀ i, Paid L F B M (t.common ∪ Z i) (3*a)) ∧ top f Z ≠ 0 := by
  let D := t.slots
  let O := t.common
  let P := fun i ↦ (D i).powerset.filter fun X ↦ B \ (O ∪ X) ∈ L
  let c := fun (_ : I) (X : Finset V) ↦ M - F (B \ (O ∪ X))
  let T := fun X : I → Finset V ↦ top f (fun i ↦ D i ∩ X i)
  have mem (i : I) (X : Finset V) : X ∈ P i ↔ X ⊆ D i ∧ B \ (O ∪ X) ∈ L := by
    simp only [P, mem_filter, mem_powerset]
  have empty : ∀ i, ∅ ∈ P i := fun i ↦ (mem i ∅).mpr
    ⟨empty_subset _, by simpa [O] using ho.1⟩
  have full : ∀ i, D i ∈ P i := fun i ↦ (mem i _).mpr ⟨Subset.rfl, (hd i).1⟩
  have both : ∀ i, ∀ X ∈ P i, ∀ Y ∈ P i,
      X ∪ Y ∈ P i ∧ X ∩ Y ∈ P i ∧ c i (X ∪ Y) + c i (X ∩ Y) ≤ c i X + c i Y := by
    intro i X hx Y hy
    obtain ⟨sx, mx⟩ := (mem i _).mp hx
    obtain ⟨sy, my⟩ := (mem i _).mp hy
    have h := uncross r M mx my
    have eq : (O ∪ X) ∪ (O ∪ Y) = O ∪ (X ∪ Y) := by
      ext
      simp only [mem_union]
      tauto
    rw [eq, ← union_inter_distrib_left] at h
    exact ⟨(mem i _).mpr ⟨union_subset sx sy, h.1⟩,
      (mem i _).mpr ⟨inter_subset_left.trans sx, h.2.1⟩, h.2.2⟩
  have nz : T D ≠ 0 := by simpa [T, D] using good.active
  obtain ⟨m, hm, keep⟩ := protectValue D P c T empty full
    (fun i X hx ↦ ((mem i _).mp hx).1)
    (fun i X hx Y hy ↦ (both i X hx Y hy).1)
    (fun i X hx Y hy ↦ (both i X hx Y hy).2.1)
    (fun i X hx ↦ sub_nonneg.mpr (bound _ ((mem i _).mp hx).2))
    (fun i X hx Y hy ↦ (both i X hx Y hy).2.2)
    (topAdditive hf good.apart) nz
  refine ⟨m, hm, ?_⟩
  intro H a ha hs hp marks
  obtain ⟨Z, hz, live⟩ := keep a H (fun _ ↦ by simpa [c, O] using ho.2.trans ha)
    (fun i ↦ (hd i).2.trans ha) (fun i ↦ (mem i _).mpr ⟨hs i, (hp i).1⟩)
    (fun i ↦ (hp i).2) marks
  have eq : (fun i ↦ D i ∩ Z i) = Z :=
    funext fun i ↦ inter_eq_right.mpr (((mem i _).mp (hz i).1).1)
  refine ⟨Z, fun i ↦ (hz i).2.1, fun i ↦ ⟨((mem i _).mp (hz i).1).2, (hz i).2.2⟩, ?_⟩
  simpa only [T, eq] using live

theorem shrinkTile : ShrinkTile := by
  intro V I K _ _ _ _ L F M b f B t r bound hB hb hf good offers
  have paid (A : Finset I) : Paid L F B M (t.cut A) b :=
    ⟨(offers A).1, by linarith only [(offers A).2]⟩
  have ho : Paid L F B M t.common b := by simpa [Tile.cut] using paid ∅
  have hd (i : I) : Paid L F B M (t.common ∪ t.slots i) b := by
    simpa [Tile.cut] using paid {i}
  obtain ⟨m, hm, keep⟩ := protect_slots r bound hf good ho hd
  refine ⟨m, ?_⟩
  intro S hs miss
  let H := t.whole \ S
  let h := M - F (B \ H)
  have rem : Paid L F B M H h := by
    refine ⟨?_, le_rfl⟩
    have eq : B \ H = (B \ t.whole) ∪ (B ∩ S) := by
      ext
      simp only [H, mem_sdiff, mem_union, mem_inter]
      tauto
    rw [eq]
    exact r.union (offers univ).1 (r.inter hB hs)
  have nn : 0 ≤ h := sub_nonneg.mpr (bound _ rem.1)
  have marked (i : I) : m i ∈ t.slots i ∩ H := by
    have sub : t.slots i ⊆ t.whole :=
      (subset_biUnion_of_mem t.slots (mem_univ i)).trans subset_union_right
    exact mem_inter.mpr ⟨hm i, mem_sdiff.mpr ⟨sub (hm i), miss i⟩⟩
  have cost (i : I) : Paid L F B M (t.common ∪ (t.slots i ∩ H)) (b + (b+h)) := by
    have eq : t.common ∪ (t.slots i ∩ H) =
        t.common ∪ ((t.common ∪ t.slots i) ∩ H) := by
      ext
      simp only [mem_union, mem_inter]
      tauto
    rw [eq]
    exact ho.union ((hd i).inter rem r bound) r bound
  obtain ⟨Z, sub, hz, live⟩ := keep _ _ (by linarith only [hb, nn])
    (fun _ ↦ inter_subset_left) cost marked
  have old (i) : Z i ⊆ t.slots i := (sub i).trans inter_subset_left
  let u : Tile V I := ⟨t.common ∩ H, Z⟩
  have eq (A : Finset I) : u.cut A = (t.common ∪ A.biUnion Z) ∩ H := by
    have inside : A.biUnion Z ⊆ H :=
      biUnion_subset.mpr fun i _ ↦ (sub i).trans inter_subset_right
    rw [union_inter_distrib_right, inter_eq_left.mpr inside]
    rfl
  have incl : u.whole ⊆ H := by rw [Tile.whole, eq]; exact inter_subset_right
  refine ⟨u, ⟨incl.trans (sdiff_subset.trans good.sub), good.apart.mono old,
      fun i ↦ (good.free i).mono inter_subset_left (old i), live⟩, incl, ?_⟩
  intro A
  have p := (ho.parts r bound hz A).inter rem r bound
  rw [eq]
  refine ⟨p.1, ?_⟩
  have card : (A.card : ℚ) ≤ Fintype.card I := by exact_mod_cast card_le_univ A
  have size : 3 * (b + (b+h)) ≤ 6 * (h+b) := by linarith only [nn]
  have cmp := mul_le_mul card size (by linarith only [hb, nn]) (Nat.cast_nonneg _)
  change M - (6*(Fintype.card I : ℚ)+2)*(h+b) ≤ _
  linarith only [p.2, cmp, hb, nn]

end GroupOptimization.GeneralDeltaIP.PolyHit
