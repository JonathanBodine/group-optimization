import GroupOptimization.DeltaModularIP.Shared.PolyHit.MixedDifference
import Mathlib.Algebra.Group.TransferInstance
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.ModEq

/-! # Preserving nonvanishing simultaneously at every cost threshold -/

namespace GroupOptimization.DeltaModularIP.Shared.PolyHit

open Finset Function

variable {I V K : Type} [DecidableEq I] [AddCommGroup K]
  {T : (I → Finset V) → K} {D : I → Finset V}

/-- Replace one coordinate at a time, preserving the nonzero value condition. -/
private theorem reselect [Fintype I] (P : I → Finset V → Prop) (nz : T D ≠ 0)
    (step : ∀ X i, X i = D i → T X ≠ 0 → ∃ Y, P i Y ∧ T (update X i Y) ≠ 0) :
    ∃ Z, (∀ i, P i (Z i)) ∧ T Z ≠ 0 := by
  suffices aux : ∀ F : Finset I,
      ∃ Z, (∀ i ∈ F, P i (Z i)) ∧ (∀ i ∉ F, Z i = D i) ∧ T Z ≠ 0 by
    obtain ⟨Z, good, _, live⟩ := aux univ
    exact ⟨Z, fun i ↦ good i (mem_univ _), live⟩
  intro F
  induction F using Finset.induction_on with
  | empty => exact ⟨D, by simp, by simp, nz⟩
  | @insert i F fresh ih =>
    obtain ⟨X, good, old, live⟩ := ih
    obtain ⟨Y, ok, val⟩ := step X i (old i fresh) live
    refine ⟨update X i Y, ?_, ?_, val⟩
    · intro j hj
      rcases mem_insert.mp hj with rfl | mem
      · rwa [update_self]
      · rw [update_of_ne (ne_of_mem_of_not_mem mem fresh)]
        exact good _ mem
    · intro j hj
      simp only [mem_insert, not_or] at hj
      rw [update_of_ne hj.1, old _ hj.2]

private theorem sum_slot (add : SeparateSum T) (X : I → Finset V) (i : I) (A : Finset V) :
    T (update X i A) = ∑ x ∈ A, T (update X i {x}) := by
  simpa using add (update X i A) i

variable [DecidableEq V]

private def membershipProfile (P : Finset (Finset V)) (v : V) : Finset (Finset V) :=
  P.filter (fun S ↦ v ∈ S)

private theorem membershipProfile_eq {P : Finset (Finset V)} {v w : V} :
    membershipProfile P v = membershipProfile P w ↔ ∀ S ∈ P, (v ∈ S ↔ w ∈ S) := by
  constructor
  · intro e S hS
    simpa [membershipProfile, hS] using (show S ∈ membershipProfile P v ↔ S ∈ membershipProfile P w by rw [e])
  · intro h
    ext S
    simp only [membershipProfile, mem_filter]
    exact and_congr_right (h S)

private theorem restrict_profile {P Q : Finset (Finset V)} (le : P ⊆ Q) {v w : V}
    (same : membershipProfile Q v = membershipProfile Q w) : membershipProfile P v = membershipProfile P w :=
  membershipProfile_eq.mpr fun S hS ↦ membershipProfile_eq.mp same S (le hS)

private def cells (D : I → Finset V) (P : I → Finset (Finset V)) (m : I → V) :
    I → Finset V :=
  fun i ↦ (D i).filter (fun x ↦ membershipProfile (P i) x = membershipProfile (P i) (m i))

/-- Every old class is a disjoint union of new classes. The new marks are
chosen within the old classes, so all coarser profiles stay unchanged. -/
private theorem refine_marks [Fintype I] (add : SeparateSum T) {P Q : I → Finset (Finset V)}
    (le : ∀ i, P i ⊆ Q i) {m : I → V} (nz : T (cells D P m) ≠ 0) :
    ∃ n : I → V, (∀ i, n i ∈ cells D P m i) ∧ T (cells D Q n) ≠ 0 := by
  let ok := fun i (Y : Finset V) ↦ ∃ v ∈ cells D P m i,
    Y = (D i).filter (fun x ↦ membershipProfile (Q i) x = membershipProfile (Q i) v)
  have step : ∀ X i, X i = cells D P m i → T X ≠ 0 →
      ∃ Y, ok i Y ∧ T (update X i Y) ≠ 0 := by
    intro X i old live
    have maps : ∀ x ∈ X i, membershipProfile (Q i) x ∈ (X i).image (membershipProfile (Q i)) :=
      fun _ hx ↦ mem_image_of_mem _ hx
    rw [add X i, ← sum_fiberwise_of_maps_to maps] at live
    obtain ⟨p, hp, nonzero⟩ := exists_ne_zero_of_sum_ne_zero live
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hp
    rw [old] at hv nonzero
    refine ⟨_, ⟨v, hv, rfl⟩, ?_⟩
    have eq : (cells D P m i).filter (fun x ↦ membershipProfile (Q i) x = membershipProfile (Q i) v) =
        (D i).filter (fun x ↦ membershipProfile (Q i) x = membershipProfile (Q i) v) := by
      ext x
      simp only [cells, mem_filter]
      exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦
        ⟨⟨h.1, (restrict_profile (le i) h.2).trans (mem_filter.mp hv).2⟩, h.2⟩⟩
    rw [eq] at nonzero
    rw [sum_slot add]
    exact nonzero
  obtain ⟨Z, good, live⟩ := reselect ok nz step
  choose n member eq using good
  exact ⟨n, member, (show Z = cells D Q n from funext eq) ▸ live⟩

variable [Fintype I]

/-- Insert cost levels in increasing order. For a threshold above the
last inserted level all tests are active, while below it the old marks
and new marks determine identical classes. -/
private theorem all_levels (L : I → Finset (Finset V)) (c : I → Finset V → ℚ)
    (add : SeparateSum T) (nz : T D ≠ 0) :
    ∃ m : I → V, (∀ i, m i ∈ D i) ∧ ∀ t : ℚ,
      T (cells D (fun i ↦ (L i).filter (fun S ↦ c i S ≤ t)) m) ≠ 0 := by
  let tests := fun (R : Finset ℚ) (t : ℚ) i ↦
    (L i).filter (fun S ↦ c i S ∈ R ∧ c i S ≤ t)
  have levels : ∀ R : Finset ℚ, ∃ m : I → V, (∀ i, m i ∈ D i) ∧ ∀ t : ℚ,
      T (cells D (tests R t) m) ≠ 0 := by
    intro R
    induction R using Finset.strongInductionOn with
    | _ R ih =>
      rcases R.eq_empty_or_nonempty with rfl | ne
      · have inhabited : ∀ i, (D i).Nonempty := by
          intro i
          by_contra! empty
          apply nz
          rw [add D i, empty, sum_empty]
        choose m hm using inhabited
        refine ⟨m, hm, fun t ↦ ?_⟩
        have eq : cells D (tests ∅ t) m = D := by
          funext i
          simp [cells, membershipProfile, tests]
        rwa [eq]
      let r := R.max' ne
      have hr : r ∈ R := max'_mem _ _
      obtain ⟨m, _, old⟩ := ih _ (erase_ssubset hr)
      have le : ∀ i, tests (R.erase r) r i ⊆ tests R r i := by
        intro i S hS
        obtain ⟨mem, h, lt⟩ := mem_filter.mp hS
        exact mem_filter.mpr ⟨mem, mem_of_mem_erase h, lt⟩
      obtain ⟨n, inside, live⟩ := refine_marks add le (old r)
      refine ⟨n, fun i ↦ (mem_filter.mp (inside i)).1, ?_⟩
      intro t
      rcases le_or_gt r t with hi | lt
      · have eq : tests R t = tests R r := by
          funext i
          ext S
          simp only [tests, mem_filter]
          exact ⟨fun h ↦ ⟨h.1, h.2.1, le_max' R _ h.2.1⟩,
            fun h ↦ ⟨h.1, h.2.1, h.2.2.trans hi⟩⟩
        rwa [eq]
      · have eq : tests R t = tests (R.erase r) t := by
          funext i
          ext S
          simp only [tests, mem_filter, mem_erase]
          exact ⟨fun h ↦ ⟨h.1, ⟨(h.2.2.trans_lt lt).ne, h.2.1⟩, h.2.2⟩,
            fun h ↦ ⟨h.1, h.2.1.2, h.2.2⟩⟩
        have sub : ∀ i, tests (R.erase r) t i ⊆ tests (R.erase r) r i := by
          intro i S hS
          obtain ⟨mem, h, low⟩ := mem_filter.mp hS
          exact mem_filter.mpr ⟨mem, h, low.trans lt.le⟩
        have preserve : cells D (tests R t) n = cells D (tests (R.erase r) t) m := by
          rw [eq]
          funext i
          simp only [cells, restrict_profile (sub i) (mem_filter.mp (inside i)).2]
        rw [preserve]
        exact old t
  let R := univ.biUnion (fun i ↦ (L i).image (c i))
  obtain ⟨m, member, live⟩ := levels R
  refine ⟨m, member, ?_⟩
  intro t
  have eq : tests R t = fun i ↦ (L i).filter (fun S ↦ c i S ≤ t) := by
    funext i
    ext S
    simp only [tests, mem_filter]
    exact ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦
      ⟨h.1, mem_biUnion.mpr ⟨i, mem_univ _, mem_image_of_mem _ h.1⟩, h.2⟩⟩
  rw [← eq]
  exact live t

/-- Restrict the singleton weights to `H i`. On the marked class this has
no effect, and on any other set it evaluates on the intersection. -/
theorem protectValue :
    ∀ {I V K : Type} [DecidableEq I] [Fintype I] [DecidableEq V] [AddCommGroup K]
      (D : I → Finset V) (L : I → Finset (Finset V)) (c : I → Finset V → ℚ)
      (T : (I → Finset V) → K),
      (∀ i, ∅ ∈ L i) → (∀ i, D i ∈ L i) → (∀ i, ∀ S ∈ L i, S ⊆ D i) →
      (∀ i, ∀ A ∈ L i, ∀ B ∈ L i, A ∪ B ∈ L i) →
      (∀ i, ∀ A ∈ L i, ∀ B ∈ L i, A ∩ B ∈ L i) →
      (∀ i, ∀ S ∈ L i, 0 ≤ c i S) →
      (∀ i, ∀ A ∈ L i, ∀ B ∈ L i, c i (A ∪ B) + c i (A ∩ B) ≤ c i A + c i B) →
      SeparateSum T → T D ≠ 0 →
      ∃ m : I → V, (∀ i, m i ∈ D i) ∧
        ∀ (t : ℚ) (H : I → Finset V),
          (∀ i, c i ∅ ≤ t) → (∀ i, c i (D i) ≤ t) →
          (∀ i, H i ∈ L i) → (∀ i, c i (H i) ≤ t) → (∀ i, m i ∈ H i) →
          ∃ Z : I → Finset V, (∀ i, Z i ∈ L i ∧ Z i ⊆ H i ∧ c i (Z i) ≤ 3 * t) ∧ T Z ≠ 0 := by
  intro I V K _ _ _ _ D L c T empty full sub join meet nn sm add nz
  obtain ⟨m, member, live⟩ := all_levels L c add nz
  refine ⟨m, member, ?_⟩
  intro t H low high hH cost marks
  apply reselect (fun i Y ↦ Y ∈ L i ∧ Y ⊆ H i ∧ c i Y ≤ 3 * t) (live t)
  intro X i old nonzero
  let f := fun x ↦ if x ∈ H i then T (update X i {x}) else 0
  have eval : ∀ A : Finset V, ∑ x ∈ A, f x = T (update X i (A ∩ H i)) := by
    intro A
    rw [sum_slot add]
    have eq : A ∩ H i = A.filter (fun x ↦ x ∈ H i) := by ext; simp
    rw [eq, sum_filter]
  by_contra none
  have vanish : ∀ S ∈ L i, c i S ≤ 2 * t → ∑ x ∈ S, f x = 0 := by
    intro S hS bound
    rw [eval]
    by_contra keep
    refine none ⟨S ∩ H i, ⟨meet _ _ hS _ (hH i), inter_subset_right, ?_⟩, keep⟩
    linarith only [bound, cost i, sm i S hS _ (hH i), nn i _ (join i S hS _ (hH i))]
  have zero := classSpan (D i) (L i) (c i) t (empty i) (full i) (sub i) (join i)
    (meet i) (nn i) (sm i) (low i) (high i) f vanish (m i) (member i)
  have eq : X i = (D i).filter
      (fun x ↦ ∀ S ∈ L i, c i S ≤ t → (x ∈ S ↔ m i ∈ S)) := by
    rw [old]
    ext x
    simp [cells, membershipProfile_eq]
  have incl : X i ⊆ H i := by
    rw [eq]
    exact fun x hx ↦ ((mem_filter.mp hx).2 _ (hH i) (cost i)).mpr (marks i)
  rw [← eq, eval, inter_eq_left.mpr incl, update_eq_self] at zero
  exact nonzero zero

end GroupOptimization.DeltaModularIP.Shared.PolyHit

/-! # Resizing an active tile inside a removable set

Each slot has its own lattice. A subset of that slot is allowed when
removing it together with the common part leaves a lattice member.
-/

namespace GroupOptimization.DeltaModularIP.Shared.PolyHit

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

theorem shrinkTile :
    ∀ {V I K : Type} [DecidableEq V] [DecidableEq I] [Fintype I] [AddCommGroup K]
      {L : Finset (Finset V)} {F : Finset V → ℚ} {M b : ℚ} {f : Finset V → K}
      {B : Finset V} {t : Tile V I},
      Reward L F → (∀ A ∈ L, F A ≤ M) → B ∈ L → 0 ≤ b →
      Degree (Fintype.card I) f → t.Good B f → t.Offers L F B (M-b) →
      ∃ m : I → V, ∀ S ∈ L, (∀ i, m i ∉ S) →
        ∃ u : Tile V I, u.Good B f ∧ u.whole ⊆ t.whole \ S ∧
          u.Offers L F B (M - (6*(Fintype.card I : ℚ)+2)*(M-F (B \ (t.whole \ S))+b)) := by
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

end GroupOptimization.DeltaModularIP.Shared.PolyHit

/-! # Mark all slots and charge the shared intersection once -/

namespace GroupOptimization.DeltaModularIP.Shared.PolyHit

open Finset

theorem shrinkStock :
    ∀ {V K G : Type} [DecidableEq V] [AddCommGroup K] [AddCommGroup G]
      {m d : ℕ} {L : Finset (Finset V)} {F : Finset V → ℚ} {M b : ℚ}
      {f : Finset V → K} {g : Finset V → G} {B : Finset V} {t : Fin m → Tile V (Fin d)},
      Reward L F → (∀ A ∈ L, F A ≤ M) → 0 ≤ b → Degree d f → Stock L F f g B t (M-b) →
      ∃ P : Finset V, P.card ≤ m*d ∧ ∀ S ∈ L, Disjoint S P →
        ∃ (u : Fin m → Tile V (Fin d)) (h : Fin m → ℚ),
          (∀ i, 0 ≤ h i) ∧ (∑ i, h i) ≤ (m:ℚ)*b + (M - F (B ∩ S)) ∧
          (∀ i j, i ≠ j → Disjoint (u i).whole (u j).whole) ∧ (∀ i, (u i).Good B f) ∧
          (∀ i, Disjoint (u i).whole S) ∧ (∀ i, (u i).Offers L F B (M - (tax d:ℚ)*(h i+b))) := by
  intro V K G _ _ _ m d L F M b f g B t r bound hb hf stock
  have deg : Degree (Fintype.card (Fin d)) f := by simpa using hf
  choose mark keep using fun i ↦
    shrinkTile r bound stock.mem hb deg (stock.good i) (stock.offers i)
  let P := univ.image fun a : Fin m × Fin d ↦ mark a.1 a.2
  refine ⟨P, card_image_le.trans (by simp), ?_⟩
  intro S hs disj
  have miss (i : Fin m) (j : Fin d) : mark i j ∉ S := fun h ↦
    disjoint_left.mp disj h (mem_image.mpr ⟨(i,j), mem_univ _, rfl⟩)
  choose u good sub offers using fun i ↦ keep i S hs (miss i)
  have cuts (i : Fin m) : B \ (t i).whole ∈ L ∧ M - F (B \ (t i).whole) ≤ b := by
    obtain ⟨mem, val⟩ := stock.offers i univ
    exact ⟨mem, by unfold Tile.whole; linarith only [val]⟩
  obtain ⟨legal, total⟩ := removalSum univ (fun i ↦ (t i).whole) r bound stock.mem hs
    (fun i _ ↦ (stock.good i).sub) (fun i _ j _ ↦ stock.split i j) (fun i _ ↦ cuts i)
  refine ⟨u, fun i ↦ M - F (B \ ((t i).whole \ S)), ?_, ?_, ?_, good, ?_, ?_⟩
  · exact fun i ↦ sub_nonneg.mpr (bound _ (legal i (mem_univ i)))
  · simpa using total
  · exact fun i j h ↦ (stock.split i j h).mono
      ((sub i).trans sdiff_subset) ((sub j).trans sdiff_subset)
  · exact fun i ↦ disjoint_left.mpr fun _ hx ↦ (mem_sdiff.mp (sub i hx)).2
  · intro i
    simpa [tax] using offers i

end GroupOptimization.DeltaModularIP.Shared.PolyHit

/-! # Shrinking the old blocks against a low-loss anchor from the next scale -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PolyHit

open Finset
open scoped Classical

variable {V I J K G : Type} [DecidableEq V] [DecidableEq I] [Fintype I]
  [AddCommGroup K] [AddCommGroup G]
variable {L : Finset (Finset V)} {F : Finset V → ℚ} {M : ℚ}
  {f : Finset V → K} {g : Finset V → G} {B S : Finset V} {t : Tile V I}
variable {d e m C : ℕ} {a : K} {Z P : Finset V} {b : ℚ}
  {T : Fin m → Tile V (Fin d)}
variable {R : ℚ} {E : ℕ}

def damage (d m C E : ℕ) : ℕ :=
  C + tax d * ((m+1)*(C+1) + C + E + 2)

private theorem damage_bound (hR : 0 ≤ R) (hm : 0 < M) (hmr : M ≤ R)
    (hb : b = ((C:ℚ)+1)*M) (hB : M-b ≤ F B) (hS : -(E:ℚ)*R ≤ F S)
    (hi : F B + F S ≤ F (B ∩ S) + F (B ∪ S)) (hu : F (B ∪ S) ≤ R)
    {a : ℚ} (ha : a ≤ (m:ℚ)*b + (M - F (B ∩ S))) :
    -(damage d m C E:ℚ)*R ≤ M - (tax d:ℚ)*(a+b) := by
  have hc : (C:ℚ)*M ≤ C*R := mul_le_mul_of_nonneg_left hmr (Nat.cast_nonneg _)
  have hc' : b ≤ (C+1:ℚ)*R := hb.le.trans
    (mul_le_mul_of_nonneg_left hmr (by positivity))
  have he : a+b ≤ (((m:ℚ)+1)*(C+1)+C+E+2)*R := by
    linarith [mul_le_mul_of_nonneg_left hc' (Nat.cast_nonneg m)]
  unfold damage
  push_cast
  linarith [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (tax d)),
    mul_nonneg (Nat.cast_nonneg C) hR]

theorem oldStock (hr : Reward L F) (hR : 0 ≤ R) (hbound : ∀ X ∈ L, F X ≤ R)
    (hm : 0 < M) (hmr : M ≤ R) (hM : ∀ X ∈ delete L Z, F X ≤ M)
    (hb : b = ((C:ℚ)+1)*M) (hf : Degree d f)
    (hs : Stock (delete L Z) F f g B T (M-b)) (E : ℕ) :
    ∃ P : Finset V, P.card ≤ m*d ∧
      ∀ S ∈ L, Disjoint S P → -(E:ℚ)*R ≤ F S →
        ∃ T' : Fin m → Tile V (Fin d),
          Stock L F f g B T' (-(damage d m C E:ℚ)*R) ∧ ∀ i, Disjoint (T' i).whole S := by
  have hb0 : 0 ≤ b := by rw [hb]; positivity
  obtain ⟨P,hP,shrink⟩ := shrinkStock (hr.restrict Z) hM hb0 hf hs
  refine ⟨P,hP,?_⟩
  intro S hS hsp hv
  have hB := (mem_delete.mp hs.mem).1
  obtain ⟨u,h,hn,hc,hsplit,hgood,hfree,ho⟩ :=
    shrink (B ∩ S) (inside_delete hr hs.mem hS) (hsp.mono_left inter_subset_right)
  rw [inter_left_idem] at hc
  refine ⟨u, ⟨hB, hs.primary, hs.second, ?_, hsplit, hgood, ?_⟩, ?_⟩
  · have hle : (C:ℚ) ≤ damage d m C E := by exact_mod_cast Nat.le_add_right _ _
    linarith [hs.value, mul_le_mul_of_nonneg_right hle hR,
      mul_le_mul_of_nonneg_left hmr (Nat.cast_nonneg C)]
  · intro i A
    obtain ⟨hx, hz⟩ := ho i A
    have hi := single_le_sum (f := h) (fun j _ => hn j) (mem_univ i)
    exact ⟨(mem_delete.mp hx).1, (damage_bound hR hm hmr hb hs.value hv (hr.sup hB hS)
      (hbound _ (hr.union hB hS)) (hi.trans hc)).trans hz⟩
  intro i
  exact disjoint_left.mpr fun x hx hxs =>
    disjoint_left.mp (hfree i) hx (mem_inter.mpr ⟨(hgood i).sub hx,hxs⟩)

end GroupOptimization.DeltaModularIP.Shared.PolyHit

end

namespace GroupOptimization.DeltaModularIP.Shared.PolyHit

open Finset

variable {V K : Type} [AddCommGroup K] {p d : ℕ}

/-- By Pascal's identity a period of the previous binomial coefficient
adds a constant to this coefficient. Repeating the shift kills the constant. -/
private theorem shift (kill : ∀ a : K, p • a = 0) (a : K) (k x : ℕ) :
    (x + p^k).choose k • a = x.choose k • a := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    let b := (p^k).choose (k+1) • a
    have step (y : ℕ) :
        (y + p^k).choose (k+1) • a = y.choose (k+1) • a + b := by
      induction y with
      | zero => simp [b]
      | succ y inner =>
        rw [Nat.succ_add, Nat.choose_succ_succ, add_smul, ih, inner,
          Nat.choose_succ_succ, add_smul, add_assoc]
    have many (t : ℕ) :
        (x + p^k * t).choose (k+1) • a = x.choose (k+1) • a + t • b := by
      induction t with
      | zero => simp
      | succ t inner => rw [Nat.mul_succ, ← add_assoc, step, inner, succ_nsmul, add_assoc]
    rw [pow_succ, many, kill, add_zero]

private theorem choose_eq (kill : ∀ a : K, p • a = 0) (a : K) {k x y : ℕ}
    (le : k ≤ d) (eq : x ≡ y [MOD p^d]) :
    x.choose k • a = y.choose k • a := by
  have many (z t : ℕ) : (z + p^k * t).choose k • a = z.choose k • a := by
    induction t with
    | zero => simp
    | succ t ih => rw [Nat.mul_succ, ← add_assoc, shift kill, ih]
  have small := eq.of_dvd (pow_dvd_pow p le)
  rcases le_total x y with xy | yx
  · obtain ⟨t, rfl⟩ := (Nat.modEq_iff_exists_eq_add xy).mp small
    exact (many x t).symm
  obtain ⟨t, rfl⟩ := (Nat.modEq_iff_exists_eq_add yx).mp small.symm
  exact many y t

private theorem expand (w : Finset V → K) {T U : Finset V} (sub : T ⊆ U) :
    evaluate w T = ∑ k ∈ range (U.card+1), ∑ A ∈ powersetCard k T, w A := by
  rw [evaluate, sum_powerset]
  refine sum_subset (range_mono (Nat.succ_le_succ (card_le_card sub))) ?_
  intro k _ miss
  rw [mem_range] at miss
  rw [powersetCard_eq_empty.mpr (by omega), sum_empty]

/-- On a homogeneous set the value depends only on the size modulo the period. -/
private theorem compare (kill : ∀ a : K, p • a = 0)
    {w : Finset V → K} (bound : OrderBound d w) {U : Finset V}
    (same : ∀ A ⊆ U, ∀ B ⊆ U, A.card = B.card → A.card ≤ d → w A = w B)
    {S T : Finset V} (su : S ⊆ U) (tu : T ⊆ U)
    (eq : S.card ≡ T.card [MOD p^d]) : evaluate w S = evaluate w T := by
  rw [expand w su, expand w tu]
  refine sum_congr rfl ?_
  intro k hk
  obtain ⟨A, au, card⟩ := exists_subset_card_eq (Nat.le_of_lt_succ (mem_range.mp hk))
  have value {R : Finset V} (sub : R ⊆ U) :
      ∑ B ∈ powersetCard k R, w B = R.card.choose k • w A := by
    rw [← card_powersetCard, ← sum_const]
    refine sum_congr rfl ?_
    intro B hb
    obtain ⟨br, size⟩ := mem_powersetCard.mp hb
    rcases le_or_gt k d with le | lt
    · exact same B (br.trans sub) A au (size.trans card.symm) (size.le.trans le)
    rw [bound B (lt.trans_eq size.symm), bound A (lt.trans_eq card.symm)]
  rw [value su, value tu]
  rcases le_or_gt k d with le | lt
  · exact choose_eq kill _ le eq
  rw [bound A (lt.trans_eq card.symm), smul_zero, smul_zero]

theorem repeatCube :
    ∀ (K : Type) [AddCommGroup K] [Fintype K] (d : ℕ), ∃ n : ℕ,
      ∀ {V : Type} [DecidableEq V] (S : Finset V), n ≤ S.card →
      ∀ f : Finset V → K, Degree d f →
      ∃ T ⊆ S, T.Nonempty ∧ f T = f ∅ := by
  intro K _ _ d
  let p := Fintype.card K
  obtain ⟨n, pick⟩ := homogeneous d p (p^d)
  refine ⟨n, ?_⟩
  rintro V _ S large f ⟨w, bound, law⟩
  obtain ⟨T, sub, count, same⟩ := pick S large (Fintype.equivFin K ∘ w)
  refine ⟨T, sub, card_pos.mp (count ▸ pow_pos Fintype.card_pos _), ?_⟩
  rw [law, law]
  apply compare (p := p) (fun _ : K ↦ card_nsmul_eq_zero) bound _ (Subset.rfl : T ⊆ T)
    (empty_subset _)
  · rw [count, card_empty]
    exact Nat.modEq_zero_iff_dvd.mpr dvd_rfl
  intro A ha B hb eq le
  exact (Fintype.equivFin K).injective (same A ha B hb eq le)

theorem separate :
    ∀ (K G : Type) [AddCommGroup K] [Fintype K] [AddCommGroup G] [Fintype G]
      (p q d : ℕ), p.Coprime q → (∀ k : K, p • k = 0) → (∀ g : G, q • g = 0) →
      ∃ n : ℕ, ∀ {V : Type} [DecidableEq V] (S : Finset V), n ≤ S.card →
      ∀ (f : Finset V → K) (g : Finset V → G), Degree d f → Degree d g →
      (∀ i ∈ S, f {i} ≠ f ∅) → ∃ T ⊆ S, g T = g ∅ ∧ f T ≠ f ∅ := by
  intro K G _ _ _ _ p q d co left right
  obtain ⟨m, mp, mq⟩ := Nat.chineseRemainder ((co.pow_left d).pow_right d) 1 0
  obtain ⟨n, pick⟩ := homogeneous d (Fintype.card (K × G)) (m+1)
  refine ⟨n, ?_⟩
  rintro V _ S large f g ⟨w, wf, fl⟩ ⟨z, zg, gl⟩ diff
  let e := Fintype.equivFin (K × G)
  obtain ⟨U, us, count, same⟩ := pick S large (fun A ↦ e (w A, z A))
  obtain ⟨i, hi⟩ := card_pos.mp (show 0 < U.card by omega)
  obtain ⟨T, tu, size⟩ := exists_subset_card_eq (show m ≤ U.card by omega)
  refine ⟨T, tu.trans us, ?_, ?_⟩
  · rw [gl, gl]
    apply compare right zg _ tu (empty_subset _)
    · rw [size, card_empty]
      exact mq
    intro A ha B hb eq le
    exact congrArg Prod.snd (e.injective (same A ha B hb eq le))
  apply ne_of_eq_of_ne _ (diff i (us hi))
  rw [fl, fl]
  apply compare left wf _ tu (singleton_subset_iff.mpr hi)
  · rw [size, card_singleton]
    exact mp
  intro A ha B hb eq le
  exact congrArg Prod.fst (e.injective (same A ha B hb eq le))

end GroupOptimization.DeltaModularIP.Shared.PolyHit

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PolyHit

open Finset
open scoped Classical

variable {V : Type} [DecidableEq V] {L R : Finset (Finset V)} {B P : Finset V}
  {F : Finset V → ℚ} {M : ℚ}

/-- A minimal cover of the omitted vertices chooses one representative
of each maximal omitted profile. -/
private structure Frontier (R : Finset (Finset V)) (B P : Finset V) : Prop where
  omitted : P ⊆ sky R \ B
  cover : ∀ x ∈ sky R \ B, ∃ p ∈ P, higher R x p
  unique : ∀ p ∈ P, ∀ q ∈ P, higher R p q → p = q

private theorem frontier (R : Finset (Finset V)) (B : Finset V) :
    ∃ P, Frontier R B P := by
  let T := sky R \ B
  let covers (P : Finset V) := ∀ x ∈ T, ∃ p ∈ P, higher R x p
  let C := T.powerset.filter covers
  have self : T ∈ C := mem_filter.mpr
    ⟨mem_powerset_self _, fun x hx ↦ ⟨x, hx, higher.refl R x⟩⟩
  obtain ⟨P, hp, least⟩ := C.exists_min_image card ⟨T, self⟩
  obtain ⟨sub, cover⟩ := mem_filter.mp hp
  refine ⟨P, mem_powerset.mp sub, cover, ?_⟩
  intro p hp q hq le
  by_contra ne
  apply (card_erase_lt_of_mem hp).not_ge (least (P.erase p) ?_)
  refine mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset _ _).trans (mem_powerset.mp sub)), ?_⟩
  intro x hx
  obtain ⟨y, hy, xy⟩ := cover x hx
  by_cases eq : y = p
  · subst y
    exact ⟨q, mem_erase.mpr ⟨Ne.symm ne, hq⟩, xy.trans le⟩
  exact ⟨y, mem_erase.mpr ⟨eq, hy⟩, xy⟩

private def enlarge (R : Finset (Finset V)) (B P S : Finset V) :=
  B ∪ (sky R).filter fun x ↦ ∃ p ∈ P, p ∈ S ∧ higher R p x

private theorem enlarged_up (up : Up R B) (P S : Finset V) : Up R (enlarge R B P S) := by
  apply up.union
  refine ⟨filter_subset _ _, ?_⟩
  intro x hx y xy
  obtain ⟨mem, p, hp, ps, px⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨(up_sky R).2 x mem y xy, p, hp, ps, px.trans xy⟩

/-- Each vertex outside the upset can be added by at most one switch. -/
private theorem unary (h : Frontier R B P) : UnaryMap (enlarge R B P) := by
  intro x
  by_cases hx : x ∈ B
  · exact ⟨∅, by simp, fun X Y _ ↦ by simp [enlarge, hx]⟩
  by_cases mem : x ∈ sky R
  · obtain ⟨q, hq, xq⟩ := h.cover x (mem_sdiff.mpr ⟨mem, hx⟩)
    have test (S : Finset V) :
        x ∈ enlarge R B P S ↔ q ∈ S ∧ higher R q x := by
      constructor
      · intro xs
        obtain ⟨_, p, hp, ps, px⟩ := mem_filter.mp ((mem_union.mp xs).resolve_left hx)
        have eq := h.unique p hp q hq (px.trans xq)
        exact eq ▸ (show p ∈ S ∧ higher R p x from ⟨ps, px⟩)
      exact fun H ↦ mem_union.mpr (.inr (mem_filter.mpr ⟨mem, q, hq, H⟩))
    refine ⟨{q}, by simp, fun X Y agree ↦ ?_⟩
    rw [test, test, agree q (mem_singleton_self _)]
  exact ⟨∅, by simp, fun X Y _ ↦ by simp [enlarge, mem]⟩

private def retained (R : Finset (Finset V)) (P : Finset V) :=
  (sky R).filter fun x ↦ ∀ p ∈ P, ¬ higher R x p

private theorem retained_eq (up : Up R B) (h : Frontier R B P) : retained R P = B := by
  ext x
  constructor
  · intro hx
    obtain ⟨mem, avoid⟩ := mem_filter.mp hx
    by_contra miss
    obtain ⟨p, hp, xp⟩ := h.cover x (mem_sdiff.mpr ⟨mem, miss⟩)
    exact avoid p hp xp
  intro hx
  exact mem_filter.mpr ⟨up.1 hx, fun p hp xp ↦
    (mem_sdiff.mp (h.omitted hp)).2 (up.2 x hx p xp)⟩

private theorem price (h : Reward L F) (cap : ∀ X ∈ L, F X ≤ M) (P : Finset V) :
    retained (rows L F) P ∈ L ∧ -(P.card : ℚ) * M ≤ F (retained (rows L F) P) := by
  induction P using Finset.induction_on with
  | empty => simpa [retained] using h.sky.2
  | @insert p P fresh ih =>
    have eq : retained (rows L F) (insert p P) =
        retained (rows L F) P ∩ outside (rows L F) p := by
      ext x
      simp [retained, and_left_comm, and_comm]
    rw [eq, card_insert_of_notMem fresh, Nat.cast_add, Nat.cast_one]
    obtain ⟨mem, nonneg⟩ := (h.outside p).2
    refine ⟨h.inter ih.1 mem, ?_⟩
    linarith only [h.sup ih.1 mem, ih.2, nonneg, cap _ (h.union ih.1 mem)]

theorem maximalUp :
    ∀ (K : Type) [AddCommGroup K] [Fintype K] (d : ℕ), ∃ n : ℕ,
      ∀ {V : Type} [DecidableEq V] [Fintype V] {L : Finset (Finset V)}
        {F : Finset V → ℚ} {M : ℚ} {f : Finset V → K},
      Reward L F → 0 ≤ M → (∀ S ∈ L, F S ≤ M) → Degree d f →
      ∃ B P : Finset V, Up (rows L F) B ∧ f B = f ∅ ∧ -(n : ℚ) * M ≤ F B ∧
        P.card ≤ n ∧ ∀ X ∈ rows L F, Disjoint X P → X ⊆ B := by
  intro K _ _ d
  obtain ⟨n, repeatAt⟩ := repeatCube K d
  refine ⟨n, ?_⟩
  intro V _ _ L F M f h nonneg cap deg
  let R := rows L F
  let C := L.filter fun B ↦ Up R B ∧ f B = f ∅
  have empty : ∅ ∈ C := mem_filter.mpr ⟨h.empty, by simp [Up], rfl⟩
  obtain ⟨B, hb, maximal⟩ := C.exists_max_image card ⟨∅, empty⟩
  obtain ⟨_, up, value⟩ := mem_filter.mp hb
  obtain ⟨P, hp⟩ := frontier R B
  have small : P.card ≤ n := by
    by_contra! big
    obtain ⟨S, sub, ne, same⟩ := repeatAt P big.le _ (substitution deg (unary hp))
    have eq : enlarge R B P ∅ = B := by simp [enlarge]
    have raised := enlarged_up up P S
    have good : enlarge R B P S ∈ C :=
      mem_filter.mpr ⟨h.up_mem raised, raised, same.trans ((congrArg f eq).trans value)⟩
    have back : B = enlarge R B P S := eq_of_subset_of_card_le subset_union_left (maximal _ good)
    obtain ⟨x, hx⟩ := ne
    obtain ⟨mem, miss⟩ := mem_sdiff.mp (hp.omitted (sub hx))
    apply miss
    rw [back]
    exact mem_union.mpr (.inr (mem_filter.mpr ⟨mem, x, sub hx, hx, higher.refl _ _⟩))
  refine ⟨B, P, up, value, ?_, small, ?_⟩
  · have bd := (price h cap P).2
    rw [retained_eq up hp] at bd
    exact (mul_le_mul_of_nonneg_right (neg_le_neg (Nat.cast_le.mpr small)) nonneg).trans bd
  intro X hx dis x mem
  by_contra miss
  obtain ⟨p, hP, xp⟩ := hp.cover x (mem_sdiff.mpr ⟨mem_sky.mpr ⟨X, hx, mem⟩, miss⟩)
  exact disjoint_left.mp dis (xp X hx mem) hP

end GroupOptimization.DeltaModularIP.Shared.PolyHit

end

namespace GroupOptimization.DeltaModularIP.Shared.PolyHit

open Finset

variable {K V J : Type} [AddCommGroup K] [DecidableEq V] [DecidableEq J]
  {B : Finset V} {U : Finset J} {d : ℕ} {t : J → Tile V (Fin d)}

omit [DecidableEq V] in
theorem Degree.zsmul {f : Finset V → K} (hf : Degree d f) (n : ℤ) :
    Degree d (fun X ↦ n • f X) := by
  obtain ⟨w, hw, law⟩ := hf
  refine ⟨fun Y ↦ n • w Y, fun Y h ↦ by simp [hw Y h], ?_⟩
  intro X
  simp only [law, evaluate, Finset.smul_sum]

private def corner (B : Finset V) (U : Finset J) (t : J → Tile V (Fin d))
    (A : Finset (Fin d)) (X : Finset J) :=
  B \ (X ∩ U).biUnion fun i ↦ (t i).cut A

/-- Disjoint whole tiles ensure that each physical bit depends on at most one switch. -/
private theorem unaryCorner
    (apart : ∀ i ∈ U, ∀ j ∈ U, i ≠ j → Disjoint (t i).whole (t j).whole)
    (A : Finset (Fin d)) : UnaryMap (corner B U t A) := by
  intro v
  let R := U.filter fun i ↦ v ∈ (t i).cut A
  refine ⟨R, card_le_one.mpr ?_, ?_⟩
  · intro i hi j hj
    obtain ⟨iu, vi⟩ := mem_filter.mp hi
    obtain ⟨ju, vj⟩ := mem_filter.mp hj
    by_contra ne
    exact disjoint_left.mp (apart i iu j ju ne) ((t i).cut_sub A vi) ((t j).cut_sub A vj)
  intro X Y same
  have test (Z : Finset J) : v ∈ corner B U t A Z ↔ v ∈ B ∧ ¬ ∃ i ∈ R, i ∈ Z := by
    simp only [corner, mem_sdiff, mem_biUnion, mem_inter, R, mem_filter]
    grind
  rw [test, test]
  exact and_congr_right fun _ ↦ not_congr (exists_congr fun i ↦ and_congr_right (same i))

omit [DecidableEq V] [DecidableEq J] in
private theorem constant_zero (pos : 0 < d) (a : K) :
    alternating (univ : Finset (Fin d)) (fun _ ↦ a) = 0 :=
  alternating_cancel (mem_univ (⟨0, pos⟩ : Fin d)) _ (fun _ _ ↦ rfl)

private theorem singleCorner {f : Finset V → K} (df : Degree d f) {i : J}
    (hi : i ∈ U) (h : (t i).Good B f) :
    alternating univ (fun A ↦ f (corner B U t A {i})) ≠ 0 := by
  have sub (j) : (t i).slots j ⊆ B \ (t i).common :=
    subset_sdiff.mpr ⟨h.slot_sub j, (h.free j).symm⟩
  have eq : alternating univ (fun A ↦ f (corner B U t A {i})) = top f (t i).slots := by
    rw [← anchorFree (by simpa using df : Degree (Fintype.card (Fin d)) f) h.apart sub]
    apply alternating_congr
    intro A _
    apply congrArg f
    rw [corner, inter_eq_left.mpr (singleton_subset_iff.mpr hi)]
    ext x
    simp [Tile.cut, and_assoc]
  exact eq ▸ h.active

theorem manyCorners :
    ∀ {K G : Type} [AddCommGroup K] [Fintype K] [AddCommGroup G] [Fintype G]
      {p q d e : ℕ}, 0 < d → p.Coprime q → (∀ x : K, p • x = 0) → (∀ x : G, q • x = 0) →
      ∃ k : ℕ, 0 < k ∧ ∀ {V J : Type} [DecidableEq V] [Fintype V] [DecidableEq J]
        {B : Finset V} {f : Finset V → K} {g : Finset V → G} {a : K}
        (U : Finset J) (t : J → Tile V (Fin d)),
        k ≤ U.card → Degree d f → Degree e g → (∀ i ∈ U, (t i).Good B f) →
        (∀ i ∈ U, ∀ j ∈ U, i ≠ j → Disjoint (t i).whole (t j).whole) →
        (∀ A : Finset (Fin d), ∀ X ⊆ U,
          let Y := B \ X.biUnion (fun i ↦ (t i).cut A)
          g Y = g B → f Y = a) → False := by
  intro K G _ _ _ _ p q d e pos cop kp gq
  have kill (z : Finset (Fin d) → G) : q • z = 0 := funext fun i ↦ gq (z i)
  obtain ⟨k, choose⟩ := separate K (Finset (Fin d) → G) p q (max d e) cop kp kill
  refine ⟨k+1, Nat.succ_pos _, ?_⟩
  intro V J _ _ _ B f g a U t count df dg good apart fixed
  let H (X : Finset J) := alternating univ (fun A ↦ f (corner B U t A X))
  let Z (X : Finset J) (A : Finset (Fin d)) := g (corner B U t A X)
  have first : Degree d H := by
    exact Degree.sum (s := (univ : Finset (Fin d)).powerset)
      (f := fun A X ↦ (-1 : ℤ)^A.card • f (corner B U t A X))
      (fun A _ ↦ (substitution df (unaryCorner apart A)).zsmul _)
  have second : Degree e Z :=
    Degree.pi (f := fun A X ↦ g (corner B U t A X)) (fun A ↦ substitution dg (unaryCorner apart A))
  have zero : H ∅ = 0 := by simpa [H, corner] using constant_zero pos (f B)
  have different (i : J) (hi : i ∈ U) : H {i} ≠ H ∅ := by
    rw [zero]
    exact singleCorner df hi (good i hi)
  obtain ⟨X, sub, same, ne⟩ := choose U (by omega) H Z (first.weaken (le_max_left _ _))
    (second.weaken (le_max_right _ _)) different
  have flat (A : Finset (Fin d)) : f (corner B U t A X) = a := by
    have law := congrFun same A
    simp [Z, corner, inter_eq_left.mpr sub] at law
    rw [corner, inter_eq_left.mpr sub]
    exact fixed A X sub law
  apply ne
  rw [zero]
  simpa only [H, flat] using constant_zero pos a

end GroupOptimization.DeltaModularIP.Shared.PolyHit

namespace GroupOptimization.DeltaModularIP.Shared.PolyHit

open Finset
open scoped Classical

variable {V : Type} [DecidableEq V] {L : Finset (Finset V)} {F : Finset V → ℚ}
  {B P : Finset V}

/-- The remaining positive rows witness largeness on the lattice of upsets below B. -/
private theorem below (h : Reward L F) {r n : ℕ} (large : Large L F (r+n+1))
    (size : P.card ≤ n) (hit : ∀ X ∈ rows L F, Disjoint X P → X ⊆ B) :
    let D := B.powerset.filter (Up (rows L F))
    Reward D F ∧ Large D F r := by
  let D := B.powerset.filter (Up (rows L F))
  have mem (X : Finset V) : X ∈ D ↔ X ⊆ B ∧ Up (rows L F) X := by
    simp only [D, mem_filter, mem_powerset]
  refine ⟨⟨(mem _).mpr ⟨empty_subset _, by simp [Up]⟩, ?_, ?_, h.zero, ?_⟩, ?_⟩
  · intro X Y hx hy
    obtain ⟨subX, upX⟩ := (mem X).mp hx
    obtain ⟨subY, upY⟩ := (mem Y).mp hy
    exact (mem _).mpr ⟨union_subset subX subY, upX.union upY⟩
  · intro X Y hx hy
    obtain ⟨subX, upX⟩ := (mem X).mp hx
    exact (mem _).mpr ⟨inter_subset_left.trans subX, upX.inter ((mem Y).mp hy).2⟩
  · intro X Y hx hy
    exact h.sup (h.up_mem ((mem X).mp hx).2) (h.up_mem ((mem Y).mp hy).2)
  intro Z hz
  obtain ⟨S, hs, free, pos⟩ := large (Z ∪ P) ((card_union_le _ _).trans_lt (by omega))
  obtain ⟨X, hx, sub⟩ := exists_row hs pos
  have xz := free.mono sub (subset_union_left : Z ⊆ Z ∪ P)
  have xp := free.mono sub (subset_union_right : P ⊆ Z ∪ P)
  exact ⟨X, (mem X).mpr ⟨hit X hx xp, up_of_mem hx⟩, xz, (mem_rows.mp hx).2.1⟩

theorem firstBlock :
    ∀ {K G : Type} [AddCommGroup K] [Fintype K] [AddCommGroup G] [Fintype G]
      {d e : ℕ}, Escape K G d e → Supply K G (d+1) e 1 := by
  rintro K G _ _ _ _ d e ⟨r, escape⟩
  obtain ⟨n, select⟩ := maximalUp (K × G) (max (d+1) e)
  let C := n + ((d+1)^2 + (d+1))
  refine ⟨r+n+1, C, Nat.succ_pos _, ?_⟩
  intro V _ _ L F M f g a h pos cap df dg fix large
  have deg := (df.weaken (le_max_left _ e)).pair (dg.weaken (le_max_right (d+1) _))
  obtain ⟨B, P, up, values, score, size, hit⟩ := select h pos.le cap deg
  rcases profileDegree up df with ⟨f', deg', law⟩ | ⟨S, J, us, sub, js, card, inc, nz⟩
  · obtain ⟨reward, many⟩ := below h large size hit
    refine (escape reward deg' dg (a := a) ⟨?_, ?_⟩ many).elim
    · rw [law _ (by simp [Up]) (empty_subset _)]
      exact fix.diff
    intro X hx positive same
    obtain ⟨xb, ux⟩ := mem_filter.mp hx
    rw [law X ux (mem_powerset.mp xb)]
    exact fix.rule X (h.up_mem ux) positive same
  obtain ⟨t, good, offers⟩ := activeTile h pos.le cap df up us sub js card inc nz
  have value : -(C : ℚ) * M ≤ F B :=
    (mul_le_mul_of_nonneg_right (neg_le_neg (Nat.cast_le.mpr (Nat.le_add_right _ _))) pos.le).trans score
  refine ⟨B, fun _ ↦ t, h.up_mem up, congrArg Prod.fst values, congrArg Prod.snd values,
    value, fun i j ne ↦ (ne (Subsingleton.elim i j)).elim, fun _ ↦ good, ?_⟩
  intro _ A
  refine ⟨(offers A).1, le_trans ?_ (offers A).2⟩
  unfold C
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_pow]
  linarith only [score]

end GroupOptimization.DeltaModularIP.Shared.PolyHit

/-! # Increasing the number of disjoint blocks -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PolyHit

open Finset
open scoped Classical

variable {V I J K G : Type} [DecidableEq V] [DecidableEq I] [Fintype I]
  [AddCommGroup K] [AddCommGroup G]
variable {L : Finset (Finset V)} {F : Finset V → ℚ} {M : ℚ}
  {f : Finset V → K} {g : Finset V → G} {B S : Finset V} {t : Tile V I}
variable {d e m C : ℕ} {a : K} {Z P : Finset V} {b : ℚ}
  {T : Fin m → Tile V (Fin d)}

omit [AddCommGroup G] in
private theorem uncharge {R : ℚ} (hr : Reward L F) (hb : 0 ≤ b)
    (hs : Stock (delete L P) (charge F b) f g S T R) :
    Stock L F f g S T R :=
  ⟨(mem_delete.mp hs.mem).1, hs.primary, hs.second, hs.value.trans (charge_le hr hb _),
    hs.split, hs.good, fun i A =>
    ⟨(mem_delete.mp (hs.offers i A).1).1, (hs.offers i A).2.trans (charge_le hr hb _)⟩⟩

theorem moreBlocks :
    ∀ {K G : Type} [AddCommGroup K] [AddCommGroup G]
      {d e m : ℕ}, Supply K G d e 1 → Supply K G d e m → Supply K G d e (m+1) := by
  intro K G _ _ d e m base old
  obtain ⟨r,E,_,base⟩ := base
  obtain ⟨n,C,hn,old⟩ := old
  let s := m*d+r
  refine ⟨scaleSize n (C+1) s, damage d m C E + E + 1, ?_, ?_⟩
  · unfold scaleSize
    positivity
  intro V _ _ L F R f g a hr hR bound hf hg ha hl
  obtain ⟨Z,M,hm,hr',large,hM,next⟩ :=
    scaleHit (e := n) (u := C+1) (r := s) hr hn hl
  let b := ((C+1:ℕ):ℚ)*M
  have hb : b = ((C:ℚ)+1)*M := by simp [b]
  have hp : 0 ≤ b := by unfold b; positivity
  have hmr : M ≤ R := by
    obtain ⟨A,hA,_,h⟩ := (next ∅ (by simp)).2 ∅ (by simp)
    have : b < F A := charge_above h
    linarith [bound _ (mem_delete.mp hA).1, mul_nonneg (Nat.cast_nonneg C) hm.le]
  obtain ⟨B,T,ht⟩ := old hr' hm hM hf hg (ha.restrict Z) large
  have hstock := ht.lower (show M-b ≤ -(C:ℚ)*M by rw [hb]; linarith)
  obtain ⟨P,hP,shrink⟩ := oldStock hr hR.le bound hm hmr hM hb hf hstock E
  obtain ⟨rr,ll⟩ := next P (by unfold s; omega)
  have cap (X) (hX : X ∈ delete L P) : charge F b X ≤ R :=
    (charge_le hr hp _).trans (bound X (mem_delete.mp hX).1)
  obtain ⟨S,U,hu⟩ := base rr hR cap (hf.fixed B) (hg.fixed B)
    (hstock.shift hr hM ha P) (ll.mono (by unfold s; omega))
  have hnew := uncharge hr hp hu
  obtain ⟨T',hs',hd⟩ := shrink S hnew.mem (mem_delete.mp hu.mem).2 hnew.value
  obtain ⟨T'',hh⟩ := hs'.extend hnew hr bound hf hd
  refine ⟨B ∪ S,T'',hh.lower ?_⟩
  push_cast
  linarith

end GroupOptimization.DeltaModularIP.Shared.PolyHit

end

namespace GroupOptimization.DeltaModularIP.Shared.PolyHit

open Finset

theorem blockContradiction :
    ∀ {K G : Type} [AddCommGroup K] [Fintype K] [AddCommGroup G] [Fintype G]
      {p q d e : ℕ}, 0 < d → p.Coprime q → (∀ x : K, p • x = 0) → (∀ x : G, q • x = 0) →
      PositiveReturn G e → (∀ m : ℕ, 0 < m → Supply K G d e m) → Escape K G d e := by
  rintro K G _ _ _ _ p q d e pos cop left right ⟨r, returnAt⟩ supply
  obtain ⟨k, hk, impossible⟩ := manyCorners (e := e) pos cop left right
  let m := 2 * tax d * k
  have hm : 0 < m := Nat.mul_pos (Nat.mul_pos (by decide) (by unfold tax; omega)) hk
  obtain ⟨n, C, hn, stockAt⟩ := supply m hm
  let u := (4 * tax d * k + 1) * (C+1)
  refine ⟨scaleSize n u (m*d+r), ?_⟩
  intro V _ _ L F f g a reward df dg fixed large
  obtain ⟨Z, M, hM, base, many, cap, charged⟩ := scaleHit reward hn large
  obtain ⟨B, t, original⟩ := stockAt base hM cap df dg (fixed.restrict Z) many
  let b := ((C : ℚ) + 1) * M
  have hb : 0 ≤ b := mul_nonneg (by positivity) hM.le
  have stock : Stock (delete L Z) F f g B t (M-b) :=
    original.lower (by unfold b; linarith)
  obtain ⟨P, size, shrink⟩ := shrinkStock base cap hb df stock
  obtain ⟨paid, enough⟩ := charged P (by omega)
  obtain ⟨S, found, profit, same⟩ := returnAt paid (dg.fixed B)
    (fun X hx ↦ enough X (by omega))
  obtain ⟨mem, miss⟩ := mem_delete.mp found
  have high : (((4 * tax d * k : ℕ) : ℚ) + 1) * b < F S := by
    have h := charge_above profit
    unfold u at h
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_add, Nat.cast_one, mul_assoc] at h
    exact h
  have agree : g (B ∪ S) = g ∅ := by simpa [stock.second] using same
  have inter := inside_delete reward stock.mem mem
  obtain ⟨tiles, h, nonneg, sum, apart, good, avoid, offers⟩ :=
    shrink (B ∩ S) inter (miss.mono_left inter_subset_right)
  rw [inter_left_idem] at sum
  have free (i) : Disjoint (tiles i).whole S := by
    refine disjoint_left.mpr fun x hx xs ↦ disjoint_left.mp (avoid i) hx ?_
    exact mem_inter.mpr ⟨(good i).sub hx, xs⟩
  obtain ⟨U, count, cheap⟩ := cheapBlocks (d := d) h hk (le_refl m) hb
    (sub_nonneg.mpr (cap _ inter)) nonneg sum
  apply impossible (B := B ∪ S) (a := a) U tiles count df dg
  · intro i _
    exact ⟨(good i).sub.trans subset_union_left, (good i).apart, (good i).free, (good i).active⟩
  · exact fun i _ j _ ↦ apart i j
  intro A X sub
  obtain ⟨legal, bound⟩ := joinReward X tiles (fun i ↦ (tax d : ℚ)*(h i+b)) A
    reward cap stock.mem stock.value mem (fun i _ ↦ offers i) (fun i _ ↦ free i)
  intro _ test
  apply fixed.rule _ legal _ (test.trans agree)
  exact lt_of_lt_of_le (by linarith only [cheap X sub, high]) bound

end GroupOptimization.DeltaModularIP.Shared.PolyHit

/-! # Simultaneous returns for finite abelian labels -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PolyHit

open Finset
open scoped Classical

private theorem degree_zero {V K : Type} [AddCommGroup K] {f : Finset V → K}
    (hf : Degree 0 f) (X : Finset V) : f X = f ∅ := by
  obtain ⟨w, hw, he⟩ := hf
  rw [he, he, evaluate, evaluate, sum_eq_single_of_mem ∅ (mem_powerset.mpr (empty_subset _))]
  · simp
  exact fun S _ h => hw S (card_pos.mpr (nonempty_iff_ne_empty.mpr h))

theorem coprimeEscape : CoprimeEscape := by
  intro K G _ _ _ _ p q d e hc hp hq ret
  induction d with
  | zero =>
    obtain ⟨n,hn⟩ := ret
    refine ⟨n, ?_⟩
    intro V _ _ L F f g a hr hf hg ha hl
    obtain ⟨X,hx,hp,he⟩ := hn hr hg hl
    exact ha.diff ((degree_zero hf X).symm.trans (ha.rule _ hx hp he))
  | succ d ih =>
    apply blockContradiction (Nat.succ_pos d) hc hp hq ret
    intro m hm
    induction m with
    | zero => exact (Nat.lt_irrefl _ hm).elim
    | succ m ih' =>
      by_cases h : m = 0
      · subst m
        exact firstBlock ih
      exact moreBlocks (firstBlock ih) (ih' (Nat.pos_of_ne_zero h))

theorem returnAll :
    ∀ (G : Type) [AddCommGroup G] [Fintype G] (e : ℕ), PositiveReturn G e := groupLift primeBit coprimeEscape

end GroupOptimization.DeltaModularIP.Shared.PolyHit

end

/-! # A single pin budget for every labelling of bounded order -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PolyHit

open Finset
open scoped Classical

private theorem hit_of_return (H : Type) [AddCommGroup H] [Fintype H] (d : ℕ) :
    ∃ t : ℕ, HitAt H d t := by
  obtain ⟨n,hr⟩ := returnAll H d
  refine ⟨n, ?_⟩
  intro V _ _ L F f h hf hh
  have hn : ¬ Large L F n := by
    intro hl
    obtain ⟨X,hx,hp,he⟩ := hr h hf hl
    exact hp.not_ge (hh _ hx he)
  unfold Large at hn
  push Not at hn
  obtain ⟨P,hP,hit⟩ := hn
  exact ⟨P,hP.le,hit⟩

private theorem move_hit {G H : Type} [AddCommGroup G] [AddCommGroup H]
    {d t t' : ℕ} (iso : G ≃+ H) (ht : HitAt H d t) (hle : t ≤ t') : HitAt G d t' := by
  intro V _ _ L F f hr hf hp
  obtain ⟨P,hP,hit⟩ := ht hr (hf.map iso.toAddMonoidHom)
    (fun X hx he => hp X hx (iso.injective he))
  exact ⟨P,hP.trans hle,hit⟩

theorem polynomialHits :
    ∀ (g d : ℕ), ∃ t : ℕ, ∀ (H : Type) [AddCommGroup H] [Fintype H],
      Fintype.card H ≤ g → HitAt H d t := by
  intro g d
  let law (m : ℕ) : Finite (AddCommGroup (Fin m)) := Finite.of_injective
    (fun H : AddCommGroup (Fin m) => H.toAdd.add) (fun _ _ h => AddCommGroup.ext h)
  let Family := Σ m : Fin (g+1), AddCommGroup (Fin m.val)
  choose t hit using fun M : Family => @hit_of_return (Fin M.1.val) M.2 _ d
  obtain ⟨b,hb⟩ := Finite.exists_le t
  refine ⟨b,?_⟩
  intro G _ _ hg
  let e := (Fintype.equivFin G).symm
  let M : Family := ⟨⟨Fintype.card G, Nat.lt_succ_of_le hg⟩,e.addCommGroup⟩
  exact @move_hit G (Fin M.1.val) _ M.2 d (t M) b (@AddEquiv.symm _ _ e.add (inferInstance : Add G) e.addEquiv) (hit M) (hb M)

end GroupOptimization.DeltaModularIP.Shared.PolyHit

end
