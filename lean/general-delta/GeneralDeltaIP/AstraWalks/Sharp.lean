import GeneralDeltaIP.AstraWalks.Costs
import GeneralDeltaIP.ActiveTile.Results

/-! # P.6. Charge one intersection per unordered pair of slots. -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.AstraWalks

open Finset PolyHit
open scoped Classical

open private cut cut_mem core core_mem slots slot_mem cell_mem cut_eq price
  from GeneralDeltaIP.ProfileCones.Results
open private activeCones reindex from GeneralDeltaIP.ActiveTile.Results

theorem sharpCore {V I : Type} [DecidableEq V] [DecidableEq I] [Fintype I]
    {L : Finset (Finset V)} {F : Finset V → ℚ} {M : ℚ} {B : Finset V}
    (h : Reward L F) (cap : ∀ X ∈ L, F X ≤ M) (base : B ∈ L) (u : I → V) :
    let T := core (rows L F) B u
    T ∈ L ∧ F B - ((Fintype.card I).choose 2 : ℚ) * M ≤ F T := by
  let R := rows L F
  let X (J : Finset I) := R.filter fun S ↦ ∃ i ∈ J, u i ∉ S
  let g (J : Finset I) := sky (X J)
  have ok (J) : g J ∈ L ∧ 0 ≤ F (g J) := (h.row_union
    (show X J ⊆ rows L F from filter_subset _ _)).2
  have mem (x : V) (J : Finset I) : x ∈ g J ↔ ∃ i ∈ J, ¬ higher R x (u i) := by
    constructor
    · intro hx
      obtain ⟨S,hs,m⟩ := mem_sky.mp hx
      obtain ⟨a,i,b,c⟩ := mem_filter.mp hs
      exact ⟨i,b,fun q ↦ c (q S a m)⟩
    rintro ⟨i,b,c⟩
    obtain ⟨S,hs,m⟩ := mem_sky.mp (show x ∈ sky (R.filter (u i ∉ ·)) from mem_outside.mpr c)
    exact mem_sky.mpr ⟨S,mem_filter.mpr ⟨(mem_filter.mp hs).1,i,b,(mem_filter.mp hs).2⟩,m⟩
  let A := (univ : Finset I).powersetCard 2
  have eq : cut B g A = core R B u := by
    ext x
    rw [cut_mem,core_mem]
    apply and_congr_right
    intro _
    constructor
    · intro hx i j a b
      by_contra ne
      have two : ({i,j} : Finset I) ∈ A := mem_powersetCard.mpr ⟨subset_univ _,by simp [ne]⟩
      obtain ⟨k,hk,n⟩ := (mem _ _).mp (hx _ two)
      simp only [mem_insert,mem_singleton] at hk
      rcases hk with rfl | rfl
      · exact n a
      · exact n b
    intro unique J hj
    obtain ⟨i,j,ne,rfl⟩ := card_eq_two.mp (mem_powersetCard.mp hj).2
    apply (mem _ _).mpr
    by_cases a : higher R x (u i)
    · exact ⟨j,by simp,fun b ↦ ne (unique i j a b)⟩
    exact ⟨i,by simp,a⟩
  have res := price h cap base g ok A
  rw [eq,show A.card = (Fintype.card I).choose 2 by simp [A]] at res
  exact res

theorem sharpCones :
  ∀ {V I : Type} [DecidableEq V] [DecidableEq I] [Fintype I]
    {L : Finset (Finset V)} {F : Finset V → ℚ} {M : ℚ}
    {B : Finset V} {u : I → V},
    Reward L F → 0 ≤ M → (∀ X ∈ L, F X ≤ M) →
    Up (rows L F) B → (∀ i, u i ∈ B) →
    (∀ i j, higher (rows L F) (u i) (u j) → i = j) →
    ∃ (O : Finset V) (D : I → Finset V),
      O ⊆ B ∧ Apart univ D ∧
      (∀ i, u i ∈ D i ∧ D i ⊆ B ∧ Disjoint O (D i) ∧
        cell (higher (rows L F)) (D i) (u i) = profile (rows L F) (u i)) ∧
      ∀ v : I → V, (∀ i, v i ∈ D i ∧ higher (rows L F) (v i) (u i)) →
      ∀ A : Finset I,
        let S := B \ (O ∪ A.biUnion fun i ↦ cone (higher (rows L F)) (D i) (v i))
        S ∈ L ∧ F B - (((Fintype.card I).choose 2 : ℚ) + Fintype.card I)*M ≤ F S := by
  intro V I _ _ _ L F M B u h pos cap up mem inc
  let R := rows L F
  refine ⟨B \ core R B u, slots R B u, sdiff_subset, ?_, ?_, ?_⟩
  · intro i _ j _ ne
    refine disjoint_left.mpr fun x xi xj ↦ ?_
    obtain ⟨xc, hi⟩ := slot_mem.mp xi
    exact ne ((core_mem.mp xc).2 i j hi (slot_mem.mp xj).2)
  · intro i
    have contained : profile R (u i) ⊆ slots R B u i := by
      intro x hx
      obtain ⟨_, ix, xi⟩ := mem_profile.mp hx
      exact slot_mem.mpr ⟨core_mem.mpr ⟨up.2 _ (mem i) _ ix,
        fun j k xj xk ↦ (inc i j (ix.trans xj)).symm.trans (inc i k (ix.trans xk))⟩, xi⟩
    refine ⟨contained (self_mem_profile (up.1 (mem i))),
      fun x hx ↦ (core_mem.mp (slot_mem.mp hx).1).1,
      disjoint_left.mpr (fun _ ho hd ↦ (mem_sdiff.mp ho).2 (slot_mem.mp hd).1), ?_⟩
    ext x
    constructor
    · intro hx
      obtain ⟨xd, xi, ix⟩ := cell_mem.mp hx
      exact mem_profile.mpr ⟨up.1 (core_mem.mp (slot_mem.mp xd).1).1, ix, xi⟩
    intro hx
    exact cell_mem.mpr ⟨contained hx, (mem_profile.mp hx).2.2, (mem_profile.mp hx).2.1⟩
  intro v hv A
  dsimp only
  rw [cut_eq v (fun i ↦ (hv i).2) A]
  obtain ⟨base, first⟩ := sharpCore h cap (h.up_mem up) u
  obtain ⟨ok, second⟩ := price h cap base (fun i ↦ outside R (v i))
    (fun i ↦ (h.outside (v i)).2) A
  have bd : (A.card : ℚ) ≤ (Fintype.card I : ℚ) := Nat.cast_le.mpr (card_le_univ A)
  refine ⟨ok, ?_⟩
  unfold R at second
  linarith only [first, second, mul_le_mul_of_nonneg_right bd pos]

theorem sharpTile :
  ∀ {V K : Type} [DecidableEq V] [Fintype V] [AddCommGroup K]
    {L : Finset (Finset V)} {F : Finset V → ℚ} {M : ℚ} {B S J : Finset V}
    {f : Finset V → K} {d : ℕ},
    Reward L F → 0 ≤ M → (∀ X ∈ L, F X ≤ M) → Degree d f →
    Up (rows L F) B → Up (rows L F) S → S ⊆ B → J ⊆ S → J.card = d →
    (∀ i ∈ J, ∀ j ∈ J, higher (rows L F) i j → i = j) →
    sieve f J S (profile (rows L F)) ≠ 0 →
    ∃ t : Tile V (Fin d), t.Good B f ∧ t.Offers L F B (F B - ((d.choose 2 : ℚ) + d)*M) := by
  intro V K _ _ _ L F M B S J f d h nonneg bound deg up us sub js size inc nz
  let e : Fin d ≃ ↥J := (Fintype.equivFinOfCardEq (by simpa using size)).symm
  let u (i : Fin d) := (e i).val
  let R := rows L F
  have present (i) : u i ∈ S := js (e i).property
  have incomparable (i j) (p : higher R (u i) (u j)) : i = j :=
    e.injective (Subtype.ext (inc _ (e i).property _ (e j).property p))
  obtain ⟨O, D, ob, ap, slots, offers⟩ :=
    sharpCones h nonneg bound up (fun i ↦ sub (present i)) incomparable
  have deg' : Degree (Fintype.card (Fin d)) f := by simpa using deg
  have live : top f (fun i ↦ cell (higher R) (D i) (u i)) ≠ 0 := by
    have eq : (fun i ↦ cell (higher R) (D i) (u i)) =
        (fun i ↦ profile R (u i)) := funext fun i ↦ (slots i).2.2.2
    have sep : Apart univ (fun i ↦ profile R (u i)) :=
      fun i _ j _ ne ↦ profile_disjoint (fun p ↦ ne (incomparable i j p))
    rw [eq, ← anchorFree deg' sep (fun i ↦ us.profile_subset (present i)),
      reindex deg e (profile R)]
    exact nz
  obtain ⟨v, hv, active⟩ := activeCones deg' ap (higher.refl R)
    (fun _ _ _ a b ↦ a.trans b) (fun i ↦ (slots i).1) live
  let W i := cone (higher R) (D i) (v i)
  have wd (i) : W i ⊆ D i := fun _ hw ↦ (mem_cone.mp hw).1
  refine ⟨⟨O, W⟩, ⟨union_subset ob ?_, ap.mono wd,
    fun i ↦ (slots i).2.2.1.mono_right (wd i), active⟩, ?_⟩
  · intro x hx
    obtain ⟨i, _, xi⟩ := mem_biUnion.mp hx
    exact (slots i).2.1 (wd i xi)
  intro A
  simpa only [Fintype.card_fin, Tile.cut, W, R] using offers v hv A

end GroupOptimization.GeneralDeltaIP.AstraWalks
