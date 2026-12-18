import Challenges.GroupConstrainedIP.Lemmas.TableData

/-!
# Interpolation and coordinate boxes for splitting tables

The increments are indexed, so choosing a subcollection preserves duplicate
transfers. The two complementary collections give complementary traces.
-/

noncomputable section

namespace GroupOptimization.Ports
open Polyhedra ResiduePatterns Finset GroupConstrainedIP
open scoped Classical

section
variable {G : Type}
namespace Table
variable (T : Table G)

@[simp] theorem row_mem (i : Fin T.size) : (T.row i).q ∈ T.domain :=
  mem_image_of_mem _ (mem_univ i)
theorem lattice {q : Triple} (h : q ∈ T.domain) : q ∈ W := by
  obtain ⟨i, _, rfl⟩ := mem_image.mp h
  exact T.valid i

theorem mem_iff {q : Triple} :
    q ∈ T.domain ↔ ∃ h c, T.offers q h c := by
  constructor
  · intro h
    obtain ⟨i, _, rfl⟩ := mem_image.mp h
    exact ⟨_, _, i, rfl⟩
  · rintro ⟨h,c,i,hi⟩
    simpa [hi] using T.row_mem i

variable {T} {q : Triple} {h : G} {c : ℚ}

theorem offers.mem (a : T.offers q h c) : q ∈ T.domain :=
  T.mem_iff.mpr ⟨h,c,a⟩

theorem offers.cost_le (a : T.offers q h c) : traceCost T q ≤ c := by
  obtain ⟨i,hi⟩ := a
  let S := (univ.filter fun j ↦ (T.row j).q = q).image fun j ↦ (T.row j).c
  have hc : c ∈ S := mem_image.mpr ⟨i,by simp [hi],by simp [hi]⟩
  have hn : S.Nonempty := ⟨_,hc⟩
  change S.min.untopD 0 ≤ c
  rw [← coe_min' hn,WithTop.untopD_coe]
  exact min'_le _ _ hc

theorem cost_mem (a : q ∈ T.domain) : ∃ h, T.offers q h (traceCost T q) := by
  obtain ⟨i,_,hi⟩ := mem_image.mp a
  let S := (univ.filter fun j ↦ (T.row j).q = q).image fun j ↦ (T.row j).c
  have hn : S.Nonempty := ⟨_,mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ i,hi⟩)⟩
  have hm : traceCost T q ∈ S := by
    change S.min.untopD 0 ∈ S
    rw [← coe_min' hn,WithTop.untopD_coe]
    exact min'_mem _ _
  obtain ⟨j,hj,hc⟩ := mem_image.mp hm
  exact ⟨(T.row j).h,j,by rw [← hc,← (mem_filter.mp hj).2]⟩

end Table
end

def Within {J : Type} (c z : J → ℤ) : Prop :=
  ∀ j, min 0 (z j) ≤ c j ∧ c j ≤ max 0 (z j)

theorem ConformalWithin {J : Type} {c z : J → ℤ} (h : ConformalTo c z) (hu : ∀ j, |c j| ≤ 1) :
    Within c z := by
  intro i
  obtain ⟨hz,hs⟩ := h i
  rcases mul_nonneg_iff.mp hs with h|h <;> have := abs_le.mp (hu i) <;> omega

section
variable {ι : Type*}
variable {J : Type} {z : J → ℤ} {c : ι → J → ℤ} {s t : Finset ι}

/-- Conformity to a common displacement makes every subcollection sum lie
coordinatewise between zero and the sum of the whole collection. -/
theorem conformal_subsum (hc : ∀ i ∈ s, Within (c i) z) (ht : t ⊆ s) :
    Within (∑ i ∈ t, c i) (∑ i ∈ s, c i) := by
  intro j
  simp only [Finset.sum_apply]
  rcases le_total 0 (z j) with h | h
  · have nn (i) (hi : i ∈ s) : 0 ≤ c i j := by
      simpa only [min_eq_left h] using (hc i hi j).1
    have lo := sum_nonneg (s := t) (f := fun i ↦ c i j) (fun i hi ↦ nn i (ht hi))
    have up := sum_le_sum_of_subset_of_nonneg (f := fun i ↦ c i j) ht
      (fun i hi _ ↦ nn i hi)
    exact ⟨(min_le_left _ _).trans lo, up.trans (le_max_right _ _)⟩
  · have np (i) (hi : i ∈ s) : c i j ≤ 0 := by
      simpa only [max_eq_left h] using (hc i hi j).2
    have up := sum_nonpos (s := t) (f := fun i ↦ c i j) (fun i hi ↦ np i (ht hi))
    have lo := sum_le_sum_of_subset_of_nonpos (f := fun i ↦ c i j) ht
      (fun i hi _ ↦ np i hi)
    exact ⟨(min_le_right _ _).trans lo, up.trans (le_max_left _ _)⟩

end

section
variable {d t u : Triple} {o i j : Fin 3} {ι κ : Type*}

theorem lattice_sum {s : Finset ι} {f : ι → Triple}
    (h : ∀ x ∈ s, f x ∈ W) : ∑ x ∈ s, f x ∈ W := by
  change (∑ x ∈ s, f x) 0 + (∑ x ∈ s, f x) 1 + (∑ x ∈ s, f x) 2 = 0
  simp only [Triple, Vec, Finset.sum_apply, ← sum_add_distrib]
  exact sum_eq_zero fun i hi ↦ h i hi

theorem lattice_sub (ht : t ∈ W) (hu : u ∈ W) : t - u ∈ W := by
  simp only [W, Set.mem_ofPred_eq, Pi.sub_apply] at *
  omega

/-- A common coordinate for all conformal unit transfers of d. -/
def Centre (d : Triple) (o : Fin 3) : Prop :=
  (∀ i, i ≠ o → 0 ≤ d i) ∨ (∀ i, i ≠ o → d i ≤ 0)

theorem centre_exists (d : Triple) : ∃ o, Centre d o := by
  have h : Centre d 0 ∨ Centre d 1 ∨ Centre d 2 := by
    simp [Centre, Fin.forall_fin_succ]
    omega
  rcases h with h|h|h
  · exact ⟨0,h⟩
  · exact ⟨1,h⟩
  · exact ⟨2,h⟩

/-- In a zero-sum triple the two off-centre values determine the third. -/
theorem lattice_ext (o : Fin 3) (ht : t ∈ W) (hu : u ∈ W)
    (h : ∀ i, i ≠ o → t i = u i) : t = u := by
  ext i
  simp only [W, Set.mem_ofPred_eq] at ht hu
  have h₀ := h 0
  have h₁ := h 1
  have h₂ := h 2
  fin_cases o <;> fin_cases i <;> simp_all <;> omega

theorem off_centre (o : Fin 3) (ht : t ∈ W) (h : t ≠ 0) :
    ∃ i, i ≠ o ∧ t i ≠ 0 := by
  by_contra! hn
  exact h (lattice_ext o ht (by simp [W]) hn)

/-- An increment can change at most one off-centre value. -/
theorem Centre.unique (h : Centre d o) (ht : t ∈ UnitTransferOrZero) (ha : Within t d)
    (hi : i ≠ o) (hj : j ≠ o) (hx : t i ≠ 0) (hy : t j ≠ 0) : i = j := by
  by_contra hne
  have hs : o ≠ i ∧ o ≠ j := ⟨Ne.symm hi,Ne.symm hj⟩
  have he : t o + t i + t j = 0 := by
    have hz : ∑ k, t k = 0 := by rw [Fin.sum_univ_three]; exact ht.1
    have eq : univ = ({o,i,j} : Finset (Fin 3)) := by
      symm
      apply eq_of_subset_of_card_le (subset_univ _)
      simp [hne, hs.1, hs.2]
    rw [eq] at hz
    simpa [hne, hs.1, hs.2, add_assoc] using hz
  have ho := abs_le.mp (ht.2 o)
  have h₁ := ha i
  have h₂ := ha j
  rcases h with h|h <;> have := h i hi <;> have := h j hj <;> omega

theorem Centre.determine (h : Centre d o) (hi : i ≠ o)
    (ht : t ∈ UnitTransferOrZero) (ha : Within t d) (hx : t i ≠ 0)
    (hu : u ∈ UnitTransferOrZero) (hb : Within u d) (hy : u i ≠ 0) : t = u := by
  apply lattice_ext o ht.1 hu.1
  intro j hj
  by_cases e : i = j
  · subst j
    have := abs_le.mp (ht.2 i)
    have := abs_le.mp (hu.2 i)
    have := ha i
    have := hb i
    omega
  · have h₁ : t j = 0 := by
      by_contra hz
      exact e (h.unique ht ha hi hj hx hz)
    have h₂ : u j = 0 := by
      by_contra hz
      exact e (h.unique hu hb hi hj hy hz)
    exact h₁.trans h₂.symm

/-- With a common orientation, no changes at one coordinate cancel. -/
theorem count_changes {s : Finset ι} {f : ι → Triple}
    (hf : ∀ x ∈ s, f x ∈ UnitTransferOrZero ∧ Within (f x) d) (i : Fin 3) :
    (s.filter fun x ↦ f x i ≠ 0).card = ((∑ x ∈ s, f x) i).natAbs := by
  simp only [Triple, Vec, Finset.sum_apply]
  rw [← @Nat.cast_inj ℤ, Int.natCast_natAbs, ← sum_boole]
  rcases le_total 0 (d i) with h|h
  · have hn (x) (hx : x ∈ s) : 0 ≤ f x i := by
      have := (hf x hx).2 i
      omega
    rw [abs_of_nonneg (sum_nonneg hn)]
    exact sum_congr rfl fun x hx ↦ by
      have := abs_le.mp ((hf x hx).1.2 i)
      have := hn x hx
      split <;> omega
  · have hn (x) (hx : x ∈ s) : f x i ≤ 0 := by
      have := (hf x hx).2 i
      omega
    rw [abs_of_nonpos (sum_nonpos hn), ← sum_neg_distrib]
    exact sum_congr rfl fun x hx ↦ by
      have := abs_le.mp ((hf x hx).1.2 i)
      have := hn x hx
      split <;> omega

/-- All nonzero increments have one common positive or one common negative index. -/
theorem common_index {s : Finset ι} {f : ι → Triple}
    (hf : ∀ x ∈ s, f x ∈ UnitTransferOrZero ∧ Within (f x) d) :
    ∃ o, (∀ x ∈ s, f x ≠ 0 → f x o = 1) ∨ (∀ x ∈ s, f x ≠ 0 → f x o = -1) := by
  obtain ⟨o,ho⟩ := centre_exists d
  refine ⟨o, ?_⟩
  rcases ho with ho|ho
  · right
    intro x hx hn
    have h₁ := abs_le.mp ((hf x hx).1.2 o)
    by_contra h
    have ha (j) : 0 ≤ f x j := by
      by_cases he : j = o
      · subst j; omega
      have := ho j he
      have := (hf x hx).2 j
      omega
    apply hn
    ext i
    have hz := (hf x hx).1.1
    change f x 0 + f x 1 + f x 2 = 0 at hz
    have := ha 0
    have := ha 1
    have := ha 2
    fin_cases i <;> simp <;> omega
  · left
    intro x hx hn
    have h₁ := abs_le.mp ((hf x hx).1.2 o)
    by_contra h
    have ha (j) : f x j ≤ 0 := by
      by_cases he : j = o
      · subst j; omega
      have := ho j he
      have := (hf x hx).2 j
      omega
    apply hn
    ext i
    have hz := (hf x hx).1.1
    change f x 0 + f x 1 + f x 2 = 0 at hz
    have := ha 0
    have := ha 1
    have := ha 2
    fin_cases i <;> simp <;> omega

theorem Centre.fibre {s : Finset ι} {f : ι → Triple}
    (h : Centre d o) (hi : i ≠ o) (ht : t ∈ UnitTransferOrZero) (ha : Within t d) (hx : t i ≠ 0)
    (hf : ∀ x ∈ s, f x ∈ UnitTransferOrZero ∧ Within (f x) d) :
    (s.filter fun x ↦ f x = t).card = ((∑ x ∈ s, f x) i).natAbs := by
  rw [← count_changes hf]
  congr 1
  ext x
  simp only [mem_filter, and_congr_right_iff]
  intro hxs
  exact ⟨fun he ↦ he.symm ▸ hx, fun hz ↦
    h.determine hi (hf x hxs).1 (hf x hxs).2 hz ht ha hx⟩

/-- Equal total trace change forces equal multiplicities of each nonzero transfer. -/
theorem multiplicity {s : Finset ι} {r : Finset κ} {f : ι → Triple} {g : κ → Triple}
    (hf : ∀ x ∈ s, f x ∈ UnitTransferOrZero ∧ Within (f x) d) (hs : ∑ x ∈ s, f x = d)
    (hg : ∀ y ∈ r, g y ∈ UnitTransferOrZero ∧ Within (g y) d) (hr : ∑ y ∈ r, g y = d)
    (hn : t ≠ 0) :
    (s.filter fun x ↦ f x = t).card = (r.filter fun y ↦ g y = t).card := by
  by_cases ht : t ∈ UnitTransferOrZero ∧ Within t d
  · obtain ⟨o,ho⟩ := centre_exists d
    obtain ⟨i,hi,hx⟩ := off_centre o ht.1.1 hn
    rw [ho.fibre hi ht.1 ht.2 hx hf, ho.fibre hi ht.1 ht.2 hx hg, hs, hr]
  · have h₁ : ∀ x ∈ s, f x ≠ t := fun x hx he ↦ ht (he ▸ hf x hx)
    have h₂ : ∀ y ∈ r, g y ≠ t := fun y hy he ↦ ht (he ▸ hg y hy)
    rw [filter_eq_empty_iff.mpr h₁, filter_eq_empty_iff.mpr h₂, card_empty, card_empty]

end

section
variable {ι : Type*} {G : Type} {d u : Triple}

/-- A trace between the endpoints is attained by a subcollection of
the given increments. This statement keeps their indices intact. -/
theorem subcollection {s : Finset ι} {f : ι → Triple}
    (hf : ∀ x ∈ s, f x ∈ UnitTransferOrZero ∧ Within (f x) d) (hs : ∑ x ∈ s, f x = d)
    (hu : u ∈ W) (ha : Within u d) :
    ∃ r ⊆ s, ∑ x ∈ r, f x = u := by
  classical
  obtain ⟨o,ho⟩ := centre_exists d
  have pick (i : Fin 3) :
      ∃ r ⊆ s.filter (fun x ↦ f x i ≠ 0), r.card = (u i).natAbs := by
    apply exists_subset_card_eq
    rw [count_changes hf, hs]
    have := ha i
    omega
  choose part hp hc using pick
  let r := (univ.erase o).biUnion part
  have hsub : r ⊆ s := by
    intro x hx
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx
    exact (mem_filter.mp (hp i hi)).1
  refine ⟨r, hsub, lattice_ext o (lattice_sum fun x hx ↦ (hf x (hsub hx)).1.1) hu ?_⟩
  intro i hi
  have he : r.filter (fun x ↦ f x i ≠ 0) = part i := by
    ext x
    constructor
    · intro hx
      obtain ⟨hx,hxi⟩ := mem_filter.mp hx
      obtain ⟨j,hj,hxj⟩ := mem_biUnion.mp hx
      obtain ⟨hs',hne⟩ := mem_filter.mp (hp j hxj)
      obtain ⟨ht,ht'⟩ := hf x hs'
      rw [ho.unique ht ht' hi (mem_erase.mp hj).1 hxi hne]
      exact hxj
    · intro hx
      refine mem_filter.mpr ⟨mem_biUnion.mpr ⟨i, by simp [hi], hx⟩, ?_⟩
      exact (mem_filter.mp (hp i hx)).2
  have hcard := hc i
  rw [← he, count_changes (s := r) (fun x hx ↦ hf x (hsub hx))] at hcard
  have ht := conformal_subsum (fun x hx ↦ (hf x hx).2) hsub i
  rw [hs] at ht
  have := ha i
  omega

/-- Coordinatewise interval between two vectors, in either orientation. -/
def Between {J : Type} (a b c : J → ℤ) : Prop :=
  ∀ i, min (a i) (b i) ≤ c i ∧ c i ≤ max (a i) (b i)

theorem Between.conformal {J : Type} {a b c : J → ℤ} (h : Between a b c) :
    Within (c - a) (b - a) := by
  intro i
  have := h i
  simp only [Pi.sub_apply]
  omega

variable [AddCommGroup G] {T : Table G} {q r : Triple} {h k : G} {c b : ℚ}

private theorem other_block {A : Type*} [AddCommGroup A] {a b : A} {n : ℕ}
    {f : Fin n → A} (hf : ∑ i, f i = b - a) (s : Finset (Fin n)) :
    a + (∑ i with i ∉ s, f i) = b - ∑ i ∈ s, f i := by
  have he := sum_filter_add_sum_filter_not (s := univ) (fun i ↦ i ∈ s) f
  rw [show (univ.filter fun i ↦ i ∈ s) = s by ext; simp, hf] at he
  rw [show (∑ i with i ∉ s, f i) = b - a - ∑ i ∈ s, f i from
    eq_sub_of_add_eq (by rw [add_comm, he])]
  abel

/-- A fixed list with the full two-block guarantee for every subset of indices. -/
theorem Table.Splitting.two (hs : T.Splitting) (a : T.offers q h c) (z : T.offers r k b) :
    ∃ D : Changes G, (∑ i, D.step i) = r - q ∧ (∑ i, D.label i) = k - h ∧
      (∀ i, D.step i ∈ UnitTransferOrZero ∧ Within (D.step i) (r - q)) ∧
      ∀ s : Finset (Fin D.n), ∃ p p',
        T.offers (q + ∑ i ∈ s, D.step i) (h + ∑ i ∈ s, D.label i) p ∧
        T.offers (r - ∑ i ∈ s, D.step i) (k - ∑ i ∈ s, D.label i) p' ∧ p+p' ≤ c+b := by
  obtain ⟨D,hq,hh,hf,hp⟩ := hs a z
  have hw (i) : D.step i ∈ UnitTransferOrZero ∧ Within (D.step i) (r-q) :=
    ⟨(hf i).1,ConformalWithin (hf i).2 (hf i).1.2⟩
  refine ⟨D,hq,hh,hw,fun s ↦ ?_⟩
  let f (i) : Fin 2 := if i ∈ s then 0 else 1
  obtain ⟨p,ho,hle⟩ := hp 2 (by decide) f
  refine ⟨p 0,p 1,?_,?_,?_⟩
  · have he : univ.filter (fun i ↦ f i = 0) = s := by ext; simp [f]
    simpa only [he] using ho 0
  · have he : univ.filter (fun i ↦ f i = 1) = univ.filter (fun i ↦ i ∉ s) := by
      ext i
      by_cases h : i ∈ s <;> simp [f,h]
    simpa only [he, other_block hq s, other_block hh s] using ho 1
  · rw [Fin.sum_univ_two] at hle
    linarith

/-- Paper II, splitting and interpolation, part (ii). -/
theorem Table.Splitting.interpolate (hs : T.Splitting)
    (a : T.offers q h c) (z : T.offers r k b) (hu : u ∈ W) (ha : Between q r u) :
    ∃ h₁ h₂ p p', T.offers u h₁ p ∧ T.offers (q+r-u) h₂ p' ∧
      h₁+h₂ = h+k ∧ p+p' ≤ c+b := by
  obtain ⟨D,hq,_,hf,hp⟩ := hs.two a z
  obtain ⟨s,_,he⟩ := subcollection (fun i _ ↦ hf i) hq
    (lattice_sub hu (T.lattice a.mem)) ha.conformal
  obtain ⟨p,p',h₁,h₂,hc⟩ := hp s
  rw [he, add_sub_cancel] at h₁
  rw [he, show r - (u-q) = q+r-u by abel] at h₂
  exact ⟨_,_,p,p',h₁,h₂,by abel,hc⟩


end

section

def traceHull (S : Set Triple) :=
  {q ∈ W | ∀ i, (∃ u ∈ S, u i ≤ q i) ∧ ∃ v ∈ S, q i ≤ v i}

variable {a b q : Triple} {S : Finset Triple}

/-- Predicate on finite sets of traces, including the empty set. -/
structure Filled (S : Finset Triple) : Prop where
  lattice : ∀ ⦃q⦄, q ∈ S → q ∈ W
  interval : ∀ ⦃a b q⦄, a ∈ S → b ∈ S → q ∈ W → Between a b q → q ∈ S

private theorem pair {a b c d t : ℤ} (lo : c+d ≤ t) (hi : t ≤ a+b) :
    ∃ x y, x+y = t ∧ min a c ≤ x ∧ x ≤ max a c ∧ min b d ≤ y ∧ y ≤ max b d := by
  let x := max (min a c) (t - max b d)
  refine ⟨x,t-x,?_⟩
  dsimp [x]
  omega

theorem Filled.axis (h : Filled S) (ha : a ∈ S) (hb : b ∈ S)
    (i : Fin 3) {t : ℤ} (ht : a i ≤ t ∧ t ≤ b i) :
    ∃ q ∈ S, q i = t := by
  have h₁ := h.lattice ha
  have h₂ := h.lattice hb
  simp only [W, Set.mem_ofPred_eq] at h₁ h₂
  fin_cases i <;> simp at ht
  · obtain ⟨x,y,hs,hx,kx,hy,ky⟩ := pair (a := a 1) (b := a 2) (c := b 1) (d := b 2)
      (t := -t) (by omega) (by omega)
    exact ⟨![t,x,y], h.interval ha hb (by simp [W]; omega)
      (by intro j; fin_cases j <;> simp <;> omega), rfl⟩
  · obtain ⟨x,y,hs,hx,kx,hy,ky⟩ := pair (a := a 0) (b := a 2) (c := b 0) (d := b 2)
      (t := -t) (by omega) (by omega)
    exact ⟨![x,t,y], h.interval ha hb (by simp [W]; omega)
      (by intro j; fin_cases j <;> simp <;> omega), rfl⟩
  · obtain ⟨x,y,hs,hx,kx,hy,ky⟩ := pair (a := a 0) (b := a 1) (c := b 0) (d := b 1)
      (t := -t) (by omega) (by omega)
    exact ⟨![x,y,t], h.interval ha hb (by simp [W]; omega)
      (by intro j; fin_cases j <;> simp <;> omega), rfl⟩

theorem Filled.width (h : Filled S) (ha : a ∈ S) (hb : b ∈ S) (i : Fin 3) :
    b i - a i ≤ (S.card : ℤ) - 1 := by
  have hi : Icc (a i) (b i) ⊆ S.image (fun x ↦ x i) :=
    fun _ ht ↦ mem_image.mpr (h.axis ha hb i (mem_Icc.mp ht))
  have hc := (card_le_card hi).trans card_image_le
  rw [Int.card_Icc] at hc
  omega

theorem Filled.hull (h : Filled S) : traceHull (↑S) = ↑S := by
  ext q
  change q ∈ traceHull (↑S) ↔ q ∈ S
  constructor
  · rintro ⟨hq,hw⟩
    obtain ⟨⟨a,ha,ha₀⟩,b,hb,hb₀⟩ := hw 0
    obtain ⟨x,hx,hx₀⟩ := h.axis ha hb 0 ⟨ha₀,hb₀⟩
    have hq' : q 0 + q 1 + q 2 = 0 := hq
    have hx' : x 0 + x 1 + x 2 = 0 := h.lattice hx
    rcases le_total (x 1) (q 1) with h₁|h₁
    · obtain ⟨y,hy,hy₁⟩ := (hw 1).2
      obtain ⟨z,hz,hz₂⟩ := (hw 2).1
      by_cases hy₂ : y 2 ≤ q 2
      · exact h.interval hx hy hq (by intro i; fin_cases i <;> simp <;> omega)
      by_cases hz₁ : q 1 ≤ z 1
      · exact h.interval hx hz hq (by intro i; fin_cases i <;> simp <;> omega)
      have hy' : y 0 + y 1 + y 2 = 0 := h.lattice hy
      have hz' : z 0 + z 1 + z 2 = 0 := h.lattice hz
      exact h.interval hy hz hq (by intro i; fin_cases i <;> simp <;> omega)
    · obtain ⟨y,hy,hy₁⟩ := (hw 1).1
      obtain ⟨z,hz,hz₂⟩ := (hw 2).2
      by_cases hy₂ : q 2 ≤ y 2
      · exact h.interval hx hy hq (by intro i; fin_cases i <;> simp <;> omega)
      by_cases hz₁ : z 1 ≤ q 1
      · exact h.interval hx hz hq (by intro i; fin_cases i <;> simp <;> omega)
      have hy' : y 0 + y 1 + y 2 = 0 := h.lattice hy
      have hz' : z 0 + z 1 + z 2 = 0 := h.lattice hz
      exact h.interval hy hz hq (by intro i; fin_cases i <;> simp <;> omega)
  · intro hq
    exact ⟨h.lattice hq, fun _ ↦ ⟨⟨q,hq,le_rfl⟩,q,hq,le_rfl⟩⟩

namespace Table

variable {G : Type} [AddCommGroup G] {T : Table G}

theorem Splitting.filled (hs : T.Splitting) : Filled T.domain where
  lattice _ hx := T.lattice hx
  interval := by
    intro a b q ha hb hq h
    obtain ⟨_,_,hx⟩ := T.mem_iff.mp ha
    obtain ⟨_,_,hy⟩ := T.mem_iff.mp hb
    obtain ⟨_,_,_,_,hz,_⟩ := hs.interpolate hx hy hq h
    exact hz.mem

/-- The three coordinate bounds describe the entire domain. -/
theorem Splitting.hull (hs : T.Splitting) : traceHull (↑T.domain) = ↑T.domain :=
  hs.filled.hull

theorem Splitting.width (hs : T.Splitting) (ha : a ∈ T.domain) (hb : b ∈ T.domain)
    (i : Fin 3) : (b i - a i).natAbs ≤ T.domain.card - 1 := by
  have := hs.filled.width ha hb i
  have := hs.filled.width hb ha i
  omega

theorem Splitting.tilted (hs : T.Splitting) (f : Triple → ℝ)
    (hf : ∀ a ∈ W, ∀ b ∈ W, ∀ q ∈ W,
      f a + f b = f q + f (a+b-q)) :
    Filled (T.domain.filter fun a ↦ ∀ b ∈ T.domain,
      (traceCost T a : ℝ) - f a ≤ traceCost T b - f b) where
  lattice _ hx := T.lattice (mem_filter.mp hx).1
  interval := by
    intro a b q ha hb hq h
    obtain ⟨ha,ha'⟩ := mem_filter.mp ha
    obtain ⟨hb,hb'⟩ := mem_filter.mp hb
    obtain ⟨_,hx⟩ := cost_mem ha
    obtain ⟨_,hy⟩ := cost_mem hb
    obtain ⟨_,_,p,p',hz,hw,_,hle⟩ := hs.interpolate hx hy hq h
    refine mem_filter.mpr ⟨hz.mem, fun x hxx ↦ ?_⟩
    have hcost := hf a (T.lattice ha) b (T.lattice hb) q hq
    have h₁ : (traceCost T q : ℝ) ≤ p := by exact_mod_cast hz.cost_le
    have h₂ : (traceCost T (a+b-q) : ℝ) ≤ p' := by exact_mod_cast hw.cost_le
    have h₃ : (p : ℝ) + p' ≤ traceCost T a + (traceCost T b : ℝ) := by exact_mod_cast hle
    linarith [hb' _ hw.mem, ha' x hxx]

end Table
end

end GroupOptimization.Ports
