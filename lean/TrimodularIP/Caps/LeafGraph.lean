import TrimodularIP.Caps.Leaves

/-! # Interpreting stars on four unmarked private leaves -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Caps

open Circuits Representatives Sites Sites.Projection Linkage Matrix Finset Function
open scoped Classical

variable {ι κ τ : Type} [Fintype ι] {n : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ : Fin n → ℤ} {I J S T : Finset ι}
  {u : τ → Fin n → ℝ} {x y z d : Fin n → ℝ}

variable [Fintype κ] {h : LocalData D F γ I} {i j k : ι} {r s : κ} {P : Form n}
variable {l : ι} {a b e : S} {μ : Fin n → ℝ}


abbrev leafGraph (D : Matrix ι (Fin n) ℤ) (F : Matrix κ (Fin n) ℝ)
    (I S : Finset ι) (x : Fin n → ℝ) := graph D F I (Subtype.val : S → ι) x

def hitGraph (h : LocalData D F γ I) (S : Finset ι) (l : ι) (a b : S) :=
  Hit h {l,a.val,b.val}

theorem hitGraph.symm (hh : hitGraph h S l a b) : hitGraph h S l b a := by
  unfold hitGraph
  rwa [show ({l,b.val,a.val} : Finset ι) = {l,a.val,b.val} by ext; simp; tauto]

theorem hitGraph.sub (hh : hitGraph h S l a b) (hl : x ∈ Lifts D I l) :
    leafGraph D F I S x a b := by
  obtain ⟨r,hf,hr⟩ := hit_single h hh
  exact ⟨r,⟨hf,hr _ (by simp),hr _ (by simp)⟩,universalLift (hr l (by simp)) hl⟩

structure StarLaw (h : LocalData D F γ I) (S : Finset ι) (l : ι) : Prop where
  classify : ∀ x ∈ Lifts D I l,
    Edgeless (leafGraph D F I S x) ∨ ∃ a, Star (leafGraph D F I S x) a
  forced : ∀ x ∈ Lifts D I l, ∀ a b : S, a ≠ b → leafGraph D F I S x a b →
    ∀ r, PairRow D F I a.val b.val r → centered F r x = 2/3

theorem Leaves.law (L : Leaves D F I S l) (h : LocalData D F γ I) (hx : Excludes D F γ)
    (hc : Complete h) (ht : TripleFree D I S) (hs : 4 ≤ S.card) : StarLaw h S l := by
  have aux (x) (hl : x ∈ Lifts D I l) :
      (Edgeless (leafGraph D F I S x) ∨ ∃ a, Star (leafGraph D F I S x) a) ∧
      ∀ a b : S, a ≠ b → leafGraph D F I S x a b →
        ∀ r, PairRow D F I a.val b.val r → centered F r x = 2/3 := by
    obtain ⟨U,hj,hu⟩ := L.joint h hx ht hl
    have htr := L.traces h hx hl hu
    have he := L.exactPairs h hc hl hu.1 hj htr
    have hk : 4 ≤ Fintype.card S := by simpa using hs
    have hw := (he.full h).starsFour h.rows hj hk htr
    refine ⟨hw,fun a b hab e r hr ↦ ?_⟩
    rcases hw with hem|⟨i,hi⟩
    · exact (hem _ _ hab e).elim
    exact he.starForced h hj htr hk hi hab e hr
  exact ⟨fun x h ↦ (aux x h).1,fun x h ↦ (aux x h).2⟩

/-- All free rows through a fixed site can be minimized together at l. -/
theorem minimizeThrough (h : LocalData D F γ I) (hx : Excludes D F γ)
    (hi : i ∈ I) (hl : l ∈ I) :
    ∃ x ∈ Lifts D I l, ∀ r, Free D I (centered F r) → Through D F I r i →
      centered F r x = 2/3 → Through D F I r l := by
  let R := univ.filter fun r ↦ Free D I (centered F r) ∧ Through D F I r i
  have hr : Intersecting D F I R :=
    ⟨fun _ h ↦ (mem_filter.mp h).2.1,fun _ h _ g _ ↦
      ⟨i,hi,(mem_filter.mp h).2.2,(mem_filter.mp g).2.2⟩⟩
  obtain ⟨x,hb⟩ := best_exists h hr.totalFree hl
  refine ⟨x,hb.1,fun r hf hu he ↦ ?_⟩
  have hlo := hr.simultaneousAt h hx hl hb.1 hb.2
    (mem_filter.mpr ⟨mem_univ _,hf,hu⟩)
  by_contra hn
  linarith [missedAtMinimum h hb.1 hlo hn]

theorem Leaves.atLeaf (L : Leaves D F I S l) (h : LocalData D F γ I)
    (hx : Excludes D F γ) (ht : TripleFree D I S) (a : S) :
    ∃ x ∈ Lifts D I l, ∀ b : S, a ≠ b →
      (leafGraph D F I S x a b ↔ hitGraph h S l a b) := by
  obtain ⟨x,hl,hm⟩ := minimizeThrough h hx (L.inside a.property) L.center
  refine ⟨_,hl,fun b _ ↦ ⟨?_,fun hh ↦ hh.sub hl⟩⟩
  intro e
  obtain ⟨r,hr,he⟩ := e
  have hu := hm r hr.free hr.left he
  have hs : ({l,a.val,b.val} : Finset ι) ⊆ insert l S := insert_subset (mem_insert_self _ _)
    (insert_subset (mem_insert_of_mem a.property) (singleton_subset_iff.mpr (mem_insert_of_mem b.property)))
  exact ((spokeTripleFree h hx ht L.spokes).mono hs).hit h hx
    (hs.trans (insert_subset L.center L.inside)) ⟨r,hr.free,by
      simp only [forall_mem_insert,mem_singleton,forall_eq];exact ⟨hu,hr.left,hr.right⟩⟩

omit [Fintype ι] [Fintype κ] in
theorem star_neighbor {α : Type} [Fintype α] {G : α → α → Prop} {a : α}
    (hs : Star G a) (hc : 2 ≤ Fintype.card α) : NoIsolate G := by
  intro i
  by_cases he : i = a
  · subst i
    obtain ⟨j,_,hj⟩ := exists_mem_notMem_of_card_lt_card
      (show ({a} : Finset α).card < univ.card by simp;omega)
    have hne : a ≠ j := Ne.symm (mt mem_singleton.mpr hj)
    exact ⟨j,hne,(hs _ _ hne).mpr (.inl rfl)⟩
  exact ⟨a,he,(hs _ _ he).mpr (.inr rfl)⟩

omit [Fintype ι] [Fintype κ] in
theorem subStar {α : Type} {G H : α → α → Prop} {a : α} (hs : Star G a)
    (hh : NoIsolate H) (hy : ∀ {i j}, H i j → H j i)
    (hsub : ∀ {i j}, H i j → G i j) : Star H a := by
  have leaf (i) (hi : i ≠ a) : H i a := by
    obtain ⟨j,hij,hj⟩ := hh i
    have he := ((hs i j hij).mp (hsub hj)).resolve_left hi
    exact he ▸ hj
  intro i j hij
  refine ⟨fun h ↦ (hs i j hij).mp (hsub h),?_⟩
  rintro (rfl|rfl)
  · exact hy (leaf _ hij.symm)
  exact leaf _ hij

theorem Leaves.emptyLift (L : Leaves D F I S l) (h : LocalData D F γ I)
    (hx : Excludes D F γ) (ht : TripleFree D I S) (w : StarLaw h S l)
    (hs : 2 ≤ S.card) (hn : Edgeless (hitGraph h S l)) :
    ∃ x ∈ Lifts D I l, Edgeless (leafGraph D F I S x) := by
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < S.card by omega)
  obtain ⟨x,hl,he⟩ := L.atLeaf h hx ht ⟨i,hi⟩
  refine ⟨x,hl,?_⟩
  rcases w.classify _ hl with hem|⟨a,ha⟩
  · exact hem
  obtain ⟨j,hij,hj⟩ := star_neighbor ha (by simpa using hs) ⟨i,hi⟩
  exact (hn _ _ hij ((he j hij).mp hj)).elim

theorem Leaves.classify (L : Leaves D F I S l) (h : LocalData D F γ I)
    (hx : Excludes D F γ) (ht : TripleFree D I S) (w : StarLaw h S l)
    (hs : 2 ≤ S.card) : Edgeless (hitGraph h S l) ∨ FullStar h S l := by
  by_cases hem : Edgeless (hitGraph h S l)
  · exact .inl hem
  have stars (x) (hl : x ∈ Lifts D I l) : ∃ i, Star (leafGraph D F I S x) i :=
    (w.classify _ hl).resolve_left fun he ↦ hem (fun _ _ hij e ↦ he _ _ hij (hitGraph.sub e hl))
  have hh : NoIsolate (hitGraph h S l) := by
    intro a
    obtain ⟨x,hl,he⟩ := L.atLeaf h hx ht a
    obtain ⟨i,hi⟩ := stars _ hl
    obtain ⟨j,hj,he'⟩ := star_neighbor hi (by simpa using hs) a
    exact ⟨_,hj,(he _ hj).mp he'⟩
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < S.card by omega)
  obtain ⟨x,hl,_⟩ := L.atLeaf h hx ht ⟨a,ha⟩
  obtain ⟨i,hi⟩ := stars _ hl
  have hstar := subStar hi hh hitGraph.symm (fun h ↦ hitGraph.sub h hl)
  exact .inr ⟨i.val,i.property,fun j hj k hk hjk ↦
    hstar ⟨j,hj⟩ ⟨k,hk⟩ (mt (congrArg Subtype.val) hjk) |>.trans
      (by simp only [Subtype.ext_iff])⟩

theorem Leaves.capOfEmpty (L : Leaves D F I S l) (h : LocalData D F γ I)
    (hc : Complete h) (he : Edgeless (hitGraph h S l)) : Cap h (insert l S) := by
  have hs := insert_subset L.center L.inside
  refine ⟨hs,fun i hi j hj ↦ hc _ (hs hi) _ (hs hj),?_⟩
  have no (i j) (hi : i ∈ S) (hj : j ∈ S) (hij : i ≠ j) : ¬ Hit h {l,i,j} :=
    he ⟨i,hi⟩ ⟨j,hj⟩ (mt (congrArg Subtype.val) hij)
  intro i hi₀ j hj₀ k hk₀ hij hik hjk
  rcases mem_insert.mp hi₀ with rfl|hi
  · exact no _ _ ((mem_insert.mp hj₀).resolve_left hij.symm)
      ((mem_insert.mp hk₀).resolve_left hik.symm) hjk
  rcases mem_insert.mp hj₀ with rfl|hj
  · rw [show ({i,j,k} : Finset ι) = {j,i,k} by ext;simp;tauto]
    exact no _ _ hi ((mem_insert.mp hk₀).resolve_left hjk.symm) hik
  rcases mem_insert.mp hk₀ with rfl|hk
  · rw [show ({i,j,k} : Finset ι) = {k,i,j} by ext;simp;tauto]
    exact no _ _ hi hj hij
  have ne (u) (hu : u ∈ S) : l ≠ u := by rintro rfl;exact L.outside hu
  have link (u) (hu : u ∈ S) := hc _ L.center _ (L.inside hu) (ne _ hu)
  exact fourSite h (ne _ hi) (ne _ hj) (ne _ hk) hij hik hjk (link _ hi) (link _ hj) (link _ hk)
    (no _ _ hi hj hij) (no _ _ hi hk hik) (no _ _ hj hk hjk)

theorem Leaves.unmarked (L : Leaves D F I S l) (h : LocalData D F γ I)
    (hx : Excludes D F γ) (hc : Complete h) (ht : TripleFree D I S) (hs : 4 ≤ S.card) :
    Cap h (insert l S) ∨ FullStar h S l :=
  (L.classify h hx ht (L.law h hx hc ht hs) (by omega)).imp_left (L.capOfEmpty h hc)

end GroupOptimization.TrimodularIP.Caps
