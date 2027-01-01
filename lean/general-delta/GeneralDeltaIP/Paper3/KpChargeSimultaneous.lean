import GeneralDeltaIP.Paper3.KpChargeMarks
import GeneralDeltaIP.Paper3.KpToggle

/-!
# Simultaneous high-order supports and the full response calculation
-/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

namespace Kp.Charge

open Matrix Binary Relations Block Clique Function
open Module (finrank)
open scoped Classical


variable {E M : Type} [Fintype E] [Fintype M] {k : ℕ} {X : Space E} {t : E → E}
    {f : Bits E →ₗ[ZMod 2] Bits M} {g : Bits E →ₗ[ZMod 2] Bits (Fin k)}
    {R Y : Set M} {i : E} {w : Bits E} {a : M}


open Routing Signed

theorem small_union {I V : Type} [Fintype I] [Fintype V] (T : I → Set V)
    (le : ∀ i, (T i).ncard ≤ 3) (A : Set I) : (⋃ i ∈ A, T i).ncard ≤ 3 * A.ncard := by
  induction A, Set.toFinite A using Set.Finite.induction_on with
  | empty => simp
  | @insert i A hi _ ih =>
    rw [Set.biUnion_insert,Set.ncard_insert_of_notMem hi]
    exact (Set.ncard_union_le _ _).trans (by have := le i; omega)

theorem enclosure {I : Type} [Fintype I] {n : ℕ}
    {L : I → Set (M ⊕ E)} (vis : Visible X t f g R Y)
    (full : Full (stars (sees X t f R)) L) (space : 4*n < Fintype.card I)
    (low : Low (stars (sees X t f R)) L (target X t f R w) n) :
    Low (stars (sees X t f R)) L (Sum.inl '' locations X t f R w) (4*n) := by
  let T := sees X t f R
  obtain ⟨A,B,⟨cut,keep,miss⟩,bound⟩ := low
  let J : Set E := Sum.inr ⁻¹' (A ∩ B)
  have size : J.ncard ≤ n :=
    (Set.ncard_le_ncard_of_injOn Sum.inr (fun _ m ↦ m) Sum.inr_injective.injOn).trans bound
  let K : Set (M ⊕ E) := ⋃ i ∈ J, Sum.inl '' T i
  have small : K.ncard ≤ 3*n :=
    (small_union (fun i ↦ Sum.inl '' T i) (fun i ↦
      (Set.ncard_image_le (f := Sum.inl)).trans (vis.small i)) J).trans (Nat.mul_le_mul_left _ size)
  have contain : Sum.inl '' locations X t f R w ⊆ A ∪ K := by
    rintro _ ⟨a,ha,rfl⟩
    by_cases free : ∀ i ∈ busy X t w, a ∈ T i → ¬(T i).Nontrivial
    · exact .inl (keep (show Sum.inl a ∈ target X t f R w from ⟨ha,free⟩))
    push Not at free
    obtain ⟨i,hi,hit,nt⟩ := free
    have ia := keep (show Sum.inr i ∈ target X t f R w from ⟨hi,nt⟩)
    by_cases ib : Sum.inr i ∈ B
    · exact .inr (Set.mem_iUnion₂.mpr ⟨i,⟨ia,ib⟩,a,hit,rfl⟩)
    exact .inl (cut.edge (b := 0) (show (stars T).adj (.inr i) (.inl a) 0 from ⟨hit,trivial⟩) ia ib)
  have loA : Low (stars T) L A n := ⟨A,B,⟨cut,Set.Subset.rfl,miss⟩,bound⟩
  obtain ⟨X',Y',⟨sep,incl,avoid⟩,cost⟩ := lowUnion _ _ _ _ _ _ full loA
    (selfLow full (show K.ncard < Fintype.card I by omega)) (by omega)
  exact ⟨X',Y',⟨sep,contain.trans incl,avoid⟩,by omega⟩

theorem disjoint_high {V I D : Type} [Fintype V] [Fintype I] [Fintype D] {G : Net V}
    {L : I → Set V} {n : ℕ} (full : Full G L) (z : D × Fin (n+1) → V) (inj : Injective z)
    (space : Fintype.card (D × Fin (n+1)) < Fintype.card I)
    (free : Free G L (Set.range z)) (a : D) (S : Set V) (contains : ∀ j, z (a,j) ∈ S) :
    ¬ Low G L S n := by
  intro low
  let T := Set.range fun j ↦ z (a,j)
  let J := Set.range z \ T
  have sub : T ⊆ Set.range z := by
    rintro _ ⟨j,rfl⟩
    exact ⟨_,rfl⟩
  have eq : (Set.range z).ncard = T.ncard + J.ncard := by
    have split := Set.ncard_inter_add_ncard_sdiff_eq_ncard (Set.range z) T
    rw [Set.inter_eq_self_of_subset_right sub] at split
    exact split.symm
  have size : T.ncard = n+1 := by
    unfold T
    rw [Set.ncard_range_of_injective (fun _ _ e ↦ (Prod.mk.inj (inj e)).2),Nat.card_fin]
  have small : (Set.range z).ncard < Fintype.card I := by
    rwa [Set.ncard_range_of_injective inj,Nat.card_eq_fintype_card]
  obtain ⟨A,B,⟨cut,incl,miss⟩,bound⟩ := lowUnion _ _ _ _ _ _ full low
    (selfLow full (show J.ncard < Fintype.card I by omega)) (by omega)
  have cover : Set.range z ⊆ S ∪ J := by
    intro x hx
    by_cases m : x ∈ T
    · obtain ⟨j,rfl⟩ := m
      exact .inl (contains j)
    exact .inr ⟨hx,m⟩
  have ge := free A B ⟨cut,cover.trans incl,miss⟩
  omega

theorem simultaneous {H I : Type} [Fintype H] [Fintype I] {n : ℕ} {L : I → Set (M ⊕ E)}
    (vis : Visible X t f g R Y) (full : Full (stars (sees X t f R)) L)
    (w : H → Bits E) (space : 4 * (Fintype.card H * (n+1)) < Fintype.card I)
    (high : ∀ h, ¬ Low (stars (sees X t f R)) L (Sum.inl '' locations X t f R (w h))
      (4 * (Fintype.card H * (n+1)))) :
    ∃ c : ∀ i, Choice X t f g R Y i,
      ∀ h, ¬ Low (stars (sees X t f R)) L (support (response c (w h))) n := by
  let A := H × Fin (n+1)
  let T (a : A) := target X t f R (w a.1)
  have card : Fintype.card A = Fintype.card H * (n+1) := by simp [A]
  have big (a : A) : ¬ Low (stars (sees X t f R)) L (T a) (Fintype.card A) := by
    rw [card]
    exact fun low ↦ high a.1 (enclosure vis full space low)
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card I by omega)
  obtain ⟨v,_⟩ := full.1 i
  let _ : Nonempty (M ⊕ E) := ⟨v⟩
  obtain ⟨z,inj,hit,free⟩ := Toggle.free_marks full (by omega) big
  obtain ⟨c,hits⟩ := mark_all vis (fun a : A ↦ w a.1) z inj hit
  exact ⟨c,fun h ↦ disjoint_high full z inj (by rw [Fintype.card_prod,Fintype.card_fin]; omega)
    free h _ (fun j ↦ hits (h,j))⟩

def pinSet (c : ∀ i, Choice X t f g R Y i) := ⋃ i, (c i).pins

theorem response_local (c : ∀ i, Choice X t f g R Y i) {w : Bits E}
    (sub : support w ⊆ t ⁻¹' {i}) : response c w = (c i).resp w := by
  simp only [response,LinearMap.sum_apply,LinearMap.comp_apply]
  rw [Fintype.sum_eq_single i]
  · exact congrArg (c i).resp (Set.indicator_eq_self.mpr sub)
  intro j ne
  have zero : cell t j w = 0 := by
    change (t ⁻¹' {j}).indicator w = 0
    ext e
    by_cases h : t e = j
    · have off : w e = 0 := not_ne_iff.mp (fun nz ↦ ne (h.symm.trans (sub nz)))
      simp [h,off]
    simp [h]
  rw [zero,map_zero]

theorem response_carries (vis : Visible X t f g R Y)
    (c : ∀ i, Choice X t f g R Y i) {w : Bits E} (hw : w ∈ X) :
    response c w = ordinary R f w := by
  have sum : ∑ i, cell t i w = w := Pair.CellGraph.splitCells t w
  calc
    _ = ∑ i, ordinary R f (cell t i w) := by
      simp only [response,LinearMap.sum_apply,LinearMap.comp_apply]
      apply Finset.sum_congr rfl
      intro i _
      exact (c i).conserve _ (Section.mem.mpr ⟨vis.pieces.1 {i} _ hw,cell_sub⟩)
    _ = _ := by rw [← map_sum,sum]

theorem response_free (vis : Visible X t f g R Y) (c : ∀ i, Choice X t f g R Y i)
    {p : Bits M} (zero : Set.EqOn p 0 Y) (x : Bits E) :
    (Traced X f g x p 0 ∧ ∀ e ∈ pinSet c, x e = 0) ↔
      ∃ v : Bits E, ∀ w, w ⬝ᵥ x = response c w ⬝ᵥ Sum.elim p v := by
  constructor
  · rintro ⟨tr,off⟩
    choose v read using fun i ↦ ((c i).free p zero x).mp
      ⟨fun _ h ↦ tr _ (Section.mem.mp h).1, fun _ h ↦ off _ (Set.mem_iUnion.mpr ⟨i,h⟩)⟩
    let u := fun i ↦ v i i
    refine ⟨u,?_⟩
    intro w
    have sum : ∑ i, cell t i w = w := Pair.CellGraph.splitCells t w
    calc
      _ = (∑ i, cell t i w) ⬝ᵥ x := by rw [sum]
      _ = _ := by
        simp only [response,LinearMap.sum_apply,LinearMap.comp_apply,sum_dotProduct]
        apply Finset.sum_congr rfl
        intro i _
        rw [read i _ cell_sub]
        apply Pasting.dot_eq ((c i).support _)
        rintro _ (⟨a,_,rfl⟩|rfl) <;> rfl
  rintro ⟨v,read⟩
  constructor
  · intro z hz
    rw [read,response_carries vis c hz,ordinary_dot vis zero v hz]
  intro e he
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp he
  have localPrice := ((c i).free p zero x).mpr ⟨v,fun _ sub ↦ by rw [read,response_local c sub]⟩
  exact localPrice.2 e hi

end Kp.Charge

end GroupOptimization.GeneralDeltaIP.Paper.S3
