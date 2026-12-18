import GroupOptimization.Statements.LaminarTrees
import GroupOptimization.Algorithms.SubmodularMin
import GroupOptimization.TU.SignedFactorization
import GroupOptimization.TU.StarRefinement
import GroupOptimization.TU.RankWitness

/-! # Construction of signed laminar sum trees -/

namespace GroupOptimization.LaminarTrees

open Set
open Polyhedra (Mat Ternary TotallyUnimodular)
open StarRefinement (Bag Link SumTree)
open scoped Classical Matrix

section Size

private noncomputable def ports (ls : List Link) (b : Bag) :=
  ls.filter fun l ↦ l.incident b.id

private theorem port_mem {ls : List Link} {b : Bag} {l : Link} :
    l ∈ ports ls b ↔ l ∈ ls ∧ l.incident b.id := by simp [ports]

private theorem port_slots {n : ℕ} {T : SumTree} (h : T.labelling n) {b : Bag}
    (hb : b ∈ T.bags) : ((ports T.links b).flatMap Link.keys).length ≤ b.edges := by
  let xs := (ports T.links b).flatMap Link.keys
  have nd : xs.Nodup := (List.filter_sublist.flatMap Link.keys).nodup h.2.2.1
  have sub : (xs.toFinset : Set ℕ) ⊆ b.labels := by
    intro a ha
    obtain ⟨l,hl,hk⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp ha)
    obtain ⟨hm,hi⟩ := port_mem.mp hl
    exact (h.2.2.2.2 b hb a (h.2.2.2.1 l hm a hk)).mpr ⟨l,hm,hi,hk⟩
  have le := ncard_le_ncard sub (finite_range b.label)
  rw [ncard_coe_finset, List.toFinset_card_of_nodup nd, StarRefinement.Bag.labels,
    ncard_range_of_injective (h.1 b hb).1, Nat.card_eq_fintype_card, Fintype.card_fin] at le
  exact le

private theorem port_size {n : ℕ} {T : SumTree} (h : T.proper n) {b : Bag}
    (hb : b ∈ T.bags) {l : Link} (hl : l ∈ ports T.links b) :
    2 * l.keys.length < b.edges ∧ l.keys.length ≤ 3 := by
  obtain ⟨M,_,he⟩ := h.2.2.1 b hb
  obtain ⟨hm,hi⟩ := port_mem.mp hl
  have hp := he l hm hi
  unfold StarRefinement.ProperEnd at hp
  dsimp only at hp
  generalize l.keys.length = k at hp ⊢
  split at hp <;> first | contradiction | omega

private theorem port_charge {n : ℕ} {T : SumTree} (h : T.proper n) {b : Bag}
    (hb : b ∈ T.bags) (hne : ports T.links b ≠ []) :
    3 + 2 * ((ports T.links b).flatMap Link.keys).length ≤
      2 * b.edges + (ports T.links b).length := by
  have hle := port_slots h.2.1 hb
  have hs : ∀ l ∈ ports T.links b, 2 * l.keys.length < b.edges :=
    fun _ hl ↦ (port_size h hb hl).1
  generalize ports T.links b = ls at hne hs hle ⊢
  match ls with
  | [] => contradiction
  | [l] =>
    have := hs l (by simp)
    simp only [List.flatMap_cons, List.flatMap_nil, List.length_append, List.length_nil,
      List.length_cons]
    omega
  | [l,k] =>
    have := hs l (by simp)
    have := hs k (by simp)
    simp only [List.flatMap_cons, List.flatMap_nil, List.length_append, List.length_nil,
      List.length_cons]
    omega
  | _ :: _ :: _ :: _ =>
    simp only [List.length_cons]
    omega

private theorem sum_at {T : SumTree} (h : T.topology) {j : ℕ}
    (hj : j ∈ T.bags.map Bag.id) (k : ℕ) :
    (T.bags.map fun b ↦ if b.id = j then k else 0).sum = k := by
  have aux (bs : List Bag) :
      (bs.map fun b ↦ if b.id = j then k else 0).sum = (bs.map Bag.id).count j * k := by
    induction bs with
    | nil => simp
    | cons b bs ih =>
      by_cases he : b.id = j <;> simp [he, ih, Nat.add_mul, Nat.add_comm]
  rw [aux, List.count_eq_one_of_mem h.2.1 hj, one_mul]

private theorem total_ports {T : SumTree} (h : T.topology) (f : Link → ℕ)
    (ls : List Link) (hl : ∀ l ∈ ls, l ∈ T.links) :
    (T.bags.map fun b ↦ ((ports ls b).map f).sum).sum = 2 * (ls.map f).sum := by
  induction ls with
  | nil => simp [ports]
  | cons l ls ih =>
    obtain ⟨ha,hb,hn⟩ := h.2.2.2.1 l (hl l List.mem_cons_self)
    have ne : l.left ≠ l.right := fun he ↦ hn (he ▸ Relation.EqvGen.refl _)
    have aux (b : Bag) : ((ports (l :: ls) b).map f).sum =
        (if b.id = l.left then f l else 0) + (if b.id = l.right then f l else 0) +
        ((ports ls b).map f).sum := by
      by_cases h₁ : b.id = l.left <;> by_cases h₂ : b.id = l.right <;>
        simp [ports, StarRefinement.Link.incident, h₁, h₂, ne, Ne.symm ne]
    simp only [aux, List.sum_map_add, sum_at h ha, sum_at h hb,
      ih (fun k hk ↦ hl _ (List.mem_cons_of_mem _ hk)), List.map_cons, List.sum_cons]
    omega

private theorem sum_const {α : Type} (l : List α) (k : ℕ) :
    (l.map fun _ ↦ k).sum = l.length * k := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; ring

private theorem ports_nonempty {T : SumTree} (h : T.topology) (hl : T.links ≠ [])
    {b : Bag} (hb : b ∈ T.bags) : ports T.links b ≠ [] := by
  intro hz
  have away (l : Link) (hm : l ∈ T.links) : ¬l.incident b.id := by
    intro hi
    have := port_mem.mpr ⟨hm,hi⟩
    simp [hz] at this
  have inv (a c : ℕ) (hj : StarRefinement.joined T.links a c) : b.id = a ↔ b.id = c := by
    induction hj with
    | rel _ _ he =>
      obtain ⟨l,hm,rfl,rfl⟩ := he
      exact iff_of_false (fun e ↦ away l hm (.inl e)) (fun e ↦ away l hm (.inr e))
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih jk => exact ih.trans jk
  obtain ⟨l,hm⟩ := List.exists_mem_of_ne_nil _ hl
  apply away l hm
  exact .inl ((inv _ _ (h.2.2.2.2 _ (List.mem_map_of_mem hb) _ (h.2.2.2.1 l hm).1)).mp rfl)

/-- Exact accounting on any proper tree, including each intermediate stage. -/
private theorem count_tree {n : ℕ} (hn : 0 < n) {T : SumTree} (h : T.proper n)
    (euler : T.links.length + 1 = T.bags.length)
    (occ : T.occurrences = n + 2 * (T.links.flatMap Link.keys).length) :
    T.bags.length ≤ 2 * n ∧ T.occurrences ≤ 13 * n := by
  have ht := h.1
  have arity (l : Link) (hl : l ∈ T.links) : l.keys.length ≤ 3 := by
    obtain ⟨b,hb,he⟩ := List.mem_map.mp (ht.2.2.2.1 _ hl).1
    exact (port_size h hb (port_mem.mpr ⟨hl,.inl he⟩)).2
  have keys : (T.links.flatMap Link.keys).length ≤ T.links.length * 3 := by
    rw [List.length_flatMap, ← sum_const]
    exact List.sum_le_sum arity
  by_cases hl : T.links = []
  · simp only [hl, List.length_nil, List.flatMap_nil] at euler occ
    omega
  have deg := total_ports ht (fun _ ↦ 1) T.links (fun _ h ↦ h)
  simp only [sum_const, mul_one] at deg
  have slots := total_ports ht (fun l ↦ l.keys.length) T.links (fun _ h ↦ h)
  have pay := List.sum_le_sum (l := T.bags)
    (f := fun b ↦ 3 + 2 * ((ports T.links b).flatMap Link.keys).length)
    (g := fun b ↦ 2 * b.edges + (ports T.links b).length)
    (fun b hb ↦ port_charge h hb (ports_nonempty ht hl hb))
  simp only [List.sum_map_add, List.sum_map_mul_left, List.length_flatMap, sum_const,
    slots, deg] at pay
  unfold StarRefinement.SumTree.occurrences at *
  rw [List.length_flatMap] at keys occ
  omega

open StarRefinement in
open private tree_count_iff from GroupOptimization.TU.StarRefinement in
theorem proper_size {T : SumTree} {n : ℕ} (hn : 0 < n) (hp : T.proper n) :
    T.bags.length ≤ 2 * n ∧ T.occurrences ≤ 13 * n := by
  have ht := hp.1
  have count := tree_count_iff ht.1 ht.2.1 ht.2.2.1
    (fun l hl ↦ ⟨(ht.2.2.2.1 l hl).1,(ht.2.2.2.1 l hl).2.1⟩) ht.2.2.2.2
  exact count_tree hn hp (count.mp ht) (StarRefinement.occurrences_eq ht hp.2.1)

end Size

open BinaryMatroids (connectivity rank KConnected IsExactSeparation IsSeparation)
open TreePaths (Execution Holds)

section Anchors

variable {a e f : ℕ} {M : Matroid (Fin e)} {atom : Fin e → Fin a}
    {p : Anchors a} {free : Fin f ↪ Fin a} {h : ℕ}

private theorem rank_card (M : Matroid (Fin e)) (X : Set (Fin e)) : rank M X ≤ X.ncard := by
  rw [← Nat.cast_le (α := ℕ∞), BinaryMatroids.cast_rank, X.toFinite.cast_ncard_eq]
  exact M.eRk_le_encard X

private theorem shore_union (A B : Finset (Fin f)) :
    shore atom p free (A ∪ B) = shore atom p free A ∪ shore atom p free B := by
  simp only [shore, Finset.coe_union, image_union, preimage_union]
  exact Set.ext fun i ↦ by simp only [mem_union]; tauto

private theorem shore_inter (A B : Finset (Fin f)) :
    shore atom p free (A ∩ B) = shore atom p free A ∩ shore atom p free B := by
  simp only [shore, Finset.coe_inter, image_inter free.injective, preimage_union, preimage_inter]
  exact Set.ext fun i ↦ by simp only [mem_inter_iff, mem_union]; tauto

noncomputable def oracle (M : Matroid (Fin e)) (atom : Fin e → Fin a) (p : Anchors a)
    (free : Fin f ↪ Fin a) : SchrijverSFM.IntegralOracle f :=
  fun D ↦ connectivity M (shore atom p free D)

theorem oracle_submodular (hM : M.E = univ) (atom : Fin e → Fin a)
    (p : Anchors a) (free : Fin f ↪ Fin a) :
    SchrijverSFM.Submodular (SchrijverSFM.values (oracle M atom p free)) := by
  intro A B
  have full (D : Finset (Fin f)) : shore atom p free D ⊆ M.E := hM.symm ▸ subset_univ _
  have le := (BinaryMatroids.connectivityLaws M _ (full A)).2.2 _ (full B)
  simp only [SchrijverSFM.values, oracle, shore_inter, shore_union]
  rw [add_comm]
  exact_mod_cast le

def SmallFibres (atom : Fin e → Fin a) : Prop :=
  ∀ j, (atom ⁻¹' {j}).ncard ≤ 3

private theorem fibre_bound (hs : SmallFibres atom) (X : Set (Fin a)) :
    (atom ⁻¹' X).ncard ≤ 3 * X.ncard := by
  let s := (atom ⁻¹' X).toFinset
  have im : s.image atom ⊆ X.toFinset := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
    exact Set.mem_toFinset.mpr (show j ∈ atom ⁻¹' X from Set.mem_toFinset.mp hj)
  rw [ncard_eq_toFinset_card', ncard_eq_toFinset_card']
  apply le_trans _ (Nat.mul_le_mul_left 3 (Finset.card_le_card im))
  apply Finset.card_le_mul_card_image
  intro b _
  have sub : s.filter (fun i ↦ atom i = b) ⊆ (atom ⁻¹' {b}).toFinset := by
    intro i hi
    exact Set.mem_toFinset.mpr (Finset.mem_filter.mp hi).2
  have hb := hs b
  rw [ncard_eq_toFinset_card'] at hb
  exact (Finset.card_le_card sub).trans hb

theorem oracle_bounded (hs : SmallFibres atom) (hh : h ≤ 2) (hp : Eligible M atom h p)
    (free : Fin f ↪ Fin a) : SchrijverSFM.LinearlyBounded 12 (oracle M atom p free) := by
  intro D
  have hcard : p.left.card ≤ 4 := by
    have := hp.2.1
    split at this <;> omega
  have him : (free '' (D : Set (Fin f))).ncard ≤ f := by
    refine (ncard_image_le (toFinite _)).trans ?_
    simpa using D.card_le_univ
  have hu := ncard_union_le (p.left : Set (Fin a)) (free '' (D : Set (Fin f)))
  rw [ncard_coe_finset] at hu
  have he : (shore atom p free D).ncard ≤ 3 * (4 + f) :=
    (fibre_bound hs _).trans (Nat.mul_le_mul_left _ (by omega))
  have hr := rank_card M (shore atom p free D)
  have hle := BinaryMatroids.rank_mono M (sdiff_subset : M.E \ shore atom p free D ⊆ M.E)
  simp only [oracle, Int.natAbs_natCast, connectivity]
  omega

/-- A union of complete atoms. -/
def Whole (atom : Fin e → Fin a) (X : Set (Fin e)) : Prop :=
  ∀ i j, atom i = atom j → i ∈ X → j ∈ X

def Wide (M : Matroid (Fin e)) (h : ℕ) (X : Set (Fin e)) : Prop :=
  X.Nonempty ∧ 2 * h ≤ rank M X

def Admissible (M : Matroid (Fin e)) (atom : Fin e → Fin a) (h : ℕ)
    (X : Set (Fin e)) : Prop :=
  Whole atom X ∧ Wide M h X ∧ Wide M h (M.E \ X)

def Prior (M : Matroid (Fin e)) (h : ℕ) : Prop :=
  (1 ≤ h → KConnected 2 M) ∧ (2 ≤ h → TableauTests.Reduced M)

theorem Admissible.floor {X : Set (Fin e)} (hw : Admissible M atom h X)
    (hM : M.E = univ) (hh : h ≤ 2) (hp : Prior M h) : h ≤ connectivity M X := by
  have hx := hw.2.1.2
  have hy := hw.2.2.2
  have sub : X ⊆ M.E := hM.symm ▸ subset_univ _
  have lx := rank_card M X
  have ly := rank_card M (M.E \ X)
  by_cases h0 : h = 0
  · omega
  have hc : 1 ≤ connectivity M X := by
    by_contra! hn
    exact hp.1 (by omega) 1 (by decide) X ⟨sub, by omega, by omega, hn⟩
  by_contra! hn
  exact (hp.2 (by omega)).2 X ⟨⟨sub, by omega, by omega, by omega⟩,by omega⟩
    (by omega) (by omega)

theorem Admissible.exact {X : Set (Fin e)} (hw : Admissible M atom h X)
    (hM : M.E = univ) (hc : connectivity M X = h) : IsExactSeparation (h+1) M X := by
  have lhs := (ncard_pos (toFinite _)).mpr hw.2.1.1
  have rhs := (ncard_pos (toFinite _)).mpr hw.2.2.1
  have hx := hw.2.1.2.trans (rank_card M X)
  have hy := hw.2.2.2.trans (rank_card M (M.E \ X))
  exact ⟨⟨hM.symm ▸ subset_univ _, by omega, by omega, by omega⟩,by omega⟩

private def GoodSide (M : Matroid (Fin e)) (atom : Fin e → Fin a) (h : ℕ)
    (D : Finset (Fin a)) :=
  if h = 0 then D.card = 1 else D.card ≤ 2*h ∧ 2*h ≤ rank M (atom ⁻¹' ↑D)

private theorem wide_of_good (hs : Function.Surjective atom) {D : Finset (Fin a)}
    (hd : GoodSide M atom h D) {X : Set (Fin e)} (hx : atom ⁻¹' ↑D ⊆ X) : Wide M h X := by
  unfold GoodSide at hd
  split at hd
  · obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0 < D.card by omega)
    obtain ⟨i,rfl⟩ := hs a
    exact ⟨⟨i,hx ha⟩,by omega⟩
  · have hle := hd.2.trans (BinaryMatroids.rank_mono M hx)
    exact ⟨(ncard_pos (toFinite _)).mp ((show 0 < rank M X by omega).trans_le
      (rank_card M X)),hle⟩

private theorem good_of_wide (atom : Fin e → Fin a) {X : Set (Fin e)} (hx : X ⊆ M.E)
    (hw : Wide M h X) : ∃ D, GoodSide M atom h D ∧ (D : Set (Fin a)) ⊆ atom '' X := by
  by_cases h0 : h = 0
  · obtain ⟨i,hi⟩ := hw.1
    exact ⟨{atom i},by simp [GoodSide,h0],by simpa using mem_image_of_mem atom hi⟩
  obtain ⟨I,hI⟩ := M.exists_isBasis X hx
  have hi : 2*h ≤ I.ncard := hw.2.trans_eq (congrArg ENat.toNat hI.eRk_eq_encard)
  obtain ⟨J,hj,_,hc⟩ := exists_subset_ncard_eq hi
  have hJ := BinaryMatroids.indep_iff_rank.mp (hI.indep.subset hj)
  have him := ncard_image_le (f := atom) (toFinite J)
  refine ⟨(atom '' J).toFinset,?_,by
    rw [coe_toFinset]
    exact image_mono (hj.trans hI.subset)⟩
  rw [GoodSide, ite_eq_right h0, coe_toFinset, ← ncard_eq_toFinset_card']
  exact ⟨him.trans_eq hc, (hJ.trans hc).symm.le.trans
    (BinaryMatroids.rank_mono M (subset_preimage_image atom J))⟩

theorem shore_admissible (hM : M.E = univ) (hs : Function.Surjective atom)
    (hp : Eligible M atom h p) (hf : range free = (↑p.left ∪ ↑p.right)ᶜ)
    (D : Finset (Fin f)) : Admissible M atom h (shore atom p free D) := by
  refine ⟨fun i j he hij ↦ ?_, wide_of_good hs (D := p.left) hp.2.1 (fun i hi ↦ .inl hi),
    wide_of_good hs (D := p.right) hp.2.2 ?_⟩
  · unfold shore at *
    rw [mem_preimage, ← he]
    exact hij
  · intro i hi
    refine ⟨by simp [hM],?_⟩
    rintro (hl|⟨j,hj,he⟩)
    · exact Finset.disjoint_left.mp hp.1 hl hi
    · have mem : atom i ∈ range free := ⟨j,he⟩
      rw [hf] at mem
      exact mem (.inr hi)

theorem Admissible.anchored {X : Set (Fin e)} (hw : Admissible M atom h X)
    (hM : M.E = univ) :
    ∃ p, Eligible M atom h p ∧ ∀ (f : ℕ) (free : Fin f ↪ Fin a),
      range free = (↑p.left ∪ ↑p.right)ᶜ → ∃ D, shore atom p free D = X := by
  obtain ⟨L,hl,hlx⟩ := good_of_wide atom (hM.symm ▸ subset_univ X) hw.2.1
  obtain ⟨R,hr,hry⟩ := good_of_wide atom sdiff_subset hw.2.2
  have apart : Disjoint (atom '' X) (atom '' (M.E \ X)) := by
    rw [Set.disjoint_left]
    rintro _ ⟨i,hi,rfl⟩ ⟨j,hj,he⟩
    exact hj.2 (hw.1 i j he.symm hi)
  have disj : Disjoint L R := Finset.disjoint_left.mpr fun _ i j ↦
    Set.disjoint_left.mp apart (hlx i) (hry j)
  refine ⟨⟨L,R⟩,⟨disj,hl,hr⟩,fun f u hu ↦ ⟨(u ⁻¹' (atom '' X)).toFinset,?_⟩⟩
  ext i
  simp only [shore, mem_preimage, mem_union, mem_image, coe_toFinset]
  constructor
  · rintro (hi|⟨j,⟨k,hk,he⟩,he'⟩)
    · obtain ⟨k,hk,he⟩ := hlx hi
      exact hw.1 _ _ he hk
    · exact hw.1 _ _ (he.trans he') hk
  · intro hi
    by_cases hl : atom i ∈ L
    · exact .inl hl
    have mem : atom i ∈ range u := by
      rw [hu]
      exact fun h ↦ h.elim hl (fun hr ↦ Set.disjoint_left.mp apart ⟨i,hi,rfl⟩ (hry hr))
    obtain ⟨j,hj⟩ := mem
    exact .inr ⟨j,⟨i,hi,hj.symm⟩,hj⟩

variable {r : Routines} {E : Execution} {lo hi : ℕ} {X : Set (Fin e)}

/-- Optimality is needed only on the single anchored trial covering the witness. -/
theorem Search.excludes (scan : Search r E M atom h lo hi none)
    (hM : M.E = univ) (hs : Function.Surjective atom) (hh : h ≤ 2) (hp : Prior M h)
    (hw : Admissible M atom h X) (hc : connectivity M X ≤ h) : False := by
  obtain ⟨m,pair,cut,tm,_,_,_,_,tr,all,miss⟩ := scan
  obtain ⟨p,he,repr⟩ := hw.anchored hM
  obtain ⟨i,rfl⟩ := all p he
  obtain ⟨_,f,u,hu,_,_,_,t,z,D,stop,_,_,_,opt,hD,_⟩ := tr i
  obtain ⟨Y,hY⟩ := repr f u hu
  have hmin : (connectivity M (shore atom (pair i) u D) : ℤ) ≤ connectivity M
      (shore atom (pair i) u Y) := opt Y
  have hle : connectivity M (shore atom (pair i) u D) ≤ connectivity M X := by
    rw [hY] at hmin
    exact_mod_cast hmin
  apply miss i
  rw [hD]
  exact le_antisymm (hle.trans hc) ((shore_admissible hM hs he hu D).floor hM hh hp)

theorem Search.hit (scan : Search r E M atom h lo hi (some X)) (hM : M.E = univ)
    (hs : Function.Surjective atom) :
    Admissible M atom h X ∧ IsExactSeparation (h+1) M X := by
  obtain ⟨m,pair,cut,tm,_,_,_,_,tr,i,_,hi,hc,_⟩ := scan
  obtain ⟨he,f,u,hu,_,_,_,t,z,D,stop,_,_,_,_,hD,_⟩ := tr i
  rw [hi] at hD
  have hw : Admissible M atom h X := hD.symm ▸ shore_admissible hM hs he hu D
  exact ⟨hw,hw.exact hM hc⟩

/-- Reducedness allows the empty family for the factor subroutine.
The stronger whole-atom property is kept for routing the inherited links. -/
theorem Search.three (scan : Search r E M atom 2 lo hi (some X))
    (hM : M.E = univ) (hs : Function.Surjective atom) (hr : TableauTests.Reduced M) :
    Whole atom X ∧ SignedSums.ThreeSeparation M ∅ X := by
  obtain ⟨hw,he⟩ := scan.hit hM hs
  have hx := hw.2.1.2
  have hy := hw.2.2.2
  exact ⟨hw.1, hr.1, fun Z hz _ ↦ hr.2 Z hz.1 hz.2.1 hz.2.2, ⟨he.1.1,by simp⟩, he,
    hx.trans (rank_card M X), hy.trans (rank_card M _), by omega, by omega⟩

/-- Code a side of at most four anchors by four padded indices. -/
private theorem padded_side (D : Finset (Fin a)) (hd : D.card ≤ 4) :
    ∃ u : Fin 4 → Option (Fin a), ∀ j, j ∈ D ↔ some j ∈ range u := by
  let v := D.equivFin
  refine ⟨fun i ↦ if hi : i.val < D.card then some (v.symm ⟨i.val,hi⟩).val else none,?_⟩
  intro j
  constructor
  · intro hj
    let i := v ⟨j,hj⟩
    exact ⟨⟨i.val,i.isLt.trans_le hd⟩,by simp [i]⟩
  · rintro ⟨i,he⟩
    dsimp only at he
    split at he
    · rw [← Option.some.inj he]
      exact Subtype.property _
    · contradiction

end Anchors

section Marks

open StarRefinement
open private key_owner label_preimage_size from GroupOptimization.TU.StarRefinement

variable {b : Bag} {T : SumTree} {n a : ℕ} {M : Matroid (Fin b.edges)}
    {atom : Fin b.edges → Fin a}

def marks (b : Bag) (ls : List Link) : Set (Set (Fin b.edges)) :=
  {S | ∃ l ∈ ls, l.incident b.id ∧ l.keys.length = 3 ∧ S = b.label ⁻¹' l.labels}

theorem marks_family (h : T.labelling n) (hb : b ∈ T.bags) (hM : M.E = univ)
    (hp : ∀ l ∈ T.links, l.incident b.id → ProperEnd b M l) :
    TriangleSums.IsVirtualSeparatorFamily M (marks b T.links) := by
  constructor
  · rintro _ ⟨l,hl,_,_,rfl⟩ _ ⟨k,hk,_,_,rfl⟩ hne
    exact Set.disjoint_left.mpr fun i hi hj ↦ hne (by
      rw [key_owner h.2.2.1 hl hk (a := b.label i) hi hj])
  · rintro _ ⟨l,hl,hi,hk,rfl⟩
    have he := hp l hl hi
    simp only [ProperEnd,hk] at he
    exact ⟨hM.symm ▸ subset_univ _, .inr ⟨(label_preimage_size h hb hl hi).trans hk,he.2.1⟩⟩

theorem Atoms.small (ha : Atoms b T.links atom) (h : T.labelling n) (hb : b ∈ T.bags) :
    SmallFibres atom := by
  intro t
  obtain ⟨i,rfl⟩ := ha.1 t
  by_cases hs : ∃ l ∈ T.links, l.incident b.id ∧ l.keys.length = 3 ∧ b.label i ∈ l.labels
  · obtain ⟨l,hl,hi,hk,hm⟩ := hs
    have sub : atom ⁻¹' {atom i} ⊆ b.label ⁻¹' l.labels := by
      intro j hj
      rcases (ha.2 j i).mp hj with rfl | ⟨k,hk,_,_,hj',hi'⟩
      · exact hm
      rw [key_owner h.2.2.1 hl hk (a := b.label i) hm hi']
      exact hj'
    exact (ncard_le_ncard sub).trans_eq ((label_preimage_size h hb hl hi).trans hk)
  · have sub : atom ⁻¹' {atom i} ⊆ ({i} : Set (Fin b.edges)) := by
      intro j hj
      rcases (ha.2 j i).mp hj with rfl | ⟨k,hk,hki,hkl,_,hi'⟩
      · exact rfl
      · exact (hs ⟨k,hk,hki,hkl,hi'⟩).elim
    exact (ncard_le_ncard sub).trans (by simp)

theorem Atoms.whole (ha : Atoms b T.links atom) (h : T.labelling n)
    (hb' : b ∈ T.bags) {X : Set (Fin b.edges)}
    (hu : TriangleSums.Unsplit M (marks b T.links) X) : Whole atom X := by
  intro i j he hi
  rcases (ha.2 i j).mp he with rfl | ⟨l,hl,hb,hk,hi',hj⟩
  · exact hi
  have hm : b.label ⁻¹' l.labels ∈ marks b T.links := ⟨l,hl,hb,hk,rfl⟩
  have sides := hu.2 _ hm ((label_preimage_size h hb' hl hb).trans hk)
  exact (sides.resolve_right (fun sub ↦ (sub hi').2 hi)) hj

def SameAtom (b : Bag) (ls : List Link) (i j : Fin b.edges) : Prop :=
  i = j ∨ ∃ l ∈ ls, l.incident b.id ∧ l.keys.length = 3 ∧
    b.label i ∈ l.labels ∧ b.label j ∈ l.labels

private theorem same_trans (h : T.labelling n) {i j k : Fin b.edges}
    (hij : SameAtom b T.links i j) (hjk : SameAtom b T.links j k) :
    SameAtom b T.links i k := by
  rcases hij with rfl | ⟨l,hl,hb,hlk,hi,hj⟩
  · exact hjk
  rcases hjk with rfl | ⟨t,ht,_,_,hj',hk⟩
  · exact .inr ⟨l,hl,hb,hlk,hi,hj⟩
  obtain rfl := key_owner h.2.2.1 hl ht (a := b.label j) hj hj'
  exact .inr ⟨l,hl,hb,hlk,hi,hk⟩

private theorem same_symm {ls : List Link} {i j : Fin b.edges} (hij : SameAtom b ls i j) :
    SameAtom b ls j i := by
  rcases hij with rfl | ⟨l,hl,hb,hlk,hi,hj⟩
  · exact .inl rfl
  exact .inr ⟨l,hl,hb,hlk,hj,hi⟩

noncomputable def repIndex (b : Bag) (ls : List Link) (i : Fin b.edges) :=
  (Finset.univ.filter fun j ↦ SameAtom b ls i j).min'
    ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,.inl rfl⟩⟩

theorem repIndex_iff (h : T.labelling n) (i j : Fin b.edges) :
    repIndex b T.links i = repIndex b T.links j ↔ SameAtom b T.links i j := by
  have minimal (u : Fin b.edges) : SameAtom b T.links u (repIndex b T.links u) ∧
      ∀ v, SameAtom b T.links u v → repIndex b T.links u ≤ v := by
    refine ⟨(Finset.mem_filter.mp (Finset.min'_mem _ _)).2, fun v hv ↦
      Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨Finset.mem_univ v,hv⟩)⟩
  constructor
  · intro he
    have hi := (minimal i).1
    rw [he] at hi
    exact same_trans h hi (same_symm (minimal j).1)
  · intro hij
    exact le_antisymm ((minimal i).2 _ (same_trans h hij (minimal j).1))
      ((minimal j).2 _ (same_trans h (same_symm hij) (minimal i).1))

end Marks

/-! ## Private calls on the work tapes

Each primitive is preceded by a sequence tick. A checkpoint for that primitive
comes after the tick. Emission writes the private output and moves its cursor.
The private computation has no access to any of the higher numbered tapes. -/

namespace Embed

open IntegerTape

variable {ι : Type} {w : ℕ} {s z base : Store}

structure Outside (w : ℕ) (base z : Store) : Prop where
  result : z.result = base.result
  rat : ∀ i, w < i → z.rat i = base.rat i
  bit : ∀ i, w < i → z.bit i = base.bit i

structure Match (w : ℕ) (base s z : Store) : Prop where
  frame : Frame w s z
  outside : Outside w base z

theorem Match.start (h : Frame w s z) : Match w z s z :=
  ⟨h, rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

theorem Match.read (h : Match w base s z) {i} (hi : i < w) :
    (z.rat i).read = (s.rat i).read := congrArg RationalTape.Tape.read (h.frame.2.2.1 i hi).1.symm

theorem Match.updateRat (h : Match w base s z) {j} (hj : j < w) (v : RationalTape.Tape ℚ) :
    Match w base {s with rat := Function.update s.rat j v}
      {z with rat := Function.update z.rat j v} := by
  obtain ⟨⟨hf,hq,ht,hb,hr,hbs,hrs⟩,ho⟩ := h
  refine ⟨⟨hf,hq,?_,hb,?_,hbs,?_⟩,ho.result,?_,ho.bit⟩
  · intro i hi
    obtain ⟨hr,hb⟩ := ht i hi
    by_cases he : i = j
    · subst i
      exact ⟨by simp,hb⟩
    · exact ⟨by simp [he,hr],hb⟩
  · simpa only [RationalTape.Store.result,Function.update_of_ne hj.ne'] using hr
  · simpa only [Holds,RationalTape.Store.result, Function.update_of_ne hj.ne'] using hrs
  · intro i hi
    simp [ne_of_gt (hj.trans hi),ho.rat i hi]

theorem Match.put (h : Match w base s z) {j} (hj : j < w) (q : ℚ) :
    Match w base (s.putRat j q) (z.putRat j q) := by
  unfold RationalTape.Store.putRat
  rw [← (h.frame.2.2.1 j hj).1]
  exact h.updateRat hj _

theorem Match.updateBit (h : Match w base s z) {j} (hj : j < w) (v : RationalTape.Tape Bool) :
    Match w base {s with bit := Function.update s.bit j v}
      {z with bit := Function.update z.bit j v} := by
  obtain ⟨⟨hf,hq,ht,hb,hr,hbs,hrs⟩,ho⟩ := h
  refine ⟨⟨hf,hq,?_,?_,hr,?_,hrs⟩,ho.result,ho.rat,?_⟩
  · intro i hi
    obtain ⟨hr,hb⟩ := ht i hi
    by_cases he : i = j
    · subst i
      exact ⟨hr,by simp⟩
    · exact ⟨hr,by simp [he,hb]⟩
  · simpa only [RationalTape.Store.result,Function.update_of_ne hj.ne'] using hb
  · simpa only [RationalTape.Store.result,Function.update_of_ne hj.ne'] using hbs
  · intro i hi
    simp [ne_of_gt (hj.trans hi),ho.bit i hi]

theorem Match.setFlag (h : Match w base s z) (b : Bool) :
    Match w base {s with flag := b} {z with flag := b} :=
  ⟨⟨rfl,h.frame.2⟩,h.outside.result,h.outside.rat,h.outside.bit⟩

theorem Match.setQuery (h : Match w base s z) (q : Word) :
    Match w base {s with queryRev := q} {z with queryRev := q} :=
  ⟨⟨h.frame.1,rfl,h.frame.2.2⟩,h.outside.result,h.outside.rat,h.outside.bit⟩

private def advance {α : Type} (t : RationalTape.Tape α) (v : α) := (t.write v).move .right

private theorem advance_spec {α : Type} (t : RationalTape.Tape α) (xs : List α) (a : α)
    (h : t.pos = xs.length) (ha : ∀ i : Fin xs.length, t.cell i.val = xs[i]) :
    (advance t a).pos = (xs ++ [a]).length ∧
      ∀ i : Fin (xs ++ [a]).length, (advance t a).cell i.val = (xs ++ [a])[i] := by
  refine ⟨by simp [advance,RationalTape.Tape.move,RationalTape.Tape.write,h],fun i ↦ ?_⟩
  change (advance t a).cell i.val = (xs ++ [a])[i.val]
  by_cases hi : i.val < xs.length
  · rw [List.getElem_append_left hi]
    simp only [advance,RationalTape.Tape.move,RationalTape.Tape.write,h,Function.update_of_ne hi.ne]
    exact ha ⟨i,hi⟩
  · have he : i.val = xs.length := by have := i.isLt; simp at this; omega
    rw [List.getElem_append_right (by omega)]
    simp [advance,RationalTape.Tape.move,RationalTape.Tape.write,h,he]

private theorem advance_cells {α : Type} (t : RationalTape.Tape α) (xs : List α) (a : α)
    (h : t.pos = xs.reverse.length) (ha : ∀ i : Fin xs.reverse.length, t.cell i.val = xs.reverse[i]) :
    ∀ i : Fin (a :: xs).reverse.length, (advance t a).cell i.val = (a :: xs).reverse[i] := by
  let P (ys : List α) := ∀ i : Fin ys.length, (advance t a).cell i.val = ys[i]
  change P (a :: xs).reverse
  rw [List.reverse_cons]
  exact (advance_spec _ _ a h ha).2

private def tagStep (w : ℕ) (z : Store) :=
  {z with bit := Function.update z.bit w (advance (z.bit w) z.flag)}

private def ratStep (w : ℕ) (z : Store) (q : ℚ) :=
  {z with rat := Function.update z.rat w (advance (z.rat w) q)}

private theorem Match.tag (h : Match w base s z) :
    Match w base {s with tagRev := s.flag :: s.tagRev} (tagStep w z) := by
  obtain ⟨⟨hf,hq,ht,hb,hr,hbs,hrs⟩,ho⟩ := h
  obtain ⟨hp,hc⟩ := advance_spec _ _ s.flag hb hbs
  refine ⟨⟨hf,hq,?_,?_,hr,?_,hrs⟩,ho.result,ho.rat,?_⟩
  · intro i hi
    simpa only [tagStep,Function.update_of_ne hi.ne] using ht i hi
  · simp only [tagStep, Function.update_self, RationalTape.Store.result,List.reverse_cons] at hp ⊢
    exact hf ▸ hp
  · simp only [tagStep, Function.update_self,← hf]
    exact advance_cells _ s.tagRev s.flag hb hbs
  · intro i hi
    simp [tagStep,hi.ne',ho.bit i hi]

private theorem Match.emit (h : Match w base s z) (q : ℚ) :
    Match w base {s with outputRev := q :: s.outputRev} (ratStep w z q) := by
  obtain ⟨⟨hf,hq,ht,hb,hr,hbs,hrs⟩,ho⟩ := h
  obtain ⟨hp,hc⟩ := advance_spec _ _ q hr hrs
  refine ⟨⟨hf,hq,?_,hb,?_,hbs,?_⟩,ho.result,?_,ho.bit⟩
  · intro i hi
    simpa only [ratStep,Function.update_of_ne hi.ne] using ht i hi
  · simpa only [ratStep, Function.update_self, RationalTape.Store.result,List.reverse_cons] using hp
  · simp only [Holds,ratStep,Function.update_self]
    exact advance_cells _ s.outputRev q hr hrs
  · intro i hi
    simp [ratStep,hi.ne',ho.rat i hi]

def post (w : ℕ) : Instr → Program
  | .base .emitTag => .op (.base (.bitMove w .right))
  | .base (.emitRat _) => .op (.base (.ratMove w .right))
  | _ => .skip

def code (w : ℕ) (eval : ι → Program) : Code ι → Program
  | .skip => .skip
  | .op op => .seq (.op (capture w op)) (post w op)
  | .seq p q => .seq (code w eval p) (code w eval q)
  | .branch p q => .branch (code w eval p) (code w eval q)
  | .loop p => .loop (code w eval p)
  | .invoke p => .invoke (code w eval p)
  | .hole i => .invoke (eval i)

def Good (w : ℕ) : Code ι → Prop
  | .op op => Local w op
  | .seq p q | .branch p q => Good w p ∧ Good w q
  | .loop p | .invoke p => Good w p
  | _ => True

private theorem post_free (op : Instr) : OracleFree (post w op) := by
  cases op with
  | divmod => trivial
  | base i => cases i <;> trivial

theorem free {p : Code ι} (hp : Good w p) {eval : ι → Program}
    (he : ∀ i, OracleFree (eval i)) : OracleFree (code w eval p) := by
  induction p with
  | skip => trivial
  | op op =>
    refine ⟨?_,post_free _⟩
    cases op with
    | divmod => trivial
    | base i => cases i <;> first | trivial | exact hp
  | seq p q ih jh | branch p q ih jh => exact ⟨ih hp.1,jh hp.2⟩
  | loop p ih | invoke p ih => exact ih hp
  | hole i => exact he i

def width : Instr → ℕ
  | .base (.literal i _) | .base (.ratMove i _) | .base (.bitMove i _)
  | .base (.bitRead i) | .base (.bitWrite i) | .base (.emitRat i) => i + 1
  | .base (.copy i j) | .base (.compare _ i j) => max i j + 1
  | .base (.field _ i j k) => max i (max j k) + 1
  | .divmod i j k l => max (max i j) (max k l) + 1
  | _ => 0

def space : Code ι → ℕ
  | .op op => width op
  | .seq p q | .branch p q => max (space p) (space q)
  | .loop p | .invoke p => space p
  | _ => 0

def clean : Code ι → Code ι
  | .op (.base .ask) => .skip
  | .seq p q => .seq (clean p) (clean q)
  | .branch p q => .branch (clean p) (clean q)
  | .loop p => .loop (clean p)
  | .invoke p => .invoke (clean p)
  | p => p

theorem good_clean (p : Code ι) (hw : space p ≤ w) : Good w (clean p) := by
  induction p with
  | op op =>
    cases op with
    | divmod => simp only [space,width] at hw; simp only [clean,Good,Local]; omega
    | base i =>
      cases i <;> simp only [space,width] at hw <;>
        simp only [clean,Good,Local] <;> first | trivial | omega
  | seq p q ih jh | branch p q ih jh =>
    exact ⟨ih (le_trans (le_max_left ..) hw), jh (le_trans (le_max_right ..) hw)⟩
  | loop p ih | invoke p ih => exact ih hw
  | skip | hole => trivial

private def Safe (B : ℕ) (x : Event) := ∀ q ∈ x.rationals, RationalTape.ratSize q ≤ B

private theorem pay {B : ℕ} {x : Event} (h : Safe B x) :
    WritesFit [x, .base .tick] B := by
  intro e he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl
  · exact h
  · simp [Event.rationals,RationalTape.Event.rational]

private theorem run_skip (y : Store) :
    Reach none noCalls [some .skip] y [.base .tick] [] y :=
  .next rfl (.refl ..)

set_option maxHeartbeats 1200000 in
private theorem primitive_run {op : Instr} (hl : Local w op) (hm : Match w base s z)
    {k l : Stack ι} {e : Event} {u : Store} {B : ℕ}
    (hs : primitive none s k op = .next e u l) (hf : Safe B e) :
    l = k ∧ ∃ y t, Reach none noCalls [some (.op (capture w op)),some (post w op)] z t [] y ∧
      Match w base u y ∧ t.length = 2 ∧ WritesFit t B := by
  cases op with
  | divmod q r a b =>
    obtain ⟨hq,hr,ha,hb⟩ := hl
    simp only [primitive] at hs
    split at hs
    · contradiction
    rename_i x y hd
    cases hs
    refine ⟨rfl,_,_,.next ?_ (run_skip _),(hm.put hq x).put hr y,rfl,pay hf⟩
    simp only [step,capture,post,primitive,hm.read ha,hm.read hb,hd]
  | base op =>
    cases op with
    | ask => contradiction
    | literal j val =>
      cases hs
      exact ⟨rfl,_,_,.next rfl (.next rfl (.refl ..)),hm.put hl _,rfl,pay hf⟩
    | copy j i =>
      cases hs
      refine ⟨rfl,_,_,.next ?_ (run_skip _),hm.put hl.1 _,rfl,pay hf⟩
      simp [step,capture,post,primitive,RationalTape.primitive,hm.read hl.2]
    | field op j a b =>
      obtain ⟨hj,ha,hb⟩ := hl
      by_cases hd : op = .div ∧ (s.rat b).read = 0
      · simp [primitive,RationalTape.primitive,hd] at hs
      simp only [primitive,RationalTape.primitive,ite_eq_right hd] at hs
      cases hs
      refine ⟨rfl,_,_,.next ?_ (run_skip _),hm.put hj _,rfl,pay hf⟩
      simp [step,capture,post,primitive,RationalTape.primitive,hm.read ha,hm.read hb,hd]
    | compare op a b =>
      cases hs
      refine ⟨rfl,_,_,.next ?_ (run_skip _),hm.setFlag _,rfl,pay hf⟩
      simp [step,capture,post,primitive,RationalTape.primitive,hm.read hl.1,hm.read hl.2]
    | ratMove i d =>
      cases hs
      refine ⟨rfl,_,_,.next ?_ (run_skip _),hm.updateRat hl _,rfl,pay hf⟩
      simp [step,capture,post,primitive,RationalTape.primitive,← (hm.frame.2.2.1 i hl).1]
    | bitMove i d =>
      cases hs
      refine ⟨rfl,_,_,.next ?_ (run_skip _),hm.updateBit hl _,rfl,pay hf⟩
      simp [step,capture,post,primitive,RationalTape.primitive,← (hm.frame.2.2.1 i hl).2]
    | bitRead i =>
      cases hs
      refine ⟨rfl,_,_,.next ?_ (run_skip _),hm.setFlag _,rfl,pay hf⟩
      simp [step,capture,post,primitive,RationalTape.primitive,← (hm.frame.2.2.1 i hl).2]
    | bitWrite i =>
      cases hs
      refine ⟨rfl,_,_,.next ?_ (run_skip _),hm.updateBit hl _,rfl,pay hf⟩
      simp [step,capture,post,primitive,RationalTape.primitive,← (hm.frame.2.2.1 i hl).2,← hm.frame.1]
    | setFlag b =>
      cases hs
      exact ⟨rfl,_,_,.next rfl (.next rfl (.refl ..)),hm.setFlag b,rfl,pay hf⟩
    | push =>
      cases hs
      refine ⟨rfl,_,_,.next ?_ (run_skip _),hm.setQuery _,rfl,pay hf⟩
      simp [step,capture,post,primitive,RationalTape.primitive,hm.frame.1,hm.frame.2.1]
    | pop =>
      cases hs
      refine ⟨rfl,_,_,.next ?_ (run_skip _),(hm.setFlag (s.queryRev.headD false)).setQuery s.queryRev.tail,rfl,pay hf⟩
      simp [step,capture,post,primitive,RationalTape.primitive,hm.frame.2.1]
    | pending =>
      cases hs
      refine ⟨rfl,_,_,.next ?_ (run_skip _),hm.setFlag _,rfl,pay hf⟩
      simp [step,capture,post,primitive,RationalTape.primitive,hm.frame.2.1]
    | emitTag =>
      cases hs
      refine ⟨rfl,_,[.base .tick,.base .tick],.next rfl (.next ?_ (.refl ..)),hm.tag,rfl,pay hf⟩
      simp [step,post,primitive,RationalTape.primitive,tagStep,advance]
    | emitRat i =>
      cases hs
      refine ⟨rfl,_,_,.next (u := z.putRat w (s.rat i).read)
        (rest := [some (post w (.base (.emitRat i)))]) ?_ (.next ?_ (.refl ..)),hm.emit _,rfl,pay hf⟩
      · simp [step,capture,post,primitive,RationalTape.primitive,hm.read hl]
      · simp [step,post,primitive,RationalTape.primitive,ratStep,advance,RationalTape.Store.putRat]

private def stack (w : ℕ) (eval : ι → Program) (k : Stack ι) : Stack Empty :=
  k.map (Option.map (code w eval ∘ clean))

private def Bounded (w : ℕ) (k : Stack ι) : Prop := ∀ p, some p ∈ k → space p ≤ w

def Unique (calls : Calls ι) : Prop :=
  ∀ i s t u t' u', calls i s t u → calls i s t' u' → t = t' ∧ u = u'

/-- Local services may read the saved higher tapes. The call preserves them and
the public output. A service spends at least the local charge on its body. -/
def Service (w : ℕ) (calls : Calls ι) (eval : ι → Program) (base : Store) (B cost : ℕ) :
    Prop :=
  ∀ i s t u z, calls i s t u → Match w base s z →
    ∃ v y, Executes (eval i) z v y ∧ Match w base u y ∧ WritesFit v B ∧
      t.length ≤ v.length ∧ v.length ≤ cost

private def Pending (w : ℕ) (k : Stack ι) (l : Stack Empty) : Prop :=
  ∀ op rest, k = some (.op op) :: rest →
    Local w op ∧ ∃ tail, l = some (.op (capture w op)) :: tail

private inductive Chunk (c : Calls ι) : Stack ι → Store → Trace → Stack ι → Store → Prop
  | next {k s x y l} : step none s k = .next x y l → Chunk c k s [x] l y
  | call {k s i l t y} : step none s k = .call i l → c i s t y →
      Chunk c k s (.base .enter :: (t ++ [.base .leave])) l y

variable {c : Calls ι} {eval : ι → Program} {B cost : ℕ}
    {k l : Stack ι} {u : Store} {t : Trace}

private theorem Chunk.pos (h : Chunk c k s t l u) : 0 < t.length := by
  cases h <;> simp

private theorem Chunk.split (hu : Unique c) (h : Chunk c k s t l u)
    {v j y} (g : Reach none c k s v j y) :
    v = [] ∧ j = k ∧ y = s ∨ ∃ r, v = t ++ r ∧ Reach none c l u r j y := by
  cases g with
  | refl => exact .inl ⟨rfl,rfl,rfl⟩
  | next hg r =>
    cases h with
    | call hs _ => rw [hg] at hs; contradiction
    | next hs => rw [hg] at hs; cases hs; exact .inr ⟨_,rfl,r⟩
  | call hg hc r =>
    cases h with
    | next hs => rw [hg] at hs; contradiction
    | call hs hd =>
      rw [hg] at hs
      cases hs
      obtain ⟨rfl,rfl⟩ := hu _ _ _ _ _ _ hc hd
      exact .inr ⟨_,by simp,r⟩

private theorem clean_prim {op : Instr} {e} (h : primitive none s k op = .next e u l) :
    clean (.op op : Code ι) = .op op := by
  cases op with
  | divmod => rfl
  | base i => cases i <;> first | rfl | cases h

private theorem prim_no_call {op : Instr} {i} (h : primitive none s k op = .call i l) :
    False := by
  cases op with
  | divmod => simp only [primitive] at h; split at h <;> contradiction
  | base j =>
    cases j <;> simp only [primitive] at h <;> first | contradiction | split at h <;> contradiction

private def Paid (w : ℕ) (base : Store) (eval : ι → Program) (B cost : ℕ)
    (k : Stack ι) (z : Store) (t : Trace) (l : Stack ι) (u : Store) : Prop :=
  Bounded w l ∧ ∃ y v d j,
    Reach none noCalls (stack w eval k) z v (stack w eval l) y ∧
    Match w base u y ∧ WritesFit v B ∧ t.length + d ≤ v.length ∧
    v.length ≤ t.length * (cost+3) ∧
    Reach none noCalls (stack w eval k) z (v.take d) j z ∧ Pending w k j

private theorem admin {e : Event} (hm : Match w base s z)
    (hb : Bounded w l) (h : step none z (stack w eval k) = .next e z (stack w eval l))
    (hn : ∀ op rest, k ≠ some (.op op) :: rest) (hf : WritesFit [e] B) :
    Paid w base eval B cost k z [e] l s := by
  refine ⟨hb,z,[e],0,_,.next h (.refl ..),hm,hf,le_rfl,?_,.refl ..,
    fun op rest he ↦ (hn op rest he).elim⟩
  simp

private theorem bounded_cons {p : Code ι} :
    Bounded w (some p :: k) ↔ space p ≤ w ∧ Bounded w k := by
  simp [Bounded]

private theorem bounded_none : Bounded w (none :: k) ↔ Bounded w k := by simp [Bounded]

private theorem next_paid {e : Event} (hs : step none s k = .next e u l)
    (hm : Match w base s z) (hb : Bounded w k) (hf : WritesFit [e] B) :
    Paid w base eval B cost k z [e] l u := by
  rcases k with _ | ⟨_ | p,k⟩
  · cases hs
  · cases hs
    exact admin hm (bounded_none.mp hb) rfl (by simp) hf
  replace hb := bounded_cons.mp hb
  obtain ⟨hw,hb⟩ := hb
  cases p with
  | op op =>
    change primitive none s k op = .next e u l at hs
    have he := clean_prim hs
    have hl : Local w op := by
      have h := good_clean _ hw
      rw [he] at h
      exact h
    obtain ⟨rfl,y,v,hv,hy,hlen,hfit⟩ := primitive_run hl hm hs (B := B)
      (hf e List.mem_cons_self)
    have hr := reach_suffix hv (stack w eval l)
    have heq : stack w eval (some (Code.op op) :: l) =
        some (.seq (.op (capture w op)) (post w op)) :: stack w eval l := by
      simp [stack,he,code]
    refine ⟨hb,y,.base .tick :: v,1,
      some (.op (capture w op)) :: some (post w op) :: stack w eval l,?_,hy,?_,?_,?_,?_,?_⟩
    · rw [heq]
      exact .next rfl hr
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · simp [Event.rationals,RationalTape.Event.rational]
      exact hfit x hx
    · simp [hlen]
    · simp [hlen]
    · rw [heq]
      exact .next rfl (.refl ..)
    · intro op' rest h
      cases h
      exact ⟨hl,_,rfl⟩
  | skip =>
    cases hs
    exact admin hm hb rfl (by simp) hf
  | seq p q =>
    cases hs
    obtain ⟨hp,hq⟩ := max_le_iff.mp hw
    exact admin hm (bounded_cons.mpr ⟨hp,bounded_cons.mpr ⟨hq,hb⟩⟩) rfl (by simp) hf
  | branch p q =>
    obtain ⟨hp,hq⟩ := max_le_iff.mp hw
    cases ht : s.flag <;> simp only [step,ht,Bool.false_eq_true,ite_false,ite_true] at hs <;>
      cases hs <;> apply admin hm _ _ (by simp) hf
    all_goals first | exact bounded_cons.mpr ⟨hq,hb⟩ | exact bounded_cons.mpr ⟨hp,hb⟩ |
      simp [stack,clean,code,step,← hm.frame.1,ht]
  | loop p =>
    cases ht : s.flag <;> simp only [step,ht,Bool.false_eq_true,ite_false,ite_true] at hs <;>
      cases hs <;> apply admin hm _ _ (by simp) hf
    all_goals first | exact hb | exact bounded_cons.mpr ⟨hw,bounded_cons.mpr ⟨hw,hb⟩⟩ |
      simp [stack,clean,code,step,← hm.frame.1,ht]
  | invoke p =>
    cases hs
    exact admin hm (bounded_cons.mpr ⟨hw,bounded_none.mpr hb⟩) rfl (by simp) hf
  | hole => cases hs

private theorem Chunk.paid (h : Chunk c k s t l u) (serv : Service w c eval base B cost)
    (hm : Match w base s z) (hb : Bounded w k) (hf : WritesFit t B) :
    Paid w base eval B cost k z t l u := by
  cases h with
  | next hs => exact next_paid hs hm hb hf
  | @call i l t u hs hc =>
    rcases k with _ | ⟨_ | p,k⟩
    · cases hs
    · cases hs
    cases p <;> first | cases hs | skip
    · exact (prim_no_call hs).elim
    obtain ⟨v,y,hr,hy,hf',hmn,hmx⟩ := serv _ _ _ _ _ hc hm
    have ht := reach_suffix hr (none :: stack w eval l)
    refine ⟨(bounded_cons.mp hb).2,y,.base .enter :: (v ++ [.base .leave]),0,_,?_,hy,?_,?_,
      ?_,.refl ..,by simp [Pending]⟩
    · exact .next rfl (reach_trans ht (.next rfl (.refl ..)))
    · intro e he
      simp only [List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at he
      rcases he with rfl | he | rfl
      · simp [Event.rationals,RationalTape.Event.rational]
      · exact hf' e he
      · simp [Event.rationals,RationalTape.Event.rational]
    · simp [hmn]
    · simp only [List.length_cons,List.length_append,List.length_nil]
      nlinarith

private def Aligned (w : ℕ) (c : Calls ι) (k : Stack ι) (s : Store) (t : Trace)
    (l : Stack Empty) (z : Store) (v : Trace) : Prop :=
  ∃ clock : ℕ → ℕ, StrictMono clock ∧ clock t.length = v.length ∧
    ∀ i ≤ t.length, ∀ j y, Reach none c k s (t.take i) j y →
      ∃ j' y', Reach none noCalls l z (v.take (clock i)) j' y' ∧
        Frame w y y' ∧ Pending w j j'

private theorem Aligned.prepend (hc : Unique c) (h : Chunk c k s t l u)
    {v r q : Trace} {a a' b : Stack Empty} {d : ℕ} {x : Store}
    (localFrame : Frame w s z) (hd : t.length + d ≤ v.length)
    (run : Reach none noCalls a z v b x) (pre : Reach none noCalls a z (v.take d) a' z)
    (pend : Pending w k a') (tail : Aligned w c l u r b x q) :
    Aligned w c k s (t ++ r) a z (v ++ q) := by
  obtain ⟨f,hf,hl,ha⟩ := tail
  let clock (i : ℕ) := if i < t.length then d + i else v.length + f (i - t.length)
  refine ⟨clock,?_,?_,?_⟩
  · intro i j hij
    dsimp [clock]
    split_ifs with hi hj hj
    · omega
    · omega
    · omega
    · exact Nat.add_lt_add_left (hf (show i - t.length < j - t.length by omega)) _
  · simp [clock,hl]
  · intro i hi j y hj
    rcases h.split hc hj with ⟨hz,rfl,rfl⟩ | ⟨p,hp,hj⟩
    · have hlen := congrArg List.length hz
      rw [List.length_take,List.length_nil,min_eq_left hi] at hlen
      subst i
      have hh : clock 0 = d := by simp [clock,h.pos]
      rw [hh,List.take_append_of_le_length (show d ≤ v.length by omega)]
      exact ⟨_,_,pre,localFrame,pend⟩
    · have hlen := congrArg List.length hp
      rw [List.length_take,min_eq_left hi,List.length_append] at hlen
      have he := show t.length ≤ i by omega
      rw [List.take_append,List.take_of_length_le he,List.append_cancel_left_eq] at hp
      subst p
      rw [List.length_append] at hi
      obtain ⟨j',y',hj',hy',hp'⟩ := ha (i-t.length) (by omega) _ _ hj
      have hh : clock i = v.length + f (i - t.length) := ite_eq_right (not_lt.mpr he)
      rw [hh,List.take_append,List.take_of_length_le (Nat.le_add_right ..),Nat.add_sub_cancel_left]
      exact ⟨j',y',reach_trans run hj',hy',hp'⟩

private def Simulation (w : ℕ) (c : Calls ι) (eval : ι → Program) (base : Store)
    (B cost : ℕ) (k : Stack ι) (s z : Store) (t : Trace) (l : Stack ι) (u : Store) : Prop :=
  ∃ v y, Reach none noCalls (stack w eval k) z v (stack w eval l) y ∧
    Match w base u y ∧ WritesFit v B ∧ v.length ≤ t.length * (cost+3) ∧
    Aligned w c k s t (stack w eval k) z v

private theorem prepend (hc : Unique c) (serv : Service w c eval base B cost)
    (h : Chunk c k s t l u) (hb : Bounded w k) (hm : Match w base s z)
    {r j y} (hf : WritesFit (t ++ r) B)
    (ih : ∀ {x}, Bounded w l → Match w base u x → WritesFit r B →
      Simulation w c eval base B cost l u x r j y) :
    Simulation w c eval base B cost k s z (t ++ r) j y := by
  obtain ⟨hl,x,v,d,a,hv,hx,hfit,hmin,hmax,hpre,hpend⟩ :=
    h.paid serv hm hb (fun e he ↦ hf e (List.mem_append_left _ he))
  obtain ⟨q,y',hr,hy,hq,hqmax,ht⟩ :=
    ih hl hx (fun e he ↦ hf e (List.mem_append_right _ he))
  refine ⟨_,_,reach_trans hv hr,hy,?_,?_,ht.prepend hc h hm.frame hmin hv hpre hpend⟩
  · intro e he
    exact (List.mem_append.mp he).elim (hfit e) (hq e)
  · rw [List.length_append,List.length_append,Nat.add_mul]
    exact Nat.add_le_add hmax hqmax

private theorem simulate (hc : Unique c) (serv : Service w c eval base B cost)
    (h : Reach none c k s t l u) (hb : Bounded w k) (hm : Match w base s z)
    (hf : WritesFit t B) (finish : l = []) :
    Simulation w c eval base B cost k s z t l u := by
  induction h generalizing z with
  | refl =>
    subst finish
    refine ⟨[],z,.refl ..,hm,hf,by simp,id,strictMono_id,rfl,?_⟩
    intro i hi j y hj
    have : i = 0 := Nat.eq_zero_of_le_zero hi
    subst i
    cases hj
    exact ⟨_,_,.refl ..,hm.frame,by simp [Pending]⟩
  | next hs _ ih =>
    exact prepend hc serv (.next hs) hb hm hf (fun hb hm hf ↦ ih hb hm hf finish)
  | @call k s i l t u r j y hs ht _ ih =>
    have step : Chunk c k s (.base .enter :: (t ++ [.base .leave])) l u := .call hs ht
    have he : .base .enter :: (t ++ .base .leave :: r) =
        (.base .enter :: (t ++ [.base .leave])) ++ r := by simp
    rw [he] at hf ⊢
    exact prepend hc serv step hb hm hf (fun hb hm hf ↦ ih hb hm hf finish)

/-- This particular block is reached in the closed execution with the given
trace segment ahead. Its continuation can be arbitrary. -/
def Inside (E : Execution) (lo : ℕ) (p : Program) (z : Store) (v : Trace) : Prop :=
  ∃ pre rest k, pre.length = lo ∧ E.trace = pre ++ v ++ rest ∧
    Reach none noCalls [some E.prog] E.start pre (some p :: k) z

theorem Inside.bound {E : Execution} {lo p z v} (h : Inside E lo p z v) :
    lo + v.length ≤ E.trace.length := by
  obtain ⟨pre,rest,k,rfl,he,_⟩ := h
  simp [he]

theorem Inside.lift {E : Execution} {lo p z v i} (h : Inside E lo p z v) (hi : i ≤ v.length)
    {j y} (hr : Reach none noCalls [some p] z (v.take i) j y) :
    ∃ k, Reach none noCalls [some E.prog] E.start (E.trace.take (lo+i)) (j ++ k) y := by
  obtain ⟨pre,rest,k,rfl,he,hp⟩ := h
  refine ⟨k,?_⟩
  rw [he,List.append_assoc,List.take_append,List.take_of_length_le (Nat.le_add_right ..),
    Nat.add_sub_cancel_left,List.take_append_of_le_length hi]
  exact reach_trans hp (reach_suffix hr k)

def runCode (w : ℕ) (eval : ι → Program) (p : Code ι) : Program :=
  code w eval (clean p)

theorem runCode_free {p : Code ι} (hw : space p ≤ w) (he : ∀ i, OracleFree (eval i)) :
    OracleFree (runCode w eval p) := free (good_clean _ hw) he

/-- All checkpoints, each captured primitive, and the result are preserved
together. The real service cost is charged even inside open SFM calls. -/
theorem run {p : Code ι} (hw : space p ≤ w) (hc : Unique c)
    (serv : Service w c eval z B cost) (h : Runs none c p s t u)
    (hm : Frame w s z) (hf : WritesFit t B) :
    ∃ v y, Executes (runCode w eval p) z v y ∧ Match w z u y ∧
      WritesFit v B ∧ v.length ≤ t.length * (cost+3) ∧
      ∀ E lo, Inside E lo (runCode w eval p) z v →
        Subrun E w lo (lo+v.length) c p s t u := by
  have hbs : Bounded w [some p] := by simp [Bounded,hw]
  obtain ⟨v,y,hv,hy,hf',hl,clock,hc',he,ha⟩ := simulate hc serv h hbs (Match.start hm) hf rfl
  refine ⟨v,y,hv,hy,hf',hl,fun E lo hi ↦ ⟨h,hi.bound,fun i ↦ lo + clock i,fun i j hij ↦
    Nat.add_lt_add_left (hc' hij) _, Nat.le_add_right ..,congrArg (lo + ·) he,?_⟩⟩
  intro i hal j x hj
  obtain ⟨a,b,hr,hfr,hp⟩ := ha i hal j x hj
  obtain ⟨tail,hk⟩ := hi.lift ((hc'.monotone hal).trans_eq he) hr
  refine ⟨_,_,hk,hfr,fun op rest hrest ↦ ?_⟩
  obtain ⟨hl,k,rfl⟩ := hp op rest hrest
  exact ⟨hl,k ++ tail,rfl⟩

def closed (w : ℕ) (p : Program) : Program := runCode w Empty.elim p

theorem closed_free {p : Program} (hw : space p ≤ w) : OracleFree (closed w p) :=
  runCode_free hw (fun i ↦ nomatch i)

theorem run_closed {p : Program} (hw : space p ≤ w) (h : Executes p s t u)
    (hm : Frame w s z) (hf : WritesFit t B) :
    ∃ v y, Executes (closed w p) z v y ∧ Match w z u y ∧ WritesFit v B ∧
      v.length ≤ t.length * 3 ∧ ∀ E lo, Inside E lo (closed w p) z v →
        Subrun E w lo (lo+v.length) noCalls p s t u :=
  run (cost := 0) hw (fun i ↦ nomatch i) (fun i ↦ nomatch i) h hm hf

theorem unique_value {n} (g : SchrijverSFM.ValueFunction n) : Unique (SchrijverSFM.valueCall g) := by
  intro i s t u t' u' h h'
  exact ⟨h.2.2.trans h'.2.2.symm,h.2.1.trans h'.2.1.symm⟩

theorem frame_initial (w : ℕ) (dims : List ℕ) (blocks : List (List ℚ)) (z : Store)
    (hf : z.flag = false) (hq : z.queryRev = [])
    (ht : ∀ i < w, (initial dims blocks).rat i = z.rat i ∧ (initial dims blocks).bit i = z.bit i)
    (hb : (z.bit w).pos = 0) (hr : (z.rat w).pos = 0) :
    Frame w (initial dims blocks) z :=
  ⟨hf.symm,hq.symm,ht,hb,hr,fun i ↦ Fin.elim0 i,fun i ↦ Fin.elim0 i⟩

end Embed

/-- The part of the output guarantee that must be checked by the driver.
The size claims follow even on the intermediate decompositions. -/
def Delivered {k n : ℕ} (r : Routines) (p : IntegerTape.Program) (A : Mat ℤ k n)
    (o : Output) (t : IntegerTape.Trace) (z : IntegerTape.Store) : Prop :=
  IntegerTape.Executes p (TreePaths.input A) t z ∧ z.result = o.encode n ∧
    Construction r ⟨p,TreePaths.input A,t⟩ A o ∧
    ∀ i, BagSpec o.tree (o.tree.bags.get i) (o.extra i)

theorem Delivered.correct {k n : ℕ} {r p} {A : Mat ℤ k n} {o t z}
    (h : Delivered r p A o t z) (hn : 1 ≤ n) : o.Correct A := by
  obtain ⟨M,root,m,w,time,hm,_,_,_,_,_,_,_,hd⟩ := h.2.2.1
  obtain ⟨hb,he⟩ := proper_size hn hd.1
  exact ⟨by omega,by omega,⟨M,hm,hd⟩,h.2.2.2⟩

def Arithmetic : Prop :=
  ∃ (p : IntegerTape.Program) (r : Routines) (C d : ℕ),
    IntegerTape.OracleFree p ∧ 5 ≤ r.width ∧
    IntegerTape.OracleFree r.support ∧ IntegerTape.OracleFree r.signs ∧ IntegerTape.OracleFree r.refine ∧
    ∀ (k n : ℕ) (A : Mat ℤ k n), 1 ≤ n → (∀ i j, Ternary (A i j)) → TotallyUnimodular A →
      let bound := C * (1+k+n)^d
      ∃ o t z, Delivered r p A o t z ∧ IntegerTape.Within (TreePaths.input A) t bound bound

namespace Embed

open IntegerTape

variable {E : Execution} {lo : ℕ} {p q : Program} {s z u : Store} {t v : Trace}

theorem Inside.at_end (h : Inside E lo p s t) (hr : Executes p s t z) (P : Store → Prop)
    (hp : P z) : E.At (lo + t.length) P := by
  obtain ⟨k,hk⟩ := h.lift (i := t.length) le_rfl
    (show Reach none noCalls [some p] s (t.take t.length) [] z by
      rw [List.take_length]; exact hr)
  exact ⟨h.bound,_,_,hk,hp⟩

theorem Inside.parts (h : Inside E lo (.seq p q) s (.base .tick :: (t ++ v)))
    (hr : Executes p s t z) :
    Inside E (lo+1) p s t ∧ Inside E (lo+1+t.length) q z v := by
  obtain ⟨pre,rest,k,rfl,he,hp⟩ := h
  have h1 : Reach none noCalls [some E.prog] E.start (pre ++ [.base .tick])
      (some p :: some q :: k) s := reach_trans hp (.next rfl (.refl ..))
  have h2 := reach_trans h1 (reach_suffix hr (some q :: k))
  exact ⟨⟨_,v ++ rest,_,by simp,by simp [he],h1⟩,⟨_,rest,_,by simp; omega,by simp [he],h2⟩⟩

theorem seq {x : Store} (hr : Executes p s t z) (hu : Executes q z v x) :
    Executes (.seq p q) s (.base .tick :: (t ++ v)) x :=
  .next rfl (reach_trans (reach_suffix hr [some q]) hu)

theorem seq_fit {B : ℕ} (ht : WritesFit t B) (hv : WritesFit v B) :
    WritesFit (.base .tick :: (t ++ v)) B := by
  intro e he
  rcases List.mem_cons.mp he with rfl|he
  · simp [Event.rationals,RationalTape.Event.rational]
  exact (List.mem_append.mp he).elim (ht e) (hv e)

def refineStart (n : ℕ) (T : SumTree) : Store :=
  initial [(T.encode n).length] [T.encode n]

def decision (w : ℕ) (p q : Program) : Program :=
  .seq (.op (.base (.compare .eq (w+1) (w+2)))) (.branch p q)

def chooseCode (a b : ℚ) (p q : Program) := if a = b then p else q

theorem decision_free {w : ℕ} (hp : OracleFree p) (hq : OracleFree q) :
    OracleFree (decision w p q) := ⟨trivial,hp,hq⟩

theorem decision_run {w : ℕ} {data : List ℚ} {a b : ℚ} {P : Prop}
    (hm : Holds s (w+3) data) (ha : (s.rat (w+1)).read = a)
    (hb : (s.rat (w+2)).read = b) (ht : a = b ↔ P)
    (hr : Executes (chooseCode a b p q) {s with flag := decide (a = b)} t z) :
    let v := .base .tick :: .base (.comparison (decide (a = b))) :: .base .tick :: t
    Executes (decision w p q) s v z ∧
    (∀ E lo, Inside E lo (decision w p q) s v →
      Compare E w lo (lo+v.length) data a b P ∧
      Inside E (lo+3) (chooseCode a b p q) {s with flag := decide (a = b)} t) := by
  let x := {s with flag := decide (a = b)}
  let e := Event.base (.comparison (decide (a = b)))
  have comp (k : Stack Empty) : step none s
      (some (.op (.base (.compare .eq (w+1) (w+2)))) :: k) = .next e x k := by
    simp [e,x,step,primitive,RationalTape.primitive,RationalTape.Test.value,ha,hb]
  have test (k : Stack Empty) : step none x (some (.branch p q) :: k) =
      .next (.base .tick) x (some (chooseCode a b p q) :: k) := by
    simp [x,step,chooseCode]
  refine ⟨.next rfl (.next (comp _) (.next (test _) hr)),fun E lo h ↦ ?_⟩
  have le := h.bound
  simp only [List.length_cons] at le
  obtain ⟨pre,rest,k,rfl,he,hp⟩ := h
  have h1 : Reach none noCalls [some E.prog] E.start (pre ++ [.base .tick])
      (some (.op (.base (.compare .eq (w+1) (w+2)))) :: some (.branch p q) :: k) s :=
    reach_trans hp (.next rfl (.refl ..))
  have h2 := reach_trans h1 (.next (comp _) (.refl ..))
  have h3 := reach_trans h2 (.next (test _) (.refl ..))
  refine ⟨⟨pre.length+1,by omega,by simp; omega,⟨by omega,some (.branch p q) :: k,s,?_,hm,ha,hb⟩,
    by omega, p,q,k,x,?_,by simp [x,ht]⟩,⟨_,rest,k,by simp,by simp [he,e],h3⟩⟩
  · rw [he,List.append_assoc,List.take_append,List.take_of_length_le (by omega),
      Nat.add_sub_cancel_left]
    exact h1
  · rw [he,List.append_assoc,List.take_append,List.take_of_length_le (by omega),
      show pre.length+1+1-pre.length = 2 by omega]
    simpa using h2

def verdict (w : ℕ) (p q : Program) : Program :=
  .seq (.op (.base (.bitMove w .left))) (.seq (.op (.base (.bitRead w))) (.branch p q))

def rewind (s : Store) (w : ℕ) : Store :=
  {s with bit := Function.update s.bit w ((s.bit w).move .left)}

def decided (s : Store) (w : ℕ) (b : Bool) := {rewind s w with flag := b}

def verdictTrace (t : Trace) : Trace := List.replicate 5 (.base .tick) ++ t

def Observed (E : Execution) (w stop : ℕ) (b : Bool) : Prop :=
  E.Throughout stop (stop+3) (fun z ↦ (z.bit w).cell 0 = b) ∧
    E.Does (stop+3) (.bitRead w) (fun z ↦ (z.bit w).pos = 0) ∧ Branch E (stop+4) (b = true)

theorem verdict_free {w : ℕ} (hp : OracleFree p) (hq : OracleFree q) :
    OracleFree (verdict w p q) := ⟨trivial,trivial,hp,hq⟩

theorem verdict_run {w : ℕ} {b : Bool} (hpos : (s.bit w).pos = 1)
    (hcell : (s.bit w).cell 0 = b)
    (hr : Executes (if b then p else q) (decided s w b) t z) :
    Executes (verdict w p q) s (verdictTrace t) z ∧
    ∀ E lo, Inside E lo (verdict w p q) s (verdictTrace t) →
      Observed E w lo b ∧ Inside E (lo+5) (if b then p else q) (decided s w b) t := by
  let c : Program := .op (.base (.bitRead w))
  let d : Program := .branch p q
  let x := rewind s w
  have px : (x.bit w).pos = 0 := by simp [x,rewind,RationalTape.Tape.move,hpos]
  have cx : (x.bit w).cell 0 = b := by simp [x,rewind,RationalTape.Tape.move,hcell]
  have read (k : Stack Empty) :
      step none x (some c :: k) = .next (.base .tick) (decided s w b) k := by
    have hb : (x.bit w).read = b := by rw [RationalTape.Tape.read,px,cx]
    simp only [step,c,primitive,RationalTape.primitive,hb]
    rfl
  have br (k : Stack Empty) :
      step none (decided s w b) (some d :: k) =
        .next (.base .tick) (decided s w b) (some (if b then p else q) :: k) := rfl
  let op : Program := .op (.base (.bitMove w .left))
  have init : Reach none noCalls [some (verdict w p q)] s [.base .tick]
      [some op,some (.seq c d)] s := .next rfl (.refl ..)
  have left : Reach none noCalls [some (verdict w p q)] s [.base .tick,.base .tick]
      [some (.seq c d)] x := reach_trans init (.next rfl (.refl ..))
  have before : Reach none noCalls [some (verdict w p q)] s (List.replicate 3 (.base .tick))
      [some c,some d] x := reach_trans left (.next rfl (.refl ..))
  have after : Reach none noCalls [some (verdict w p q)] s (List.replicate 4 (.base .tick))
      [some d] (decided s w b) := reach_trans before (.next (read _) (.refl ..))
  have final : Reach none noCalls [some (verdict w p q)] s (List.replicate 5 (.base .tick))
      [some (if b then p else q)] (decided s w b) :=
    reach_trans after (.next (br _) (.refl ..))
  refine ⟨reach_trans final hr,fun E lo h ↦ ?_⟩
  have le := h.bound
  simp only [verdictTrace,List.length_append,List.length_replicate] at le
  have vlen : 5 ≤ (verdictTrace t).length := by simp [verdictTrace]
  obtain ⟨k₃,h₃⟩ := h.lift (i := 3) (by omega) (j := [some c,some d]) (y := x) before
  obtain ⟨k₄,h₄⟩ := h.lift (i := 4) (by omega) (j := [some d]) (y := decided s w b) after
  refine ⟨⟨?_,⟨by omega,some d :: k₃,x,h₃,px⟩,by omega,p,q,k₄,_,h₄,Iff.rfl⟩,?_⟩
  · intro j hj hj'
    refine ⟨by omega,?_⟩
    rcases (show j = lo + 0 ∨ j = lo+1 ∨ j = lo+2 ∨ j = lo+3 by omega) with
      rfl|rfl|rfl|rfl
    · obtain ⟨k,hk⟩ := h.lift (i := 0) (by omega) (.refl ..)
      exact ⟨_,_,hk,hcell⟩
    · obtain ⟨k,hk⟩ := h.lift (i := 1) (by omega) init
      exact ⟨_,_,hk,hcell⟩
    · obtain ⟨k,hk⟩ := h.lift (i := 2) (by omega) left
      exact ⟨_,_,hk,cx⟩
    · exact ⟨_,_,h₃,cx⟩
  · obtain ⟨pre,rest,k,rfl,he,hp⟩ := h
    exact ⟨_,rest,k,by simp,by simp only [he,verdictTrace,List.append_assoc],
      reach_trans hp (reach_suffix final k)⟩

def phases (r : Routines) : Program :=
  .seq (closed r.width r.support) (closed r.width r.signs)

def testCode (r : Routines) (p q : Program) : Program :=
  .seq (phases r) (verdict r.width p q)

theorem testCode_free {r : Routines} (h₁ : space r.support ≤ r.width)
    (h₂ : space r.signs ≤ r.width) (hp : OracleFree p) (hq : OracleFree q) :
    OracleFree (testCode r p q) :=
  ⟨⟨closed_free h₁,closed_free h₂⟩,verdict_free hp hq⟩

variable {a b : ℕ} {r : Routines} {A : Mat ℤ a b}

def PhaseAnswer (A : Mat ℤ a b) (out : TreePaths.Output)
    (yes : TreePaths.TreeEdges a → TreePaths.ColumnPairs a b → Prop) (no : Prop) : Prop :=
  (∃ T P, out = ([true], TreePaths.endpoints T P) ∧ T.Tree ∧ Polyhedra.pathMatrix T P = A ∧ yes T P) ∨
  (out = TreePaths.rejected ∧ ¬TreePaths.Realizable A ∧ no)

def Recorded (r : Routines) (A : Mat ℤ a b) (out : TreePaths.Output) (E : Execution)
    (lo stop : ℕ) : Prop :=
  ∃ t mid u halt handoff,
    Subrun E r.width lo handoff noCalls r.support (TreePaths.input A) t mid ∧
    Subrun E r.width handoff stop noCalls r.signs mid u halt ∧
    TreePaths.PhaseResult A r.support r.signs t u mid out ∧ halt.result = out

theorem call_phases {mid halt : Store} {ops B : ℕ} (h₁ : space r.support ≤ r.width)
    (h₂ : space r.signs ≤ r.width) (hm : Frame r.width (TreePaths.input A) s)
    (h : Executes r.support (TreePaths.input A) t mid)
    (g : Executes r.signs mid v halt) (hb : Within (TreePaths.input A) (t ++ v) ops B)
    (hp : TreePaths.PhaseResult A r.support r.signs t v mid halt.result) :
    ∃ x y, Executes (phases r) s x y ∧ Match r.width s halt y ∧
      WritesFit x B ∧ x.length ≤ ops*3+1 ∧
      ∀ E lo, Inside E lo (phases r) s x →
        Recorded r A halt.result E lo (lo+x.length) := by
  obtain ⟨u,z,hu,hz,huB,hul,hpre⟩ := run_closed h₁ h hm
    (B := B) (fun e he ↦ hb.2.2 e (List.mem_append_left _ he))
  obtain ⟨w,y,hw,hy,hwB,hwl,hpost⟩ := run_closed h₂ g hz.frame
    (B := B) (fun e he ↦ hb.2.2 e (List.mem_append_right _ he))
  have hxy : Match r.width s halt y := ⟨hy.frame,
    hy.outside.result.trans hz.outside.result,
    fun i hi ↦ (hy.outside.rat i hi).trans (hz.outside.rat i hi),
    fun i hi ↦ (hy.outside.bit i hi).trans (hz.outside.bit i hi)⟩
  refine ⟨_,_,seq hu hw,hxy,seq_fit huB hwB,?_,fun E lo hx ↦ ?_⟩
  · have := hb.1
    simp only [List.length_cons,List.length_append] at *
    omega
  · obtain ⟨lhs,rhs⟩ := hx.parts hu
    have hd := hpre E _ lhs
    have he := hpost E _ rhs
    rw [show lo + List.length (.base .tick :: (u ++ w)) = lo+1+u.length+w.length by
      simp only [List.length_cons,List.length_append]; omega]
    obtain ⟨hh,le,clock,hclock,hl,rest⟩ := hd
    exact ⟨t,mid,v,halt,_,⟨hh,le,clock,hclock,by omega,rest⟩,he,hp,rfl⟩

theorem PhaseAnswer.bit {out : TreePaths.Output} {yes no} (h : PhaseAnswer A out yes no) :
    out.1.length = 1 ∧ (out.1.headD false = true ↔ out.1 = [true]) := by
  rcases h with ⟨T,P,rfl,_⟩|⟨rfl,_⟩ <;> simp [TreePaths.rejected]

theorem call_test {mid halt : Store} {ops B : ℕ}
    {yes : TreePaths.TreeEdges a → TreePaths.ColumnPairs a b → Prop} {no : Prop}
    (h₁ : space r.support ≤ r.width) (h₂ : space r.signs ≤ r.width)
    (hm : Frame r.width (TreePaths.input A) s)
    (h : Executes r.support (TreePaths.input A) t mid) (g : Executes r.signs mid v halt)
    (hb : Within (TreePaths.input A) (t ++ v) ops B)
    (hp : TreePaths.PhaseResult A r.support r.signs t v mid halt.result)
    (ans : PhaseAnswer A halt.result yes no) (p q : Program) :
    let w := r.width
    let flag := halt.result.1.headD false
    ∃ y len, Match w s halt y ∧ len ≤ ops*3+7 ∧
      ∀ u z, Executes (if flag then p else q) (decided y w flag) u z → WritesFit u B →
        ∃ x, Executes (testCode r p q) s x z ∧ WritesFit x B ∧ x.length = len + u.length ∧
          ∀ E lo, Inside E lo (testCode r p q) s x →
            NetworkTest r E lo (lo+len) A yes no ∧ Inside E (lo+len)
              (if flag then p else q) (decided y w flag) u := by
  obtain ⟨x,y,hx,hy,hfit,hl,hrec⟩ := call_phases h₁ h₂ hm h g hb hp
  have hpos := hy.frame.2.2.2.1.trans ans.bit.1
  have hcell : (y.bit r.width).cell 0 = halt.result.1.headD false := by
    have hzero : 0 < halt.result.1.length := by rw [ans.bit.1]; decide
    have hc := hy.frame.2.2.2.2.2.1 ⟨0,hzero⟩
    have aux (l : List Bool) (hl : 0 < l.length) : l[0] = l.headD false := by
      cases l <;> first | rfl | contradiction
    exact hc.trans (aux _ hzero)
  refine ⟨y,x.length+6,hy,by omega,fun u z hu huB ↦ ?_⟩
  obtain ⟨hv,hd⟩ := verdict_run hpos hcell hu
  have hvB : WritesFit (verdictTrace u) B := by
    intro e he
    rcases List.mem_append.mp he with he|he
    · obtain rfl := (List.mem_replicate.mp he).2
      simp [Event.rationals,RationalTape.Event.rational]
    · exact huB _ he
  refine ⟨_,seq hx hv,seq_fit hfit hvB,by
    simp only [List.length_cons,verdictTrace,List.length_replicate,List.length_append]; omega,
    fun E lo he ↦ ?_⟩
  obtain ⟨ha,hv'⟩ := he.parts hx
  obtain ⟨t,mid,v,halt',handoff,hs,hg,hp',hout⟩ := hrec E _ ha
  obtain ⟨⟨hth,hop,hj⟩,hend⟩ := hd E _ hv'
  refine ⟨?_,by rw [show lo+(x.length+6) = lo+1+x.length+5 by omega]; exact hend⟩
  obtain ⟨rh,le,clock,hc,hl',tail⟩ := hs
  refine ⟨t,mid,v,halt',handoff,lo+1+x.length,lo+1+x.length+3,
    ⟨rh,le,clock,hc,by omega,tail⟩,hg,?_,by omega,by omega,?_,hop,?_,?_⟩
  · rw [hout]; exact hp'
  · rw [hout]; exact hth
  · rw [hout,← ans.bit.2]
    exact hj
  · rw [hout]; exact ans

end Embed

/-! ## Uniform binary simulation

The two-phase simulator of TreePaths runs the arithmetic program followed by
one skip. The empty tag makes the public-result transformation the identity.
Only the promised input domain is used for the running-time estimates. -/

section Binary

open Turing.MultiTapeTM
open ComputableTidilyInPolyTime
open TreePaths (TernaryInput BitMachine input inputBits outputBits)
open TreePaths in
open private TernaryInput.encoding codeTable_fixed_tapes primitiveFits_mono dualRunner
  DualConfig.initial_time DualConfig.result_time DualConfig.encoding DualConfig.initial
  BinaryStore.initial BinaryStore.initial_extent BinaryConfig.advance BinaryConfig.start
  binaryInitial_correct packedInput packedEncoding packedEncoding_input auditedPrefixWidth
  polyAuditedPrefix from GroupOptimization.TU.TreePathRecognition in
set_option maxHeartbeats 5500000 in
private theorem simulate_binary (p : IntegerTape.Program) {α : Type}
    (x : α ↪ TernaryInput) (t : α → IntegerTape.Trace) (z : α → IntegerTape.Store) (C d : ℕ)
    (hr : ∀ a, IntegerTape.Executes p (input (x a).matrix) (t a) (z a))
    (hw : ∀ a, let b := C * (1 + (x a).rows + (x a).cols)^d
      IntegerTape.Within (input (x a).matrix) (t a) b b)
    (htag : ∀ a, (z a).result.1 = []) :
    ∃ (machine : BitMachine) (c e : ℕ), ∀ a, machine.returns (inputBits (x a).matrix)
      (outputBits (z a).result) (c * (1 + (x a).rows + (x a).cols)^e) := by
  let src := x.trans TernaryInput.encoding
  let N (a : α) := (x a).rows + (x a).cols
  let B (a : α) := C * (1 + (x a).rows + (x a).cols)^d
  have srcPoly : PolyBounded N (fun a ↦ (src a).length) := by
    apply PolyBounded.of_forall_le 40 2
    intro a
    change (inputBits (x a).matrix).length ≤ 40 * ((x a).rows + (x a).cols + 1)^2
    simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using inputBits_bound (x a).ternary
  have bp : PolyBounded N B := PolyBounded.of_forall_le C d (by
    intro a
    simp only [B,N,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]; exact le_rfl)
  have tp : PolyBounded N (fun a ↦ (t a).length) := bp.mono (fun a ↦ (hw a).1)
  have ipoly : PolyBounded N (fun a ↦ (x a).rows * (x a).cols + 2) :=
    (((PolyBounded.self (size := N)).mono (fun a ↦ Nat.le_add_right ..)).mul
      ((PolyBounded.self (size := N)).mono (fun a ↦ Nat.le_add_left ..))).add (PolyBounded.const 2)
  have read : ComputableTidilyInPolyTime (fun a ↦ packedInput (x a)) src packedEncoding :=
    ComputableTidilyInPolyTime.of_eq (fun a ↦ packedEncoding_input (x a))
  let q : IntegerTape.Program := .skip
  let u : IntegerTape.Trace := [.base .tick]
  have runq (a : α) : IntegerTape.Executes q (z a) u (z a) := .next rfl (.refl ..)
  obtain ⟨np, fp⟩ := codeTable_fixed_tapes p
  obtain ⟨nq, fq⟩ := codeTable_fixed_tapes q
  let n := max 2 (max np nq)
  have le : 2 ≤ n := le_max_left ..
  have fs (op) (h) := primitiveFits_mono (fp op h) ((le_max_left np nq).trans (le_max_right 2 _))
  have fg (op) (h) := primitiveFits_mono (fq op h) ((le_max_right np nq).trans (le_max_right 2 _))
  obtain ⟨k, Q, finite, replay, c, e, run⟩ := dualRunner p q n fs fg
  obtain ⟨it, is, ip, _, ki, Qi, iFinite, prep, inputRun⟩ :=
    DualConfig.initial_time n p read (const [])
  obtain ⟨ot, os, op, _, ko, Qo, oFinite, answer, readOut⟩ := DualConfig.result_time n
  let b (a : α) := BinaryStore.initial n (packedInput (x a))
  let prepared (a : α) := DualConfig.initial p (b a) []
  let finished (a : α) :=
    let mid := (BinaryConfig.advance p)^[(t a).length] (BinaryConfig.start p (b a) [])
    (true, (BinaryConfig.advance q)^[u.length] (BinaryConfig.start q mid.2.1 []), (mid.2.2, ([] : IntegerTape.Word)))
  let bound (a : α) := auditedPrefixWidth p q n ((x a).rows * (x a).cols + 2)
    (B a) (t a).length u.length 0
  let midTime (a : α) := c * ((t a).length + u.length + 2) * (bound a + 1)^e
  have actual (a : α) := run (b a) _ (z a) (z a) (t a) u _ (B a) []
    (binaryInitial_correct n (x a) le) (BinaryStore.initial_extent n (x a)) (hw a).2.1
    (by
      intro event he
      rcases List.mem_append.mp he with he|he
      · exact (hw a).2.2 event he
      · obtain rfl := List.mem_singleton.mp he
        simp [IntegerTape.Event.rationals,RationalTape.Event.rational]) (hr a) (runq a)
  have exe (a : α) : (DualConfig.encoding n (prepared a)).length ≤ bound a ∧
      (DualConfig.encoding n (finished a)).length ≤ bound a ∧
      ∃ S, replay.ComputesTidilyInTimeAndSpace (DualConfig.encoding n (prepared a))
        (DualConfig.encoding n (finished a)) (midTime a) S := (actual a).2
  let allTime (a : α) := it a + midTime a + 4 * (DualConfig.encoding n (prepared a)).length + 9 +
    ot (finished a) + 4 * (DualConfig.encoding n (finished a)).length + 9
  let allSpace (a : α) := is a + (exe a).2.2.choose + 5 * (DualConfig.encoding n (prepared a)).length +
    (6 * max ki k + 20) + os (finished a) + 5 * (DualConfig.encoding n (finished a)).length +
      (6 * max (max ki k + 2) ko + 20)
  have work : ComputableInTimeAndSpace (fun a ↦ outputBits (z a).result)
      src encBits allTime allSpace := by
    let final := answer.comp (replay.comp prep true) true
    refine ⟨_, _, inferInstance, final, fun a ↦ ?_⟩
    have prior := (inputRun a).comp (exe a).2.2.choose_spec true
    have out := (prior.comp (readOut (finished a)) true).computesInTimeAndSpace
    have hne : (z a).result ≠ rejected := by
      intro h
      have ht := htag a
      rw [h] at ht
      contradiction
    have he := (actual a).1
    simp only [publicResult,ite_eq_right hne] at he
    dsimp only
    rw [← he]
    exact out
  let nat (k : ℕ) := PolyBounded.const (size := N) k
  have poly : PolyBounded N bound := polyAuditedPrefix p q n ipoly bp tp (nat u.length) (nat 0)
  have prepSize := poly.mono (fun a ↦ (exe a).1)
  have finalSize := poly.mono (fun a ↦ (exe a).2.1)
  have midPoly : PolyBounded N midTime :=
    ((nat c).mul ((tp.add (nat u.length)).add (nat 2))).mul ((poly.add (nat 1)).pow e)
  have wholePoly : PolyBounded N allTime :=
    ((((((ip.comp srcPoly).add midPoly).add ((nat 4).mul prepSize)).add (nat 9)).add
      (op.comp finalSize)).add ((nat 4).mul finalSize)).add (nat 9)
  obtain ⟨K, D, large⟩ := wholePoly.exists_le
  obtain ⟨machine, returns⟩ := TreePaths.bitMachine_of_computable work
  refine ⟨machine, K, D, fun a ↦ ?_⟩
  obtain ⟨steps, time, result⟩ := returns a
  refine ⟨steps, time.trans ?_, result⟩
  simpa only [N,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using large a

end Binary

theorem statement_of_arithmetic (h : Arithmetic) : Statement := by
  obtain ⟨p,r,C,d,hp,hw,hs,ht,hr,h⟩ := h
  let dom (x : TreePaths.TernaryInput) := 1 ≤ x.cols ∧ TotallyUnimodular x.matrix
  let X := Subtype dom
  let x := Function.Embedding.subtype dom
  choose o t z hz using fun a : X ↦
    h _ _ a.val.matrix a.property.1 a.val.ternary a.property.2
  obtain ⟨b,c,e,hb⟩ := simulate_binary p x t z C d (fun a ↦ (hz a).1.1)
    (fun a ↦ (hz a).2) (fun a ↦ by rw [(hz a).1.2.1]; rfl)
  refine ⟨p,b,r,max C c,max d e,hp,hw,hs,ht,hr,?_⟩
  intro k n A hn hA tu
  let a : X := ⟨⟨k,n,A,hA⟩,hn,tu⟩
  obtain ⟨ha,hv⟩ := hz a
  let N := 1+k+n
  let H := max C c * N ^ max d e
  have hN : 0 < N := by unfold N; omega
  have ha' : C * N ^ d ≤ H := Nat.mul_le_mul (le_max_left ..)
    (Nat.pow_le_pow_right hN (le_max_left ..))
  have hb' : c * N ^ e ≤ H := Nat.mul_le_mul (le_max_right ..)
    (Nat.pow_le_pow_right hN (le_max_right ..))
  refine ⟨o a,t a,z a,ha.correct hn,ha.1,⟨hv.1.trans ha',⟨fun i j ↦
    (hv.2.1.1 i j).trans ha', fun q hq ↦ (hv.2.1.2 q hq).trans ha'⟩,
    fun i hi q hq ↦ (hv.2.2 i hi q hq).trans ha'⟩,ha.2.1,ha.2.2.1,?_⟩
  obtain ⟨steps,hsteps,hrun⟩ := hb a
  rw [ha.2.1] at hrun
  exact ⟨steps,hsteps.trans hb',hrun⟩

section SearchMiss

open TriangleSums
open private Cut Cut.move Stable settle unsplit_one unsplit_two from GroupOptimization.TU.TriangleUnsplitting
open TableauTests
open private simplified_connected lift_simplified from GroupOptimization.TU.RankWitness

variable {b : Bag} {T : SumTree} {n a : ℕ} {M : Matroid (Fin b.edges)}
    {atom : Fin b.edges → Fin a} {r : Routines} {E : Execution} {lo hi : ℕ}

structure SearchContext (n : ℕ) (T : SumTree) (b : Bag) (M : Matroid (Fin b.edges))
    (atom : Fin b.edges → Fin a) : Prop where
  lab : T.labelling n
  bag : b ∈ T.bags
  ground : M.E = univ
  atoms : Atoms b T.links atom
  family : IsVirtualSeparatorFamily M (marks b T.links)

theorem Search.connected (scan : Search r E M atom 0 lo hi none)
    (ctx : SearchContext n T b M atom) : KConnected 2 M := by
  rintro j hj X hx
  have hc := hx.2.2.2
  obtain rfl : j = 1 := by omega
  have hu := unsplit_one ctx.family hx
  exact scan.excludes ctx.ground ctx.atoms.1 (by decide) ⟨by simp,by simp⟩
    ⟨ctx.atoms.whole ctx.lab ctx.bag hu,
      ⟨(ncard_pos (toFinite _)).mp hx.2.1, Nat.zero_le _⟩,
      ⟨(ncard_pos (toFinite _)).mp hx.2.2.1,Nat.zero_le _⟩⟩ (by omega)

theorem Search.reduced (scan : Search r E M atom 1 lo hi none)
    (ctx : SearchContext n T b M atom) (hk : KConnected 2 M) : Reduced M := by
  refine ⟨hk, fun X hx hl hr ↦ ?_⟩
  obtain ⟨Y,hu,he,hy,hz⟩ := unsplit_two ctx.family hk hx hl hr
  exact scan.excludes ctx.ground ctx.atoms.1 (by decide) ⟨fun _ ↦ hk,by simp⟩
    ⟨ctx.atoms.whole ctx.lab ctx.bag hu,
      ⟨(ncard_pos (toFinite _)).mp (by have := he.1.2.1; omega),hy⟩,
      ⟨(ncard_pos (toFinite _)).mp (by have := he.1.2.2.1; omega),hz⟩⟩
    (by have := he.2; omega)

private def StrongCut (M : Matroid (Fin b.edges)) (X Y : Set (Fin b.edges)) : Prop :=
  rank M X + rank M Y = rank M M.E + 2 ∧ 4 ≤ rank M X ∧ 4 ≤ rank M Y

private theorem stable_strong (hr : Reduced M) : Stable M (StrongCut (b := b) M) := by
  intro X Y hxy hp e he heq
  obtain ⟨hs,hx,hy⟩ := hp
  have hc := Cut.move hxy he
  have hle := BinaryMatroids.rank_mono M (sdiff_subset : Y \ {e} ⊆ Y)
  have hge := BinaryMatroids.rank_submod M (Y \ {e}) {e}
  rw [sdiff_union_of_subset (singleton_subset_iff.mpr he)] at hge
  have hone := rank_card M {e}
  rw [ncard_singleton] at hone
  have ha := rank_card M (insert e X)
  have hb := rank_card M (Y \ {e})
  have hl : 1 ≤ connectivity M (insert e X) := by
    by_contra! hn
    apply hr.1 1 (by decide) (insert e X)
    refine ⟨hc.1,by omega,?_,hn⟩
    rw [← hc.2]
    omega
  have hk : 2 ≤ connectivity M (insert e X) := by
    by_contra! hn
    apply hr.2 (insert e X)
    · refine ⟨⟨hc.1,by omega,?_,hn⟩,by omega⟩
      rw [← hc.2]; omega
    · omega
    · rw [← hc.2]; omega
  unfold connectivity at hk
  rw [← hc.2] at hk
  unfold StrongCut
  omega

private theorem strong_unsplit (hr : Reduced M) (ctx : SearchContext n T b M atom)
    {X : Set (Fin b.edges)} (hx : X ⊆ M.E) (hc : connectivity M X = 2)
    (hl : 4 ≤ rank M X) (hy : 4 ≤ rank M (M.E \ X)) :
    ∃ Z, Admissible M atom 2 Z ∧ connectivity M Z = 2 := by
  let P := StrongCut (b := b) M
  have swap {U V} (h : P U V) : P V U := ⟨(Nat.add_comm ..).trans h.1,h.2.2,h.2.1⟩
  have hg := stable_strong (b := b) hr
  have hs : Stable M (fun U V ↦ P V U) :=
    fun U V huv hp e he h ↦ swap (hg U V huv (swap hp) e he h)
  have hxy : Cut M X (M.E \ X) := ⟨hx,rfl⟩
  unfold connectivity at hc
  have hp : P X (M.E \ X) := ⟨by omega,hl,hy⟩
  obtain ⟨Z,W,⟨hz,rfl⟩,⟨hsum,ha,hb⟩,hset⟩ := settle _ hg hs hxy hp ctx.family
  refine ⟨Z,⟨ctx.atoms.whole ctx.lab ctx.bag (M := M) ⟨hz,hset⟩,⟨?_,ha⟩,⟨?_,hb⟩⟩,?_⟩
  · exact (ncard_pos (toFinite _)).mp (by have := rank_card M Z; omega)
  · exact (ncard_pos (toFinite _)).mp (by have := rank_card M (M.E \ Z); omega)
  · unfold connectivity; omega

theorem Search.forces_basic (scan : Search r E M atom 2 lo hi none)
    (ctx : SearchContext n T b M atom) (reg : BinaryMatroids.Regular M) (hr : Reduced M)
    {S} (rep : Representatives M S)
    (ng : ¬ GraphicMatroids.Graphic (M.restrict S)) (nc : ¬ GraphicMatroids.Cographic (M.restrict S)) :
    Decomposition.IsR10Copy (M.restrict S) := by
  by_contra nr
  have minor : (M.restrict S).IsMinor M :=
    ⟨∅,M.E \ S,by rw [Matroid.contract_empty,Matroid.delete_eq_restrict,sdiff_sdiff_cancel_left rep.1]⟩
  have rs := ((BinaryMatroids.representationClosure M).2 reg).2 _ minor
  have simple := ((TableauTests.main.2.1.2 _ M reg hr).2 S rep).1
  have hk := (simplified_connected hr rep).2
  obtain ⟨X,sep,hl,hy⟩ := TableauTests.main.2.2.2 _ _ rs simple hk ng nc nr
  obtain ⟨Y,sub,_,_,a₁,a₂,c⟩ := lift_simplified rep sep.1.1
  have ce := sep.2
  rw [c] at ce
  obtain ⟨Z,hw,hc⟩ := strong_unsplit hr ctx sub (by omega) (hl.trans_eq a₁) (hy.trans_eq a₂)
  exact scan.excludes ctx.ground ctx.atoms.1 (by decide) ⟨fun _ ↦ hr.1,fun _ ↦ hr⟩ hw hc.le

end SearchMiss

section Parallel

open TableauTests BinaryMatroids GraphicMatroids
open private no_loop_of_connected same_class rank_le_of_closure from GroupOptimization.TU.RankWitness
open Decomposition
open private full_minor_iff minor_in_representatives five_connected three_connected
  from GroupOptimization.Matroid.SeymourDecomp
open SporadicMatroids
open private conn_dual from GroupOptimization.Matroid.R10R12

variable {e : ℕ} {M : Matroid (Fin e)} {S : Set (Fin e)}

private theorem representative {i : Fin e} (hi : i ∈ M.E) (hk : KConnected 2 M)
    (hn : 2 ≤ M.E.ncard) (hs : Representatives M S) :
    ∃! j, j ∈ S ∧ M.closure {i} = M.closure {j} := by
  have hnl := no_loop_of_connected hk hn i
  simpa only [same_class (M.isNonloop_of_not_isLoop hi hnl)] using hs.2.2 i hi hnl

private theorem all_columns (hk : KConnected 2 M) (hn : 2 ≤ M.E.ncard)
    (hs : Representatives M S) {s : ℕ} {B : Mat (ZMod 2) s e} (hB : Represents B M) :
    B.col '' S = B.col '' M.E := by
  refine Subset.antisymm (image_mono hs.1) ?_
  rintro _ ⟨i,hi,rfl⟩
  obtain ⟨j,⟨hj,h⟩,_⟩ := hs.2.2 i hi (no_loop_of_connected hk hn i)
  refine ⟨j,hj,?_⟩
  by_cases he : i = j
  · rw [he]
  have cir := h.resolve_left he
  have cyc : IsCycle M {i,j} := ⟨{{i,j}}, by simpa using cir,by simp,by simp⟩
  have hz := (((BinaryMatroids.main.1 (Fin e)).2.2.1 s B M hB _).mp cyc).2
  simp only [Set.toFinset_insert, Set.toFinset_singleton, Finset.sum_insert
    (show i ∉ ({j} : Finset (Fin e)) by simp [he]), Finset.sum_singleton] at hz
  ext k
  have hp := congrFun hz k
  exact (by decide : ∀ a b : ZMod 2, a + b = 0 → b = a) _ _ hp

theorem simplification_obstructions (hk : KConnected 2 M) (hn : 2 ≤ M.E.ncard)
    (hs : Representatives M S) (hr : Regular M) :
    (¬ Graphic M → ¬ Graphic (M.restrict S)) ∧ (¬ Cographic M → ¬ Cographic (M.restrict S)) := by
  obtain ⟨s,B,hB⟩ := regular_binary hr
  have hcols := all_columns hk hn hs hB
  have eq : M.delete (M.E \ S) = M.restrict S := by
    rw [Matroid.delete_eq_restrict,sdiff_sdiff_cancel_left hs.1]
  have copy {k : ℕ} {K : Matroid (Fin k)} (hK : K.E = univ)
      (hc : KConnected 3 K) (h4 : 4 ≤ k) (h : HasMinorCopy M K) :
      HasMinorCopy (M.restrict S) K := by
    obtain ⟨l,hl⟩ := (full_minor_iff hK).mp h
    rw [← eq]
    exact (full_minor_iff hK).mpr (minor_in_representatives hK hc h4 hB hs.1 hcols l hl)
  obtain ⟨K,hK,_⟩ := GraphicMatroids.main.1 _ _ k5
  obtain ⟨L,hL,_⟩ := GraphicMatroids.main.1 _ _ k33
  have crit := GraphicMatroids.main.2.2.2 K L hK hL (Fin e)
  have rs : Regular (M.restrict S) := regular_minor hr ⟨∅,M.E \ S,by rw [Matroid.contract_empty,eq]⟩
  have h₁ := five_connected hK
  have h₂ := three_connected hL
  constructor
  · intro ng g
    have hg := (crit _ rs).1.mp g
    apply ng
    apply (crit _ hr).1.mpr
    exact ⟨fun h ↦ hg.1 (copy (K := K.dual) hK.1 (conn_dual.mpr h₁) (by decide) h),
      fun h ↦ hg.2 (copy (K := L.dual) hL.1 (conn_dual.mpr h₂) (by decide) h)⟩
  · intro nc c
    have hc := (crit _ rs).2.1.mp c
    exact nc ((crit _ hr).2.1.mpr ⟨fun h ↦ hc.1 (copy hK.1 h₁ (by decide) h),
      fun h ↦ hc.2 (copy hL.1 h₂ (by decide) h)⟩)

abbrev tenMatrix := (BinaryMatroids.tableau BinaryMatroids.r10Block).map (fun z ↦ (z : ZMod 2))

private theorem base_size {m : ℕ} {N : Matroid (Fin m)} {X : Set (Fin m)} (h : N.IsBase X) :
    X.ncard = rank N N.E := (congrArg ENat.toNat h.isBasis_ground.eRk_eq_encard).symm

private theorem base_iff {m : ℕ} {N : Matroid (Fin m)} {X : Set (Fin m)} :
    N.IsBase X ↔ N.Indep X ∧ X.ncard = rank N N.E := by
  refine ⟨fun h ↦ ⟨h.indep,base_size h⟩,fun ⟨hi,he⟩ ↦ hi.isBase_of_eRk_ge (toFinite _) ?_⟩
  rw [← N.eRk_ground,← cast_rank,← cast_rank,indep_iff_rank.mp hi,he]

private theorem same_rank (hk : KConnected 2 M) (hn : 2 ≤ M.E.ncard)
    (hs : Representatives M S) (hr : Regular M) :
    rank (M.restrict S) (M.restrict S).E = rank M S ∧ rank M S = rank M M.E := by
  obtain ⟨s,B,hB⟩ := regular_binary hr
  refine ⟨congrArg ENat.toNat (M.restrict_eRk_eq (Subset.rfl (s := S))),?_⟩
  rw [rank_columns hB hs.1,rank_columns hB Subset.rfl,all_columns hk hn hs hB]

private theorem base_rep_iff (hk : KConnected 2 M) (hn : 2 ≤ M.E.ncard)
    (hs : Representatives M S) (hr : Regular M) {X : Set (Fin e)} (hX : X ⊆ S) :
    (M.restrict S).IsBase X ↔ M.IsBase X := by
  obtain ⟨h₁,h₂⟩ := same_rank hk hn hs hr
  rw [base_iff,base_iff,Matroid.restrict_indep_iff,h₁,h₂,and_iff_left hX]

variable {R : Matroid (Fin 10)}

private theorem copy_bases (hk : KConnected 2 M) (hn : 2 ≤ M.E.ncard)
    (hs : Representatives M S) (hr : Regular M) (hR : IsR10 R) (p : Fin 10 ↪ Fin e)
    (h : R.mapEmbedding p = M.restrict S) :
    S.ncard = 10 ∧ rank M S = 5 ∧ range p = S ∧ bases M p = bases R id := by
  have he := congrArg Matroid.E h
  rw [Matroid.mapEmbedding_ground_eq,hR.1,image_univ] at he
  change range p = S at he
  refine ⟨?_,?_,he,?_⟩
  · rw [← he,← image_univ,p.injective.injOn.ncard_image,ncard_univ,Nat.card_fin]
  · rw [← (same_rank hk hn hs hr).1,← h]
    exact (congrArg ENat.toNat (R.eRk_map p.injective.injOn Subset.rfl)).trans
      (BinaryMatroids.main.2.2.2.1 R hR).2.1
  · ext D
    have sub : p '' (D : Set (Fin 10)) ⊆ range p := image_subset_range ..
    simp only [bases,mem_setOf_eq,image_id,← base_rep_iff hk hn hs hr (sub.trans_eq he),← h,
      Matroid.mapEmbedding_isBase_iff,preimage_image_eq _ p.injective,and_iff_left sub]

theorem R10Test.excludes {r E lo hi} (test : R10Test r E lo hi M none)
    (hk : KConnected 2 M) (hn : 2 ≤ M.E.ncard) (hr : Regular M) :
    ∃ S, Representatives M S ∧ ¬ IsR10Copy (M.restrict S) := by
  obtain ⟨S,j,hs,_,_,_,test⟩ := test
  refine ⟨S,hs,?_⟩
  rintro ⟨R,p,hR,h⟩
  obtain ⟨h₁,h₂,he,eq⟩ := copy_bases hk hn hs hr hR p h
  rw [if_pos ⟨h₁,h₂⟩] at test
  obtain ⟨R',hR',_,hno⟩ := test
  have eqR : R = R' := (exists_column_matroid tenMatrix univ).unique hR hR'
  subst R'
  exact hno p ⟨p.injective,he⟩ eq

theorem Dispatch.not_basic {r E lo hi o} {b : Node} {N : Matroid (Fin b.size)}
    (test : Dispatch r E o lo hi b N none) (hk : KConnected 2 N)
    (tu : TotallyUnimodular (tableau b.B)) (hN : SignedSums.RepresentsAll (tableau b.B) N) :
    ∃ S, Representatives N S ∧ ¬ Graphic (N.restrict S) ∧ ¬ Cographic (N.restrict S) ∧
      ¬ IsR10Copy (N.restrict S) := by
  rcases test with ⟨_,_,G,_,(_|_)⟩ | ⟨hn,mid,_,t,u,z,w,_,_,_,_,_,_,_,_,_,_,_,test⟩
  · simp_all
  · simp_all
  rcases test with ⟨_,_,_,_,_,_,h⟩ | ⟨_,hg,last,_,test⟩
  · contradiction
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,test⟩ := test
  rcases test with ⟨_,_,_,_,_,_,h⟩ | ⟨_,hc,result,test,ans⟩
  · contradiction
  cases result with
  | some cls => exact absurd ans.1 (by simp)
  | none =>
    have reg : Regular N := ⟨_,_,tu,hN.2⟩
    have he : 2 ≤ N.E.ncard := by rw [hN.1,ncard_univ,Nat.card_fin]; exact hn
    obtain ⟨S,hs,hr⟩ := test.excludes hk he reg
    obtain ⟨_,g,c,_⟩ := (TableauTests.main.2.2.1.2 _ _ b.B tu).2.2.2.2 N hN
    have hgc := simplification_obstructions hk he hs reg
    exact ⟨S,hs,hgc.1 (mt g.mp hg),hgc.2 (mt c.mp hc),hr⟩

theorem Search.order_two {r E lo mid hi o} {b : Node} {N : Matroid (Fin b.size)}
    {n a T} {atom : Fin b.size → Fin a} {answer}
    (scan : Search r E N atom 2 mid hi answer) (ctx : SearchContext n T b.bag N atom)
    (hr : Reduced N) (tu : TotallyUnimodular (tableau b.B))
    (hN : SignedSums.RepresentsAll (tableau b.B) N) (test : Dispatch r E o lo mid b N none) :
    ∃ X, answer = some X ∧ Whole atom X ∧ SignedSums.ThreeSeparation N ∅ X := by
  cases answer with
  | some X => exact ⟨X,rfl,scan.three hN.1 ctx.atoms.1 hr⟩
  | none =>
    obtain ⟨S,hs,hg,hc,hn⟩ := test.not_basic hr.1 tu hN
    exact (hn (scan.forces_basic ctx ⟨_,_,tu,hN.2⟩ hr hs hg hc)).elim

private theorem of_bases (hk : KConnected 2 M) (hn : 2 ≤ M.E.ncard)
    (hs : Representatives M S) (hr : Regular M) (hR : IsR10 R) (p : Fin 10 ↪ Fin e)
    (he : range p = S) (h5 : rank M S = 5) (hb : bases M p = bases R id) :
    R.mapEmbedding p = M.restrict S := by
  apply Matroid.ext_isBase (by rw [Matroid.mapEmbedding_ground_eq,hR.1,image_univ,he]; rfl)
  intro X hX
  rw [Matroid.mapEmbedding_ground_eq,hR.1,image_univ] at hX
  rw [base_rep_iff hk hn hs hr (hX.trans_eq he)]
  obtain ⟨Y,rfl⟩ := subset_range_iff_exists_image_eq.mp hX
  rw [Matroid.mapEmbedding_isBase_iff,preimage_image_eq _ p.injective,and_iff_left hX]
  have eq : (Y.ncard = 5 ∧ M.IsBase (p '' Y)) ↔ (Y.ncard = 5 ∧ R.IsBase Y) := by
    have he' : Y.toFinset ∈ bases M p ↔ Y.toFinset ∈ bases R id := by rw [hb]
    simpa only [bases,mem_setOf_eq,← ncard_coe_finset,coe_toFinset,image_id] using he'
  refine ⟨fun hy ↦ (eq.mpr ⟨(base_size hy).trans (BinaryMatroids.main.2.2.2.1 R hR).2.1,hy⟩).2,
    fun hy ↦ (eq.mp ⟨?_,hy⟩).2⟩
  rw [← p.injective.injOn.ncard_image,base_size hy,← (same_rank hk hn hs hr).2,h5]

theorem of_bijection (hM : M.E = univ) (red : Reduced M) (hn : 2 ≤ M.E.ncard)
    (hs : Representatives M S) (hr : Regular M) (hR : IsR10 R) (p : Fin 10 ↪ Fin e)
    (he : range p = S) (h5 : rank M S = 5) (hb : bases M p = bases R id) :
    ∃ cls, ParallelR10 M cls ∧ ∀ i, cls (p i) = i := by
  have hk := red.1
  have eq := of_bases hk hn hs hr hR p he h5 hb
  obtain ⟨s,B,hB⟩ := regular_binary hr
  have ex (i : Fin e) : ∃ j, B.col (p j) = B.col i := by
    have hi : B.col i ∈ B.col '' S := by
      rw [all_columns hk hn hs hB]
      exact mem_image_of_mem _ (hM.symm ▸ mem_univ _)
    rw [← he] at hi
    obtain ⟨_,⟨j,rfl⟩,hj⟩ := hi
    exact ⟨j,hj⟩
  choose cls hcls using ex
  have hleft (i : Fin 10) : cls (p i) = i := by
    have sub : {p (cls (p i)), p i} ⊆ S := by rw [← he]; exact pair_subset (mem_range_self _) (mem_range_self _)
    have hsi := ((TableauTests.main.2.1.2 _ M hr red).2 S hs).1
    have hi := (Matroid.restrict_indep_iff.mp (hsi _ sub (by
      by_cases e : p (cls (p i)) = p i
      · simp [e]
      · rw [ncard_pair e]))).1
    exact p.injective (((hB _ hi.subset_ground).mp hi).injOn (mem_insert _ _) (by simp) (hcls (p i)))
  refine ⟨cls,⟨fun i ↦ ⟨p i,hleft i⟩,?_⟩,hleft⟩
  let A := tenMatrix.submatrix id cls
  obtain ⟨N,⟨hN,hA⟩,_⟩ := exists_column_matroid A univ
  suffices M = N by rwa [this]
  apply Matroid.ext_indep (hM.trans hN.symm)
  intro X hx
  let Y := cls '' X
  have sub : p '' Y ⊆ S := by rw [← he]; exact image_subset_range ..
  have hcols : B.col '' X = B.col '' (p '' Y) := by
    rw [image_image,show Y = cls '' X from rfl,image_image]
    simp only [Function.comp_def,hcls]
  have h₁ : rank M X = rank M (p '' Y) := by
    rw [rank_columns hB hx,rank_columns hB (sub.trans hs.1),hcols]
  have h₂ : rank M (p '' Y) = rank R Y := by
    rw [show rank M (p '' Y) = rank (M.restrict S) (p '' Y) from
        congrArg ENat.toNat (M.restrict_eRk_eq sub).symm,← eq]
    exact congrArg ENat.toNat (R.eRk_map p.injective.injOn (hR.1.symm ▸ subset_univ _))
  have h₃ : rank R Y = rank N X := by
    rw [rank_columns hR.2 (hR.1.symm ▸ subset_univ _),rank_columns hA (hN.symm ▸ subset_univ _)]
    dsimp only [Y]
    rw [image_image]
    rfl
  rw [indep_iff_rank,indep_iff_rank,h₁,h₂,h₃]

theorem ParallelR10.no_triangle {cls} (h : ParallelR10 M cls) {X : Set (Fin e)}
    (hc : M.IsCircuit X) (h3 : X.ncard = 3) : False := by
  obtain ⟨N,hN,_⟩ := exists_column_matroid tenMatrix univ
  have inj : InjOn cls X := by
    intro i hi j hj he
    by_contra hn
    have hs : ({i,j} : Set (Fin e)) ⊂ X := by
      refine ⟨pair_subset hi hj,fun hsub ↦ ?_⟩
      have le := ncard_le_ncard hsub
      rw [ncard_pair hn,h3] at le
      omega
    have hi' := hc.ssubset_indep hs
    have hcol : tenMatrix.col (cls i) = tenMatrix.col (cls j) := by rw [he]
    exact hn (((h.2 _ hi'.subset_ground).mp hi').injOn (mem_insert ..) (by simp) hcol)
  have cir : N.IsCircuit (cls '' X) := by
    apply Matroid.isCircuit_iff_forall_ssubset.mpr
    have sub : cls '' X ⊆ N.E := hN.1.symm ▸ subset_univ _
    constructor
    · apply (Matroid.not_indep_iff sub).mp
      intro hi
      exact hc.not_indep ((h.2 X hc.subset_ground).mpr (((hN.2 _ sub).mp hi).comp_of_image inj))
    · intro Y hY
      let Z := X ∩ cls ⁻¹' Y
      have hz : cls '' Z = Y := (image_inter_preimage _ _ _).trans (inter_eq_self_of_subset_right hY.1)
      have ss : Z ⊂ X := ⟨inter_subset_left,fun hle ↦
        hY.2 (hz ▸ image_mono hle : cls '' X ⊆ Y)⟩
      have hi := hc.ssubset_indep ss
      rw [← hz,hN.2 _ (hN.1.symm ▸ subset_univ _)]
      exact LinearIndepOn.image_of_comp cls tenMatrix.col ((h.2 _ hi.subset_ground).mp hi)
  exact (BinaryMatroids.main.2.2.2.1 N hN).2.2.2.1 _ cir (inj.ncard_image.trans h3)

end Parallel

section Packing

private theorem pack_disjoint (s t : Finset ℕ) (h : Disjoint s t)
    (hs : (∑ i ∈ s, 2^i) = (∑ i ∈ t, (2:ℕ)^i)) : s = ∅ := by
  have step (u v : Finset ℕ) (hu : u.Nonempty) (hd : Disjoint u v)
      (he : (∑ i ∈ u, 2^i) = (∑ i ∈ v, (2:ℕ)^i)) :
      ∃ j ∈ v, u.max' hu < j := by
    by_contra! hn
    let m := u.max' hu
    have hm : m ∈ u := u.max'_mem hu
    have sub : v ⊆ Finset.range m := by
      intro j hj
      exact Finset.mem_range.mpr ((hn j hj).lt_of_ne (fun e ↦
        Finset.disjoint_left.mp hd (e.symm ▸ u.max'_mem hu) hj))
    have le : 2^m ≤ ∑ i ∈ Finset.range m, (2:ℕ)^i := calc
      _ ≤ ∑ i ∈ u, (2:ℕ)^i := Finset.single_le_sum (fun i _ ↦ Nat.zero_le (2^i)) hm
      _ = _ := he
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg sub (by intros; exact Nat.zero_le _)
    rw [Nat.geomSum_eq (by decide : 2 ≤ 2),Nat.div_one] at le
    have := Nat.two_pow_pos m
    omega
  by_contra hn
  obtain ⟨j,hj,hj'⟩ := step s t (Finset.nonempty_iff_ne_empty.mpr hn) h hs
  obtain ⟨i,hi,hi'⟩ := step t s ⟨j,hj⟩ h.symm hs.symm
  exact (lt_irrefl j) ((((t.le_max' _ hj).trans_lt hi').trans_le (s.le_max' _ hi)).trans hj')

private theorem pack_uniq {α : Type} (f : α → ℕ) (hf : Function.Injective f) :
    Function.Injective (fun s : Finset α ↦ ∑ a ∈ s, (2:ℕ) ^ f a) := by
  intro s t he
  let u := s.image f
  let v := t.image f
  have h : ∑ i ∈ u, (2:ℕ)^i = ∑ i ∈ v, (2:ℕ)^i := by
    rw [Finset.sum_image hf.injOn,Finset.sum_image hf.injOn]; exact he
  have hu : u ∩ v ⊆ u := Finset.inter_subset_left
  have hv : u ∩ v ⊆ v := Finset.inter_subset_right
  have hd : (∑ i ∈ u \ (u ∩ v), (2:ℕ)^i) = ∑ i ∈ v \ (u ∩ v), (2:ℕ)^i := by
    apply Nat.add_right_cancel (m := ∑ i ∈ u ∩ v, (2:ℕ)^i)
    rw [Finset.sum_sdiff hu,Finset.sum_sdiff hv,h]
  have hh : Disjoint (u \ (u ∩ v)) (v \ (u ∩ v)) := by
    refine Finset.disjoint_left.mpr fun i hi hj ↦ ?_
    exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_inter.mpr
      ⟨(Finset.mem_sdiff.mp hi).1,(Finset.mem_sdiff.mp hj).1⟩)
  have le := Finset.sdiff_eq_empty_iff_subset.mp (pack_disjoint _ _ hh hd)
  have ge := Finset.sdiff_eq_empty_iff_subset.mp (pack_disjoint _ _ hh.symm hd.symm)
  exact Finset.image_injective hf ((le.trans hv).antisymm (ge.trans hu))

theorem basisWord_injective : Function.Injective basisWord := by
  let ix (s : Finset (Fin 10)) := ∑ i ∈ s, (2:ℕ)^i.val
  have inj : Function.Injective ix := pack_uniq Fin.val Fin.val_injective
  have eq (L : Set (Finset (Fin 10))) :
      basisWord L = ((∑ D ∈ L.toFinset, (2:ℕ)^ix D) : ℕ) := by
    have h : L.toFinset = Finset.univ.filter (· ∈ L) := by ext; simp
    unfold basisWord
    rw [h,Finset.sum_filter]
    simp only [Nat.cast_sum,Nat.cast_ite,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_zero,ix]
  intro L K h
  rw [eq L,eq K] at h
  have same := pack_uniq ix inj (Nat.cast_injective (R := ℚ) h)
  simpa using congrArg (fun s : Finset (Finset (Fin 10)) ↦ (s : Set (Finset (Fin 10)))) same

end Packing

/-! ## Eliminating a new link

The integer predicate for an order-three factorization only matches
boundaries. Subtract one multiple of the positive circuit from the right
factor. In the binary case the labelled cycle witness determines both
old vectors and equates the two fresh vectors. -/

section FactorTraces

open SignedSums Matrix
open scoped symmDiff
open private embedded_cycles commonLabels shared_labels labelledSupport shoreVector
  fresh_mem_support support_traces support_symmDiff binary_eq_of_ne_zero_iff
  binaryMatrix from GroupOptimization.TU.SignedFactorization

variable {r m s : ℕ} {A : Mat ℤ r m} {X : Finset (Fin m)}

def ExactGlue {K : Type} [CommRing K] {a b : ℕ} (P : Mat K r m)
    (L : Matrix (Fin a) (↥X ⊕ Fin s) K) (R : Matrix (Fin b) (↥(Xᶜ) ⊕ Fin s) K) : Prop :=
  ∀ z : Fin m → K, P *ᵥ z = 0 ↔ ∃ t : Fin s → K,
    L *ᵥ Sum.elim (fun i ↦ z i.val) t = 0 ∧ R *ᵥ Sum.elim (fun i ↦ z i.val) (-t) = 0

theorem singleton_glue {L : Factor X 1} {R : Factor Xᶜ 1}
    (hg : KernelGluing A L R (fun a b ↦ a 0 + b 0 = 0)) :
    ExactGlue A L.matrix R.matrix := by
  intro z
  rw [hg z]
  constructor
  · rintro ⟨a,b,ha,hb,hc⟩
    have he : b = -a := funext fun i ↦ by fin_cases i; simp at *; omega
    exact ⟨a,ha,he ▸ hb⟩
  · rintro ⟨a,ha,hb⟩
    exact ⟨a,-a,ha,hb,by simp⟩

theorem triangle_glue {L : Factor X 3} {R : Factor Xᶜ 3}
    (ht : PositiveTriangle R)
    (hg : KernelGluing A L R (fun a b ↦ tracePartial a + tracePartial b = 0)) :
    ExactGlue A L.matrix R.matrix := by
  intro z
  rw [hg z]
  constructor
  · rintro ⟨a,b,ha,hb,hc⟩
    rw [triangle_compatible,← Matrix.mulVec_add,triangle_kernel] at hc
    refine ⟨a,ha,?_⟩
    let d := Sum.elim (fun _ : ↥(Xᶜ) ↦ (0 : ℤ)) (fun _ : Fin 3 ↦ (1 : ℤ))
    have hd : R.matrix *ᵥ d = 0 := ht.2.1
    have he : Sum.elim (fun i : ↥(Xᶜ) ↦ z i.val) (-a) =
        Sum.elim (fun i : ↥(Xᶜ) ↦ z i.val) b - (a+b) 0 • d := by
      ext (i|j)
      · simp [d]
      · have h := hc j
        simp [d] at *
        omega
    rw [he,Matrix.mulVec_sub,Matrix.mulVec_smul,hd,hb,smul_zero,sub_zero]
  · rintro ⟨a,ha,hb⟩
    exact ⟨a,-a,ha,hb,by dsimp only; rw [triangle_compatible,← Matrix.mulVec_add,add_neg_cancel,mulVec_zero]⟩

private theorem binary_support {z w : Fin m → ZMod 2}
    (h : (Sum.inl : Fin m → Fin m ⊕ Fin s) '' Function.support z =
      Sum.inl '' Function.support w) : z = w := by
  have he := Set.image_injective.mpr Sum.inl_injective h
  exact funext fun i ↦ binary_eq_of_ne_zero_iff (Set.ext_iff.mp he i)

theorem binary_glue {k : ℕ} {M : Matroid (Fin m)} {L : Factor X s} {R : Factor Xᶜ s}
    (tu : TotallyUnimodular A) (hM : RepresentsAll A M)
    (hL : TotallyUnimodular L.matrix) (hR : TotallyUnimodular R.matrix)
    (hs : LabelledSum k M L R) :
    ExactGlue (binaryMatrix A) (binaryMatrix L.matrix) (binaryMatrix R.matrix) := by
  obtain ⟨ML,MR,hl,hr,hk⟩ := hs
  have ha₂ := (BinaryMatroids.tuReduction _ A tu M).mp hM.2
  have hl₂ := (BinaryMatroids.tuReduction _ L.matrix hL ML).mp hl.2
  have hr₂ := (BinaryMatroids.tuReduction _ R.matrix hR MR).mp hr.2
  let fl := factorLabels (s := s) X
  let fr := factorLabels (s := s) Xᶜ
  let fm : Fin m ↪ Fin m ⊕ Fin s := Function.Embedding.inl
  have shared : (ML.mapEmbedding fl).E ∩ (MR.mapEmbedding fr).E = commonLabels m s := by
    rw [Matroid.mapEmbedding_ground_eq,Matroid.mapEmbedding_ground_eq,hl.1,hr.1,
      image_univ,image_univ]
    exact shared_labels X
  intro z
  have eq := hk.2.2.2.2.2 (fm '' Function.support z)
  rw [embedded_cycles _ hM.1 ha₂ fm, shared] at eq
  have neg (t : Fin s → ZMod 2) : -t = t := funext fun i ↦
    (by decide : ∀ j : ZMod 2, -j = j) (t i)
  constructor
  · intro hz
    obtain ⟨CL,CR,hCL,hCR,ht,he⟩ := eq.mp ⟨z,hz,rfl⟩
    obtain ⟨a,ha,rfl⟩ := (embedded_cycles _ hl.1 hl₂ fl _).mp hCL
    obtain ⟨b,hb,rfl⟩ := (embedded_cycles _ hr.1 hr₂ fr _).mp hCR
    change labelledSupport X a ∩ commonLabels m s = labelledSupport Xᶜ b ∩ commonLabels m s at ht
    let t (j : Fin s) := a (.inr j)
    have htr (j : Fin s) : a (.inr j) = b (.inr j) := by
      apply binary_eq_of_ne_zero_iff
      have hmem := Set.ext_iff.mp ht (.inr j)
      simpa [fresh_mem_support,commonLabels] using hmem
    let w (i : Fin m) := if h : i ∈ X then a (.inl ⟨i,h⟩) else b (.inl ⟨i,Finset.mem_compl.mpr h⟩)
    have hwa : shoreVector X w t = a := by
      ext (i|j)
      · simp [shoreVector,w,i.property]
      · rfl
    have hwb : shoreVector Xᶜ w t = b := by
      ext (i|j)
      · simp [shoreVector,w,Finset.mem_compl.mp i.property]
      · exact htr j
    have ze : z = w := binary_support (s := s) (he.trans (by
      rw [← hwa,← hwb]; exact support_symmDiff X w t))
    refine ⟨t,?_⟩
    rw [ze,neg]
    rw [← hwa] at ha
    rw [← hwb] at hb
    exact ⟨ha,hb⟩
  · rintro ⟨t,ht,hu⟩
    rw [neg] at hu
    obtain ⟨w,hw,he⟩ := eq.mpr
      ⟨labelledSupport X (shoreVector X z t),labelledSupport Xᶜ (shoreVector Xᶜ z t),
        (embedded_cycles _ hl.1 hl₂ fl _).mpr ⟨_,ht,rfl⟩,
        (embedded_cycles _ hr.1 hr₂ fr _).mpr ⟨_,hu,rfl⟩,
        support_traces X z t,(support_symmDiff X z t).symm⟩
    exact (binary_support (s := s) he).symm ▸ hw

end FactorTraces

section Direct

open SignedSums Submodule Matrix

variable {r m : ℕ} {X : Finset (Fin m)} {K : Type} {M : Matroid (Fin m)}

def onlyOld (X : Finset (Fin m)) : (↥X ⊕ Fin 0) → Fin m := Sum.elim Subtype.val Fin.elim0

def direct (A : Mat ℤ r m) (X : Finset (Fin m)) : Factor X 0 :=
  ⟨r,A.submatrix id (onlyOld X)⟩

def project [CommRing K] (A : Mat K r m) (X : Finset (Fin m)) (z : Fin m → K) :=
  A.submatrix id (Subtype.val : ↥X → Fin m) *ᵥ fun i ↦ z i.val

private theorem direct_action [CommRing K] (A : Mat K r m) (z : Fin m → K)
    (t : Fin 0 → K) (X : Finset (Fin m)) :
    (A.submatrix id (onlyOld X)) *ᵥ Sum.elim (fun j ↦ z j.val) t = project A X z := by
  ext i
  simp [onlyOld,project,mulVec,dotProduct,Fintype.sum_sum_type]

private theorem direct_iff [CommRing K] (A : Mat K r m) (X : Finset (Fin m)) :
    ExactGlue A (A.submatrix id (onlyOld X)) (A.submatrix id (onlyOld Xᶜ)) ↔
      ∀ z, A *ᵥ z = 0 ↔ project A X z = 0 ∧ project A Xᶜ z = 0 := by
  simp only [ExactGlue,direct_action,exists_const]

private theorem project_span [Field K] (A : Mat K r m) (X : Finset (Fin m)) (z : Fin m → K) :
    project A X z ∈ span K (A.col '' (X : Set (Fin m))) := by
  let B := A.submatrix id (Subtype.val : ↥X → Fin m)
  have he : range B.col = A.col '' (X : Set (Fin m)) := by
    exact Set.ext fun _ ↦ ⟨fun ⟨i,hi⟩ ↦ ⟨i.val,i.property,hi⟩,
      fun ⟨j,hj,he⟩ ↦ ⟨⟨j,hj⟩,he⟩⟩
  rw [← he,← Matrix.range_mulVecLin]
  exact ⟨fun i ↦ z i.val,rfl⟩

private theorem direct_field [Field K] {A : Mat K r m} (hM : M.E = univ)
    (h : BinaryMatroids.Represents A M) (hc : connectivity M X = 0) (z : Fin m → K) :
    A *ᵥ z = 0 ↔ project A X z = 0 ∧ project A Xᶜ z = 0 := by
  have cut := finrank_intersection h (X := X) (hM.symm ▸ subset_univ _)
  rw [hc,hM,← compl_eq_univ_sdiff,← Finset.coe_compl] at cut
  have he : A *ᵥ z = project A X z + project A Xᶜ z := by
    ext i
    change (∑ j, A i j * z j) = _
    rw [← Equiv.sum_comp (partitionEquiv X) (fun j ↦ A i j * z j),Fintype.sum_sum_type]
    rfl
  rw [he]
  constructor
  · intro hz
    have hneg := eq_neg_of_add_eq_zero_left hz
    have mem : project A X z ∈
        (span K (A.col '' (X : Set (Fin m))) ⊓ span K (A.col '' (Xᶜ : Finset (Fin m))) :
          Submodule K (Fin r → K)) :=
      ⟨project_span A X z,by rw [hneg]; exact Submodule.neg_mem _ (project_span A Xᶜ z)⟩
    rw [Submodule.finrank_eq_zero.mp cut,mem_bot] at mem
    rw [mem,zero_add] at hz
    exact ⟨mem,hz⟩
  · rintro ⟨h₁,h₂⟩
    rw [h₁,h₂,add_zero]

theorem direct_binary {A : Mat ℤ r m} (tu : TotallyUnimodular A) (hm : RepresentsAll A M)
    (hc : connectivity M X = 0) :
    ExactGlue (A.map (Int.castRingHom (ZMod 2)))
      ((direct A X).matrix.map (Int.castRingHom (ZMod 2)))
      ((direct A Xᶜ).matrix.map (Int.castRingHom (ZMod 2))) :=
  (direct_iff _ _).mpr (direct_field hm.1 ((BinaryMatroids.tuReduction _ A tu M).mp hm.2) hc)

private theorem cast_zero {I J : Type} [Fintype J] (A : Matrix I J ℤ) (z : J → ℤ) :
    A.map (Int.castRingHom ℚ) *ᵥ (Int.castRingHom ℚ ∘ z) = 0 ↔ A *ᵥ z = 0 := by
  simp only [funext_iff,← RingHom.map_mulVec,Pi.zero_apply]
  simp

theorem direct_integer {A : Mat ℤ r m} (hm : RepresentsAll A M) (hc : connectivity M X = 0) :
    ExactGlue A (direct A X).matrix (direct A Xᶜ).matrix := by
  apply (direct_iff A X).mpr
  intro z
  have h := direct_field (A := A.map (Int.castRingHom ℚ)) hm.1 hm.2 hc (Int.castRingHom ℚ ∘ z)
  change _ ↔ ((A.submatrix id (Subtype.val : ↥X → Fin m)).map (Int.castRingHom ℚ)
      *ᵥ (Int.castRingHom ℚ ∘ fun i ↦ z i.val) = 0 ∧
    (A.submatrix id (Subtype.val : ↥(Xᶜ) → Fin m)).map (Int.castRingHom ℚ)
      *ᵥ (Int.castRingHom ℚ ∘ fun i ↦ z i.val) = 0) at h
  rw [cast_zero,cast_zero,cast_zero] at h
  exact h

end Direct

/-! ## Standard tables and labels -/

section Standard

open SignedSums StarRefinement BinaryMatroids
open Matrix hiding rank
open private kernel_mul_unit represents_mul from GroupOptimization.TU.SignedFactorization

variable {a b r n : ℕ} {K : Type} [CommRing K]

theorem table_mul (B : Mat K a b) (z : Fin (a+b) → K) :
    tableau B *ᵥ z = (z ∘ Fin.castAdd b) + B *ᵥ (z ∘ Fin.natAdd a) := by
  ext i
  simp [mulVec,dotProduct,Fin.sum_univ_add,tableau,Matrix.one_apply]

theorem map_table (B : Mat ℤ a b) :
    (tableau B).map (Int.castRingHom K) = tableau (B.map (Int.castRingHom K)) := by
  ext i j
  induction j using Fin.addCases with
  | left j => simp [tableau,Matrix.one_apply]
  | right j => simp [tableau]

private theorem table_rows (B : Mat ℤ a b) (tu : TotallyUnimodular (tableau B)) :
    FullRowRankTU (tableau B) := by
  refine ⟨tu,?_⟩
  change ((tableau B).map (Int.castRingHom ℚ)).rank = a
  rw [map_table]
  refine (Matrix.mulVec_surjective_iff_rank_eq_card.mp ?_).trans (Fintype.card_fin _)
  intro x
  refine ⟨Fin.addCases x (fun _ ↦ 0),?_⟩
  rw [table_mul]
  simp [Function.comp_def]
  exact mulVec_zero _

theorem table_lift (B : Mat ℤ a b) (z : Fin (a+b) → ZMod 2) :
    (∃ y, tableau B *ᵥ y = 0 ∧ ∀ i, (y i : ZMod 2) = z i) ↔
      (tableau B).map (Int.castRingHom (ZMod 2)) *ᵥ z = 0 := by
  let f := Int.castRingHom (ZMod 2)
  constructor
  · rintro ⟨y,hy,hz⟩
    have e : z = f ∘ y := funext fun i ↦ (hz i).symm
    rw [e]
    exact funext fun i ↦ ((f.map_mulVec (tableau B) y i).symm.trans (by rw [hy]; simp))
  · rw [map_table,table_mul]
    intro h
    let x (j : Fin b) := ((z (Fin.natAdd a j)).val : ℤ)
    have hx : f ∘ x = z ∘ Fin.natAdd a := by
      ext j
      change (((z (Fin.natAdd a j)).val : ℤ) : ZMod 2) = _
      simp
    let y : Fin (a+b) → ℤ := Fin.addCases (-(B *ᵥ x)) x
    refine ⟨y,?_,?_⟩
    · rw [table_mul]
      simp [y,Function.comp_def]
      exact neg_add_cancel _
    · intro i
      induction i using Fin.addCases with
      | left i =>
        have e := eq_neg_of_add_eq_zero_left h
        change f (y (Fin.castAdd b i)) = (z ∘ Fin.castAdd b) i
        rw [e]
        dsimp only [y]
        rw [Fin.addCases_left,Pi.neg_apply,map_neg,RingHom.map_mulVec,hx]
        rfl
      | right i =>
        dsimp only [y]
        rw [Fin.addCases_right]
        exact congrFun hx i

def localVector (c : Node) (x : ℕ → K) : Fin c.size → K :=
  fun i ↦ signed (c.neg i) (x (c.label i))

def TableRule (K : Type) [CommRing K] : Prop :=
  ∀ (c : Node) (x : ℕ → K), c.bag.allows x ↔
    (tableau c.B).map (Int.castRingHom K) *ᵥ localVector c x = 0

theorem int_rule : TableRule ℤ := by
  intro c x
  change (∃ z, tableau c.B *ᵥ z = 0 ∧ ∀ i, (z i : ℤ) = localVector c x i) ↔ _
  have he : (tableau c.B).map (Int.castRingHom ℤ) = tableau c.B := by ext; simp
  simp only [he,Int.cast_id,← funext_iff,exists_eq_right]

theorem bit_rule : TableRule (ZMod 2) := fun c x ↦ table_lift c.B (localVector c x)

theorem node_rep {c : Node} {M : Matroid (Fin c.size)}
    (tu : TotallyUnimodular (tableau c.B)) (hM : RepresentsAll (tableau c.B) M) :
    c.bag.represents M := ⟨hM.1,c.r,tableau c.B,tu,hM.2,fun _ ↦ Iff.rfl⟩

structure TableOrder {J : Type} (A : Matrix (Fin r) J ℤ) where
  rows : ℕ
  rest : ℕ
  block : Mat ℤ rows rest
  order : Fin (rows + rest) ≃ J
  transform : Matrix (Fin r) (Fin r) ℤ
  invertible : IsUnit transform
  pick : Fin rows → Fin r
  chosen : (transform * A).submatrix pick order = tableau block
  dropped : ∀ i, i ∉ range pick → ∀ j, (transform * A) i j = 0

variable {J : Type} {A : Matrix (Fin r) J ℤ}

theorem TableOrder.tu (u : TableOrder A) (h : TotallyUnimodular (u.transform * A)) :
    TotallyUnimodular (tableau u.block) := by
  rw [← u.chosen]
  exact h.submatrix _ _

theorem TableOrder.kernel [Fintype J] (u : TableOrder A) (z : J → K) :
    (tableau u.block).map (Int.castRingHom K) *ᵥ (z ∘ u.order) = 0 ↔
    A.map (Int.castRingHom K) *ᵥ z = 0 := by
  let f := Int.castRingHom K
  have hi : IsUnit (u.transform.map f) := u.invertible.map f.mapMatrix
  rw [kernel_mul_unit hi,← Matrix.map_mul,← u.chosen]
  change ((u.transform * A).map f).submatrix u.pick u.order *ᵥ (z ∘ u.order) = 0 ↔ _
  rw [submatrix_mulVec_equiv,Function.comp_assoc,Equiv.self_comp_symm,Function.comp_id]
  refine ⟨fun h ↦ ?_,fun h ↦ by rw [h]; rfl⟩
  ext i
  by_cases hp : i ∈ range u.pick
  · obtain ⟨j,rfl⟩ := hp
    exact congrFun h j
  · simp [mulVec,dotProduct,u.dropped i hp,f]

theorem TableOrder.rep (u : TableOrder A) {M : Matroid J} (h : RepresentsAll A M) :
    RepresentsAll (tableau u.block) (M.mapEquiv u.order.symm) := by
  have ht := represents_mul u.transform u.invertible h.2
  refine ⟨show u.order.symm '' M.E = univ by rw [h.1,image_univ,Equiv.range_eq_univ],?_⟩
  intro X _
  rw [Matroid.mapEquiv_indep_iff,ht _ (h.1.symm ▸ subset_univ _),← u.chosen]
  let B := (u.transform * A).map (Int.castRingHom ℚ)
  let v := fun j : X ↦ u.order j.val
  let C := B.submatrix id v
  have eq : LinearIndepOn ℚ B.col (u.order '' X) ↔ LinearIndependent ℚ C.col :=
    ⟨fun hi ↦ hi.comp_of_image u.order.injective.injOn,
      fun hi ↦ LinearIndepOn.image_of_comp u.order B.col hi⟩
  change LinearIndepOn ℚ B.col (u.order '' X) ↔ LinearIndependent ℚ (B.submatrix u.pick v).col
  rw [eq,← Matrix.mulVec_injective_iff,← Matrix.mulVec_injective_iff]
  constructor
  · intro hi x y hxy
    apply hi
    ext i
    by_cases hp : i ∈ range u.pick
    · obtain ⟨j,rfl⟩ := hp
      exact congrFun hxy j
    · have hz (j : X) : C i j = 0 := by
        change (Int.castRingHom ℚ) ((u.transform * A) i (v j)) = 0
        rw [u.dropped i hp,map_zero]
      simp [mulVec,dotProduct,hz]
  · intro hi x y hxy
    exact hi (funext fun i ↦ congrFun hxy (u.pick i))

def TableOrder.node (u : TableOrder A) (id : ℕ) (lab : J → ℕ) (sg : J → Bool) : Node :=
  ⟨id,u.rows,u.rest,u.block,lab ∘ u.order,sg ∘ u.order⟩

theorem TableOrder.allows [Fintype J] (u : TableOrder A) (id : ℕ) (lab : J → ℕ) (sg : J → Bool)
    (hk : TableRule K) (x : ℕ → K) :
    (u.node id lab sg).bag.allows x ↔
      A.map (Int.castRingHom K) *ᵥ (fun j ↦ signed (sg j) (x (lab j))) = 0 :=
  (hk _ x).trans (u.kernel (fun j ↦ signed (sg j) (x (lab j))))

end Standard

section Normalize

open SignedSums SignedSums.Algorithm
open Matrix hiding rank
open private Good Good.mk Good.transform Good.tu Good.labels Good.free_zero Good.lower_zero
  State R M key init GroupOptimization.SignedSums.Algorithm.cell grid table val pack val_pack ternary_of_tu grid_at packet_cell
  good_pass packet_cols normalized bothCols shoreCols from GroupOptimization.TU.SignedFactorization

variable {r n : ℕ} {A : Mat ℤ r n} {X : Finset (Fin n)}

private theorem normalized_good (A : Mat ℤ r n) (X : Finset (Fin n)) (tu : TotallyUnimodular A) :
    Good A X (normalized (IO.packet A X)) (bothCols (IO.packet A X)) := by
  have ht : table (init (IO.packet A X)) = A := by
    ext i j
    change val (GroupOptimization.SignedSums.Algorithm.cell (grid r n _) i j) = A i j
    rw [grid_at,packet_cell]
    exact val_pack (ternary_of_tu tu i j)
  have h0 : Good A X (init (IO.packet A X)) [] := by
    refine Good.mk ⟨1,isUnit_one,ht.trans (Matrix.one_mul A).symm⟩ (by rw [ht]; exact tu) ?_ ?_ ?_
    · intro i
      left
      simp [key,init,List.getD_eq_getElem?_getD,i.isLt,R,IO.packet]
    · simp
    · simp
  let x := IO.packet A X
  have h₁ := good_pass true (shoreCols x true) h0 (by simp)
    (fun a ha ↦ (packet_cols A X true a).mp ha)
  rw [List.nil_append] at h₁
  have h₂ := good_pass false (shoreCols x false) h₁ (by simp)
    (fun a ha ↦ (packet_cols A X false a).mp ha)
  simpa [normalized,bothCols,List.foldl_append,x] using h₂

private theorem both_all (A : Mat ℤ r n) (X : Finset (Fin n)) (j : Fin n) :
    j.val ∈ bothCols (IO.packet A X) := by
  by_cases hj : j ∈ X
  · exact List.mem_append_left _ ((packet_cols A X true _).mpr ⟨j,rfl,by simp [hj]⟩)
  · exact List.mem_append_right _ ((packet_cols A X false _).mpr ⟨j,rfl,by simp [hj]⟩)

open private represents_mul rank_with_units rank_on_shore from GroupOptimization.TU.SignedFactorization

def active (A : Mat ℤ r n) (X : Finset (Fin n)) : Finset (Fin r) :=
  Finset.univ.filter (fun i ↦ ∃ j ∈ X, key (normalized (IO.packet A X)) i = j.val+1)

def liveRow (A : Mat ℤ r n) (X : Finset (Fin n)) :=
  (active A X).orderEmbOfFin rfl

def swept (A : Mat ℤ r n) (X : Finset (Fin n)) : Mat ℤ r n :=
  table (normalized (IO.packet A X))

private theorem pivot_index (A : Mat ℤ r n) (X : Finset (Fin n)) (i : Fin (active A X).card) :
    ∃ j ∈ X, key (normalized (IO.packet A X)) (liveRow A X i) = j.val+1 :=
  (Finset.mem_filter.mp ((active A X).orderEmbOfFin_mem rfl i)).2

def pivotAt (A : Mat ℤ r n) (X : Finset (Fin n)) (i : Fin (active A X).card) : Fin n :=
  ⟨key (normalized (IO.packet A X)) (liveRow A X i)-1,by
    obtain ⟨j,_,h⟩ := pivot_index A X i
    rw [h,Nat.add_sub_cancel]
    exact j.isLt⟩

theorem pivot_mem (A : Mat ℤ r n) (X : Finset (Fin n)) (i : Fin (active A X).card) :
    pivotAt A X i ∈ X := by
  obtain ⟨j,hj,h⟩ := pivot_index A X i
  have he : pivotAt A X i = j := Fin.ext (by simp [pivotAt,h])
  exact he.symm ▸ hj

theorem pivot_col (tu : TotallyUnimodular A) (X : Finset (Fin n))
    (i : Fin (active A X).card) (a : Fin r) :
    swept A X a (pivotAt A X i) = if a = liveRow A X i then 1 else 0 := by
  obtain ⟨j,_,h⟩ := pivot_index A X i
  rcases Good.labels (normalized_good A X tu) (liveRow A X i) with he | ⟨l,_,hl,hcol⟩
  · omega
  have he : pivotAt A X i = l := Fin.ext (by simp [pivotAt,hl])
  rw [he]
  exact hcol a

theorem pivot_inj (tu : TotallyUnimodular A) (X : Finset (Fin n)) :
    Function.Injective (pivotAt A X) := by
  intro i j he
  by_contra h
  have hc := pivot_col tu X i (liveRow A X i)
  rw [he,pivot_col tu,if_neg ((liveRow A X).injective.ne h),if_pos rfl] at hc
  contradiction

theorem swept_zero (tu : TotallyUnimodular A) {i : Fin r} (hi : i ∉ range (liveRow A X))
    {j : Fin n} (hj : j ∈ X) : swept A X i j = 0 := by
  apply Good.lower_zero (normalized_good A X tu) i _ j (both_all A X j) hj
  intro k he hk
  apply hi
  rw [liveRow,Finset.range_orderEmbOfFin]
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,k,hk,he⟩

/-- The rank oracle counts the used rows of the first SignedSums pivot pass.
Rows unassigned at the end of both passes are permitted. -/
theorem active_rank (tu : TotallyUnimodular A) {N : Matroid (Fin n)} (hN : RepresentsAll A N)
    (X : Finset (Fin n)) : (active A X).card = rank N X := by
  let Q := (swept A X).map (Int.castRingHom ℚ)
  have rep : BinaryMatroids.Represents Q N := by
    obtain ⟨P,hp,he⟩ := Good.transform (normalized_good A X tu)
    unfold Q swept
    rw [he]
    exact represents_mul P hp hN.2
  let H := Q.submatrix id (Subtype.val : ↥X → Fin n)
  let D := H.submatrix (liveRow A X) id
  have hu : D.submatrix id (fun i ↦ (⟨pivotAt A X i,pivot_mem A X i⟩ : ↥X)) = 1 := by
    ext i j
    change (Int.castRingHom ℚ) (swept A X (liveRow A X i) (pivotAt A X j)) = _
    rw [pivot_col tu]
    simp [Matrix.one_apply,(liveRow A X).injective.eq_iff]
  have hk : LinearMap.ker H.mulVecLin = LinearMap.ker D.mulVecLin := by
    ext z
    change H *ᵥ z = 0 ↔ D *ᵥ z = 0
    refine ⟨fun he ↦ funext fun i ↦ congrFun he (liveRow A X i),fun he ↦ ?_⟩
    ext i
    by_cases hp : i ∈ range (liveRow A X)
    · obtain ⟨j,rfl⟩ := hp
      exact congrFun he j
    · have hz (j : ↥X) : H i j = 0 := by
        change (Int.castRingHom ℚ) (swept A X i j.val) = 0
        rw [swept_zero tu hp j.property,map_zero]
      simp [mulVec,dotProduct,hz]
  have hr : H.rank = D.rank := by
    have hl := H.mulVecLin.finrank_range_add_finrank_ker
    rw [hk] at hl
    exact Nat.add_right_cancel (hl.trans D.mulVecLin.finrank_range_add_finrank_ker.symm)
  rw [← rank_with_units _ _ hu,← hr]
  exact rank_on_shore Q rep (Equiv.refl _) X (hN.1.symm ▸ subset_univ _)

def remaining (A : Mat ℤ r n) : Finset (Fin n) :=
  (Finset.univ.image (pivotAt A Finset.univ))ᶜ

def otherCol (A : Mat ℤ r n) := (remaining A).orderEmbOfFin rfl

def ordered (A : Mat ℤ r n) :
    Fin ((active A Finset.univ).card + (remaining A).card) → Fin n :=
  Fin.addCases (pivotAt A Finset.univ) (otherCol A)

theorem ordered_bijective (tu : TotallyUnimodular A) : Function.Bijective (ordered A) := by
  have sep (i j) : pivotAt A Finset.univ i ≠ otherCol A j := by
    exact fun h ↦ Finset.mem_compl.mp ((remaining A).orderEmbOfFin_mem rfl j)
      (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,h⟩)
  constructor
  · intro i j
    induction i using Fin.addCases <;> induction j using Fin.addCases
    · simp [ordered,(pivot_inj tu _).eq_iff]
    · simp [ordered,sep]
    · simp [ordered,fun j i ↦ (sep i j).symm]
    · simp [ordered,(otherCol A).injective.eq_iff]
  · intro j
    by_cases hj : j ∈ remaining A
    · have he : j ∈ range (otherCol A) := by rw [otherCol,Finset.range_orderEmbOfFin]; exact hj
      obtain ⟨i,rfl⟩ := he
      exact ⟨Fin.natAdd _ i,by simp [ordered]⟩
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp (Finset.notMem_compl.mp hj)
      exact ⟨Fin.castAdd _ i,by simp [ordered]⟩

/-- Data read by the procedure consist of the live pivot rows, their
assigned columns and the complementary columns in increasing order.
The row transformation is proof data only. -/
noncomputable def normalize (A : Mat ℤ r n) (tu : TotallyUnimodular A) : TableOrder A where
  rows := (active A Finset.univ).card
  rest := (remaining A).card
  block := (swept A Finset.univ).submatrix (liveRow A Finset.univ) (otherCol A)
  order := Equiv.ofBijective (ordered A) (ordered_bijective tu)
  transform := (Good.transform (normalized_good A Finset.univ tu)).choose
  invertible := (Good.transform (normalized_good A Finset.univ tu)).choose_spec.1
  pick := liveRow A Finset.univ
  chosen := by
    ext i j
    have h : swept A Finset.univ =
        (Good.transform (normalized_good A Finset.univ tu)).choose * A :=
      (Good.transform (normalized_good A Finset.univ tu)).choose_spec.2
    rw [← h]
    induction j using Fin.addCases with
    | left j =>
      simp only [Matrix.submatrix_apply,Equiv.ofBijective_apply,ordered,Fin.addCases_left,
        BinaryMatroids.tableau,pivot_col tu,(liveRow A _).injective.eq_iff,Matrix.one_apply]
    | right j => simp [BinaryMatroids.tableau,ordered]
  dropped := by
    intro i hi j
    rw [← (Good.transform (normalized_good A Finset.univ tu)).choose_spec.2]
    exact swept_zero tu hi (Finset.mem_univ j)

theorem normalize_tu (tu : TotallyUnimodular A) :
    TotallyUnimodular (BinaryMatroids.tableau (normalize A tu).block) := by
  apply TableOrder.tu
  change TotallyUnimodular ((Good.transform (normalized_good A Finset.univ tu)).choose * A)
  rw [← (Good.transform (normalized_good A Finset.univ tu)).choose_spec.2]
  exact Good.tu (normalized_good A Finset.univ tu)

end Normalize

section Root

open SignedSums StarRefinement BinaryMatroids
open private action_eq_support_sum toFinset_sum_eq from GroupOptimization.TU.SignedFactorization

variable {k n : ℕ} {A : Mat ℤ k n} {M : Matroid (Fin n)}

def root (u : TableOrder A) := u.node 0 Fin.val (fun _ ↦ false)

def start (u : TableOrder A) : Stage := ⟨[root u],[],[]⟩

theorem root_size (u : TableOrder A) : (root u).size = n :=
  by simpa [root,TableOrder.node,Node.size] using Fintype.card_congr u.order

private theorem root_labels (u : TableOrder A) : (start u).tree.labelling n := by
  change (SumTree.mk [(root u).bag] []).labelling n
  refine ⟨?_,?_,by simp,by simp,?_⟩
  · intro b hb
    obtain rfl := List.mem_singleton.mp hb
    exact ⟨Fin.val_injective.comp u.order.injective,fun _ _ ↦ rfl⟩
  · intro i
    refine ⟨(root u).bag,⟨by simp, u.order.symm i,?_⟩,fun b hb ↦ List.mem_singleton.mp hb.1⟩
    exact congrArg Fin.val (u.order.apply_symm_apply i)
  · intro b hb a ha
    obtain rfl := List.mem_singleton.mp hb
    refine ⟨fun ⟨i,hi⟩ ↦ ?_,by simp⟩
    rw [← hi] at ha
    exact ((u.order i).isLt.not_ge ha).elim

theorem root_proper (u : TableOrder A) (tu : TotallyUnimodular (tableau u.block))
    (hm : RepresentsAll A M) : (start u).tree.proper n := by
  refine ⟨?_,root_labels u,?_,by simp [start,Stage.tree]⟩
  · change (SumTree.mk [(root u).bag] []).topology
    simp only [SumTree.topology,List.map_singleton,List.map_nil,List.cons_ne_nil,not_false_eq_true,
      List.nodup_singleton,List.nodup_nil,List.not_mem_nil,false_implies,implies_true,
      List.mem_singleton,true_and]
    refine ⟨by simp,?_⟩
    rintro a rfl b rfl
    exact Relation.EqvGen.refl _
  · intro c hc
    obtain rfl : c = (root u).bag := List.mem_singleton.mp hc
    exact ⟨_,node_rep (c := root u) tu (u.rep hm),by simp [start,Stage.tree]⟩

theorem root_glued {K : Type} [CommRing K] (u : TableOrder A) (hk : TableRule K)
    (z : Fin n → K) :
    (start u).tree.glued z ↔ A.map (Int.castRingHom K) *ᵥ z = 0 := by
  have eq (x : ℕ → K) (h : ∀ i : Fin n, x i.val = z i) :
      (root u).bag.allows x ↔ A.map (Int.castRingHom K) *ᵥ z = 0 := by
    rw [root,TableOrder.allows _ _ _ _ hk]
    simp only [signed,Bool.false_eq_true,if_false,h]
  constructor
  · rintro ⟨x,hx,h⟩
    exact (eq x hx).mp (h _ (List.mem_singleton_self _))
  · intro h
    let x := Function.extend Fin.val z 0
    have hx (i : Fin n) : x i.val = z i := Fin.val_injective.extend_apply _ _ _
    refine ⟨x,hx,fun c hc ↦ ?_⟩
    obtain rfl : c = (root u).bag := List.mem_singleton.mp hc
    exact (eq x hx).mpr h

theorem cycles_action {I : Type} [Fintype I] {P : Matrix (Fin k) I ℤ} {N : Matroid I}
    (tu : TotallyUnimodular P) (hm : RepresentsAll P N) (C : Set I) :
    P.map (Int.castRingHom (ZMod 2)) *ᵥ (fun i ↦ if i ∈ C then (1 : ZMod 2) else 0) = 0 ↔
      IsCycle N C := by
  have h := (BinaryMatroids.tuReduction _ P tu N).mp hm.2
  have he : Function.support (fun i ↦ if i ∈ C then (1 : ZMod 2) else 0) = C := by
    ext i; by_cases hi : i ∈ C <;> simp [hi,Function.mem_support]
  rw [BinaryMatroids.binaryCycles _ _ _ h C,and_iff_right (hm.1.symm ▸ subset_univ _),
    action_eq_support_sum,he,toFinset_sum_eq]
  rfl

theorem initial_stage (tu : TotallyUnimodular A) (hm : RepresentsAll A M) :
    (start (normalize A tu)).tree.decomposes A M := by
  let u := normalize A tu
  have hp := root_proper u (normalize_tu tu) hm
  refine ⟨hp,SumTree.laminar_of_topology hp.1 hp.2.1,?_,?_⟩
  · intro z
    simpa using root_glued u int_rule z
  · intro C
    exact (root_glued u bit_rule _).trans (cycles_action tu hm C)

end Root

section EndData

open SignedSums StarRefinement BinaryMatroids
open TableauTests
open private no_loop_of_connected dual_connected from GroupOptimization.TU.RankWitness

variable {e a : ℕ} {P : Mat ℤ a e} {M : Matroid (Fin e)} {D : Set (Fin e)}

private theorem three_cycle (hk : KConnected 2 M) (h : IsCycle M D) (hc : D.ncard = 3) :
    M.IsCircuit D := by
  obtain ⟨p,hp,hd,hu⟩ := h
  have sub {X} (hx : X ∈ p) : X ⊆ D := by
    rw [hu]; exact fun _ h ↦ mem_iUnion₂.mpr ⟨_,hx,h⟩
  have gd : D ⊆ M.E := by
    rw [hu]
    exact iUnion₂_subset fun X h ↦ (hp X h).subset_ground
  have he : 2 ≤ M.E.ncard := by have := ncard_le_ncard gd; omega
  have big {X} (hx : X ∈ p) : 2 ≤ X.ncard := by
    have hpos := (ncard_pos (toFinite X)).mpr (hp X hx).nonempty
    by_contra! hn
    obtain ⟨i,rfl⟩ := ncard_eq_one.mp (show X.ncard = 1 by omega)
    exact no_loop_of_connected hk he i (Matroid.singleton_isCircuit.mp (hp _ hx))
  obtain ⟨i,hi⟩ := (ncard_pos (toFinite _)).mp (show 0 < D.ncard by omega)
  rw [hu] at hi
  obtain ⟨X,hx,_⟩ := mem_iUnion₂.mp hi
  have eq : D = X := by
    refine Subset.antisymm ?_ (sub hx)
    rw [hu]
    apply iUnion₂_subset
    intro Y hy
    by_cases h : X = Y
    · exact h ▸ Subset.rfl
    have le := ncard_le_ncard (union_subset (sub hx) (sub hy))
    rw [ncard_union_eq (show Disjoint X Y from hd hx hy h)] at le
    have := big hx
    have := big hy
    omega
  rw [eq]
  exact hp X hx

private theorem pos_triangle (hm : RepresentsAll P M) (tu : TotallyUnimodular P)
    (hk : KConnected 2 M) (hc : D.ncard = 3)
    (hp : P *ᵥ D.indicator (fun _ ↦ (1 : ℤ)) = 0) : M.IsCircuit D := by
  apply three_cycle hk _ hc
  rw [← cycles_action tu hm]
  let f := Int.castRingHom (ZMod 2)
  have e : (fun i ↦ if i ∈ D then (1 : ZMod 2) else 0) = f ∘ D.indicator (fun _ ↦ (1 : ℤ)) := by
    ext i; by_cases h : i ∈ D <;> simp [h]
  rw [e]
  ext i
  rw [← RingHom.map_mulVec,hp,Pi.zero_apply,map_zero]
  rfl

private theorem no_cocircuit (h : M.IsCircuit D) (hc : D.ncard = 3) (he : connectivity M D = 2) :
    ∀ U ⊆ D, ¬ M.IsCocircuit U := by
  have hr : rank M D + 1 = D.ncard := by
    rw [← Nat.cast_inj (R := ℕ∞),Nat.cast_add,cast_rank,Nat.cast_one,h.eRk_add_one_eq,
      D.toFinite.cast_ncard_eq]
  have hd := rank_dual M h.subset_ground
  have hco : M.dual.Indep D := indep_iff_rank.mpr (by unfold connectivity at he; omega)
  intro U hU hu
  exact (show M.dual.IsCircuit U from hu).not_indep (hco.subset hU)

/-- A dependence supported on an independent set vanishes pointwise. -/
private theorem supported_zero (hm : RepresentsAll P M) (hi : M.Indep D)
    {x : Fin e → ℤ} (hx : ∀ i ∉ D, x i = 0) (hp : P *ᵥ x = 0) : x = 0 := by
  let B := P.map (Int.castRingHom ℚ)
  have hli : LinearIndependent ℚ (fun i : D ↦ B.col i.val) := (hm.2 _ hi.subset_ground).mp hi
  have hz : ∑ j : D, (x j.val : ℚ) • B.col j.val = 0 := by
    let F (i) := (x i : ℚ) • B.col i
    rw [← Finset.sum_subtype D.toFinset (fun i ↦ mem_toFinset) F]
    rw [Finset.sum_subset (Finset.subset_univ _) (f := F) (fun i _ h ↦ by
      simp [F,hx i (fun hi ↦ h (mem_toFinset.mpr hi))])]
    ext a
    have hh := congrFun ((cast_zero P x).mpr hp) a
    simpa [F,B,Matrix.mulVec,dotProduct,mul_comm] using hh
  have hz' := Fintype.linearIndependent_iff.mp hli _ hz
  ext i
  by_cases hi : i ∈ D
  · exact_mod_cast hz' ⟨i,hi⟩
  · exact hx i hi

private theorem triangle_line (hm : RepresentsAll P M) (hc : M.IsCircuit D)
    (ht : P *ᵥ D.indicator (fun _ ↦ (1 : ℤ)) = 0) {x : Fin e → ℤ}
    (hx : ∀ i ∉ D, x i = 0) :
    P *ᵥ x = 0 ↔ ∀ i ∈ D, ∀ j ∈ D, x i = x j := by
  obtain ⟨k,hk⟩ := hc.nonempty
  have he : P *ᵥ (x k • D.indicator (fun _ ↦ (1 : ℤ))) = 0 := by
    rw [Matrix.mulVec_smul,ht,smul_zero]
  constructor
  · intro hz
    have h : x - x k • D.indicator (fun _ ↦ (1 : ℤ)) = 0 := by
      apply supported_zero hm (hc.sdiff_singleton_indep hk)
      · intro i hi
        by_cases h : i ∈ D
        · obtain rfl : i = k := by simpa [h] using hi
          simp [h]
        · simp [hx i h,h]
      · rw [Matrix.mulVec_sub,hz,he,sub_zero]
    intro i hi j hj
    rw [sub_eq_zero.mp h]
    simp [hi,hj]
  · intro h
    have hx' : x = x k • D.indicator (fun _ ↦ (1 : ℤ)) := by
      ext i
      by_cases hi : i ∈ D
      · simpa [hi] using h i hi k hk
      · simp [hx i hi,hi]
    exact (congrArg (P *ᵥ ·) hx').trans he

def slots (b : Node) (l : Link) := b.label ⁻¹' l.labels

def Positive (b : Node) (l : Link) : Prop :=
  tableau b.B *ᵥ (slots b l).indicator (fun _ ↦ (1:ℤ)) = 0

def Uniform (b : Node) (l : Link) : Prop :=
  ∃ flag, ∀ i ∈ slots b l, b.neg i = flag

def Level (N : Matroid (Fin e)) (s : ℕ) : Prop :=
  (0 < s → KConnected 2 N) ∧ (3 = s → Reduced N)

structure EndData (b : Node) (N : Matroid (Fin b.size)) (l : Link) : Prop where
  arity : l.keys.length = 0 ∨ l.keys.length = 1 ∨ l.keys.length = 3
  room : 2 * l.keys.length < b.size
  level : Level N l.keys.length
  triple : l.keys.length = 3 → connectivity N (slots b l) = 2 ∧ Positive b l ∧ Uniform b l

def Live (ls : List Link) (b : Node) (N : Matroid (Fin b.size)) : Prop :=
  TotallyUnimodular (tableau b.B) ∧ RepresentsAll (tableau b.B) N ∧ 0 < b.size ∧
    ∀ l ∈ ls, l.incident b.id → EndData b N l

def Plain (b : Bag) (l : Link) : Prop :=
  ∀ x : ℕ → ℤ, (∀ a ∉ l.labels, x a = 0) →
    (b.allows x ↔ ∀ i ∈ l.labels, ∀ j ∈ l.labels, x i = x j)

variable {b : Node} {N : Matroid (Fin b.size)} {l : Link} {ls : List Link}

theorem EndData.proper (d : EndData b N l) (tu : TotallyUnimodular (tableau b.B))
    (hm : RepresentsAll (tableau b.B) N) (hs : (slots b l).ncard = l.keys.length) :
    ProperEnd b.bag N l := by
  have h := d.room
  rcases d.arity with h0|h1|h3
  · simp only [ProperEnd,h0]; change 0 < b.size; omega
  · simp only [ProperEnd,h1]
    have hk := d.level.1 (by omega)
    have hc : 2 ≤ N.E.ncard := by rw [hm.1,ncard_univ,Nat.card_fin]; omega
    exact ⟨show 3 ≤ b.size by omega,fun i _ ↦
      ⟨no_loop_of_connected hk hc i,no_loop_of_connected (dual_connected hk) hc i⟩⟩
  · simp only [ProperEnd,h3]
    obtain ⟨he,hp,_⟩ := d.triple h3
    have hcard := hs.trans h3
    have ht := pos_triangle hm tu (d.level.1 (by omega)) hcard hp
    exact ⟨show 7 ≤ b.size by omega,ht,no_cocircuit ht hcard he⟩

theorem EndData.plain (d : EndData b N l) (tu : TotallyUnimodular (tableau b.B))
    (hm : RepresentsAll (tableau b.B) N) (hs : (slots b l).ncard = l.keys.length)
    (hsub : l.labels ⊆ b.bag.labels) (h3 : l.keys.length = 3) : Plain b.bag l := by
  obtain ⟨_,hp,sg,hsg⟩ := d.triple h3
  have ht := pos_triangle hm tu (d.level.1 (by omega)) (hs.trans h3) hp
  intro x hx
  rw [int_rule]
  have hsupp (i) (hi : i ∉ slots b l) : localVector b x i = 0 := by
    simp [localVector,signed,hx (b.label i) hi]
  have he : (tableau b.B).map (Int.castRingHom ℤ) = tableau b.B := by ext; simp
  rw [he,triangle_line hm ht hp hsupp]
  have hsigned (i) (h : i ∈ slots b l) : localVector b x i = signed sg (x (b.label i)) := by
    rw [localVector,hsg i h]
  constructor
  · intro h i hi j hj
    obtain ⟨u,rfl⟩ := hsub hi
    obtain ⟨v,rfl⟩ := hsub hj
    have e := h u hi v hj
    rw [hsigned u hi,hsigned v hj] at e
    change x (b.label u) = x (b.label v)
    cases sg <;> simpa [signed] using e
  · intro h u hu v hv
    rw [hsigned u hu,hsigned v hv,h _ hu _ hv]

theorem Live.order {atom : Fin b.size → Fin a} {X : Set (Fin b.size)} {h : ℕ}
    (p : Live ls b N) (d : EndData b N l) (hw : Admissible N atom h X)
    (he : IsExactSeparation (h+1) N X) (hh : h ≤ 2) :
    l.keys.length ≤ (if h = 2 then 3 else h) := by
  by_cases hz : l.keys.length = 0
  · omega
  have hk := d.level.1 (by omega)
  have hzero : h ≠ 0 := by
    rintro rfl
    exact hk 1 (by decide) X he.1
  by_cases h1 : h = 1
  · subst h
    have ht : l.keys.length ≠ 3 := fun eq ↦ (d.level.2 eq.symm).2 X he hw.2.1.2 hw.2.2.2
    have := d.arity; split <;> omega
  · have := d.arity; split <;> omega

end EndData

section Children

open SignedSums StarRefinement BinaryMatroids

variable {b c d : Node} {s : ℕ} {X : Finset (Fin b.size)} {g : Fin s ↪ ℕ}
    {flag : Bool} {l : Link} {K : Type} [CommRing K]

def TableOrder.transport {a : ℕ} {I J : Type} {P : Matrix (Fin a) J ℤ} (v : I ≃ J)
    (u : TableOrder (P.submatrix id v)) : TableOrder P where
  rows := u.rows
  rest := u.rest
  block := u.block
  order := u.order.trans v
  transform := u.transform
  invertible := u.invertible
  pick := u.pick
  chosen := u.chosen
  dropped := by
    intro i h j
    obtain ⟨j,rfl⟩ := v.surjective j
    exact u.dropped i h j

noncomputable def normalSide {n : ℕ} {X : Finset (Fin n)} (L : Factor X s)
    (tu : TotallyUnimodular L.matrix) : TableOrder L.matrix :=
  let v := finSumFinEquiv.symm.trans (((X.orderIsoOfFin rfl).toEquiv).sumCongr (Equiv.refl (Fin s)))
  TableOrder.transport v (normalize _ (tu.submatrix id v))

theorem normalSide_tu {n : ℕ} {X : Finset (Fin n)} (L : Factor X s)
    (tu : TotallyUnimodular L.matrix) :
    TotallyUnimodular (tableau (normalSide L tu).block) := by
  let v : Fin (X.card+s) ≃ _ := finSumFinEquiv.symm.trans
    (((X.orderIsoOfFin rfl).toEquiv).sumCongr (Equiv.refl (Fin s)))
  exact normalize_tu (A := L.matrix.submatrix id v) (tu.submatrix id v)

def sideLab (b : Node) (X : Finset (Fin b.size)) (g : Fin s ↪ ℕ) : (↥X ⊕ Fin s) → ℕ :=
  Sum.elim (fun i ↦ b.label i.val) g

def sideNeg (b : Node) (X : Finset (Fin b.size)) (s : ℕ) (flag : Bool) : (↥X ⊕ Fin s) → Bool :=
  Sum.elim (fun i ↦ b.neg i.val) (fun _ ↦ flag)

def makeChild (b : Node) {X : Finset (Fin b.size)} {L : Factor X s}
    (u : TableOrder L.matrix) (g : Fin s ↪ ℕ) (flag : Bool) (id : ℕ) : Node :=
  u.node id (sideLab b X g) (sideNeg b X s flag)

/-- Coordinate correspondence for either normalized factor. -/
structure Wing (b c : Node) (X : Finset (Fin b.size)) (g : Fin s ↪ ℕ)
    (flag : Bool) (L : Factor X s) where
  order : Fin c.size ≃ (↥X ⊕ Fin s)
  lab : c.label = sideLab b X g ∘ order
  neg : c.neg = sideNeg b X s flag ∘ order
  kernel : ∀ (K : Type) [CommRing K] (z : (↥X ⊕ Fin s) → K),
    (tableau c.B).map (Int.castRingHom K) *ᵥ (z ∘ order) = 0 ↔
      L.matrix.map (Int.castRingHom K) *ᵥ z = 0

variable {L : Factor X s} {R : Factor Xᶜ s}

def wing (b : Node) {X : Finset (Fin b.size)} {L : Factor X s} (u : TableOrder L.matrix)
    (g : Fin s ↪ ℕ) (flag : Bool) (id : ℕ) :
    Wing b (makeChild b (L := L) u g flag id) X g flag L :=
  ⟨u.order,rfl,rfl,fun _ _ ↦ u.kernel⟩

theorem Wing.raw (w : Wing b c X g flag L) (z : (↥X ⊕ Fin s) → ℤ) :
    tableau c.B *ᵥ (z ∘ w.order) = 0 ↔ L.matrix *ᵥ z = 0 := by
  simpa using w.kernel ℤ z

theorem Wing.size (w : Wing b c X g flag L) : c.size = X.card + s :=
  by simpa using Fintype.card_congr w.order

theorem Wing.room (w : Wing b c X g flag L) (hl : s < X.card) : 2*s < c.size := by
  rw [w.size]; omega

theorem Wing.smaller (w : Wing b c X g flag L) (hr : s < Xᶜ.card) : c.size < b.size := by
  rw [w.size]
  rw [Finset.card_compl,Fintype.card_fin] at hr
  omega

theorem Wing.labels (w : Wing b c X g flag L) :
    c.bag.labels = b.label '' (X : Set (Fin b.size)) ∪ range g := by
  change range c.label = _
  rw [w.lab,range_comp,Equiv.range_eq_univ,image_univ]
  ext a
  constructor
  · rintro ⟨i|j,rfl⟩
    · exact .inl ⟨i.val,i.property,rfl⟩
    · exact .inr ⟨j,rfl⟩
  · rintro (⟨i,hi,rfl⟩|⟨j,rfl⟩)
    · exact ⟨.inl ⟨i,hi⟩,rfl⟩
    · exact ⟨.inr j,rfl⟩

theorem Wing.inv_lab (w : Wing b c X g flag L) (i) :
    c.label (w.order.symm i) = sideLab b X g i := by simp [w.lab]

theorem Wing.inv_neg (w : Wing b c X g flag L) (i) :
    c.neg (w.order.symm i) = sideNeg b X s flag i := by simp [w.neg]

theorem Wing.injective (w : Wing b c X g flag L) (hb : Function.Injective b.label)
    (hd : Disjoint b.bag.labels (range g)) : Function.Injective c.label := by
  rw [w.lab]
  refine Function.Injective.comp ?_ w.order.injective
  rintro (i|j) (u|v) he
  · exact congrArg Sum.inl (Subtype.ext (hb he))
  · exact (Set.disjoint_left.mp hd ⟨i.val,rfl⟩ ⟨v,he.symm⟩).elim
  · exact (Set.disjoint_left.mp hd ⟨u.val,rfl⟩ ⟨j,he⟩).elim
  · exact congrArg Sum.inr (g.injective he)

theorem Wing.key (w : Wing b c X g flag L) (hd : Disjoint b.bag.labels (range g))
    (j) (hj : c.label j ∈ range g) : c.neg j = flag := by
  rw [w.lab,Function.comp_apply] at hj
  rw [w.neg,Function.comp_apply]
  cases he : w.order j with
  | inl i => rw [he] at hj; exact (Set.disjoint_left.mp hd ⟨i.val,rfl⟩ hj).elim
  | inr i => rfl

def UnitTrace {m : ℕ} {X : Finset (Fin m)} (L : Factor X s) : Prop :=
  s = 3 → L.matrix *ᵥ Sum.elim (fun _ ↦ 0) (fun _ ↦ 1) = 0

theorem Wing.positive (w : Wing b c X g flag L) (hd : Disjoint b.bag.labels (range g))
    (he : l.labels = range g) (ht : UnitTrace L) (h3 : s = 3) : Positive c l := by
  have eq : (slots c l).indicator (fun _ ↦ (1:ℤ)) =
      (Sum.elim (fun _ : ↥X ↦ (0:ℤ)) (fun _ : Fin s ↦ (1:ℤ))) ∘ w.order := by
    ext j
    obtain ⟨i|t,rfl⟩ := w.order.symm.surjective j
    · have hn : b.label i.val ∉ range g := fun h ↦ Set.disjoint_left.mp hd ⟨i.val,rfl⟩ h
      simp [slots,he,w.inv_lab,sideLab,hn]
    · simp [slots,he,w.inv_lab,sideLab]
  unfold Positive
  rw [eq,w.raw]
  exact ht h3

theorem Wing.child (w : Wing b c X g flag L) (hr : s < Xᶜ.card)
    (hd : Disjoint b.bag.labels (range g)) (he : l.labels = range g) (hl : l.keys.length = s)
    (ht : UnitTrace L) : Child b c X l flag := by
  refine ⟨w.smaller hr,w.labels.trans (by rw [he]),?_,?_,fun h3 ↦
    w.positive hd he ht (hl.symm.trans h3)⟩
  · intro i hi
    exact ⟨w.order.symm (.inl ⟨i,hi⟩),w.inv_lab _,w.inv_neg _⟩
  · intro j hj
    exact w.key hd j (he ▸ hj)

theorem Wing.allows (w : Wing b c X g flag L) (rule : TableRule K) (x : ℕ → K) :
    c.bag.allows x ↔ L.matrix.map (Int.castRingHom K) *ᵥ
      Sum.elim (fun i ↦ localVector b x i.val) (fun j ↦ signed flag (x (g j))) = 0 := by
  let z : (↥X ⊕ Fin s) → K := Sum.elim (fun i ↦ localVector b x i.val)
    (fun j ↦ signed flag (x (g j)))
  have he : localVector c x = z ∘ w.order := by
    ext i
    simp only [localVector,w.lab,w.neg,Function.comp_apply]
    cases w.order i <;> rfl
  rw [rule,he,w.kernel]

theorem Wing.allowed (w : Wing b c X g flag L) (rule : TableRule K) {x y : ℕ → K}
    (hy : EqOn y x b.bag.labels) :
    c.bag.allows y ↔ L.matrix.map (Int.castRingHom K) *ᵥ
      Sum.elim (fun i ↦ localVector b x i.val) (fun j ↦ signed flag (y (g j))) = 0 := by
  have eq : localVector b y = localVector b x := funext fun i ↦
    congrArg (signed (b.neg i)) (hy (show b.label i ∈ b.bag.labels from ⟨i,rfl⟩))
  rw [w.allows rule,eq]

def TraceEq (b c d : Node) (K : Type) [CommRing K] : Prop :=
  ∀ x : ℕ → K, b.bag.allows x ↔ patchTrace [c.bag,d.bag] b.bag.labels x

theorem child_traces (left : Wing b c X g false L) (right : Wing b d Xᶜ g true R)
    (hd : Disjoint b.bag.labels (range g)) (rule : TableRule K)
    (gl : ExactGlue ((tableau b.B).map (Int.castRingHom K))
      (L.matrix.map (Int.castRingHom K)) (R.matrix.map (Int.castRingHom K))) :
    TraceEq b c d K := by
  intro x
  rw [rule,gl]
  constructor
  · rintro ⟨t,hl,hr⟩
    let y := Function.extend g t x
    have hy : EqOn y x b.bag.labels := fun a ha ↦ Function.extend_apply' _ _ _
      (show ¬ ∃ i, g i = a from fun h ↦ Set.disjoint_left.mp hd ha h)
    have ey (i) : y (g i) = t i := g.injective.extend_apply _ _ _
    refine ⟨y,hy,?_⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq,
      left.allowed rule hy,right.allowed rule hy,signed,ey,Bool.false_eq_true,if_false,if_true]
    exact ⟨hl,hr⟩
  · rintro ⟨y,hy,hw⟩
    exact ⟨y ∘ g,(left.allowed rule hy).mp (hw _ (by simp)),
      (right.allowed rule hy).mp (hw _ (by simp))⟩

theorem child_traces_int (left : Wing b c X g false L) (right : Wing b d Xᶜ g true R)
    (hd : Disjoint b.bag.labels (range g))
    (gl : ExactGlue (tableau b.B) L.matrix R.matrix) : TraceEq b c d ℤ :=
  child_traces left right hd int_rule (by simpa using gl)

private theorem old_boundary (b : Node) : patchLabels [b.bag] \ linkLabels [] = b.bag.labels := by
  ext; simp [patchLabels,linkLabels]

theorem child_boundary (left : Wing b c X g false L) (right : Wing b d Xᶜ g true R)
    (hd : Disjoint b.bag.labels (range g)) (he : l.labels = range g) :
    patchLabels [b.bag] \ linkLabels [] = patchLabels [c.bag,d.bag] \ linkLabels [l] := by
  rw [old_boundary]
  ext a
  simp only [patchLabels,linkLabels,mem_sdiff,mem_setOf_eq,List.mem_cons,List.not_mem_nil,
    or_false,exists_eq_left,or_and_right,exists_or,left.labels,right.labels,he,mem_union]
  constructor
  · rintro ha
    have hn : a ∉ range g := fun h ↦ Set.disjoint_left.mp hd ha h
    obtain ⟨i,rfl⟩ := ha
    by_cases hi : i ∈ X
    · exact .inl (.inl ⟨⟨i,hi,rfl⟩,hn⟩)
    · exact .inr (.inl ⟨⟨i,Finset.mem_compl.mpr hi,rfl⟩,hn⟩)
  · rintro ((⟨⟨i,_,hi⟩,_⟩|⟨hg,hn⟩)|(⟨⟨i,_,hi⟩,_⟩|⟨hg,hn⟩))
    · exact ⟨i,hi⟩
    · exact (hn hg).elim
    · exact ⟨i,hi⟩
    · exact (hn hg).elim

theorem TraceEq.patch (ht : TraceEq b c d K) (x : ℕ → K) :
    patchTrace [b.bag] (patchLabels [b.bag] \ linkLabels []) x ↔
    patchTrace [c.bag,d.bag] (patchLabels [b.bag] \ linkLabels []) x := by
  rw [old_boundary,← ht x]
  constructor
  · rintro ⟨y,hy,h⟩
    exact (b.bag.allows_congr hy).mp (h b.bag (by simp))
  · intro h
    exact ⟨x,Set.eqOn_refl ..,by simpa using h⟩

end Children

section SumRanks

open SignedSums StarRefinement BinaryMatroids TableauTests
open SporadicMatroids
open private conn_map from GroupOptimization.Matroid.R10R12
open Splitter
open private map_comp from GroupOptimization.Matroid.SplitterTheorem
open private commonLabels shared_labels factorLabels_range from GroupOptimization.TU.SignedFactorization

private theorem im_rank {I J : Type} (f : I ↪ J) {N : Matroid I} {S : Set I} (hs : S ⊆ N.E) :
    rank (N.mapEmbedding f) (f '' S) = rank N S :=
  congrArg ENat.toNat (N.eRk_map f.injective.injOn hs)

private theorem im_conn {I J : Type} (f : I ↪ J) {N : Matroid I} {S : Set I} (hs : S ⊆ N.E) :
    connectivity (N.mapEmbedding f) (f '' S) = connectivity N S := by
  rw [connectivity,Matroid.mapEmbedding_ground_eq,← image_sdiff f.injective,
    im_rank f hs,im_rank f sdiff_subset,im_rank f Subset.rfl]
  rfl

private theorem im_reduced {I J : Type} [Fintype I] [Fintype J]
    (f : I ↪ J) {N : Matroid I} : Reduced (N.mapEmbedding f) ↔ Reduced N := by
  have aux {S : Set I} (hs : S ⊆ N.E) :
      (IsExactSeparation 2 (N.mapEmbedding f) (f '' S) →
        2 ≤ rank (N.mapEmbedding f) (f '' S) →
        2 ≤ rank (N.mapEmbedding f) ((N.mapEmbedding f).E \ f '' S) → False) ↔
      (IsExactSeparation 2 N S → 2 ≤ rank N S → 2 ≤ rank N (N.E \ S) → False) := by
    simp only [IsExactSeparation,IsSeparation,im_conn f hs,Matroid.mapEmbedding_ground_eq,
      ← image_sdiff f.injective,im_rank f hs,im_rank f sdiff_subset,f.injective.injOn.ncard_image,
      hs,image_mono (f := f) hs,true_and]
  rw [Reduced,Reduced,conn_map]
  apply and_congr_right
  intro _
  constructor
  · exact fun h S he ↦ (aux he.1.1).mp (h _) he
  · intro h S he
    obtain ⟨Y,hy,rfl⟩ := subset_image_iff.mp he.1.1
    exact (aux hy).mpr (h _) he

private theorem im_level {I J : Type} [Fintype I] [Fintype J] {N : Matroid I} {s : ℕ}
    (f : I ↪ J) :
    ((0 < s → KConnected 2 (N.mapEmbedding f)) ∧ (3 = s → Reduced (N.mapEmbedding f))) ↔
      ((0 < s → KConnected 2 N) ∧ (3 = s → Reduced N)) := by
  rw [conn_map,im_reduced]

variable {b c : Node} {s h : ℕ} {X : Finset (Fin b.size)} {g : Fin s ↪ ℕ} {flag : Bool}
    {L : Factor X s} {F : Matroid (↥X ⊕ Fin s)}
    {N : Matroid (Fin b.size)} {G : Matroid (Fin b.size ⊕ Fin s)} {l : Link}

def Wing.embed (w : Wing b c X g flag L) : Fin c.size ↪ Fin b.size ⊕ Fin s :=
  w.order.toEmbedding.trans (factorLabels X)

theorem Wing.copy (w : Wing b c X g flag L) (F : Matroid (↥X ⊕ Fin s)) :
    (F.mapEquiv w.order.symm).mapEmbedding w.embed = F.mapEmbedding (factorLabels X) := by
  change (F.mapEmbedding w.order.symm.toEmbedding).mapEmbedding w.embed = _
  rw [map_comp]
  congr 1
  ext i
  simp [embed]

def JoinSide (b : Node) {s : ℕ} (h : ℕ) (X : Finset (Fin b.size))
    (N : Matroid (Fin b.size)) (F : Matroid (↥X ⊕ Fin s)) : Prop :=
  ∃ G, IsKSum (h+1) (F.mapEmbedding (factorLabels X)) G (N.mapEmbedding Function.Embedding.inl) ∧
    (F.mapEmbedding (factorLabels X)).E ∩ G.E = commonLabels b.size s

theorem Wing.level (w : Wing b c X g flag L) (hjoin : JoinSide b h X N F)
    (hs : s = if h = 2 then 3 else h) (hh : h ≤ 2) (prior : Prior N h) :
    Level (F.mapEquiv w.order.symm) s := by
  obtain ⟨G,hk,_⟩ := hjoin
  apply (im_level (s := s) w.embed).mp
  rw [w.copy]
  have hp := TableauTests.main.2.1.1 _ _ _ _ _ hk
  constructor
  · intro hpos
    exact (hp.1 (by split at hs <;> omega) ((conn_map _).mpr
      (prior.1 (by split at hs <;> omega)))).1
  · intro h3
    have he : h = 2 := by split at hs <;> omega
    exact (hp.2 (by omega) ((im_reduced _).mpr (prior.2 he.ge))).1

private theorem Wing.label_image (w : Wing b c X g flag L) (D : Set ℕ) :
    w.embed '' (c.label ⁻¹' D) =
      Sum.inl '' (b.label ⁻¹' D ∩ (X : Set (Fin b.size))) ∪ Sum.inr '' (g ⁻¹' D) := by
  ext j
  constructor
  · rintro ⟨i,hi,rfl⟩
    change factorLabels X (w.order i) ∈ _
    change c.label i ∈ D at hi
    rw [w.lab,Function.comp_apply] at hi
    cases hi' : w.order i with
    | inl k =>
      rw [hi'] at hi
      exact .inl ⟨k.val,⟨hi,k.property⟩,rfl⟩
    | inr k =>
      rw [hi'] at hi
      exact .inr ⟨k,hi,rfl⟩
  · rintro (⟨i,⟨hi,hx⟩,rfl⟩|⟨j,hj,rfl⟩)
    · refine ⟨w.order.symm (.inl ⟨i,hx⟩),?_,by simp [embed]; rfl⟩
      rw [mem_preimage,w.inv_lab]; exact hi
    · refine ⟨w.order.symm (.inr j),?_,by simp [embed]; rfl⟩
      rw [mem_preimage,w.inv_lab]; exact hj

theorem Wing.fresh_conn (w : Wing b c X g flag L) (hjoin : JoinSide b 2 X N F)
    (hf : F.E = univ) (hd : Disjoint b.bag.labels (range g)) (he : l.labels = range g) :
    connectivity (F.mapEquiv w.order.symm) (slots c l) = 2 := by
  obtain ⟨G,hk,hs⟩ := hjoin
  have sg : (F.mapEquiv w.order.symm).E = univ := by
    change w.order.symm '' F.E = _
    rw [hf,image_univ,Equiv.range_eq_univ]
  rw [← im_conn w.embed (sg.symm ▸ subset_univ _ : slots c l ⊆ _),w.copy]
  have empty : b.label ⁻¹' l.labels = ∅ := eq_empty_iff_forall_notMem.mpr
    (fun i hi ↦ Set.disjoint_left.mp hd ⟨i,rfl⟩ (show b.label i ∈ range g by rw [← he]; exact hi))
  have im : w.embed '' slots c l = commonLabels b.size s := by
    rw [slots,w.label_image,empty,he,empty_inter,image_empty,empty_union,
      show g ⁻¹' range g = univ from univ_subset_iff.mp (fun i _ ↦ mem_range_self i),image_univ]
    rfl
  rw [im,← hs,connectivity]
  obtain ⟨hr,hfull,_⟩ := (TableauTests.main.1 _ _ _ _ _ hk).1
  rw [hfull]
  omega

theorem Wing.old_conn (w : Wing b c X g flag L) (hjoin : JoinSide b h X N F)
    (hf : F.E = univ) (hn : N.E = univ)
    (hd : Disjoint l.labels (range g)) (hsub : slots b l ⊆ X) :
    connectivity (F.mapEquiv w.order.symm) (slots c l) = connectivity N (slots b l) := by
  obtain ⟨G,hk,hs⟩ := hjoin
  have sg : (F.mapEquiv w.order.symm).E = univ := by
    change w.order.symm '' F.E = _
    rw [hf,image_univ,Equiv.range_eq_univ]
  let f : Fin b.size ↪ Fin b.size ⊕ Fin s := Function.Embedding.inl
  rw [← im_conn w.embed (sg.symm ▸ subset_univ _ : slots c l ⊆ _),w.copy,
    ← im_conn f (hn.symm ▸ subset_univ _ : slots b l ⊆ _)]
  have empty : g ⁻¹' l.labels = ∅ := eq_empty_iff_forall_notMem.mpr
    (fun i hi ↦ Set.disjoint_left.mp hd hi (mem_range_self _))
  have im : w.embed '' slots c l = f '' slots b l := by
    change b.label ⁻¹' l.labels ⊆ X at hsub
    rw [slots,w.label_image,empty,image_empty,union_empty,inter_eq_self_of_subset_left hsub]; rfl
  rw [im]
  refine ((TableauTests.main.1 _ _ _ _ _ hk).1.2.2.2 _ ?_).2.2.symm
  rw [hs,Matroid.mapEmbedding_ground_eq,hf,image_univ,factorLabels_range]
  rintro _ ⟨i,hi,rfl⟩
  exact ⟨.inl ⟨i,hsub hi,rfl⟩,fun ⟨j,hj⟩ ↦ by cases hj⟩

open private swap_sum from GroupOptimization.TU.RankWitness in
theorem join_sides {R : Factor Xᶜ s} (sum : LabelledSum (h+1) N L R) :
    ∃ F H, RepresentsAll L.matrix F ∧ RepresentsAll R.matrix H ∧
      JoinSide b h X N F ∧ JoinSide b h Xᶜ N H := by
  obtain ⟨F,H,hf,hg,hk⟩ := sum
  have hs : (F.mapEmbedding (factorLabels X)).E ∩ (H.mapEmbedding (factorLabels Xᶜ)).E =
      commonLabels b.size s := by
    rw [Matroid.mapEmbedding_ground_eq,Matroid.mapEmbedding_ground_eq,hf.1,hg.1,image_univ,image_univ]
    exact shared_labels X
  exact ⟨F,H,hf,hg,⟨_,hk,hs⟩,⟨_,swap_sum hk,(inter_comm ..).trans hs⟩⟩

/-- A factor can come from a direct split without a nonempty interface. -/
def FactorRep (b : Node) {s : ℕ} (h : ℕ) (X : Finset (Fin b.size))
    (N : Matroid (Fin b.size)) (L : Factor X s) (F : Matroid (↥X ⊕ Fin s)) : Prop :=
  TotallyUnimodular L.matrix ∧ RepresentsAll L.matrix F ∧ UnitTrace L ∧
    (h ≠ 0 → JoinSide b h X N F)

def arity (h : ℕ) := if h = 2 then 3 else h

structure Factorization (b : Node) (N : Matroid (Fin b.size)) (h : ℕ)
    (X : Finset (Fin b.size)) (s : ℕ) where
  L : Factor X s
  R : Factor Xᶜ s
  F : Matroid (↥X ⊕ Fin s)
  G : Matroid (↥(Xᶜ) ⊕ Fin s)
  left : FactorRep b h X N L F
  right : FactorRep b h Xᶜ N R G
  int : ExactGlue (tableau b.B) L.matrix R.matrix
  bit : ExactGlue ((tableau b.B).map (Int.castRingHom (ZMod 2)))
    (L.matrix.map (Int.castRingHom (ZMod 2))) (R.matrix.map (Int.castRingHom (ZMod 2)))

private theorem direct_rep (b : Node) (X : Finset (Fin b.size)) (N : Matroid (Fin b.size))
    (tu : TotallyUnimodular (tableau b.B)) :
    ∃ F, FactorRep b 0 X N (direct (tableau b.B) X) F := by
  obtain ⟨F,hf,_⟩ := exists_column_matroid
    ((direct (tableau b.B) X).matrix.map (Int.castRingHom ℚ)) univ
  exact ⟨F,tu.submatrix id _,hf,by simp [UnitTrace],by simp⟩

noncomputable def direct_pair (b : Node) {N : Matroid (Fin b.size)}
    (tu : TotallyUnimodular (tableau b.B)) (hm : RepresentsAll (tableau b.B) N)
    (X : Finset (Fin b.size)) (hc : connectivity N X = 0) : Factorization b N 0 X 0 :=
  ⟨_,_,_,_,(direct_rep b X N tu).choose_spec,(direct_rep b Xᶜ N tu).choose_spec,
    direct_integer hm hc,direct_binary tu hm hc⟩

theorem two_pair {X : Finset (Fin b.size)} {L : Factor X 1} {R : Factor Xᶜ 1}
    (tu : TotallyUnimodular (tableau b.B)) (hm : RepresentsAll (tableau b.B) N)
    (tl : TotallyUnimodular L.matrix) (tr : TotallyUnimodular R.matrix)
    (hs : LabelledSum 2 N L R)
    (hi : KernelGluing (tableau b.B) L R (fun a b ↦ a 0 + b 0 = 0)) :
    ∃ f : Factorization b N 1 X 1, f.L = L ∧ f.R = R := by
  obtain ⟨F,G,hf,hg,hl,hr⟩ := join_sides (b := b) (h := 1) hs
  exact ⟨⟨L,R,F,G,⟨tl,hf,by simp [UnitTrace],fun _ ↦ hl⟩,
    ⟨tr,hg,by simp [UnitTrace],fun _ ↦ hr⟩,singleton_glue hi,binary_glue tu hm tl tr hs⟩,rfl,rfl⟩

theorem three_pair {X : Finset (Fin b.size)} {L : Factor X 3} {R : Factor Xᶜ 3}
    (tu : TotallyUnimodular (tableau b.B)) (hm : RepresentsAll (tableau b.B) N)
    (tl : TotallyUnimodular L.matrix) (tr : TotallyUnimodular R.matrix)
    (hs : LabelledSum 3 N L R) (lp : PositiveTriangle L) (rp : PositiveTriangle R)
    (hi : KernelGluing (tableau b.B) L R (fun a b ↦ tracePartial a + tracePartial b = 0)) :
    ∃ f : Factorization b N 2 X 3, f.L = L ∧ f.R = R := by
  obtain ⟨F,G,hf,hg,hl,hr⟩ := join_sides (b := b) (h := 2) hs
  exact ⟨⟨L,R,F,G,⟨tl,hf,fun _ ↦ lp.2.1,fun _ ↦ hl⟩,⟨tr,hg,fun _ ↦ rp.2.1,fun _ ↦ hr⟩,
      triangle_glue rp hi,binary_glue tu hm tl tr hs⟩,rfl,rfl⟩

structure OrderCut (b : Node) (N : Matroid (Fin b.size)) (h : ℕ) (X : Finset (Fin b.size))
    (s : ℕ) : Prop where
  max : h ≤ 2
  count : s = arity h
  prior : Prior N h
  smallL : s < X.card
  smallR : s < Xᶜ.card

theorem Search.room {r E a lo hi} {atom : Fin b.size → Fin a}
    (scan : Search r E N atom h lo hi (some X))
    (hn : N.E = univ) (hs : Function.Surjective atom) (hh : h ≤ 2) (hp : Prior N h) :
    OrderCut b N h X (arity h) := by
  obtain ⟨hw,he⟩ := scan.hit hn hs
  have hl := hw.2.1.2.trans (rank_card N _)
  have hr := hw.2.2.2.trans (rank_card N _)
  have ha := he.1.2.1
  have hb := he.1.2.2.1
  rw [hn,← compl_eq_univ_sdiff,← Finset.coe_compl,ncard_coe_finset] at hr hb
  rw [ncard_coe_finset] at hl ha
  refine ⟨hh,rfl,hp,?_,?_⟩ <;> unfold arity <;> split <;> omega

end SumRanks

section Inherit

open SignedSums StarRefinement BinaryMatroids

variable {b c d : Node} {N : Matroid (Fin b.size)} {s h : ℕ} {g : Fin s ↪ ℕ}
  {flag : Bool} {X : Finset (Fin b.size)} {L : Factor X s} {F : Matroid (↥X ⊕ Fin s)}
  {l k : Link}

structure Born (b c : Node) (X : Finset (Fin b.size)) (g : Fin s ↪ ℕ) (flag : Bool)
    (L : Factor X s) (F : Matroid (↥X ⊕ Fin s)) extends Wing b c X g flag L where
  tu : TotallyUnimodular (tableau c.B)
  rep : RepresentsAll (tableau c.B) (F.mapEquiv toWing.order.symm)

abbrev Born.mat (w : Born b c X g flag L F) := F.mapEquiv w.order.symm

noncomputable def newNode (b : Node) {X : Finset (Fin b.size)} (L : Factor X s)
    (tu : TotallyUnimodular L.matrix) (g : Fin s ↪ ℕ) (flag : Bool) (id : ℕ) :=
  makeChild b (L := L) (normalSide L tu) g flag id

noncomputable def FactorRep.born (p : FactorRep b h X N L F)
    (g : Fin s ↪ ℕ) (flag : Bool) (id : ℕ) :
    Born b (newNode b L p.1 g flag id) X g flag L F :=
  ⟨wing b (L := L) (normalSide L p.1) g flag id,normalSide_tu L p.1,
    (normalSide L p.1).rep p.2.1⟩

def Sized (N : Matroid (Fin b.size)) (h : ℕ) (s : ℕ) : Prop :=
  h ≤ 2 ∧ s = arity h ∧ Prior N h

theorem Born.fresh_end (w : Born b c X g flag L F) (p : FactorRep b h X N L F)
    (hc : Sized (b := b) N h s) (room : s < X.card) (hd : Disjoint b.bag.labels (range g))
    (he : k.labels = range g) (hl : k.keys.length = s) : EndData c w.mat k := by
  obtain ⟨hh,hs,hp⟩ := hc
  unfold arity at hs
  have cases : s = 0 ∨ s = 1 ∨ s = 3 := by split at hs <;> omega
  have join := p.2.2.2
  refine ⟨by rw [hl]; exact cases,by rw [hl]; exact w.toWing.room room,?_,?_⟩
  · rw [hl]
    by_cases hz : h = 0
    · have : s = 0 := by simp [hz] at hs; exact hs
      exact ⟨fun h ↦ by omega,fun h ↦ by omega⟩
    exact w.toWing.level (join hz) hs hh hp
  · intro h3
    have eq : h = 2 := by split at hs <;> omega
    subst h
    exact ⟨w.toWing.fresh_conn (join (by decide)) p.2.1.1 hd he,
      w.toWing.positive hd he p.2.2.1 (by omega),flag,fun j hj ↦
      w.toWing.key hd j (show c.label j ∈ range g by rw [← he]; exact hj)⟩

private theorem at_fresh (w : Wing b c X g flag L) (he : k.labels = range g) :
    k.labels ⊆ c.bag.labels := by
  rw [w.labels,he]
  exact subset_union_right

theorem Born.plain (w : Born b c X g flag L F) (hb : Function.Injective b.label)
    (hd : Disjoint b.bag.labels (range g)) (he : k.labels = range g) (hl : k.keys.length = s)
    (fresh : EndData c w.mat k) (h3 : s = 3) : Plain c.bag k := by
  have sub : k.labels ⊆ range c.label := at_fresh w.toWing he
  have hs : (slots c k).ncard = k.keys.length := by
    rw [← (w.toWing.injective hb hd).injOn.ncard_image,slots,image_preimage_eq_iff.mpr sub,he,
      ncard_range_of_injective g.injective,Nat.card_fin,hl]
  exact fresh.plain w.tu w.rep hs sub (hl.trans h3)

private theorem wing_neg (w : Wing b c X g flag L)
    (hd : Disjoint l.labels (range g)) (h : Uniform b l) : Uniform c l := by
  obtain ⟨t,ht⟩ := h
  refine ⟨t,?_⟩
  intro i hi
  rw [slots,mem_preimage,w.lab,Function.comp_apply] at hi
  rw [w.neg,Function.comp_apply]
  cases he : w.order i with
  | inl j =>
    rw [he] at hi
    exact ht j.val hi
  | inr j =>
    rw [he] at hi
    exact (Set.disjoint_left.mp hd hi (mem_range_self _)).elim

private theorem vector_sub (b : Node) (x y : ℕ → ℤ) :
    localVector b (x-y) = localVector b x - localVector b y := by
  ext i
  cases h : b.neg i <;> simp [localVector,signed,h,sub_eq_add_neg,add_comm]

private theorem takes_sub {x y : ℕ → ℤ} (hx : b.bag.allows x) (hy : b.bag.allows y) :
    b.bag.allows (x-y) := by
  rw [int_rule] at hx hy ⊢
  rw [vector_sub,Matrix.mulVec_sub,hx,hy,sub_zero]

def OutsideFresh (k : Link) (b c : Node) : Prop :=
  k.labels ⊆ c.bag.labels ∧ c.bag.labels ⊆ b.bag.labels ∪ k.labels

theorem Wing.outside (w : Wing b c X g flag L) (he : k.labels = range g) :
    OutsideFresh k b c := by
  refine ⟨at_fresh w he,?_⟩
  rw [w.labels,he]
  exact union_subset_union (image_subset_range ..) Subset.rfl

/-- If the opposite child's old coordinates vanish, its new coordinates
can be matched separately. Subtraction clears the new link. -/
theorem clear_fresh (hc : OutsideFresh k b c) (hd : OutsideFresh k b d)
    (same : SameLine c.bag d.bag k) {x : ℕ → ℤ} (hx : b.bag.allows x)
    (hz : ∀ i ∈ d.bag.labels, x i = 0)
    (hpatch : b.bag.allows x → patchTrace [c.bag,d.bag] b.bag.labels x) :
    c.bag.allows x := by
  obtain ⟨y,hy,hc'⟩ := hpatch hx
  let z := k.labels.indicator y
  have hj : d.bag.allows z := by
    apply (d.bag.allows_congr (x := y) (y := z) ?_).mp (hc' d.bag (by simp))
    intro i hi
    by_cases hm : i ∈ k.labels
    · exact (indicator_of_mem hm _).symm
    rw [hy ((hd.2 hi).resolve_right hm),hz i hi]
    exact (indicator_of_notMem hm _).symm
  have hk := (same z (fun _ hi ↦ indicator_of_notMem hi _)).mpr hj
  have ht := takes_sub (b := c) (hc' c.bag (by simp)) hk
  apply (c.bag.allows_congr (x := y-z) (y := x) ?_).mp ht
  intro i hi
  by_cases hm : i ∈ k.labels
  · simp [z,hm,hz i (hd.1 hm)]
  · simp [z,hm,hy ((hc.2 hi).resolve_right hm)]

theorem Wing.other {R : Factor Xᶜ s} (w : Wing b d Xᶜ g flag R)
    (sub : slots b l ⊆ X)
    (hd : Disjoint l.labels (range g)) : Disjoint l.labels d.bag.labels := by
  rw [w.labels]
  rw [Set.disjoint_union_right]
  refine ⟨Set.disjoint_left.mpr ?_,hd⟩
  rintro _ hi ⟨i,hi',rfl⟩
  exact Finset.mem_compl.mp hi' (sub hi)

private theorem power {x : ℕ → ℤ} {sg : Bool} (he : ∀ i ∈ slots b l, b.neg i = sg)
    (hx : x = l.labels.indicator (fun _ ↦ signed sg 1)) :
    localVector b x = (slots b l).indicator (fun _ ↦ (1:ℤ)) := by
  ext i
  by_cases hi : b.label i ∈ l.labels
  · have hi' : i ∈ slots b l := hi
    cases sg <;> simp [localVector,he i hi',hi',hx,hi,signed]
  · have hi' : i ∉ slots b l := hi
    simp [localVector,hx,hi,hi',signed]

theorem Wing.inherit_positive (w : Wing b c X g flag L) (hd : Disjoint l.labels (range g))
    (h : Uniform b l) (p : Positive b l) (carry : ∀ x : ℕ → ℤ, (∀ i ∉ l.labels, x i = 0) →
      b.bag.allows x → c.bag.allows x) : Positive c l := by
  obtain ⟨sg,hsg⟩ := h
  let x := l.labels.indicator (fun _ ↦ signed sg (1:ℤ))
  have h₁ : b.bag.allows x := by
    rw [int_rule,power hsg (show x = _ from rfl)]
    simpa using (show tableau b.B *ᵥ _ = 0 from p)
  have h₂ := carry x (fun i hi ↦ indicator_of_notMem hi _) h₁
  have he : ∀ i ∈ slots c l, c.neg i = sg := by
    intro i hi
    rw [slots,mem_preimage,w.lab,Function.comp_apply] at hi
    rw [w.neg,Function.comp_apply]
    cases h : w.order i with
    | inl j => rw [h] at hi; exact hsg j.val hi
    | inr j => rw [h] at hi; exact (Set.disjoint_left.mp hd hi (mem_range_self _)).elim
  rw [int_rule,power he (show x = _ from rfl)] at h₂
  unfold Positive
  simpa using h₂

theorem Born.inherited (w : Born b c X g flag L F) (p : FactorRep b h X N L F)
    (ed : EndData b N l) (hf : EndData c w.mat k) (hs : k.keys.length = s)
    (hs' : s = arity h) (hle : l.keys.length ≤ s) (hn : N.E = univ)
    (hd : Disjoint l.labels (range g)) (sub : slots b l ⊆ X)
    (carry : s = 3 → ∀ x : ℕ → ℤ, (∀ i ∉ l.labels, x i = 0) →
      b.bag.allows x → c.bag.allows x) : EndData c w.mat l := by
  have big := hf.room
  have bound := hf.arity
  refine ⟨ed.arity,by omega,⟨fun _ ↦ hf.level.1 (by omega),fun _ ↦ hf.level.2 (by omega)⟩,?_⟩
  intro h3
  have h : s = 3 := by omega
  obtain ⟨hc,hp,hu⟩ := ed.triple h3
  have h0 : _ := p.2.2.2 (by intro hzero; simp [arity,hzero] at hs'; omega)
  exact ⟨(w.toWing.old_conn h0 p.2.1.1 hn hd sub).trans hc,
    w.toWing.inherit_positive hd hu hp (carry h),wing_neg w.toWing hd hu⟩

end Inherit

section Routing

open StarRefinement
open private GroupOptimization.StarRefinement.Layout GroupOptimization.StarRefinement.Layout.mk GroupOptimization.StarRefinement.Layout.topology GroupOptimization.StarRefinement.Layout.patch internal_nil InternalEnds joined_link
  joined_self key_owner label_at_end patch_both from GroupOptimization.TU.StarRefinement

def keep (ls ks : List Link) (i : ℕ) : Prop :=
  ∀ k ∈ ks, k.incident i → ∃ l ∈ ls, l.incident i ∧ k.keys = l.keys

def Backed (ls : List Link) (a : Bag) : Prop :=
  ∃ M, a.represents M ∧ ∀ l ∈ ls, l.incident a.id → ProperEnd a M l ∧
    (l.keys.length = 3 → Plain a l)

theorem link_eq {l k : Link} (h : l.keys = k.keys) : l.labels = k.labels :=
  by unfold Link.labels; rw [h]

theorem Backed.of_keep {ls ks : List Link} {a : Bag} (h : Backed ls a)
    (hcopy : keep ls ks a.id) : Backed ks a := by
  obtain ⟨M,ha,h⟩ := h
  refine ⟨M,ha,fun k hk hi ↦ ?_⟩
  obtain ⟨l,hl,hj,he⟩ := hcopy k hk hi
  simpa only [ProperEnd,Plain,he,link_eq he] using h l hl hj

theorem EndData.rekey {l k : Link} {b : Node} {N : Matroid (Fin b.size)}
    (d : EndData b N l) (eq : k.keys = l.keys) : EndData b N k := by
  obtain ⟨ha,hr,hl,ht⟩ := d
  refine ⟨by rwa [eq],by rwa [eq],by rwa [eq],?_⟩
  simpa only [Positive,Uniform,slots,eq,link_eq eq] using ht

theorem Live.of_keep {ls ks : List Link} {b : Node} {N : Matroid (Fin b.size)}
    (h : Live ls b N) (hcopy : keep ls ks b.id) : Live ks b N := by
  refine ⟨h.1,h.2.1,h.2.2.1,fun k hk hi ↦ ?_⟩
  obtain ⟨l,hl,hj,he⟩ := hcopy k hk hi
  exact (h.2.2.2 _ hl hj).rekey he

open private label_preimage_size from GroupOptimization.TU.StarRefinement in
theorem Live.backed {n : ℕ} {T : SumTree} {b : Node} {N : Matroid (Fin b.size)}
    (h : Live T.links b N) (hlab : T.labelling n) (hb : b.bag ∈ T.bags) :
    Backed T.links b.bag := by
  refine ⟨N,node_rep (c := b) h.1 h.2.1,fun l hl hi ↦ ?_⟩
  have d := h.2.2.2 l hl hi
  have card := label_preimage_size hlab hb hl hi
  refine ⟨d.proper h.1 h.2.1 card,d.plain h.1 h.2.1 card ?_⟩
  exact fun _ ha ↦ (hlab.2.2.2.2 _ hb _ (hlab.2.2.2.1 _ hl _ ha)).mpr ⟨l,hl,hi,ha⟩

theorem proper_of_backed {n : ℕ} {T : SumTree} (ht : T.topology) (lab : T.labelling n)
    (h : ∀ b ∈ T.bags, Backed T.links b) : T.proper n := by
  refine ⟨ht,lab,?_,?_⟩
  · intro b hb
    obtain ⟨M,hm,h'⟩ := h b hb
    exact ⟨M,hm,fun l hl hi ↦ (h' _ hl hi).1⟩
  · intro l hl h3 b hb he c hc hf x hx
    obtain ⟨_,_,h1⟩ := h b hb
    obtain ⟨_,_,h2⟩ := h c hc
    exact ((h1 l hl (.inl he)).2 h3 x hx).trans ((h2 l hl (.inr hf)).2 h3 x hx).symm

theorem patch_decomp {n r : ℕ} {T U : SumTree} {A : Mat ℤ r n} {M : Matroid (Fin n)}
    {old new rem add} (p : Patch n T U old new rem add)
    (decomp : T.decomposes A M) (ho : InternalEnds old rem) (hn : InternalEnds new add)
    (h : ∀ b ∈ U.bags, Backed U.links b) : U.decomposes A M := by
  have hp := proper_of_backed p.1 p.2.1 h
  obtain ⟨hi,hb⟩ := patch_both p decomp.1.1 decomp.1.2.1 ho hn
  exact ⟨hp,SumTree.laminar_of_topology p.1 p.2.1,
    fun z ↦ (hi z).symm.trans (decomp.2.2.1 z),fun C ↦ (hb _).symm.trans (decomp.2.2.2 C)⟩

def nextLabel (ls : List ℕ) := ls.foldl max 0 + 1

theorem nextLabel_gt {a : ℕ} {ls : List ℕ} (ha : a ∈ ls) : a < nextLabel ls := by
  suffices ∀ i, a ≤ ls.foldl max i by exact Nat.lt_succ_of_le (this 0)
  induction ls with
  | nil => simp at ha
  | cons b bs ih =>
    intro i
    rw [List.foldl_cons]
    rcases List.mem_cons.mp ha with rfl|ha
    · exact le_trans (le_max_right i a) (by
        generalize max i a = j
        clear ih
        clear * - j bs
        induction bs generalizing j with
        | nil => exact le_rfl
        | cons c cs ih' => exact (le_max_left j c).trans (ih' _))
    · exact ih ha _

def keys (n : ℕ) (ls : List Link) (s : ℕ) : Fin s ↪ ℕ :=
  ⟨fun j ↦ max n (nextLabel (ls.flatMap Link.keys)) + j.val,
    fun _ _ eq ↦ Fin.ext (Nat.add_left_cancel eq)⟩

def newLink (ls : List Link) (left right : ℕ) {s : ℕ} (g : Fin s ↪ ℕ) : Link :=
  ⟨nextLabel (ls.map Link.id),left,right,List.ofFn g⟩

def goes (b : Node) (X : Finset (Fin b.size)) (l : Link) : Prop := slots b l ⊆ X

noncomputable def send (b : Node) (X : Finset (Fin b.size)) (right : ℕ) (l : Link)
    (i : ℕ) : ℕ := if i = b.id ∧ ¬ goes b X l then right else i

noncomputable def route (b : Node) (X : Finset (Fin b.size)) (right : ℕ) (l : Link) : Link :=
  ⟨l.id,send b X right l l.left,send b X right l l.right,l.keys⟩

variable {n s : ℕ} {b c d : Node} {bs : List Bag} {ls : List Link} {g : Fin s ↪ ℕ}
    {X : Finset (Fin b.size)} {l k : Link}

def before (b : Node) (bs : List Bag) (ls : List Link) : SumTree := ⟨b.bag :: bs,ls⟩

def after (c d : Node) (bs : List Bag) (l : Link) (ks : List Link) : SumTree :=
  ⟨c.bag :: d.bag :: bs,l :: ks⟩

structure Routing (n : ℕ) (b c d : Node) (bs : List Bag) (ls : List Link)
    (X : Finset (Fin b.size)) (g : Fin s ↪ ℕ) : Prop where
  top : (before b bs ls).topology
  lab : (before b bs ls).labelling n
  left : c.id = b.id
  right : d.id ∉ (before b bs ls).bags.map Bag.id
  fresh : g = keys n ls s
  fit : ∀ l ∈ ls, l.incident b.id → ¬ goes b X l → slots b l ⊆ (Xᶜ : Finset (Fin b.size))
  labL : c.bag.labels = b.label '' (X : Set (Fin b.size)) ∪ range g
  labR : d.bag.labels = b.label '' ((Xᶜ : Finset (Fin b.size)) : Set (Fin b.size)) ∪ range g
  goodL : Function.Injective c.label ∧ ∀ i, c.label i < n → c.neg i = false
  goodR : Function.Injective d.label ∧ ∀ i, d.label i < n → d.neg i = false

abbrev plug (ls : List Link) (c d : Node) {s : ℕ} (g : Fin s ↪ ℕ) := newLink ls c.id d.id g

noncomputable def fork (b c d : Node) (bs : List Bag) (ls : List Link) (X : Finset (Fin b.size))
    {s : ℕ} (g : Fin s ↪ ℕ) : SumTree :=
  after c d bs (plug ls c d g) (ls.map (route b X d.id))

private theorem keysHigh (n : ℕ) (ls : List Link) {a : ℕ} (h : a ∈ range (keys n ls s)) :
    n ≤ a ∧ a ∉ ls.flatMap Link.keys := by
  obtain ⟨i,rfl⟩ := h
  change n ≤ max n _ + _ ∧ max n (nextLabel (ls.flatMap Link.keys)) + i.val ∉ _
  exact ⟨by omega,fun h ↦ by have := nextLabel_gt h; omega⟩

private theorem keysApart (hlab : (before b bs ls).labelling n)
    {a : Bag} (ha : a ∈ (before b bs ls).bags) :
    Disjoint a.labels (range (keys n ls s)) := by
  apply Set.disjoint_left.mpr
  intro j hj hk
  have h := keysHigh n ls hk
  obtain ⟨l,hl,_,hx⟩ := (hlab.2.2.2.2 _ ha _ h.1).mp hj
  exact h.2 (List.mem_flatMap.mpr ⟨l,hl,hx⟩)

private theorem wing_good {flag : Bool} {L : SignedSums.Factor X s}
    (w : Wing b c X (keys n ls s) flag L) (hlab : (before b bs ls).labelling n) :
    Function.Injective c.label ∧ ∀ i, c.label i < n → c.neg i = false := by
  have good := hlab.1 b.bag List.mem_cons_self
  refine ⟨w.injective good.1 (keysApart hlab List.mem_cons_self),?_⟩
  intro i
  obtain ⟨j|j,rfl⟩ := w.order.symm.surjective i <;> rw [w.inv_lab,w.inv_neg]
  · exact good.2 j.val
  · exact fun h ↦ (h.not_ge (keysHigh n ls (mem_range_self (f := keys n ls s) j)).1).elim

private theorem fit_of_whole {a : ℕ} {atom : Fin b.size → Fin a}
    {N : Matroid (Fin b.size)} (p : Live ls b N) (ha : Atoms b.bag ls atom)
    (hw : Whole atom X) (hinj : Function.Injective b.label) (hl : l ∈ ls) (hi : l.incident b.id) (hn : ¬ goes b X l) :
    slots b l ⊆ (Xᶜ : Finset (Fin b.size)) := by
  obtain ⟨i,hi',hn'⟩ := Set.not_subset.mp hn
  intro j hj
  refine Finset.mem_compl.mpr (fun hx ↦ hn' (hw j i ?_ hx))
  apply (ha.2 j i).mpr
  rcases (p.2.2.2 l hl hi).arity with h|h|h
  · exact (List.not_mem_nil (show b.label i ∈ [] by rw [← List.eq_nil_of_length_eq_zero h]; exact hi')).elim
  · obtain ⟨k,hk⟩ := List.length_eq_one_iff.mp h
    have hi'' : b.label i = k := List.mem_singleton.mp (hk ▸ (show b.label i ∈ l.keys from hi'))
    have hj' : b.label j = k := List.mem_singleton.mp (hk ▸ (show b.label j ∈ l.keys from hj))
    exact .inl (hinj (hj'.trans hi''.symm))
  · exact .inr ⟨l,hl,hi,h,hj,hi'⟩

theorem Routing.make {a : ℕ} {atom : Fin b.size → Fin a}
    {N : Matroid (Fin b.size)} (p : Live ls b N) (ha : Atoms b.bag ls atom)
    (hw : Whole atom X) (hp : (before b bs ls).proper n)
    {L : SignedSums.Factor X s} {R : SignedSums.Factor Xᶜ s}
    (wl : Wing b c X (keys n ls s) false L) (wr : Wing b d Xᶜ (keys n ls s) true R)
    (cl : c.id = b.id) (dr : d.id ∉ (before b bs ls).bags.map Bag.id) :
    Routing n b c d bs ls X (keys n ls s) :=
  ⟨hp.1,hp.2.1,cl,dr,rfl,fun _ ↦ fit_of_whole p ha hw (hp.2.1.1 _ List.mem_cons_self).1,
    wl.labels,wr.labels,wing_good wl hp.2.1,wing_good wr hp.2.1⟩

theorem plug_labels : (plug ls c d g).labels = range g := by
  ext i; simp [Link.labels,plug,newLink,List.mem_ofFn]

theorem plug_count : (plug ls c d g).keys.length = s := by simp [plug,newLink]

namespace Routing

variable (p : Routing n b c d bs ls X g)
include p

theorem apart {a : Bag} (ha : a ∈ (before b bs ls).bags) :
    Disjoint a.labels (range g) := by rw [p.fresh]; exact keysApart p.lab ha

theorem old {l : Link} (hl : l ∈ ls) : Disjoint l.labels (range g) := by
  rw [p.fresh]
  exact Set.disjoint_left.mpr fun _ hx hy ↦
    (keysHigh _ _ hy).2 (List.mem_flatMap.mpr ⟨l,hl,hx⟩)

theorem distinct : d.id ≠ b.id := fun eq ↦ p.right (by simp [before,eq,Node.bag,Node.display])

theorem kept {u : Bag} (hu : u ∈ bs) : u.id ≠ b.id ∧ u.id ≠ d.id := by
  have h := List.mem_map_of_mem (f := Bag.id) hu
  exact ⟨fun he ↦ (List.nodup_cons.mp p.top.2.1).1 (show b.id ∈ bs.map Bag.id from he ▸ h),
    fun he ↦ p.right (List.mem_cons_of_mem _ (he ▸ h))⟩

theorem rerouted (l : Link) :
    reroutes [b.bag] [c.bag,d.bag] l (route b X d.id l) := by
  have h (i : ℕ) : if i ∈ [b.bag].map Bag.id then send b X d.id l i ∈ [c.bag,d.bag].map Bag.id
      else send b X d.id l i = i := by
    simp only [List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false,
      show b.bag.id = b.id from rfl,show c.bag.id = c.id from rfl,show d.bag.id = d.id from rfl,p.left]
    unfold send
    split_ifs <;> grind
  exact ⟨rfl,rfl,h _,h _⟩

theorem end_left (l : Link) :
    (route b X d.id l).incident c.id ↔ l.incident b.id ∧ goes b X l := by
  have := p.distinct
  simp only [route,Link.incident,send,p.left]
  split_ifs <;> grind

theorem end_right (hl : l ∈ ls) :
    (route b X d.id l).incident d.id ↔ l.incident b.id ∧ ¬ goes b X l := by
  have edge := p.top.2.2.2.1 l hl
  have hl' : d.id ≠ l.left := fun he ↦ p.right (he.symm ▸ edge.1)
  have hr' : d.id ≠ l.right := fun he ↦ p.right (he.symm ▸ edge.2.1)
  simp only [route,Link.incident,send]
  split_ifs <;> grind

theorem end_kept {u : Bag} (hu : u ∈ bs) (l : Link) :
    (route b X d.id l).incident u.id ↔ l.incident u.id := by
  obtain ⟨ha,hb⟩ := p.kept hu
  simp only [route,Link.incident,send]
  split_ifs <;> grind

theorem copies {u : Bag} (hu : u ∈ bs) :
    keep ls (fork b c d bs ls X g).links u.id := by
  intro k hk hi
  rcases List.mem_cons.mp hk with rfl|hm
  · obtain ⟨ha,hb⟩ := p.kept hu
    exact (hi.elim (fun he ↦ ha (he.trans p.left)) hb).elim
  · obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hm
    exact ⟨l,hl,(p.end_kept hu l).mp hi,rfl⟩

noncomputable def layout :
    GroupOptimization.StarRefinement.Layout (before b bs ls) (fork b c d bs ls X g) [b.bag] [c.bag,d.bag] [] [plug ls c d g] :=
  GroupOptimization.StarRefinement.Layout.mk bs ls (ls.map (route b X d.id)) (List.Perm.refl _) (List.Perm.refl _)
    (List.Perm.refl _) (List.Perm.refl _) (by
      suffices ∀ ks : List Link, List.Forall₂ (reroutes [b.bag] [c.bag,d.bag]) ks
          (ks.map (route b X d.id)) from this _
      intro ks
      induction ks with
      | nil => exact .nil
      | cons k ks ih => exact .cons (p.rerouted k) ih)

omit p in
theorem internal : InternalEnds [c.bag,d.bag] [plug ls c d g] := by
  intro k hk
  obtain rfl := List.mem_singleton.mp hk
  exact ⟨List.mem_cons_self,List.mem_cons_of_mem _ List.mem_cons_self⟩

theorem topology : (fork b c d bs ls X g).topology := by
  apply GroupOptimization.StarRefinement.Layout.topology p.layout p.top ⟨_,List.mem_cons_self⟩ ⟨_,List.mem_cons_self⟩
    c.id _ (internal_nil _) internal _ _ rfl
  · intro i hi
    rcases List.mem_cons.mp hi with rfl|hi
    · exact joined_self _ _
    obtain rfl := List.mem_singleton.mp hi
    exact joined_link (l := plug ls c d g) List.mem_cons_self
  · change (c.id :: d.id :: bs.map Bag.id).Nodup
    rw [p.left]
    obtain ⟨ha,hb⟩ := List.nodup_cons.mp p.top.2.1
    exact List.nodup_cons.mpr ⟨fun h ↦ (List.mem_cons.mp h).elim p.distinct.symm ha,
      List.nodup_cons.mpr ⟨fun h ↦ p.right (List.mem_cons_of_mem _ h),hb⟩⟩
  · change (nextLabel (ls.map Link.id) :: (ls.map (route b X d.id)).map Link.id).Nodup
    rw [List.map_map]
    exact List.nodup_cons.mpr ⟨fun h ↦ (lt_irrefl _ (nextLabel_gt (ls := ls.map Link.id) h)),
      p.top.2.2.1⟩

theorem high {a} (ha : a ∈ range g) : n ≤ a := by
  rw [p.fresh] at ha
  exact (keysHigh n ls ha).1

theorem distinctKeys : ((fork b c d bs ls X g).links.flatMap Link.keys).Nodup := by
  change ((List.ofFn g) ++ (ls.map (route b X d.id)).flatMap Link.keys).Nodup
  rw [List.flatMap_map]
  refine List.nodup_append'.mpr ⟨List.nodup_ofFn.mpr g.injective,p.lab.2.2.1,?_⟩
  intro a ha hb
  obtain ⟨l,hl,he⟩ := List.mem_flatMap.mp hb
  exact Set.disjoint_left.mp (p.old hl) he (List.mem_ofFn.mp ha)

theorem virtual_bound : ∀ l ∈ (fork b c d bs ls X g).links, ∀ a ∈ l.keys, n ≤ a := by
  intro k hk a ha
  rcases List.mem_cons.mp hk with rfl|hk
  · exact p.high (List.mem_ofFn.mp ha)
  · obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hk
    exact p.lab.2.2.2.1 l hl a ha

theorem unique_real (a : Fin n) : ∃! u, u ∈ (fork b c d bs ls X g).bags ∧ a.val ∈ u.labels := by
  have hn : a.val ∉ range g := fun ha ↦ a.isLt.not_ge (p.high ha)
  have hsubL : a.val ∈ c.bag.labels ↔ a.val ∈ b.label '' (X : Set (Fin b.size)) := by
    rw [p.labL,mem_union,or_iff_left hn]
  have hsubR : a.val ∈ d.bag.labels ↔ a.val ∈ b.label '' ((Xᶜ : Finset (Fin b.size)) : Set _) := by
    rw [p.labR,mem_union,or_iff_left hn]
  have union : a.val ∈ b.bag.labels ↔ a.val ∈ c.bag.labels ∨ a.val ∈ d.bag.labels := by
    rw [hsubL,hsubR]
    constructor
    · rintro ⟨i,hi⟩
      by_cases h : i ∈ X
      · exact .inl ⟨i,h,hi⟩
      · exact .inr ⟨i,Finset.mem_compl.mpr h,hi⟩
    · rintro (⟨i,_,he⟩|⟨i,_,he⟩) <;> exact ⟨i,he⟩
  have ex : ¬ (a.val ∈ c.bag.labels ∧ a.val ∈ d.bag.labels) := by
    rintro ⟨hl,hr⟩
    obtain ⟨i,hi,hh⟩ := hsubL.mp hl
    obtain ⟨j,hj,h⟩ := hsubR.mp hr
    obtain rfl : i = j := (p.lab.1 b.bag List.mem_cons_self).1 (hh.trans h.symm)
    exact Finset.mem_compl.mp hj hi
  obtain ⟨u,⟨hu,ha⟩,uniq⟩ := p.lab.2.1 a
  rcases List.mem_cons.mp hu with rfl|hu
  · have none {v} (hv : v ∈ bs) (h : a.val ∈ v.labels) : False :=
      (p.kept hv).1 (congrArg Bag.id (uniq v ⟨List.mem_cons_of_mem _ hv,h⟩))
    rcases union.mp ha with hl|hr
    · refine ⟨c.bag,⟨List.mem_cons_self,hl⟩,?_⟩
      rintro v ⟨hv,h⟩
      rcases List.mem_cons.mp hv with rfl|hv
      · rfl
      rcases List.mem_cons.mp hv with rfl|hv
      · exact (ex ⟨hl,h⟩).elim
      · exact (none hv h).elim
    · refine ⟨d.bag,⟨.tail _ List.mem_cons_self,hr⟩,?_⟩
      rintro v ⟨hv,h⟩
      rcases List.mem_cons.mp hv with rfl|hv
      · exact (ex ⟨h,hr⟩).elim
      rcases List.mem_cons.mp hv with rfl|hv
      · rfl
      · exact (none hv h).elim
  · have hn' : a.val ∉ b.bag.labels := fun h ↦ (p.kept hu).1
      (congrArg Bag.id (uniq _ ⟨List.mem_cons_self,h⟩).symm)
    refine ⟨u,⟨.tail _ (.tail _ hu),ha⟩,?_⟩
    rintro v ⟨hv,h⟩
    rcases List.mem_cons.mp hv with rfl|hv
    · exact (hn' (union.mpr (.inl h))).elim
    rcases List.mem_cons.mp hv with rfl|hv
    · exact (hn' (union.mpr (.inr h))).elim
    · exact uniq _ ⟨.tail _ hv,h⟩

theorem virtual (u : Bag) (hu : u ∈ (fork b c d bs ls X g).bags) (a : ℕ) (ha : n ≤ a) :
    a ∈ u.labels ↔ ∃ l ∈ (fork b c d bs ls X g).links, l.incident u.id ∧ a ∈ l.keys := by
  have hit {l : Link} (hl : l ∈ ls) (hi : l.incident b.id) (hk : a ∈ l.keys) :
      ∃ i, b.label i = a ∧ i ∈ slots b l := by
    obtain ⟨i,hi'⟩ := (p.lab.2.2.2.2 b.bag List.mem_cons_self a ha).mpr ⟨l,hl,hi,hk⟩
    exact ⟨i,hi',show b.bag.label i ∈ l.keys by rw [hi']; exact hk⟩
  have pre {i} (hi : b.label i = a) : ∃ l ∈ ls, l.incident b.id ∧ a ∈ l.keys ∧ i ∈ slots b l := by
    obtain ⟨l,hl,hj,hk⟩ := (p.lab.2.2.2.2 b.bag List.mem_cons_self a ha).mp ⟨i,hi⟩
    exact ⟨l,hl,hj,hk,show b.label i ∈ l.keys by rw [hi]; exact hk⟩
  have fresh : a ∈ (plug ls c d g).keys ↔ a ∈ range g := List.mem_ofFn
  have routed (i : ℕ) :
      (∃ l ∈ (fork b c d bs ls X g).links, l.incident i ∧ a ∈ l.keys) ↔
        ((i = c.id ∨ i = d.id) ∧ a ∈ range g) ∨
          ∃ l ∈ ls, (route b X d.id l).incident i ∧ a ∈ l.keys := by
    simp only [fork,after,List.mem_cons,or_and_right,exists_or,exists_eq_left,
      fresh]
    rw [← or_and_right]
    apply or_congr Iff.rfl
    constructor
    · rintro ⟨q,hq,hi,hk⟩
      obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hq
      exact ⟨l,hl,hi,hk⟩
    · rintro ⟨l,hl,hi,hk⟩
      exact ⟨_,List.mem_map_of_mem hl,hi,hk⟩
  rw [routed]
  rcases List.mem_cons.mp hu with rfl|hu
  · rw [p.labL]
    constructor
    · rintro (⟨i,hx,hi⟩|hf)
      · obtain ⟨l,hl,hj,hk,hm⟩ := pre hi
        have h : goes b X l := by
          by_contra hd
          exact Finset.mem_compl.mp (p.fit l hl hj hd hm) hx
        exact .inr ⟨l,hl,(p.end_left l).mpr ⟨hj,h⟩,hk⟩
      · exact .inl ⟨.inl rfl,hf⟩
    · rintro (⟨_,hf⟩|⟨l,hl,hi,hk⟩)
      · exact .inr hf
      · obtain ⟨hi',hx⟩ := (p.end_left l).mp hi
        obtain ⟨i,he,h⟩ := hit hl hi' hk
        exact .inl ⟨i,hx h,he⟩
  rcases List.mem_cons.mp hu with rfl|hu
  · rw [p.labR]
    constructor
    · rintro (⟨i,hx,hi⟩|hf)
      · obtain ⟨l,hl,hj,hk,hm⟩ := pre hi
        exact .inr ⟨l,hl,(p.end_right hl).mpr ⟨hj,fun h ↦ Finset.mem_compl.mp hx (h hm)⟩,hk⟩
      · exact .inl ⟨.inr rfl,hf⟩
    · rintro (⟨_,hf⟩|⟨l,hl,hi,hk⟩)
      · exact .inr hf
      · obtain ⟨hi',hx⟩ := (p.end_right hl).mp hi
        obtain ⟨i,he,h⟩ := hit hl hi' hk
        exact .inl ⟨i,p.fit l hl hi' hx h,he⟩
  · obtain ⟨hb,hd⟩ := p.kept hu
    rw [p.lab.2.2.2.2 u (List.mem_cons_of_mem _ hu) a ha]
    simp only [before,p.left,hb,hd,p.end_kept hu,false_or,false_and]

theorem labelling : (fork b c d bs ls X g).labelling n := by
  refine ⟨?_,p.unique_real,p.distinctKeys,p.virtual_bound,p.virtual⟩
  intro u hu
  rcases List.mem_cons.mp hu with rfl|hu
  · exact p.goodL
  rcases List.mem_cons.mp hu with rfl|hu
  · exact p.goodR
  exact p.lab.1 u (List.mem_cons_of_mem _ hu)

theorem patch (hz : TraceEq b c d ℤ) (hf : TraceEq b c d (ZMod 2))
    {L : SignedSums.Factor X s} {R : SignedSums.Factor Xᶜ s}
    (wl : Wing b c X g false L) (wr : Wing b d Xᶜ g true R) :
    Patch n (before b bs ls) (fork b c d bs ls X g) [b.bag] [c.bag,d.bag] [] [plug ls c d g] :=
  GroupOptimization.StarRefinement.Layout.patch p.layout p.topology p.labelling
    (child_boundary wl wr (p.apart List.mem_cons_self) plug_labels) hz.patch hf.patch

end Routing
end Routing

section StepSplit

open SignedSums StarRefinement BinaryMatroids

variable {n s h : ℕ} {b c d : Node} {bs : List Bag} {ls ks : List Link}
    {N : Matroid (Fin b.size)} {X : Finset (Fin b.size)} {g : Fin s ↪ ℕ}
    {flag : Bool} {k : Link} {L : Factor X s} {F : Matroid (↥X ⊕ Fin s)}

def Follows (b c : Node) (ls ks : List Link) (X : Finset (Fin b.size)) (k : Link) : Prop :=
  ∀ l ∈ ks, l.incident c.id → l = k ∨
    ∃ j ∈ ls, j.incident b.id ∧ slots b j ⊆ X ∧ l.keys = j.keys

theorem Routing.follows (p : Routing n b c d bs ls X g) :
    Follows b c ls (fork b c d bs ls X g).links X (plug ls c d g) ∧
    Follows b d ls (fork b c d bs ls X g).links Xᶜ (plug ls c d g) := by
  constructor
  · intro l hl hi
    rcases List.mem_cons.mp hl with h|hl
    · exact .inl h
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hl
    exact .inr ⟨j,hj,((p.end_left j).mp hi).1,((p.end_left j).mp hi).2,rfl⟩
  · intro l hl hi
    rcases List.mem_cons.mp hl with h|hl
    · exact .inl h
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hl
    obtain ⟨hi',hn⟩ := (p.end_right hj).mp hi
    exact .inr ⟨j,hj,hi',p.fit j hj hi' hn,rfl⟩

theorem TraceEq.flip {K : Type} [CommRing K] (t : TraceEq b c d K) : TraceEq b d c K := by
  intro x
  rw [t x]
  simp only [patchTrace,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]
  simp only [and_comm (a := c.bag.allows _)]

theorem Born.live (w : Born b c X g flag L F) (p : FactorRep b h X N L F)
    (live : Live ls b N) (ed : EndData c w.mat k)
    (he : k.labels = range g) (hl : k.keys.length = s)
    (front : Follows b c ls ks X k) (hs : s = arity h)
    (bound : ∀ l ∈ ls, l.incident b.id → l.keys.length ≤ s)
    (old : ∀ l ∈ ls, Disjoint l.labels (range g)) (other : OutsideFresh k b d)
    (safe : ∀ l, slots b l ⊆ X → Disjoint l.labels (range g) → Disjoint l.labels d.bag.labels)
    (same : s = 3 → SameLine c.bag d.bag k) (t : TraceEq b c d ℤ) :
    Live ks c w.mat := by
  refine ⟨w.tu,w.rep,by have := ed.room; omega,?_⟩
  intro l hm hi
  rcases front l hm hi with rfl|⟨j,hj,hj',hsub,eq⟩
  · exact ed
  apply EndData.rekey _ eq
  apply w.inherited p (live.2.2.2 j hj hj') ed hl hs (bound j hj hj') live.2.1.1 (old _ hj) hsub
  intro h3 x hx h
  apply clear_fresh (w.toWing.outside he) other (same h3) h _ (t x).mp
  exact fun i hi ↦ hx i (fun hj' ↦ Set.disjoint_left.mp (safe j hsub (old j hj)) hj' hi)

theorem split_live (p : Routing n b c d bs ls X g) (q : Factorization b N h X s)
    (o : OrderCut b N h X s) (live : Live ls b N)
    (bound : ∀ l ∈ ls, l.incident b.id → l.keys.length ≤ s)
    (wl : Born b c X g false q.L q.F) (wr : Born b d Xᶜ g true q.R q.G)
    (t : TraceEq b c d ℤ) :
    Live (fork b c d bs ls X g).links c wl.mat ∧
    Live (fork b c d bs ls X g).links d wr.mat := by
  let k := plug ls c d g
  have he : k.labels = range g := plug_labels
  have hk : k.keys.length = s := plug_count
  have hb : Function.Injective b.label := (p.lab.1 b.bag List.mem_cons_self).1
  have hd := p.apart (a := b.bag) List.mem_cons_self
  have sz : Sized (b := b) N h s := ⟨o.max,o.count,o.prior⟩
  have el := wl.fresh_end q.left sz o.smallL hd he hk
  have er := wr.fresh_end q.right sz o.smallR hd he hk
  have same (h3 : s = 3) : SameLine c.bag d.bag k := by
    intro x hx
    exact (wl.plain hb hd he hk el h3 x hx).trans (wr.plain hb hd he hk er h3 x hx).symm
  refine ⟨wl.live q.left live el he hk p.follows.1 o.count bound (fun _ ↦ p.old)
      (wr.toWing.outside he) (fun _ ↦ wr.toWing.other) same t,
    wr.live q.right live er he hk p.follows.2 o.count bound (fun _ ↦ p.old)
      (wl.toWing.outside he) ?_ (fun hs x hx ↦ (same hs x hx).symm) t.flip⟩
  intro l sub hdis
  rw [wl.toWing.labels,Set.disjoint_union_right]
  refine ⟨Set.disjoint_left.mpr ?_,hdis⟩
  rintro _ ha ⟨i,hi,rfl⟩
  exact Finset.mem_compl.mp (sub ha) hi

def nextId (b : Node) (bs : List Bag) := nextLabel (b.id :: bs.map Bag.id)

noncomputable def Factorization.leftChild (q : Factorization b N h X s) (n : ℕ) (ls : List Link) :=
  newNode b q.L q.left.1 (keys n ls s) false b.id

noncomputable def Factorization.rightChild (q : Factorization b N h X s) (n : ℕ) (ls : List Link)
    (bs : List Bag) := newNode b q.R q.right.1 (keys n ls s) true (nextId b bs)

noncomputable def Factorization.step (q : Factorization b N h X s) (n : ℕ) (rest : List Node)
    (closed : List Bag) (ls : List Link) : Stage :=
  let bs := rest.map Node.bag ++ closed
  let c := q.leftChild n ls
  let d := q.rightChild n ls bs
  ⟨c :: d :: rest,closed,(fork b c d bs ls X (keys n ls s)).links⟩

def Stage.Pending (w : Stage) : Prop :=
  ∀ b ∈ w.pending, ∃ N, Live w.links b N

def Stage.Good {r n : ℕ} (w : Stage) (A : Mat ℤ r n) (M : Matroid (Fin n)) : Prop :=
  w.tree.decomposes A M ∧ w.Pending ∧ ∀ u ∈ w.closed, Backed w.links u

theorem start_good {r : ℕ} {A : Mat ℤ r n} {M : Matroid (Fin n)} (hn : 1 ≤ n)
    (tu : TotallyUnimodular A) (hm : RepresentsAll A M) :
    (start (normalize A tu)).Good A M := by
  refine ⟨initial_stage tu hm,?_,by simp [start]⟩
  intro c hc
  obtain rfl : c = root (normalize A tu) := List.mem_singleton.mp hc
  exact ⟨_,normalize_tu tu,(normalize A tu).rep hm,by rw [root_size]; omega,by simp [start]⟩

open private internal_nil from GroupOptimization.TU.StarRefinement in
theorem Factorization.install {r a : ℕ} {A : Mat ℤ r n} {M : Matroid (Fin n)}
    {rest : List Node} {closed : List Bag} {atom : Fin b.size → Fin a}
    (q : Factorization b N h X s) (o : OrderCut b N h X s)
    (good : Stage.Good ⟨b :: rest,closed,ls⟩ A M) (live : Live ls b N)
    (ha : Atoms b.bag ls atom) (hw : Whole atom X)
    (bound : ∀ l ∈ ls, l.incident b.id → l.keys.length ≤ s) :
    let w : Stage := ⟨b :: rest,closed,ls⟩
    let u := q.step n rest closed ls
    Split n h w u b rest X ∧ u.Good A M ∧
      ∀ v ∈ closed, keep ls u.links v.id := by
  let bs := rest.map Node.bag ++ closed
  let g := keys n ls s
  let c := q.leftChild n ls
  let d := q.rightChild n ls bs
  let U := fork b c d bs ls X g
  have ht : (before b bs ls).decomposes A M := good.1
  let wl : Born b c X g false q.L q.F := q.left.born g false b.id
  let wr : Born b d Xᶜ g true q.R q.G := q.right.born g true (nextId b bs)
  have dr : d.id ∉ (before b bs ls).bags.map Bag.id :=
    fun h ↦ lt_irrefl _ (nextLabel_gt (ls := b.id :: bs.map Bag.id) h)
  have p := Routing.make live ha hw ht.1 wl.toWing wr.toWing rfl dr
  have hd := p.apart (a := b.bag) List.mem_cons_self
  have tz := child_traces_int wl.toWing wr.toWing hd q.int
  have tf := child_traces wl.toWing wr.toWing hd bit_rule q.bit
  have pat := p.patch tz tf wl.toWing wr.toWing
  obtain ⟨hl,hr⟩ := split_live p q o live bound wl wr tz
  have hrest (u) (hu : u ∈ rest) : ∃ Q, Live U.links u Q := by
    obtain ⟨Q,hh⟩ := good.2.1 u (.tail _ hu)
    exact ⟨Q,hh.of_keep (p.copies (u := u.bag) (List.mem_append_left _ (List.mem_map_of_mem hu)))⟩
  have cop (v) (hv : v ∈ closed) : keep ls U.links v.id := p.copies (List.mem_append_right _ hv)
  have hc (v) (hv : v ∈ closed) := (good.2.2 v hv).of_keep (cop v hv)
  have done : U.decomposes A M := by
    apply patch_decomp pat ht (internal_nil _) Routing.internal
    intro v hv
    rcases List.mem_cons.mp hv with rfl|hv
    · exact hl.backed p.labelling List.mem_cons_self
    rcases List.mem_cons.mp hv with rfl|hv
    · exact hr.backed p.labelling (.tail _ List.mem_cons_self)
    rcases List.mem_append.mp hv with h|h
    · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp h
      exact (hrest u hu).choose_spec.backed p.labelling (.tail _ (.tail _ hv))
    exact hc v h
  refine ⟨⟨c,d,plug ls c d g,rfl,rfl,rfl,rfl,plug_count.trans o.count,
    wl.toWing.child o.smallR hd plug_labels plug_count q.left.2.2.1,?_,pat⟩,
    ⟨done,?_,hc⟩,cop⟩
  · have hc' := wr.toWing.child (by simpa using o.smallL) hd
      (plug_labels (ls := ls) (c := c) (d := d)) plug_count q.right.2.2.1
    simpa only [Finset.coe_compl] using hc'
  · intro u hu
    rcases List.mem_cons.mp hu with rfl|hu
    · exact ⟨_,hl⟩
    rcases List.mem_cons.mp hu with rfl|hu
    · exact ⟨_,hr⟩
    exact hrest _ hu

end StepSplit

section Close

open StarRefinement SignedSums TableauTests BinaryMatroids
open GraphicMatroids
open private kernel_unique from GroupOptimization.Matroid.TutteGraphic
open Decomposition
open private full_minor_iff full_card from GroupOptimization.Matroid.SeymourDecomp

def ClosedDisplay (ls : List Link) (b : Bag) : Prop :=
  match b.rep with
  | .graphic _ G => Loopless G ∧ ∀ l ∈ ls, l.incident b.id → l.keys.length = 3 →
      DirectedTriangle G (b.label ⁻¹' l.labels)
  | .cographic _ H => H.Connected ∧ Loopless H ∧
      (∀ l ∈ ls, l.incident b.id → l.keys.length = 3 →
        ∃ M, b.represents M ∧ GoodSimplification M)
  | .matrix _ B => TotallyUnimodular B ∧
      (∃ M cls, RepresentsAll B M ∧ ParallelR10 M cls) ∧
      ∀ l ∈ ls, l.incident b.id → l.keys.length ≤ 1

def Stage.Valid {r n : ℕ} (w : Stage) (A : Mat ℤ r n) (M : Matroid (Fin n)) : Prop :=
  w.Good A M ∧ ∀ a ∈ w.closed, ClosedDisplay w.links a

theorem ClosedDisplay.keep {ls ks : List Link} {a : Bag} (h : ClosedDisplay ls a)
    (copy : keep ls ks a.id) : ClosedDisplay ks a := by
  unfold ClosedDisplay at h ⊢
  cases e : a.rep <;> rw [e] at h
  · obtain ⟨hl,ht⟩ := h
    refine ⟨hl,fun k hk hi h3 ↦ ?_⟩
    obtain ⟨l,hl,hi,he⟩ := copy _ hk hi
    rw [link_eq he]
    exact ht _ hl hi ((congrArg List.length he.symm).trans h3)
  · refine ⟨h.1,h.2.1,fun k hk hi h3 ↦ ?_⟩
    obtain ⟨l,hl,hi,he⟩ := copy _ hk hi
    exact h.2.2 _ hl hi ((congrArg List.length he.symm).trans h3)
  · refine ⟨h.1,h.2.1,fun k hk hi ↦ ?_⟩
    obtain ⟨l,hl,hi,he⟩ := copy _ hk hi
    rw [he]; exact h.2.2 _ hl hi

theorem Stage.Valid.promise {r n} {A : Mat ℤ r n} {M : Matroid (Fin n)} {w : Stage}
    (good : w.Valid A M) (done : w.pending = []) : w.tree.inputPromise := by
  intro b hb hm
  have hu := good.2 b (by simpa [Stage.tree,done] using hb)
  obtain ⟨hc,l,hl,hi,h3⟩ := hm
  unfold Bag.isCographic at hc
  unfold ClosedDisplay at hu
  cases e : b.rep <;> rw [e] at hc hu
  · contradiction
  · exact ⟨_,_,rfl,hu.1,hu.2.1,hu.2.2 _ hl hi h3⟩
  · contradiction

private theorem good_simplification {e : ℕ} {M : Matroid (Fin e)} (hr : Regular M)
    (hd : Reduced M) (hn : 2 ≤ M.E.ncard) (ng : ¬ Graphic M) :
    GoodSimplification M := by
  obtain ⟨⟨S,hs⟩,simp⟩ := TableauTests.main.2.1.2 _ M hr hd
  have gm := (simplification_obstructions hd.1 hn hs hr).1 ng
  have size : 4 ≤ S.ncard := by
    obtain ⟨K,hK,_⟩ := GraphicMatroids.main.1 _ _ k5
    obtain ⟨L,hL,_⟩ := GraphicMatroids.main.1 _ _ k33
    have rs : Regular (M.restrict S) := regular_minor hr ⟨∅,M.E \ S,
      by rw [Matroid.contract_empty,Matroid.delete_eq_restrict,sdiff_sdiff_cancel_left hs.1]⟩
    have hr' := (GraphicMatroids.main.2.2.2 K L hK hL _ _ rs).1
    by_contra! ht
    apply gm
    apply hr'.mpr
    have no {k : ℕ} {R : Matroid (Fin k)} (he : R.E = univ) (h4 : 4 ≤ k) :
        ¬ HasMinorCopy (M.restrict S) R := by
      intro hm
      obtain ⟨f,hf⟩ := (full_minor_iff he).mp hm
      have le : (R.mapEmbedding f).E.ncard ≤ S.ncard := ncard_le_ncard hf.subset
      rw [full_card he,Fintype.card_fin] at le
      omega
    exact ⟨no (R := K.dual) hK.1 (by decide),no (R := L.dual) hL.1 (by decide)⟩
  exact ⟨S,hs.1,size,(simp S hs).2.2 size,hs.2⟩

variable {n a e v : ℕ} {b : Node} {ls : List Link} {N : Matroid (Fin b.size)}
    {d : Display b.size}

structure Presentation (b : Node) (N : Matroid (Fin b.size)) (ls : List Link)
    (d : Display b.size) : Prop where
  rep : (b.display d).represents N
  int : ∀ x : ℕ → ℤ, b.bag.allows x ↔ (b.display d).allows x
  bit : ∀ x : ℕ → ZMod 2, b.bag.allows x ↔ (b.display d).allows x
  closed : ClosedDisplay ls (b.display d)

private theorem same_bits {r s : ℕ} {A : Mat ℤ r e} {B : Mat ℤ s e} {Q : Matroid (Fin e)}
    (ta : TotallyUnimodular A) (tb : TotallyUnimodular B)
    (ha : RepresentsAll A Q) (hb : RepresentsAll B Q) (z : Fin e → ZMod 2) :
    A.map (Int.castRingHom (ZMod 2)) *ᵥ z = 0 ↔ B.map (Int.castRingHom (ZMod 2)) *ᵥ z = 0 := by
  have hk := kernel_unique ha.1 ((tuReduction _ _ ta Q).mp ha.2) ((tuReduction _ _ tb Q).mp hb.2)
  exact Set.ext_iff.mp (congrArg (fun U : Submodule (ZMod 2) (Fin e → ZMod 2) ↦ (U : Set (Fin e → ZMod 2))) hk) z

def Tensions {e r : ℕ} (A : Mat ℤ r e) (H : Graph v e) : Prop :=
  ∀ z : Fin e → ℤ, A *ᵥ z = 0 ↔
    ∃ p : Fin v → ℤ, ∀ i, z i = p (H.head i) - p (H.tail i)

private theorem tension_bits {B : Mat ℤ a e} {H : Graph v (a+e)}
    (ht : Tensions (tableau B) H) (z : Fin (a+e) → ZMod 2) :
    (tableau B).map (Int.castRingHom (ZMod 2)) *ᵥ z = 0 ↔
      ∃ p : Fin v → ZMod 2, ∀ i, z i = p (H.head i) - p (H.tail i) := by
  rw [← table_lift]
  constructor
  · rintro ⟨y,hy,he⟩
    obtain ⟨p,hp⟩ := (ht y).mp hy
    refine ⟨fun i ↦ (p i : ZMod 2),fun i ↦ ?_⟩
    rw [← he i,hp,Int.cast_sub]
  · rintro ⟨p,hp⟩
    let q (i : Fin v) := ((p i).val : ℤ)
    exact ⟨fun i ↦ q (H.head i) - q (H.tail i),(ht _).mpr ⟨q,fun _ ↦ rfl⟩,
      fun i ↦ by simp [q,hp]⟩

theorem presentation_graph {G : Graph v b.size} (p : Live ls b N) (hl : Loopless G)
    (rep : RepresentsAll G.incidence N)
    (ker : ∀ z, tableau b.B *ᵥ z = 0 ↔ G.incidence *ᵥ z = 0)
    (dir : ∀ l ∈ ls, l.incident b.id → l.keys.length = 3 →
      DirectedTriangle G (slots b l)) :
    Presentation b N ls (.graphic v G) := by
  refine ⟨⟨rep.1,rep.2⟩,?_,?_,hl,dir⟩
  · intro x
    rw [int_rule]
    change _ ↔ G.incidence.map (Int.castRingHom ℤ) *ᵥ localVector b x = 0
    simpa using ker (localVector b x)
  · intro x
    exact (bit_rule b x).trans (same_bits p.1 (Polyhedra.incidence_tu G) p.2.1 rep _)

theorem presentation_cograph {H : Graph v b.size} (p : Live ls b N)
    (hc : H.Connected) (hl : Loopless H) (rep : RepresentsAll H.incidence N.dual)
    (ker : Tensions (tableau b.B) H)
    (gs : ∀ l ∈ ls, l.incident b.id → l.keys.length = 3 → GoodSimplification N) :
    Presentation b N ls (.cographic v H) := by
  have hr : (b.display (.cographic v H)).represents N := ⟨p.2.1.1,rep.2⟩
  refine ⟨hr,?_,?_,hc,hl,fun l hm hi h3 ↦ ⟨N,hr,gs _ hm hi h3⟩⟩
  · intro x
    apply (int_rule b x).trans
    apply Iff.trans _ (ker (localVector b x))
    simp
  · intro x
    exact (bit_rule b x).trans (tension_bits ker _)

open private label_preimage_size from GroupOptimization.TU.StarRefinement in
theorem graphic_ok {T : SumTree} (p : Live T.links b N) (hlab : T.labelling n)
    (hb : b.bag ∈ T.bags) {G : TreePaths.TreeEdges b.r} {P : TreePaths.ColumnPairs b.r b.s}
    (gd : GraphicDisplay b.B N G P) :
    Presentation b N T.links (.graphic _ (appendGraph G P)) := by
  obtain ⟨_,hl,rep,ker,dir⟩ := gd
  apply presentation_graph p hl rep ker
  intro l h hi h3
  have ed := p.2.2.2 l h hi
  have hs := (label_preimage_size hlab hb h hi).trans h3
  have hp := (ed.triple h3).2.1
  exact dir _ hs (pos_triangle p.2.1 p.1 (ed.level.1 (by omega)) hs hp) hp

theorem cographic_ok (p : Live ls b N) (red : Reduced N) (hn : 2 ≤ b.size)
    (ng : ¬ Graphic N) {G : TreePaths.TreeEdges b.s} {P : TreePaths.ColumnPairs b.s b.r}
    (gd : CographicDisplay b.B N G P) :
    Presentation b N ls (.cographic _ (appendGraph P G)) := by
  obtain ⟨hc,hl,rep,ker⟩ := gd
  apply presentation_cograph p hc hl rep ker
  intro _ _ _ _
  exact good_simplification ⟨_,_,p.1,p.2.1.2⟩ red
    (by rw [p.2.1.1,ncard_univ,Nat.card_fin]; exact hn) ng

open private label_preimage_size from GroupOptimization.TU.StarRefinement in
theorem matrix_ok {T : SumTree} (p : Live T.links b N) (hlab : T.labelling n)
    (hb : b.bag ∈ T.bags) {cls} (par : ParallelR10 N cls) :
    Presentation b N T.links (.matrix _ (tableau b.B)) := by
  refine ⟨node_rep (c := b) p.1 p.2.1,fun _ ↦ Iff.rfl,fun _ ↦ Iff.rfl,
    p.1,⟨N,cls,p.2.1,par⟩,?_⟩
  intro l hm hi
  have ed := p.2.2.2 l hm hi
  rcases ed.arity with h|h|h
  · omega
  · omega
  have hs := (label_preimage_size hlab hb hm hi).trans h
  exact (par.no_triangle (pos_triangle p.2.1 p.1 (ed.level.1 (by omega)) hs
    (ed.triple h).2.1) hs).elim

def oneEdge (n : ℕ) : Graph 2 n := ⟨fun _ ↦ 0,fun _ ↦ 1⟩

theorem one_loopless : Loopless (oneEdge n) := fun _ ↦ by change (0 : Fin 2) ≠ 1; decide

private theorem one_connected (hn : n = 1) : (oneEdge n).Connected := by
  subst n
  have h : (oneEdge 1).joined univ 0 1 := .rel _ _ ⟨0,mem_univ _,rfl,rfl⟩
  intro i j
  fin_cases i <;> fin_cases j
  · exact .refl _
  · exact h
  · exact .symm _ _ h
  · exact .refl _

private theorem one_rep {Q : Matroid (Fin n)} (hn : n = 1) (hq : Q.E = univ)
    (hi : Q.Indep Q.E) : RepresentsAll (oneEdge n).incidence Q := by
  subst n
  let G := oneEdge 1
  let B := G.incidence.map (Int.castRingHom ℚ)
  have hli : LinearIndepOn ℚ B.col Q.E := by
    have he : Q.E = {0} := by rw [hq]; ext i; fin_cases i; simp
    rw [he,linearIndepOn_singleton_iff]
    intro eq
    have hh := congrFun eq 1
    norm_num [B,G,oneEdge,Matrix.col,Polyhedra.Digraph.incidence] at hh
  exact ⟨hq,fun _ hs ↦ iff_of_true (hi.subset hs) (hli.mono hs)⟩

private theorem free_kernel {Q : Matroid (Fin n)} {P : Mat ℤ a n}
    (p : RepresentsAll P Q) (hi : Q.Indep Q.E) (z : Fin n → ℤ) :
    P *ᵥ z = 0 ↔ z = 0 := by
  refine ⟨fun h ↦ supported_zero p hi (fun i hn ↦ (hn (p.1.symm ▸ mem_univ _)).elim) h,
    fun h ↦ by rw [h,Matrix.mulVec_zero]⟩

theorem table_rank (p : Live ls b N) : rank N N.E = b.r := by
  rw [BinaryMatroids.rank_columns p.2.1.2 Subset.rfl,p.2.1.1,image_univ,← Matrix.rank_eq_finrank_span_cols]
  exact (table_rows _ p.1).2

theorem single_one (p : Live ls b N) (hn : b.size = 1) (hr : b.r = 1) :
    Presentation b N ls (.graphic 2 (oneEdge b.size)) := by
  have hi : N.Indep N.E := by
    rw [indep_iff_rank,table_rank p,p.2.1.1,ncard_univ,Nat.card_fin,hn,hr]
  have rep := one_rep hn p.2.1.1 hi
  apply presentation_graph p one_loopless rep
  · intro z
    exact (free_kernel p.2.1 hi z).trans (free_kernel rep hi z).symm
  · intro l hl h h3
    have := (p.2.2.2 _ hl h).room
    omega

private theorem one_tension (hn : n = 1) (z : Fin n → ℤ) :
    ∃ p : Fin 2 → ℤ, ∀ i, z i = p ((oneEdge n).head i) - p ((oneEdge n).tail i) := by
  subst n
  refine ⟨![0,z 0],fun i ↦ ?_⟩
  fin_cases i
  simp [oneEdge]

theorem single_zero (p : Live ls b N) (hn : b.size = 1) (hr : b.r = 0) :
    Presentation b N ls (.cographic 2 (oneEdge b.size)) := by
  have hi : N.dual.Indep N.dual.E := by
    have hd := rank_dual N Subset.rfl
    rw [table_rank p,hr,sdiff_self,show rank N ∅ = 0 by simp [rank]] at hd
    rw [indep_iff_rank,Matroid.dual_ground]
    omega
  apply presentation_cograph p (one_connected hn) one_loopless (one_rep hn p.2.1.1 hi)
  · intro z
    exact iff_of_true (funext fun i ↦ by have := i.isLt; omega) (one_tension hn z)
  · intro l hl h h3
    have := (p.2.2.2 _ hl h).room
    omega

private theorem topology_perm {T U : SumTree}
    (hp : (U.bags.map Bag.id).Perm (T.bags.map Bag.id)) (he : U.links = T.links)
    (ht : T.topology) : U.topology := by
  unfold SumTree.topology
  dsimp only
  rw [he]
  refine ⟨?_,hp.nodup_iff.mpr ht.2.1,ht.2.2.1,?_,?_⟩
  · intro hn
    have hl := hp.length_eq
    rw [hn,List.length_nil] at hl
    exact ht.1 (List.length_eq_zero_iff.mp hl.symm)
  · intro l hl
    obtain ⟨h₁,h₂,h₃⟩ := ht.2.2.2.1 l hl
    exact ⟨hp.mem_iff.mpr h₁,hp.mem_iff.mpr h₂,h₃⟩
  · exact fun i hi j hj ↦ ht.2.2.2.2 i (hp.mem_iff.mp hi) j (hp.mem_iff.mp hj)

private theorem close_real {bs : List Bag} {c : Bag}
    (hL : c.labels = b.bag.labels) (h : b.bag.id ∉ bs.map Bag.id) {a : ℕ}
    (old : ∃! u, u ∈ b.bag :: bs ∧ a ∈ u.labels) :
    ∃! u, u ∈ c :: bs ∧ a ∈ u.labels := by
  have sep {v : Bag} (hv : v ∈ bs) : v ≠ b.bag := by
    rintro rfl
    exact h (List.mem_map_of_mem hv)
  obtain ⟨u,⟨hm,ha⟩,uniq⟩ := old
  rcases List.mem_cons.mp hm with rfl|hm
  · refine ⟨c,⟨List.mem_cons_self,hL.symm ▸ ha⟩,?_⟩
    rintro v ⟨hv,hit⟩
    rcases List.mem_cons.mp hv with e|hv
    · exact e
    · exact (sep hv (uniq v ⟨.tail _ hv,hit⟩)).elim
  · refine ⟨u,⟨.tail _ hm,ha⟩,?_⟩
    rintro v ⟨hv,hit⟩
    rcases List.mem_cons.mp hv with rfl|hv
    · exact (sep hm (uniq b.bag ⟨List.mem_cons_self,hL ▸ hit⟩).symm).elim
    · exact uniq v ⟨.tail _ hv,hit⟩

private theorem close_lab {bs : List Bag} {U : SumTree}
    (hp : U.bags.Perm (b.display d :: bs)) (he : U.links = ls)
    (ht : (before b bs ls).proper n) : U.labelling n := by
  have ho := ht.2.1
  refine ⟨?_,?_,by rw [he]; exact ho.2.2.1,by rw [he]; exact ho.2.2.2.1,?_⟩
  · intro a ha
    rcases List.mem_cons.mp (hp.mem_iff.mp ha) with rfl|ha
    · exact ho.1 b.bag List.mem_cons_self
    · exact ho.1 a (.tail _ ha)
  · intro i
    simp only [hp.mem_iff]
    exact close_real (b := b) (c := b.display d) rfl (List.nodup_cons.mp ht.1.2.1).1 (ho.2.1 i)
  · rw [he]
    intro a ha
    rcases List.mem_cons.mp (hp.mem_iff.mp ha) with rfl|ha
    · exact ho.2.2.2.2 b.bag List.mem_cons_self
    · exact ho.2.2.2.2 a (.tail _ ha)

private theorem close_glued {K : Type} [CommRing K] {bs : List Bag} {U : SumTree}
    (hp : U.bags.Perm (b.display d :: bs))
    (h : ∀ x : ℕ → K, b.bag.allows x ↔ (b.display d).allows x) (z : Fin n → K) :
    U.glued z ↔ (before b bs ls).glued z := by
  simp only [SumTree.glued,hp.mem_iff,before,List.mem_cons,forall_eq_or_imp,h]

open private label_preimage_size from GroupOptimization.TU.StarRefinement in
theorem Presentation.backed {T : SumTree} (p : Presentation b N T.links d)
    (live : Live T.links b N) (lab : T.labelling n) (hb : b.bag ∈ T.bags) :
    Backed T.links (b.display d) := by
  refine ⟨N,p.rep,fun l hl hi ↦ ?_⟩
  have ed := live.2.2.2 l hl hi
  have card := label_preimage_size lab hb hl hi
  refine ⟨?_,fun h3 x hx ↦ ?_⟩
  · change ProperEnd b.bag N l
    exact ed.proper live.1 live.2.1 card
  · have sub : l.labels ⊆ b.bag.labels := fun _ ha ↦
      (lab.2.2.2.2 _ hb _ (lab.2.2.2.1 _ hl _ ha)).mpr ⟨l,hl,hi,ha⟩
    exact (p.int x).symm.trans (ed.plain live.1 live.2.1 card sub h3 x hx)

theorem Presentation.install {r : ℕ} {A : Mat ℤ r n} {M : Matroid (Fin n)}
    {rest : List Node} {closed : List Bag} (p : Presentation b N ls d)
    (live : Live ls b N) (old : Stage.Valid ⟨b :: rest,closed,ls⟩ A M) :
    Stage.Valid ⟨rest,b.display d :: closed,ls⟩ A M := by
  let bs := rest.map Node.bag ++ closed
  let U := (Stage.mk rest (b.display d :: closed) ls).tree
  have hT : (before b bs ls).decomposes A M := old.1.1
  have hp : U.bags.Perm (b.display d :: bs) := List.perm_middle
  have hu : U.topology := topology_perm (T := before b bs ls) (hp.map Bag.id) rfl hT.1.1
  have hl : U.labelling n := close_lab hp rfl hT.1
  have pending (a) (ha : a ∈ rest) := old.1.2.1 a (.tail _ ha)
  have cl (a) (ha : a ∈ b.display d :: closed) : Backed ls a := by
    rcases List.mem_cons.mp ha with rfl|ha
    · exact p.backed live hT.1.2.1 List.mem_cons_self
    · exact old.1.2.2 _ ha
  have backed (a) (ha : a ∈ U.bags) : Backed U.links a := by
    rcases List.mem_append.mp ha with h|h
    · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
      exact (pending v hv).choose_spec.backed hl ha
    · exact cl a h
  refine ⟨⟨⟨proper_of_backed hu hl backed,SumTree.laminar_of_topology hu hl,
      fun z ↦ (close_glued hp p.int z).trans (hT.2.2.1 z),
      fun C ↦ (close_glued hp p.bit _).trans (hT.2.2.2 C)⟩,pending,cl⟩,?_⟩
  intro a ha
  rcases List.mem_cons.mp ha with rfl|ha
  · exact p.closed
  · exact old.2 a ha

end Close

section Supplements

open SignedSums StarRefinement TableauTests BinaryMatroids
open Matrix hiding rank
open private relabel_rep dual_rep potential_diff tableau_block_tu from GroupOptimization.TU.RankWitness

variable {v e a r : ℕ}

theorem dual_tu {B : Mat ℤ r a} (h : TotallyUnimodular (tableau B)) :
    TotallyUnimodular (dualTableau B) := by
  have ht := (tableau_block_tu h).transpose
  have hn : TotallyUnimodular (-B.transpose) := by
    have neg := (Polyhedra.tuClosure _ _ B.transpose ht).2.2.1 (fun _ ↦ -1) (fun _ ↦ 1)
    change TotallyUnimodular (fun i j ↦ -B j i)
    simpa using neg
  have unit : Polyhedra.UnitRows (1 : Mat ℤ a a).transpose := by
    intro i
    refine .inr ⟨i,1,?_⟩
    ext j
    simp [Matrix.one_apply,Pi.single_apply]
  have he : dualTableau B =
      ((-B.transpose).fromCols (1 : Mat ℤ a a)).submatrix id finSumFinEquiv.symm := by
    ext i j
    induction j using Fin.addCases <;> simp [dualTableau]
  rw [he]
  exact (Polyhedra.tu_fromCols hn unit).submatrix _ _

private theorem dual_row (B : Mat ℤ r a) (z : Fin (r+a) → ℤ) :
    dualTableau B *ᵥ z = 0 ↔ ∃ x : Fin r → ℤ, x ᵥ* tableau B = z := by
  have left (x : Fin r → ℤ) (j : Fin r) : (x ᵥ* tableau B) (Fin.castAdd a j) = x j := by
    simp [vecMul,dotProduct,tableau,Matrix.one_apply]
  have right (x : Fin r → ℤ) (j : Fin a) :
      (x ᵥ* tableau B) (Fin.natAdd r j) = (x ᵥ* B) j := by simp [vecMul,dotProduct,tableau]
  have act (y : Fin (r+a) → ℤ) (i : Fin a) : (dualTableau B *ᵥ y) i =
      -((y ∘ Fin.castAdd a) ᵥ* B) i + y (Fin.natAdd r i) := by
    simp [mulVec,vecMul,dotProduct,dualTableau,Fin.sum_univ_add,Matrix.one_apply,
      mul_comm,Finset.sum_neg_distrib]
  constructor
  · intro h
    refine ⟨z ∘ Fin.castAdd a,?_⟩
    ext i
    induction i using Fin.addCases with
    | left j => exact left _ _
    | right j =>
      have hh := congrFun h j
      rw [act,Pi.zero_apply] at hh
      rw [right]; omega
  · rintro ⟨x,rfl⟩
    ext i
    have eq : (x ᵥ* tableau B) ∘ Fin.castAdd a = x := funext (left x)
    rw [act,eq,right,neg_add_cancel]; rfl

def TableOrder.complement {A : Mat ℤ v e} (u : TableOrder A) :=
  (dualTableau u.block).submatrix id u.order.symm

theorem TableOrder.complement_rep {A : Mat ℤ v e} (u : TableOrder A) {M : Matroid (Fin e)}
    (h : RepresentsAll A M.dual) : RepresentsAll u.complement M := by
  apply (relabel_rep u.order).mp
  have he : u.complement.submatrix id u.order = dualTableau u.block := by
    ext i j; simp [complement]
  rw [he]
  have hd := dual_rep (u.rep h)
  rwa [show (M.dual.mapEquiv u.order.symm).dual = M.mapEquiv u.order.symm by
    simp only [Matroid.mapEquiv,Matroid.mapEmbedding,Matroid.map_dual,Matroid.dual_dual]] at hd

private theorem TableOrder.pick_inj {A : Mat ℤ v e} (u : TableOrder A) :
    Function.Injective u.pick := by
  intro i j he
  have h (k : Fin u.rows) : (u.transform * A) (u.pick k) (u.order (Fin.castAdd u.rest i)) =
      if k = i then 1 else 0 := by
    have hh := congrFun (congrFun u.chosen k) (Fin.castAdd u.rest i)
    simpa [tableau,Matrix.one_apply] using hh
  by_contra hn
  have hi := h i
  rw [he,h,if_neg (Ne.symm hn),if_pos rfl] at hi
  contradiction

theorem TableOrder.dual_integer {A : Mat ℤ v e} (u : TableOrder A) (z : Fin e → ℤ) :
    u.complement *ᵥ z = 0 ↔ ∃ y : Fin v → ℤ, y ᵥ* A = z := by
  rw [complement,submatrix_mulVec_equiv,Equiv.symm_symm,Function.comp_id,dual_row,← u.chosen]
  constructor
  · rintro ⟨x,hx⟩
    rw [Matrix.submatrix_mul _ _ _ id _ Function.bijective_id,← vecMul_vecMul] at hx
    refine ⟨x ᵥ* u.transform.submatrix u.pick id,?_⟩
    ext i
    obtain ⟨j,rfl⟩ := u.order.surjective i
    exact congrFun hx j
  · rintro ⟨y,rfl⟩
    let P := u.invertible.unit
    let w := y ᵥ* (↑P⁻¹ : Matrix (Fin v) (Fin v) ℤ)
    have hw : w ᵥ* (u.transform * A) = y ᵥ* A := by
      change y ᵥ* (↑P⁻¹ : Matrix (Fin v) (Fin v) ℤ) ᵥ* ((↑P : Matrix (Fin v) (Fin v) ℤ) * A) = _
      rw [vecMul_vecMul,← Matrix.mul_assoc,P.inv_mul,Matrix.one_mul]
    refine ⟨w ∘ u.pick,?_⟩
    rw [← hw]
    ext j
    exact Fintype.sum_of_injective u.pick u.pick_inj
      (fun i ↦ w (u.pick i) * (u.transform * A) (u.pick i) (u.order j))
      (fun i ↦ w i * (u.transform * A) i (u.order j))
      (fun i hi ↦ by rw [u.dropped i hi,mul_zero]) (fun _ ↦ rfl)

noncomputable def tensionBlock (G : Graph v e) : Block e :=
  let u := normalize G.incidence (Polyhedra.incidence_tu G)
  ⟨u.rest,u.complement⟩

theorem tension_spec (G : Graph v e) {M : Matroid (Fin e)}
    (h : RepresentsAll G.incidence M.dual) : TotallyUnimodular (tensionBlock G).matrix ∧
      RepresentsAll (tensionBlock G).matrix M ∧ Tensions (tensionBlock G).matrix G := by
  let u := normalize G.incidence (Polyhedra.incidence_tu G)
  refine ⟨(dual_tu (normalize_tu (Polyhedra.incidence_tu G))).submatrix _ _,
    u.complement_rep h,fun z ↦ (u.dual_integer z).trans ?_⟩
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨x,potential_diff G x⟩
  · rintro ⟨x,hx⟩
    exact ⟨x,funext fun i ↦ (potential_diff G x i).trans (hx i).symm⟩

end Supplements

section Refined

open StarRefinement SignedSums
open private InternalEnds internal_nil rerouted_member key_owner label_at_end
  from GroupOptimization.TU.StarRefinement

variable {n : ℕ} {O T U : SumTree} {a : Bag} {l : Link}

private def NewMarked (O T : SumTree) : Prop :=
  ∀ b ∈ T.bags, b.isCographic → b ∈ O.bags ∨ T.marked b

private theorem NewMarked.step {old new rem add} (h : NewMarked O T) (ht : T.topology)
    (p : Patch n T U old new rem add) (hi : InternalEnds old rem)
    (fresh : ∀ b ∈ new, b.isCographic → U.marked b) : NewMarked O U := by
  obtain ⟨_,_,⟨kept,hk,hu⟩,⟨ls,ks,hl,hj,pairs⟩,_⟩ := p
  intro b hb hc
  rcases List.mem_append.mp (hu.mem_iff.mp hb) with hm|hm
  · exact .inr (fresh _ hm hc)
  rcases h b (hk.mem_iff.mpr (List.mem_append_right _ hm)) hc with ho|⟨_,l,hL,inc,h3⟩
  · exact .inl ho
  have no : b.id ∉ old.map Bag.id := by
    have hp := (hk.map Bag.id).nodup_iff.mp ht.2.1
    rw [List.map_append] at hp
    exact fun hx ↦ (List.nodup_append'.mp hp).2.2 hx (List.mem_map_of_mem hm)
  have hls : l ∈ ls := by
    refine (List.mem_append.mp (hl.mem_iff.mp hL)).resolve_left ?_
    intro hh
    obtain ⟨a,d⟩ := hi l hh
    exact no (inc.elim (fun h ↦ h.symm ▸ a) (fun h ↦ h.symm ▸ d))
  obtain ⟨k,hm,_,he,hl,hr⟩ := rerouted_member pairs hls
  refine .inr ⟨hc,k,hj.mem_iff.mpr (List.mem_append_right _ hm),?_,by rw [he,h3]⟩
  rcases inc with hl' | hr'
  · left
    exact hl'.trans (show k.left = l.left by simpa only [ite_eq_right (hl' ▸ no)] using hl).symm
  · right
    exact hr'.trans (show k.right = l.right by simpa only [ite_eq_right (hr' ▸ no)] using hr).symm

private theorem display_marked {b c : Bag} (hb : T.marked b) (hc : c.isCographic)
    (p : Patch n T U [b] [c] [] []) : U.marked c := by
  obtain ⟨_,l,hl,hi,h3⟩ := hb
  obtain ⟨ls,ks,hls,hks,pairs⟩ := p.2.2.2.1
  obtain ⟨k,hk,_,he,hf,hg⟩ := rerouted_member pairs (hls.mem_iff.mp hl)
  refine ⟨hc,k,hks.mem_iff.mpr hk,?_,by rw [he,h3]⟩
  rcases hi with h|h
  · exact .inl (by symm; simpa [← h] using hf)
  · exact .inr (by symm; simpa [← h] using hg)

private theorem created_arm {b m : Bag} {K : Core b} {A : Set (Fin K.verts)}
    {j : Arm} {arms : List Arm} (hc : j.caps K A m)
    (p : Patch n T U [b] (m :: arms.map Arm.bag) [] (arms.map Arm.link))
    (hj : j ∈ arms) (hg : j.bag.isCographic) : U.marked j.bag := by
  obtain ⟨_,_,_,hl,_⟩ := p.2.2.2.1
  refine ⟨hg,j.link,hl.mem_iff.mpr (List.mem_append_left _ (List.mem_map_of_mem hj)),?_,hc.1⟩
  exact hc.2.1.elim (fun h ↦ .inl h.1.symm) (fun h ↦ .inr h.2.symm)

private theorem new_marked {seen i j} (h : History n O seen U i j) (ho : O.proper n) :
    NewMarked O U := by
  induction h with
  | start => exact fun _ hb _ ↦ .inl hb
  | display h step _ _ ih =>
    obtain ⟨b,c,hb,hc,p⟩ := step
    apply ih.step (h.gluing ho.1 ho.2.1).1 p (internal_nil _)
    simpa only [List.mem_singleton,forall_eq] using (fun _ : c.isCographic ↦ display_marked hb hc p)
  | split h step _ _ ih =>
    obtain ⟨b,m,arms,K,A,_,_,_,hc,⟨v,G,hm,_⟩,p⟩ := step
    apply ih.step (h.gluing ho.1 ho.2.1).1 p (internal_nil _)
    intro c hc' hg
    rcases List.mem_cons.mp hc' with rfl|hc'
    · simp [Bag.isCographic,hm] at hg
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hc'
    rcases hc with ⟨_,_,i,j,rfl,hi,hj⟩|⟨_,_,j,rfl,hj⟩
    · rcases List.mem_cons.mp ha with rfl|ha'
      · exact created_arm hi p ha hg
      · obtain rfl := List.mem_singleton.mp ha'
        exact created_arm hj p ha hg
    · obtain rfl := List.mem_singleton.mp ha
      exact created_arm hj p ha hg
  | absorb h step _ _ ih =>
    obtain ⟨b,m,c,l,_,_,he,_,⟨v,w,G,H,_,hc,_⟩,p⟩ := step
    apply ih.step (h.gluing ho.1 ho.2.1).1 p
    · rcases he with ⟨h1,h2⟩|⟨h1,h2⟩ <;> simp [InternalEnds,h1,h2]
    · simp [Bag.isCographic,hc]

theorem kept_link (lab : T.labelling n) (lab' : U.labelling n)
    (old : OldLinks n T U) (ha : a ∈ T.bags) (hu : a ∈ U.bags)
    (hl : l ∈ U.links) (hi : l.incident a.id) (hne : 0 < l.keys.length) :
    ∃ j ∈ T.links, j.incident a.id ∧ l.keys = j.keys := by
  obtain ⟨k,hk⟩ := List.exists_mem_of_length_pos hne
  have hn := lab'.2.2.2.1 _ hl k hk
  have hm := (lab'.2.2.2.2 a hu k hn).mpr ⟨l,hl,hi,hk⟩
  obtain ⟨j,hj,hij,hkj⟩ := (lab.2.2.2.2 a ha k hn).mp hm
  obtain ⟨r,hr,_,he,_⟩ := old _ hj
  have hr' : k ∈ r.keys := by rw [he]; exact hkj
  exact ⟨j,hj,hij,(congrArg Link.keys (key_owner lab'.2.2.1 hl hr hk hr')).trans he⟩

abbrev Palette := ℕ → ℕ → Fin 10

def Track (p : Palette) (ls : List Link) (b : Bag) : Prop :=
  match b.rep with
  | .matrix _ B => ∃ M, RepresentsAll B M ∧ ParallelR10 M (fun i ↦ p b.id i.val) ∧
      ∀ l ∈ ls, l.incident b.id → ProperEnd b M l
  | _ => True

def Stage.Ready {r n : ℕ} (w : Stage) (A : Mat ℤ r n) (M : Matroid (Fin n)) (p : Palette) :
    Prop := w.Valid A M ∧ ∀ b ∈ w.closed, Track p w.links b

theorem Track.copy {p q : Palette} {ls ks : List Link} (h : Track p ls a)
    (copy : keep ls ks a.id) (he : q a.id = p a.id) : Track q ks a := by
  unfold Track at h ⊢
  cases e : a.rep <;> rw [e] at h <;> try trivial
  obtain ⟨M,rep,hp,h⟩ := h
  rw [he]
  refine ⟨M,rep,hp,fun l hl hi ↦ ?_⟩
  obtain ⟨k,hk,hj,eq⟩ := copy _ hl hi
  simpa only [ProperEnd,eq,link_eq eq] using h k hk hj

noncomputable def supplement (p : Palette) (id : ℕ) {e : ℕ} :
    (d : Display e) → Supplement d
  | .graphic v G => (⟨v,G.incidence⟩ : Block e)
  | .cographic _ H => tensionBlock H
  | .matrix .. => fun i : Fin e ↦ p id i.val

noncomputable def finish (U : SumTree) (p : Palette) : Output :=
  ⟨U,fun i ↦ supplement p (U.bags.get i).id (U.bags.get i).rep⟩

theorem finish_classes {p : Palette} {b : Node} {cls : Fin b.size → Fin 10}
    (hb : b.bag ∈ U.bags) (he : ∀ i, p b.id i.val = cls i) :
    (finish U p).HasClasses b cls := by
  obtain ⟨i,hi⟩ := List.mem_iff_get.mp hb
  refine ⟨i,hi,?_⟩
  change encodeExtra _ (supplement p (U.bags.get i).id (U.bags.get i).rep) = _
  rw [hi]
  exact congrArg IntegerTape.idArray (funext he)

private theorem graphic_final {v : ℕ} {G : Graph v a.edges}
    (h : a.rep = .graphic v G) (lab : T.labelling n) (lab' : U.labelling n)
    (star : StarOutput T U) (old : OldLinks n T U)
    (ha : a ∈ U.bags) (ready : ∀ b ∈ T.bags, ClosedDisplay T.links b) :
    Loopless G ∧ ∀ l ∈ U.links, l.incident a.id → l.keys.length = 3 →
      DirectedTriangle G (a.label ⁻¹' l.labels) := by
  by_cases hm : a ∈ T.bags
  · have g := ready a hm
    unfold ClosedDisplay at g
    rw [h] at g
    refine ⟨g.1,fun l hl hi h3 ↦ ?_⟩
    obtain ⟨k,hk,hj,he⟩ := kept_link lab lab' old hm ha hl hi (by omega)
    rw [link_eq he]
    exact g.2 k hk hj (by rw [← he,h3])
  · have hu := star.2 a ha
    rw [h] at hu
    exact hu hm

private theorem cog_final {v : ℕ} {H : Graph v a.edges}
    (h : a.rep = .cographic v H) (star : StarOutput T U) (marked : NewMarked T U)
    (ha : a ∈ U.bags) (ready : ∀ b ∈ T.bags, ClosedDisplay T.links b) :
    H.Connected ∧ Loopless H ∧ ∀ l ∈ U.links, l.incident a.id → l.keys.length = 3 →
      CoherentStar H (a.label ⁻¹' l.labels) := by
  have hu := star.2 a ha
  rw [h] at hu
  have hh : H.Connected ∧ Loopless H := by
    rcases marked a ha (by simp [Bag.isCographic,h]) with hm|⟨_,l,hl,hi,h3⟩
    · have g := ready a hm
      unfold ClosedDisplay at g
      rw [h] at g
      exact ⟨g.1,g.2.1⟩
    · exact ⟨(hu _ hl hi h3).1,(hu _ hl hi h3).2.1⟩
  exact ⟨hh.1,hh.2,fun _ hl hi h3 ↦ (hu _ hl hi h3).2.2⟩

theorem final_bag {p : Palette} {seen}
    (ht : T.proper n) (hu : U.proper n) (ref : Refinement n T U seen)
    (ready : ∀ b ∈ T.bags, ClosedDisplay T.links b)
    (tracked : ∀ b ∈ T.bags, Track p T.links b) (ha : a ∈ U.bags) :
    BagSpec U a (supplement p a.id a.rep) := by
  obtain ⟨M,hm,proper⟩ := hu.2.2.1 a ha
  have ground := hm.1
  have rep := hm.2
  have star := ref.1
  have old := ref.2.1
  obtain ⟨_,_,⟨_,hist⟩,_⟩ := ref.2.2.2
  unfold BagSpec
  dsimp only
  cases h : a.rep with
  | graphic v G =>
    rw [h] at rep
    have fin := graphic_final h ht.2.1 hu.2.1 star old ha ready
    exact ⟨Polyhedra.incidence_tu G,M,⟨ground,rep⟩,hm,proper,fin.1,fun _ ↦ Iff.rfl,fin.2⟩
  | cographic v H =>
    rw [h] at rep
    have fin := cog_final h star (new_marked hist ht) ha ready
    obtain ⟨tu,hr,ker⟩ := tension_spec H (M := M) ⟨ground,rep⟩
    exact ⟨tu,M,hr,hm,proper,fin.1,fin.2.1,ker,fin.2.2⟩
  | matrix r B =>
    have oldb := star.2 a ha
    rw [h] at oldb
    have tr := tracked a oldb
    have disp := ready a oldb
    unfold Track at tr
    unfold ClosedDisplay at disp
    rw [h] at tr disp
    obtain ⟨N,hr,hp,hd⟩ := tr
    have hn : a.represents N := by
      unfold Bag.represents
      rw [h]
      exact ⟨hr.1,r,B,disp.1,hr.2,fun _ ↦ Iff.rfl⟩
    have ends (l : Link) (hl : l ∈ U.links) (hi : l.incident a.id) :
        ProperEnd a N l ∧ l.keys.length ≤ 1 := by
      by_cases hz : l.keys.length = 0
      · have he := proper _ hl hi
        simp [ProperEnd,hz] at he ⊢
        exact he
      obtain ⟨j,hj,hi',hjk⟩ := kept_link ht.2.1 hu.2.1 old oldb ha hl hi (by omega)
      simpa only [ProperEnd,hjk,link_eq hjk] using And.intro (hd _ hj hi') (disp.2.2 _ hj hi')
    exact ⟨disp.1,N,hr,hn,fun l hl hi ↦ (ends l hl hi).1,hp,fun l hl hi ↦ (ends l hl hi).2⟩

theorem finish_spec {p : Palette} {seen} {w : Stage} {r : ℕ}
    {A : Mat ℤ r n} {N : Matroid (Fin n)}
    (ready : w.Ready A N p) (done : w.pending = []) (hu : U.decomposes A N)
    (ref : Refinement n w.tree U seen) :
    ∀ i, BagSpec U (U.bags.get i) ((finish U p).extra i) :=
  fun i ↦ final_bag ready.1.1.1.1 hu.1 ref
    (fun b hb ↦ ready.1.2 b (by simpa [Stage.tree,done] using hb))
    (fun b hb ↦ ready.2 b (by simpa [Stage.tree,done] using hb)) (List.get_mem _ _)

end Refined

section Schedule

open StarRefinement SignedSums BinaryMatroids

variable {n k : ℕ} {A : Mat ℤ k n} {M : Matroid (Fin n)} {r : Routines} {E : Execution}
    {w u : Stage} {p q : Palette} {o : Output} {lo hi : ℕ} {b : Node} {ls : List Link}

def classes (p : Palette) (b : Node) : Fin b.size → Fin 10 := fun i ↦ p b.id i.val

def Accounts (w : Stage) (p : Palette) (o : Output) : Prop :=
  ∀ b : Node, b.bag ∈ w.closed → o.HasClasses b (classes p b)

theorem finish_accounts {U : SumTree} (star : StarOutput w.tree U) (p : Palette) :
    Accounts w p (finish U p) := by
  intro b hb
  have hm : b.bag ∈ w.tree.bags := List.mem_append_right _ hb
  have hn : ¬ w.tree.marked b.bag := fun h ↦ Bool.noConfusion h.1
  exact finish_classes (star.1 b.bag hm hn) (fun _ ↦ rfl)

def Stage.work (w : Stage) := w.tree.bags.length + w.closed.length

theorem Stage.work_le (h : w.Good A M) (hn : 1 ≤ n) : w.work ≤ 4*n := by
  have le := (proper_size hn h.1.1).1
  simp only [Stage.work,tree,List.length_append,List.length_map] at le ⊢
  omega

/-- A successor issues a receipt for its visit once the output has been
chosen. Earlier matrix decisions depend only on surviving class arrays. -/
def Transition (r : Routines) (E : Execution) (A : Mat ℤ k n) (M : Matroid (Fin n))
    (lo hi : ℕ) (w u : Stage) (p q : Palette) : Prop :=
  u.Ready A M q ∧ lo < hi ∧ u.work = w.work + 1 ∧
    ∀ o, Accounts u q o → Accounts w p o ∧ Visit r E o n lo hi w u

def Chain (r : Routines) (E : Execution) (A : Mat ℤ k n) (M : Matroid (Fin n))
    (o : Output) (lo : ℕ) (w : Stage) : Prop :=
  ∃ (m : ℕ) (ws : Fin (m+1) → Stage) (time : Fin (m+1) → ℕ),
    ws 0 = w ∧ time 0 = lo ∧ StrictMono time ∧
    (∀ i, (ws i).Seen r E n (time i) ∧ (ws i).tree.decomposes A M) ∧
    (∀ i : Fin m, Visit r E o n (time i.castSucc) (time i.succ) (ws i.castSucc) (ws i.succ)) ∧
    let last := Fin.last m
    (ws last).pending = [] ∧ Refine r E n (time last) (ws last).tree o.tree ∧
    o.tree.decomposes A M

def Suffix (r : Routines) (E : Execution) (A : Mat ℤ k n) (M : Matroid (Fin n))
    (o : Output) (lo : ℕ) (w : Stage) (p : Palette) : Prop :=
  Accounts w p o ∧ Chain r E A M o lo w ∧
    ∀ i, BagSpec o.tree (o.tree.bags.get i) (o.extra i)

theorem Chain.nil (h : w.Seen r E n lo) (hp : w.tree.decomposes A M)
    (done : w.pending = []) (href : Refine r E n lo w.tree o.tree) (endp : o.tree.decomposes A M) :
    Chain r E A M o lo w :=
  ⟨0,fun _ ↦ w,fun _ ↦ lo,rfl,rfl,Fin.strictMono_iff_lt_succ.mpr (fun i ↦ Fin.elim0 i),
    fun _ ↦ ⟨h,hp⟩,fun i ↦ Fin.elim0 i,done,href,endp⟩

theorem Chain.cons (h : w.Seen r E n lo) (hp : w.tree.decomposes A M)
    (ht : lo < hi) (v : Visit r E o n lo hi w u) (tail : Chain r E A M o hi u) :
    Chain r E A M o lo w := by
  obtain ⟨m,ws,tm,h₀,t₀,inc,good,vis,fin⟩ := tail
  refine ⟨m+1,Fin.cons w ws,Fin.cons lo tm,Fin.cons_zero ..,Fin.cons_zero ..,
    Fin.strictMono_cons.mpr ⟨fun i ↦ ht.trans_le (t₀ ▸ inc.monotone (Fin.zero_le i)),inc⟩,?_,?_,?_⟩
  · intro i
    cases i using Fin.cases with
    | zero => simpa using And.intro h hp
    | succ i => simpa using good i
  · intro i
    cases i using Fin.cases with
    | zero => simpa [h₀,t₀] using v
    | succ i => simpa only [Fin.castSucc_succ,Fin.cons_succ] using vis i
  · simpa only [← Fin.succ_last,Fin.cons_succ] using fin

theorem Transition.cons (t : Transition r E A M lo hi w u p q) (h : w.Seen r E n lo)
    (hp : w.Ready A M p) (tail : Suffix r E A M o hi u q) : Suffix r E A M o lo w p := by
  obtain ⟨a,v⟩ := t.2.2.2 o tail.1
  exact ⟨a,Chain.cons h hp.1.1.1 t.2.1 v tail.2.1,tail.2.2⟩

theorem Suffix.finalize {U : SumTree} {seen} (h : w.Seen r E n lo) (hp : w.Ready A M p)
    (done : w.pending = []) (href : Refine r E n lo w.tree U) (hu : U.decomposes A M)
    (spec : Refinement n w.tree U seen) : Suffix r E A M (finish U p) lo w p :=
  ⟨finish_accounts spec.1 p,Chain.nil h hp.1.1.1 done href hu,finish_spec hp done hu spec⟩

theorem Suffix.root {prog : IntegerTape.Program} {t : IntegerTape.Trace} {z : IntegerTape.Store}
    (hm : RepresentsAll A M) (u : TableOrder A)
    (hr : IntegerTape.Executes prog (TreePaths.input A) t z) (ho : z.result = o.encode n)
    (h : Suffix r ⟨prog,TreePaths.input A,t⟩ A M o lo (start u) p) : Delivered r prog A o t z := by
  obtain ⟨m,ws,time,hw,_,inc,hv,hvisit,fin⟩ := h.2.1
  exact ⟨hr,ho,⟨M,GroupOptimization.LaminarTrees.root u,m,ws,time,hm,root_size u,hw,inc,hv,hvisit,fin⟩,h.2.2⟩

theorem start_ready (hn : 1 ≤ n) (tu : TotallyUnimodular A)
    (hm : RepresentsAll A M) (p : Palette) : (start (normalize A tu)).Ready A M p :=
  ⟨⟨start_good hn tu hm,by simp [start]⟩,by simp [start]⟩

noncomputable def charge (p : Palette) (b : Node) (cls : Fin b.size → Fin 10) : Palette :=
  Function.update p b.id (Function.extend Fin.val cls (fun _ ↦ 0))

theorem charge_classes (p : Palette) (b : Node) (cls : Fin b.size → Fin 10) :
    classes (charge p b cls) b = cls := by
  ext i
  simp only [classes,charge,Function.update_self,Fin.val_injective.extend_apply]

variable {N : Matroid (Fin b.size)} {rest : List Node} {closed : List Bag}
    {a : ℕ} {atom : Fin b.size → Fin a}

def Decision (r : Routines) (E : Execution) (ls : List Link) (b : Node)
    (N : Matroid (Fin b.size)) (q : Palette) (j hi : ℕ) (d : Display b.size) : Prop :=
  Presentation b N ls d ∧ Track q ls (b.display d) ∧
    ∀ o, (∀ v : Node, v.bag = b.display d → o.HasClasses v (classes q v)) →
      Dispatch r E o j hi b N (some (b.display d))

theorem close_transition {i j : ℕ} {d : Display b.size}
    (ready : Stage.Ready ⟨b :: rest,closed,ls⟩ A M p) (live : Live ls b N) (lt : lo < hi)
    (ha : Atoms b.bag ls atom) (h0 : Search r E N atom 0 lo i none)
    (h1 : Search r E N atom 1 i j none) (hr : TableauTests.Reduced N)
    (dec : Decision r E ls b N q j hi d) (copy : ∀ a, a ≠ b.id → q a = p a) :
    Transition r E A M lo hi ⟨b :: rest,closed,ls⟩ ⟨rest,b.display d :: closed,ls⟩ p q := by
  have idDiff {v} (hv : v ∈ closed) : v.id ≠ b.id := by
    have h := (List.nodup_cons.mp ready.1.1.1.1.1.2.1).1
    intro e
    apply h
    change b.id ∈ List.map Bag.id (rest.map Node.bag ++ closed)
    rw [← e]
    exact List.mem_map_of_mem (List.mem_append_right _ hv)
  refine ⟨⟨dec.1.install live ready.1,?_⟩,lt,?_,?_⟩
  · intro v hv
    rcases List.mem_cons.mp hv with rfl|hv
    · exact dec.2.1
    exact (ready.2 v hv).copy (fun l hl hi ↦ ⟨l,hl,hi,rfl⟩) (copy _ (idDiff hv))
  · simp [Stage.work,Stage.tree]; omega
  · intro o acc
    refine ⟨?_,b,rest,N,a,atom,rfl,live.1,live.2.1,ha,.inr ⟨i,h0,
      .inr ⟨j,h1,hr,.inl ⟨_,dec.2.2 o (fun v hv ↦ acc v (by simp [hv])),rfl⟩⟩⟩⟩
    intro v hv
    have h := acc v (.tail _ hv)
    have he : q v.id = p v.id := copy _ (idDiff hv)
    have eq : classes q v = classes p v := funext fun i ↦ congrFun he i.val
    rwa [eq] at h

open private label_preimage_size from GroupOptimization.TU.StarRefinement in
theorem charge_track {T : SumTree} (live : Live T.links b N) (lab : T.labelling n)
    (hb : b.bag ∈ T.bags) {cls} (h : ParallelR10 N cls) (p : Palette) :
    Track (charge p b cls) T.links b.bag := by
  change ∃ Q, RepresentsAll (tableau b.B) Q ∧ ParallelR10 Q (classes (charge p b cls) b) ∧
      ∀ l ∈ T.links, l.incident b.id → ProperEnd b.bag Q l
  rw [charge_classes]
  refine ⟨N,live.2.1,h,fun l hl hi ↦ ?_⟩
  exact (live.2.2.2 l hl hi).proper live.1 live.2.1
    (by exact label_preimage_size lab hb hl hi)

variable {h s : ℕ} {X : Finset (Fin b.size)}

def CutVisit (r : Routines) (E : Execution) (b : Node) (N : Matroid (Fin b.size))
    (atom : Fin b.size → Fin a) (h lo hi : ℕ) (X : Set (Fin b.size)) : Prop :=
  (h = 0 ∧ Search r E N atom 0 lo hi (some X)) ∨
  (∃ i, Search r E N atom 0 lo i none ∧
    ((h = 1 ∧ Search r E N atom 1 i hi (some X)) ∨
      ∃ j, Search r E N atom 1 i j none ∧ TableauTests.Reduced N ∧
        ∃ k, h = 2 ∧ (∀ o, Dispatch r E o j k b N none) ∧ Search r E N atom 2 k hi (some X)))

theorem CutVisit.facts (v : CutVisit r E b N atom h lo hi X) (hn : N.E = univ)
    (ha : Function.Surjective atom) (hh : h ≤ 2) (hp : Prior N h) :
    Admissible N atom h X ∧ IsExactSeparation (h+1) N X ∧ OrderCut b N h X (arity h) := by
  obtain ⟨i,scan⟩ : ∃ i, Search r E N atom h i hi (some X) := by
    rcases v with ⟨rfl,h⟩|⟨_,_,⟨rfl,h⟩|⟨_,_,_,_,rfl,_,h⟩⟩ <;> exact ⟨_,h⟩
  exact ⟨(scan.hit hn ha).1,(scan.hit hn ha).2,scan.room hn ha hh hp⟩

theorem split_transition (ready : Stage.Ready ⟨b :: rest,closed,ls⟩ A M p)
    (live : Live ls b N) (lt : lo < hi) (ha : Atoms b.bag ls atom)
    (v : CutVisit r E b N atom h lo hi X) (hh : h ≤ 2) (hp : Prior N h)
    (f : Factorization b N h X (arity h)) :
    Transition r E A M lo hi ⟨b :: rest,closed,ls⟩ (f.step n rest closed ls) p p := by
  obtain ⟨hw,he,hc⟩ := v.facts live.2.1.1 ha.1 hh hp
  obtain ⟨sp,good,cop⟩ := f.install hc ready.1.1 live ha hw.1
    (fun l hl hi ↦ live.order (live.2.2.2 _ hl hi) hw he hh)
  refine ⟨⟨⟨good,fun a ha ↦ (ready.1.2 a ha).keep (cop a ha)⟩,
    fun a ha ↦ (ready.2 a ha).copy (cop a ha) rfl⟩,lt,?_,?_⟩
  · simp [Factorization.step,Stage.work,Stage.tree]; omega
  · intro o ho
    refine ⟨ho,b,rest,N,a,atom,rfl,live.1,live.2.1,ha,?_⟩
    rcases v with ⟨rfl,h⟩|⟨i,hi',⟨rfl,h⟩|⟨j,hj,hr,k,rfl,hd,h⟩⟩
    · exact .inl ⟨_,h,he,sp⟩
    · exact .inr ⟨i,hi',.inl ⟨_,h,he,sp⟩⟩
    · exact .inr ⟨i,hi',.inr ⟨j,hj,hr,.inr ⟨k,_,hd o,h,he,sp⟩⟩⟩

end Schedule

/-! ### Reusable word computations

SignedSums loads the buffer starting at its head. A tidy halt leaves the input
and origin marks on its tracks. Walk to the right boundary and erase on
the way back. Relocation then allows this routine even inside an open call.
-/
namespace Controller

open IntegerTape SignedSums SignedSums.BitCompiler Turing.MultiTapeTM
open private GroupOptimization.SignedSums.BitCompiler.Track Track.input Track.work Track.state InputTrack InputTrack.left
  InputTrack.right InputTrack.data WorkTrack WorkTrack.side WorkTrack.origin WorkTrack.cell
  GroupOptimization.SignedSums.BitCompiler.Local Local.mk Local.mem Local.buf Local.flag Update Update.mk Update.apply
  GroupOptimization.SignedSums.BitCompiler.Action GroupOptimization.SignedSums.BitCompiler.Action.mk Action.apply seen Fixed act dispatch Performs render blank tape_ext
  after_cell after_pos moved inputBit inputTape inputCells workTape flagTape workCell
  snapshot render_empty GroupOptimization.SignedSums.BitCompiler.flag GroupOptimization.SignedSums.BitCompiler.start load_code rewind_code compiled_step start_correct load_loop
  ready rewind_loop machine_loop initialMem from GroupOptimization.TU.SignedFactorization

set_option backward.isDefEq.respectTransparency false

variable {k : ℕ} {S : Type} [Fintype S] [DecidableEq S]

private def printed (k : ℕ) (S : Type) (w out : Word) (p : ℕ) (b : Bool) :
    GroupOptimization.SignedSums.BitCompiler.Local (GroupOptimization.SignedSums.BitCompiler.Track k S) :=
  Local.mk (fun
       | Track.input j => inputTape w p j
       | Track.work _ j => workTape (fun _ ↦ none) 0 j
       | Track.state _ => flagTape false) out b

private def march (b : GroupOptimization.SignedSums.BitCompiler.Track k S → Bool) : Update (GroupOptimization.SignedSums.BitCompiler.Track k S) :=
  Update.mk (fun
       | Track.input _ => GroupOptimization.SignedSums.BitCompiler.Action.mk none (if b (Track.input InputTrack.right) then none else some .right)
       | _ => GroupOptimization.SignedSums.BitCompiler.Action.mk none none) (!(b (Track.input InputTrack.right)))

private theorem march_code :
    Fixed (fun x : GroupOptimization.SignedSums.BitCompiler.Local (GroupOptimization.SignedSums.BitCompiler.Track k S) ↦ Update.apply (march (seen x)) x) :=
  dispatch (fun b x ↦ Update.apply (march b) x) (fun _ ↦ act _) (fun _ _ _ ↦ rfl)

private theorem march_loop {p n}
    (run : Performs (fun x : GroupOptimization.SignedSums.BitCompiler.Local (GroupOptimization.SignedSums.BitCompiler.Track k S) ↦ Update.apply (march (seen x)) x) p n)
    (root : Store) (w out : Word) (i j : ℕ) (h : i+j = w.length + 1) :
    Tape.Run (.loop p) (render root (printed k S w out i true))
      (render root (printed k S w out (w.length+1) false)) ((n+1)*(j+1)+1) 0 := by
  induction j generalizing i with
  | zero =>
    rw [Nat.add_zero] at h
    subst i
    have hr := run root (printed k S w out (w.length+1) true)
    have he : Update.apply (march (seen (printed k S w out (w.length+1) true)))
        (printed k S w out (w.length+1) true) = printed k S w out (w.length+1) false := by
      simp only [printed,march,seen,RationalTape.Tape.read,inputTape,inputCells,decide_true,
        ↓reduceIte,Update.apply,Local.mk.injEq,Bool.not_true,and_self,and_true]
      funext l
      cases l <;> rfl
    dsimp only at hr
    rw [he] at hr
    exact (Tape.iter rfl hr (Tape.stop _ _ rfl)).mono (by omega) le_rfl
  | succ j ih =>
    have hr := run root (printed k S w out i true)
    have he : Update.apply (march (seen (printed k S w out i true))) (printed k S w out i true) =
        printed k S w out (i+1) true := by
      have ne : i ≠ w.length+1 := by omega
      simp only [printed,march,seen,RationalTape.Tape.read,inputTape,inputCells,ne,decide_false,
        Bool.false_eq_true,↓reduceIte,Update.apply,Local.mk.injEq,Bool.not_false,and_self,and_true]
      funext l
      cases l <;> rfl
    dsimp only at hr
    rw [he] at hr
    exact (Tape.iter rfl hr (ih (i+1) (by omega))).mono (by simp only [Nat.mul_succ]; omega) le_rfl

private abbrev Lanes := GroupOptimization.SignedSums.BitCompiler.Track
private abbrev Picture (k : ℕ) (S : Type) := GroupOptimization.SignedSums.BitCompiler.Local (Lanes k S)

private def trail (k : ℕ) (S : Type) (w out : Word) (p : ℕ) : Picture k S :=
  Local.mk (fun
       | Track.input j => ⟨p,fun i ↦ decide (i ≤ p) && inputCells w j i⟩
       | Track.work _ j => workTape (fun _ ↦ none) 0 j
       | Track.state _ => flagTape false) out true

private def home (k : ℕ) (S : Type) (out : Word) : Picture k S :=
  Local.mk (fun _ ↦ blank) out false

private def scrub (b : Lanes k S → Bool) : Update (Lanes k S) :=
  Update.mk (fun
       | Track.input _ => GroupOptimization.SignedSums.BitCompiler.Action.mk (some false) (some .left)
       | _ => GroupOptimization.SignedSums.BitCompiler.Action.mk (if b (Track.input InputTrack.left) then some false else none) none)
       (!(b (Track.input InputTrack.left)))

private theorem scrub_code : Fixed (fun x : Picture k S ↦ Update.apply (scrub (seen x)) x) :=
  dispatch (fun b x ↦ Update.apply (scrub b) x) (fun _ ↦ act _) (fun _ _ _ ↦ rfl)

private theorem trail_start (w out : Word) :
    printed k S w out (w.length+1) true = trail k S w out (w.length+1) := by
  simp only [printed,trail,Local.mk.injEq,and_true]
  funext l
  cases l with
  | input j =>
    refine tape_ext rfl ?_
    intro i
    by_cases hi : i ≤ w.length+1
    · simp [inputTape,hi]
    · cases j <;> simp [inputTape,inputCells,hi,show i ≠ w.length+1 by omega,show i ≠ 0 by omega]
      cases i with
      | zero => omega
      | succ i => simp [inputBit,List.getElem?_eq_none (by omega : w.length ≤ i)]
  | work | state => rfl

private theorem trail_next (w out : Word) (p : ℕ) :
    Update.apply (scrub (seen (trail k S w out (p+1)))) (trail k S w out (p+1)) =
      trail k S w out p := by
  simp only [trail,scrub,seen,RationalTape.Tape.read,inputCells,Update.apply,Local.mk.injEq,
    Nat.le_refl,decide_true,Bool.true_and,Nat.succ_ne_zero,decide_false,Bool.false_eq_true,
    ↓reduceIte,Bool.not_false,and_true]
  funext l
  cases l with
  | input j =>
    refine tape_ext rfl ?_
    intro i
    by_cases hi : i = p+1
    · simp [after_cell,hi]
    · simp [after_cell,hi,show i ≤ p+1 ↔ i ≤ p by omega]
  | work | state => rfl

private theorem trail_last (w out : Word) :
    Update.apply (scrub (seen (trail k S w out 0))) (trail k S w out 0) = home k S out := by
  simp only [trail,scrub,seen,RationalTape.Tape.read,inputCells,Update.apply,home,Local.mk.injEq,
    Nat.le_refl,decide_true,Bool.true_and,↓reduceIte,Bool.not_true,and_true]
  funext l
  cases l with
  | input j =>
    refine tape_ext rfl ?_
    intro i
    cases i <;> simp [after_cell,blank]
  | work i j =>
    cases j <;> refine tape_ext rfl ?_ <;> intro i <;> cases i <;>
      simp [after_cell,blank,workTape,flagTape,workCell] <;> rfl
  | state q =>
    refine tape_ext rfl ?_
    intro i
    simp [after_cell,flagTape,blank]

private theorem scrub_loop {p n}
    (run : Performs (fun x : Picture k S ↦ Update.apply (scrub (seen x)) x) p n)
    (root : Store) (w out : Word) (i : ℕ) :
    Tape.Run (.loop p) (render root (trail k S w out i))
      (render root (home k S out)) ((n+1)*(i+1)+1) 0 := by
  induction i with
  | zero =>
    have h := run root (trail k S w out 0)
    dsimp only at h
    rw [trail_last] at h
    exact (Tape.iter rfl h (Tape.stop _ _ rfl)).mono (by omega) le_rfl
  | succ i ih =>
    have h := run root (trail k S w out (i+1))
    dsimp only at h
    rw [trail_next] at h
    exact (Tape.iter rfl h ih).mono (by simp only [Nat.mul_succ]; omega) le_rfl

open RationalSolve.Uniform (Rate)

private def power (a : Rate) : ℕ → Rate
  | 0 => 1
  | d+1 => power a d * a

@[simp] private theorem power_eval (a : Rate) (d u : ℕ) :
    (power a d).eval u = a.eval u ^ d := by
  induction d <;> simp [power, *,pow_succ]

private theorem word {α β : Type} {ei : α ↪ Word} {eo : β ↪ Word} {f : α → β}
    (hf : ComputableInPolyTime f ei eo) :
    ∃ (p : Program) (r : Rate), OracleFree p ∧ ∀ (s : Store) (x : α),
      RationalTape.Fresh 4 s → s.queryRev = ei x →
        Tape.Run p s {s with flag := false,queryRev := (eo (f x)).reverse}
          (r.eval (ei x).length) 0 := by
  classical
  obtain ⟨time,space,ht,_,k,S,hfin,tm,run⟩ := hf.tidy
  letI : Fintype S := Fintype.ofFinite S
  obtain ⟨C,D,hT⟩ := ht.exists_le
  obtain ⟨a,fa,A,ra⟩ := act (GroupOptimization.SignedSums.BitCompiler.start (k := k) tm.q₀)
  obtain ⟨b,fb,B,rb⟩ := load_code (k := k) (S := S)
  obtain ⟨g,fg,G,rg⟩ := GroupOptimization.SignedSums.BitCompiler.flag (L := Lanes k S) true
  obtain ⟨v,fv,V,rv⟩ := rewind_code (k := k) (S := S)
  obtain ⟨p,fp,P,rp⟩ := compiled_step tm
  let prog := a.seq ((b.loop).seq (g.seq ((v.loop).seq (g.seq p.loop))))
  obtain ⟨m,fm,M,rm⟩ := march_code (k := k) (S := S)
  obtain ⟨l,fl,L,rl⟩ := scrub_code (k := k) (S := S)
  let size := Rate.arg + 1
  let rate := Rate.const (A+4*G+V+L+30) + Rate.const (B+V+M+L+4)*size +
    Rate.const ((P+1)*C) * power size D
  refine ⟨prog.seq (g.seq (m.loop.seq (g.seq l.loop))),rate,
    ⟨⟨fa,fb,fg,fv,fg,fp⟩,fg,fm,fg,fl⟩,?_⟩
  intro s x fresh buf
  let w := ei x
  let init := Turing.wordsCfg (k := k) w (some tm.q₀) (fun _ ↦ []) []
  let last := tm.runFrom init (time x)
  have hfinal : last = Turing.wordsCfg (k := k) w none (fun _ ↦ []) (eo (f x)) :=
    (computesTidily_iff_runFrom.mp (run x)).1
  have h₀ := ra s (Local.mk (fun _ ↦ blank) s.queryRev s.flag : Picture k S)
  rw [render_empty s fresh,start_correct] at h₀
  rw [buf] at h₀
  have h₁ := load_loop rb s tm.q₀ [] w
  rw [List.nil_append] at h₁
  have h₂ := rg s (ready tm.q₀ w (w.length+1) false)
  have h₃ := rewind_loop rv s tm.q₀ w (w.length+1)
  have h₄ := rg s (ready tm.q₀ w 1 false)
  have h₅ := machine_loop tm rp s init (time x) (by change last.state = none; rw [hfinal]; rfl)
  have he : ready (k := k) tm.q₀ w 1 true = snapshot init := by
    simp only [ready,snapshot,init,Turing.wordsCfg,Local.mk.injEq,List.reverse_nil,Option.isSome_some,and_self,and_true]
    funext l
    cases l with
    | input j => simp [initialMem]
    | work i j => simp [initialMem,Turing.tapeOfList_nil]
    | state q => simp [initialMem]
  change Tape.Run g _ (render _ (ready (k := k) tm.q₀ w 1 true)) _ _ at h₄
  rw [he] at h₄
  have hrun := Tape.seq h₀ (Tape.seq h₁ (Tape.seq h₂ (Tape.seq h₃ (Tape.seq h₄ h₅))))
  let out := (eo (f x)).reverse
  have hlast : snapshot last = printed k S w out 1 false := by
    rw [hfinal]
    simp only [printed,snapshot,Turing.wordsCfg,out,Local.mk.injEq,Option.isSome_none,and_true]
    funext i
    cases i <;> simp [Turing.tapeOfList_nil]
  rw [show tm.runFrom init (time x) = last from rfl,hlast] at hrun
  have a₁ := rg s (printed k S w out 1 false)
  have a₂ := march_loop rm s w out 1 w.length (by omega)
  have a₃ := rg s (printed k S w out (w.length+1) false)
  change Tape.Run g _ (render s (printed k S w out (w.length+1) true)) _ _ at a₃
  rw [trail_start] at a₃
  have a₄ := scrub_loop rl s w out (w.length+1)
  have a₅ := Tape.seq hrun (Tape.seq a₁ (Tape.seq a₂ (Tape.seq a₃ a₄)))
  have hend : render s (home k S out) = {s with flag := false,queryRev := out} :=
    render_empty (L := Lanes k S) {s with flag := false,queryRev := out} fresh
  rw [hend] at a₅
  apply a₅.mono _ le_rfl
  simp only [rate,size,Rate.eval_mul,Rate.eval_add,Rate.eval_num,Rate.eval,power_eval]
  have hle : (P+1)*time x ≤ (P+1)*(C*(w.length+1)^D) := Nat.mul_le_mul_left _ (hT x)
  change _ ≤ _ + _ * (w.length+1)^D
  nlinarith only [hle]

def relocate (a : ℕ) : Instr → Instr
  | .base i => .base (RationalTape.shiftBits a i)
  | i => i

def offset (a : ℕ) : Program → Program
  | .skip => .skip
  | .op i => .op (relocate a i)
  | .seq p q => .seq (offset a p) (offset a q)
  | .branch p q => .branch (offset a p) (offset a q)
  | .loop p => .loop (offset a p)
  | .invoke p => .invoke (offset a p)
  | .hole i => nomatch i

theorem offset_free (a : ℕ) {p : Program} (hp : OracleFree p) : OracleFree (offset a p) := by
  induction p with
  | op i => cases i with
    | base j => cases j <;> first | trivial | exact hp
    | divmod => trivial
  | seq _ _ h g | branch _ _ h g => exact ⟨h hp.1,g hp.2⟩
  | loop _ h | invoke _ h => exact h hp
  | skip => trivial
  | hole i => nomatch i

private def bank (a : ℕ) (r s : ℕ → RationalTape.Tape Bool) (j : ℕ) :=
  if j < a then r j else s (j-a)

private theorem bank_update (a : ℕ) (r v : ℕ → RationalTape.Tape Bool) (i : ℕ) (u : RationalTape.Tape Bool) :
    Function.update (bank a r v) (a+i) u = bank a r (Function.update v i u) := by
  funext j
  by_cases h : j = a+i
  · simp [h,bank]
  · by_cases he : j < a
    · simp [Function.update_of_ne h,bank,he]
    · simp [Function.update_of_ne h,bank,he,Function.update_of_ne (show j-a ≠ i by omega)]

private def overlay (a : ℕ) (r s : Store) := {s with bit := bank a r.bit s.bit}

private theorem offset_primitive {s u : Store} {i : Instr} {e} {l k : Stack Empty}
    (hs : primitive none s k i = .next e u l) (a : ℕ) (r : Store) (g : Stack Empty → Stack Empty) :
    primitive none (overlay a r s) (g k) (relocate a i) = .next e (overlay a r u) (g l) := by
  have read (i : ℕ) : bank a r.bit s.bit (a+i) = s.bit i := by simp [bank]
  cases i with
  | divmod x y j b =>
    simp only [primitive] at hs
    split at hs <;> rename_i h <;> cases hs
    simp [primitive,relocate,overlay,h,RationalTape.Store.putRat]
  | base i =>
    cases i with
    | field op j b c =>
      by_cases ht : op = .div ∧ (s.rat c).read = 0
      · simp [primitive,RationalTape.primitive,ht] at hs
      · simp [primitive,RationalTape.primitive,ht] at hs
        obtain ⟨rfl,rfl,rfl⟩ := hs
        simp [primitive,RationalTape.primitive,relocate,RationalTape.shiftBits,overlay,ht,RationalTape.Store.putRat]
    | bitMove j d | bitWrite j | bitRead j =>
      cases hs
      simp [primitive,RationalTape.primitive,relocate,RationalTape.shiftBits,overlay,read,bank_update]
    | _ => cases hs <;> rfl

private theorem offset_reach {s u : Store} {t} {l k : Stack Empty}
    (h : Reach none noCalls k s t l u) (a : ℕ) (r : Store) :
    Reach none noCalls (k.map (Option.map (offset a))) (overlay a r s) t
      (l.map (Option.map (offset a))) (overlay a r u) := by
  induction h with
  | refl => exact .refl ..
  | call _ hc => nomatch hc
  | @next k s e z l t m y hs _ ih =>
    refine .next ?_ ih
    rcases k with _ | ⟨_ | p,k⟩
    · cases hs
    · cases hs; rfl
    cases p with
    | hole i => nomatch i
    | op i => exact offset_primitive (i := i) (k := k) hs a r (List.map (Option.map (offset a)))
    | loop | branch =>
      cases hs
      cases h : s.flag <;> simp [IntegerTape.step,offset,overlay,h]
    | _ => cases hs; rfl

theorem compile {α β : Type} {ei : α ↪ Word} {eo : β ↪ Word} {f : α → β}
    (a : ℕ) (hf : ComputableInPolyTime f ei eo) :
    ∃ (p : Program) (r : Rate), OracleFree p ∧ ∀ (s : Store) (x : α),
      RationalTape.Fresh a s → s.queryRev = ei x →
        Tape.Run p s {s with flag := false,queryRev := (eo (f x)).reverse}
          (r.eval (ei x).length) 0 := by
  obtain ⟨p,b,hp,h⟩ := word hf
  refine ⟨offset a p,b,offset_free a hp,?_⟩
  intro s x hs hx
  let v := {s with bit := fun j ↦ s.bit (a+j)}
  have hv : RationalTape.Fresh 4 v := fun i _ ↦ hs (a+i) (by omega)
  have hb : bank a s.bit v.bit = s.bit := by
    funext i
    by_cases hi : i < a
    · simp [bank,hi]
    · simp [bank,hi,v,Nat.add_sub_of_le (not_lt.mp hi)]
  obtain ⟨t,ht,hl,hc,hw⟩ := h v x hv hx
  have hr := offset_reach ht a s
  refine ⟨t,?_,hl,hc,hw⟩
  simp only [overlay,hb,List.map_cons,Option.map_some,List.map_nil] at hr
  exact hr

end Controller

/-! ### Sequential I/O for the driver

A register for an explicit input field uses unary v for the integer
v-1. This includes the signed ternary alphabet. The length of an
instruction stream pays for all the movements of its destination tape. -/
namespace Bus

open IntegerTape
open RationalTape (Tape Dir)
open SignedSums.Tape (op)

def Paid (p : Program) (s z : Store) (b : ℕ) : Prop :=
  ∃ t, Executes p s t z ∧ t.length ≤ b ∧ WritesFit t b

variable {p q : Program} {s z u : Store} {b c : ℕ}

theorem Paid.mono (h : Paid p s z b) (le : b ≤ c) : Paid p s z c := by
  obtain ⟨t,ht,hl,hw⟩ := h
  exact ⟨t,ht,hl.trans le,fun e he v hv ↦ (hw e he v hv).trans le⟩

theorem Paid.seq (h : Paid p s u b) (g : Paid q u z c) :
    Paid (.seq p q) s z (1+b+c) := by
  obtain ⟨t,ht,hl,hw⟩ := h
  obtain ⟨v,hv,hm,hf⟩ := g
  refine ⟨_,Embed.seq ht hv,by simp; omega,Embed.seq_fit ?_ ?_⟩
  · exact fun e he x hx ↦ (hw e he x hx).trans (by omega)
  · exact fun e he x hx ↦ (hf e he x hx).trans (by omega)

theorem Paid.iter (hs : s.flag = true) (h : Paid p s u b) (g : Paid (.loop p) u z c) :
    Paid (.loop p) s z (1+b+c) := by
  obtain ⟨t,ht,hl,hw⟩ := h
  obtain ⟨v,hv,hm,hf⟩ := g
  refine ⟨.base .tick :: (t++v),.next (by simp [step,hs])
    (reach_trans (reach_suffix ht [some (.loop p)]) hv),by simp; omega,Embed.seq_fit ?_ ?_⟩
  · exact fun e he x hx ↦ (hw e he x hx).trans (by omega)
  · exact fun e he x hx ↦ (hf e he x hx).trans (by omega)

theorem Paid.stop (p : Program) (hs : s.flag = false) : Paid (.loop p) s s 1 :=
  ⟨[.base .tick],.next (by simp [step,hs]) (.refl ..),le_rfl,
    by simp [WritesFit,Event.rationals,RationalTape.Event.rational]⟩

theorem Paid.branch (h : Paid (if s.flag then p else q) s z b) :
    Paid (.branch p q) s z (b+1) := by
  obtain ⟨t,ht,hl,hw⟩ := h
  refine ⟨.base .tick :: t,.next rfl ht,by simp; omega,?_⟩
  intro e he
  rcases List.mem_cons.mp he with rfl|he
  · simp [Event.rationals,RationalTape.Event.rational]
  exact fun v hv ↦ (hw e he v hv).trans (by omega)

theorem Paid.one {e : Event} (h : step none s [some p] = .next e z [])
    (hw : ∀ q ∈ e.rationals, RationalTape.ratSize q ≤ b) (le : 1 ≤ b := by decide) : Paid p s z b :=
  ⟨[e],.next h (.refl ..),le,by intro f hf; obtain rfl := List.mem_singleton.mp hf; exact hw⟩

theorem tick (h : step none s [some p] = .next (.base .tick) z []) : Paid p s z 1 :=
  Paid.one h (by simp [Event.rationals,RationalTape.Event.rational])

theorem Paid.of_run {n a} (h : SignedSums.Tape.Run p s z n a) : Paid p s z (3+n) := by
  obtain ⟨t,ht,hl,_,hw⟩ := h
  exact ⟨t,ht,by omega,fun e he v hv ↦ (hw e he v hv).trans (by omega)⟩

def buf (s : Store) (w : Word) (f : Bool := false) := {s with flag := f, queryRev := w}
def rat (s : Store) (i : ℕ) (t : Tape ℚ) := {s with rat := Function.update s.rat i t}
def bit (s : Store) (i : ℕ) (t : Tape Bool) := {s with bit := Function.update s.bit i t}

theorem pop (s : Store) (f x : Bool) (w : Word) :
    Paid (op .pop) (buf s (x::w) f) (buf s w x) 1 := tick rfl

theorem push (s : Store) (x : Bool) (w : Word) :
    Paid (op .push) (buf s w x) (buf s (x::w) x) 1 :=
  Paid.one (e := .base (.writeBit x)) rfl (by simp [Event.rationals,RationalTape.Event.rational])

theorem lit (s : Store) (i : ℕ) (v : RationalTape.Literal) :
    Paid (op (.literal i v)) s (s.putRat i v.value) 3 :=
  Paid.one (e := .base (.store v.value)) rfl
    (by simp [Event.rationals,RationalTape.Event.rational]; cases v <;> decide)

def unary (n : ℕ) : Word := List.replicate n true ++ [false]

@[simp] theorem unary_len (n : ℕ) : (unary n).length = n+1 := by simp [unary]
theorem unary_next (n : ℕ) : unary (n+1) = true :: unary n := by
  simp [unary,List.replicate_succ]

def count (p : Program) : Program :=
  .seq (op .pop) (.loop (.seq p (op .pop)))

theorem count_free (h : OracleFree p) : OracleFree (count p) := ⟨trivial,h,trivial⟩

theorem pop_unary (v : Store) (f : Bool) (n : ℕ) (w : Word) :
    Paid (op .pop) (buf v (unary n ++ w) f)
      (buf v ((unary n).tail ++ w) ((unary n).headD false)) 1 := by
  cases n with
  | zero => exact pop ..
  | succ n => rw [unary_next]; exact pop ..

theorem counted (v : ℕ → Store) (p : Program) (n b : ℕ)
    (h : ∀ i < n, ∀ w, Paid p (buf (v i) w true) (buf (v (i+1)) w true) b)
    (f : Bool) (w : Word) :
    Paid (count p) (buf (v 0) (unary n ++ w) f) (buf (v n) w) (3+n*(b+3)) := by
  have aux (i k : ℕ) (he : i+k=n) :
      Paid (.loop (.seq p (op .pop)))
        (buf (v i) ((unary k).tail ++ w) ((unary k).headD false)) (buf (v n) w)
        (1+k*(b+3)) := by
    induction k generalizing i with
    | zero =>
      rw [Nat.add_zero] at he
      subst i
      exact (Paid.stop _ rfl).mono (by simp)
    | succ k ih =>
      rw [unary_next]
      have hh := (h i (by omega) (unary k ++ w)).seq (pop_unary (v (i+1)) true k w)
      exact (Paid.iter rfl hh (ih (i+1) (by omega))).mono (by rw [Nat.succ_mul]; omega)
  exact ((pop_unary (v 0) f n w).seq (aux 0 n (by omega))).mono (by omega)

def val (n : ℕ) : ℚ := (n:ℚ)-1

@[simp] theorem val_zero : val 0 = -1 := by simp [val]
@[simp] theorem val_succ (n : ℕ) : val (n+1) = n := by simp [val]

theorem val_size (n : ℕ) : RationalTape.ratSize (val n) ≤ n+3 := by
  cases n with
  | zero => rw [val_zero]; decide
  | succ n => rw [val_succ,TapeData.natSize]; have : n.size ≤ n := Nat.size_le.mpr (Nat.lt_two_pow_self); omega

def number (i unit : ℕ) : Program :=
  .seq (op (.literal i .negOne)) (count (op (.field .add i i unit)))

theorem number_free (i unit : ℕ) : OracleFree (number i unit) := ⟨trivial,count_free trivial⟩

theorem number_run (s : Store) (i unit : ℕ) (ne : unit ≠ i) (one : (s.rat unit).read = 1)
    (n : ℕ) (w : Word) (f : Bool) :
    Paid (number i unit) (buf s (unary n ++ w) f) (buf (s.putRat i (val n)) w)
      (7+n*(n+6)) := by
  let P := op (.field .add i i unit)
  let v := fun j ↦ s.putRat i (val j)
  have h (j : ℕ) (hj : j < n) (w : Word) :
      Paid P (buf (v j) w true) (buf (v (j+1)) w true) (n+3) := by
    refine Paid.one (e := .base (.field .add (val (j+1)))) ?_ ?_ (by omega)
    · have ha : val j + 1 = val (j+1) := by simp [val]
      have hb : (s.rat unit).cell (s.rat unit).pos = 1 := one
      simp [v,P,op,step,primitive,RationalTape.primitive,RationalTape.FieldOp.value,RationalTape.Store.putRat,buf,ne,
        RationalTape.Tape.read,RationalTape.Tape.write,hb,ha,Function.update_idem]
    · simp only [Event.rationals,RationalTape.Event.rational,Option.toList_some,List.mem_singleton]
      rintro _ rfl
      exact (val_size _).trans (by omega)
  have h₁ : Paid (op (.literal i .negOne)) (buf s (unary n ++ w) f)
      (buf (v 0) (unary n ++ w) f) 3 := by
    rw [show v 0 = s.putRat i RationalTape.Literal.negOne.value from by simp [v,RationalTape.Literal.value]]
    exact lit .. 
  exact (h₁.seq (counted v P n (n+3) h f w)).mono (le_of_eq (by ring))

def marchR (i : ℕ) (d : Dir) : Program := count (op (.ratMove i d))
def marchB (i : ℕ) (d : Dir) : Program := count (op (.bitMove i d))

def shift (d : Dir) (a b : ℕ) := match d with | .left => a-b | .right => a+b

theorem marchR_run (s : Store) (i : ℕ) (d : Dir) (n : ℕ) (w : Word) (f : Bool) :
    Paid (marchR i d) (buf s (unary n ++ w) f)
      (buf (rat s i {s.rat i with pos := shift d (s.rat i).pos n}) w) (3+4*n) := by
  let v (j : ℕ) := rat s i {s.rat i with pos := shift d (s.rat i).pos j}
  have h (j : ℕ) (_ : j < n) (w : Word) :
      Paid (op (.ratMove i d)) (buf (v j) w true) (buf (v (j+1)) w true) 1 := by
    apply tick
    cases d <;> simp [step,op,primitive,RationalTape.primitive,v,rat,buf,shift,RationalTape.Tape.move,
      Nat.sub_sub,Nat.add_assoc]
  have h₀ : v 0 = s := by cases d <;> simp [v,shift,rat,Function.update_eq_self]
  have hr := counted v _ _ _ h f w
  rw [h₀] at hr
  exact hr.mono (by omega)

theorem marchB_run (s : Store) (i : ℕ) (d : Dir) (n : ℕ) (w : Word) (f : Bool) :
    Paid (marchB i d) (buf s (unary n ++ w) f)
      (buf (bit s i {s.bit i with pos := shift d (s.bit i).pos n}) w) (3+4*n) := by
  let v (j : ℕ) := bit s i {s.bit i with pos := shift d (s.bit i).pos j}
  have h (j : ℕ) (_ : j < n) (w : Word) :
      Paid (op (.bitMove i d)) (buf (v j) w true) (buf (v (j+1)) w true) 1 := by
    apply tick
    cases d <;> simp [step,op,primitive,RationalTape.primitive,v,bit,buf,shift,RationalTape.Tape.move,
      Nat.sub_sub,Nat.add_assoc]
  have h₀ : v 0 = s := by cases d <;> simp [v,shift,bit,Function.update_eq_self]
  have hr := counted v _ _ _ h f w
  rw [h₀] at hr
  exact hr.mono (by omega)

def spool {α} (t : Tape α) : List α → Tape α
  | [] => t
  | x :: xs => spool ((t.write x).move .right) xs

@[simp] theorem spool_pos {α} (t : Tape α) (xs : List α) :
    (spool t xs).pos = t.pos + xs.length := by
  induction xs generalizing t with
  | nil => rfl
  | cons x xs ih =>
    rw [spool,ih]
    simp [Tape.move,Tape.write]
    omega

theorem spool_cell {α} (t : Tape α) (xs : List α) (j : ℕ) :
    (spool t xs).cell j =
      if j < t.pos then t.cell j else (xs[j-t.pos]?).getD (t.cell j) := by
  induction xs generalizing t with
  | nil => simp [spool]
  | cons x xs ih =>
    rw [spool,ih]
    rcases lt_trichotomy j t.pos with h|h|h
    · simp [Tape.move,Tape.write,h,h.ne,show j < t.pos + 1 by omega]
    · simp [Tape.move,Tape.write,h]
    · have e : j-t.pos = (j-(t.pos+1))+1 := by omega
      simp [Tape.move,Tape.write,h.ne',not_lt.mpr h.le,not_le.mpr h,e]

def strip {α} (xs : List α) (d : α) : Tape α := ⟨0,fun j ↦ xs[j]?.getD d⟩

def laid {α} (t : Tape α) (xs : List α) : Tape α := ⟨0,(spool t xs).cell⟩

theorem laid_strip {α} (d : α) (xs : List α) :
    laid (strip [] d) xs = strip xs d := by
  unfold laid strip
  congr 1
  funext j
  simp [spool_cell,strip]

def stream : List ℕ → Word
  | [] => [false]
  | x :: xs => true :: (unary x ++ stream xs)

def ribbon (xs : List ℕ) : Word := stream xs ++ unary xs.length

def feed (p : Program) : Program := .seq (op .pop) (.loop (.seq p (op .pop)))

theorem feed_run (p : Program) (act : Store → ℕ → Store) (ok : Store → Prop)
    (h : ∀ s, ok s → ∀ n w, Paid p (buf s (unary n ++ w) true) (buf (act s n) w)
      (12+n*(n+6)+n) ∧ ok (act s n))
    (s : Store) (hs : ok s) (xs : List ℕ) (w : Word) (f : Bool) :
    Paid (feed p) (buf s (stream xs ++ w) f) (buf (xs.foldl act s) w)
      (20*((stream xs).length+1)^2) := by
  have aux (s : Store) (hs : ok s) (ys : List ℕ) :
      Paid (.loop (.seq p (op .pop)))
        (buf s ((stream ys).tail ++ w) ((stream ys).headD false))
        (buf (ys.foldl act s) w) (20*(stream ys).length^2) := by
    induction ys generalizing s with
    | nil => exact (Paid.stop _ rfl).mono (by decide)
    | cons x ys ih =>
      obtain ⟨ha,hb⟩ := h s hs x (stream ys ++ w)
      have hp : Paid (op .pop) (buf (act s x) (stream ys ++ w))
          (buf (act s x) ((stream ys).tail ++ w) ((stream ys).headD false)) 1 := by
        cases ys <;> exact pop ..
      simp only [stream,List.tail_cons,List.headD_cons,List.append_assoc,List.foldl_cons]
      exact (Paid.iter rfl (ha.seq hp) (ih _ hb)).mono (by
        simp only [List.length_cons,List.length_append,unary_len]; ring_nf; omega)
  have hp : Paid (op .pop) (buf s (stream xs ++ w) f)
      (buf s ((stream xs).tail ++ w) ((stream xs).headD false)) 1 := by
    cases xs <;> exact pop ..
  exact (hp.seq (aux s hs xs)).mono (by ring_nf; omega)

def advance (i : ℕ) (s : Store) (n : ℕ) :=
  rat s i (((s.rat i).write (val n)).move .right)

theorem advance_all (i : ℕ) (s : Store) (xs : List ℕ) :
    xs.foldl (advance i) s = rat s i (spool (s.rat i) (xs.map val)) := by
  induction xs generalizing s with
  | nil => simp [rat,spool,Function.update_eq_self]
  | cons x xs ih =>
    rw [List.foldl_cons,ih]
    simp [advance,rat,spool,Function.update_idem]

def load (i unit : ℕ) : Program :=
  .seq (feed (.seq (number i unit) (op (.ratMove i .right)))) (marchR i .left)

theorem load_free (i unit : ℕ) : OracleFree (load i unit) :=
  ⟨⟨trivial,⟨number_free ..,trivial⟩,trivial⟩,count_free trivial⟩

theorem load_run (s : Store) (i unit : ℕ) (ne : unit ≠ i) (one : (s.rat unit).read = 1)
    (pos : (s.rat i).pos = 0) (xs : List ℕ) (w : Word) (f : Bool) :
    Paid (load i unit) (buf s (ribbon xs ++ w) f)
      (buf (rat s i (laid (s.rat i) (xs.map val))) w)
      (30*((ribbon xs).length+1)^2) := by
  let P := (number i unit).seq (op (.ratMove i .right))
  have step' (z : Store) (hz : (z.rat unit).read = 1) (n : ℕ) (q : Word) :
      Paid P (buf z (unary n ++ q) true) (buf (advance i z n) q) (12+n*(n+6)+n) ∧
      ((advance i z n).rat unit).read = 1 := by
    have hm : Paid (op (.ratMove i .right)) (buf (z.putRat i (val n)) q)
        (buf (advance i z n) q) 1 := by
      apply tick
      simp [op,step,primitive,RationalTape.primitive,RationalTape.Store.putRat,advance,rat,buf,Function.update_idem]
    exact ⟨((number_run z i unit ne hz n q true).seq hm).mono (by omega), by simp [advance,rat,ne,hz]⟩
  have ha := feed_run P _ (fun z ↦ (z.rat unit).read = 1) step' s one xs (unary xs.length ++ w) f
  rw [advance_all] at ha
  have hb := marchR_run (rat s i (spool (s.rat i) (xs.map val))) i .left xs.length w false
  have hh := ha.seq hb
  simp only [rat,Function.update_self,spool_pos,List.length_map,pos,Nat.zero_add,shift,
    Nat.sub_self,Function.update_idem] at hh
  rw [ribbon,List.append_assoc]
  exact hh.mono (by simp only [List.length_append,unary_len]; ring_nf; omega)

def printOne (i unit : ℕ) : Program := .seq (number i unit) (op (.emitRat i))

def printed (i : ℕ) (s : Store) (n : ℕ) :=
  {s.putRat i (val n) with outputRev := val n :: s.outputRev}

theorem print_all (i : ℕ) (s : Store) (xs : List ℕ) :
    (xs.foldl (printed i) s).result = (s.result.1,s.result.2 ++ xs.map val) := by
  induction xs generalizing s with
  | nil => simp
  | cons n ns ih =>
    rw [List.foldl_cons,ih]
    simp [printed,RationalTape.Store.result,RationalTape.Store.putRat]

theorem print_run (s : Store) (i unit : ℕ) (ne : unit ≠ i) (one : (s.rat unit).read = 1)
    (xs : List ℕ) (w : Word) (f : Bool) :
    Paid (feed (printOne i unit)) (buf s (stream xs ++ w) f)
      (buf (xs.foldl (printed i) s) w) (20*((stream xs).length+1)^2) := by
  apply feed_run _ _ (fun z ↦ (z.rat unit).read = 1) _ s one
  intro z hz n q
  have hm : Paid (op (.emitRat i)) (buf (z.putRat i (val n)) q)
      (buf (printed i z n) q) (n+3) := by
    refine Paid.one (e := .base (.store (val n))) ?_ ?_ (by omega)
    · simp [op,step,primitive,RationalTape.primitive,RationalTape.Store.putRat,printed,buf,RationalTape.Tape.read,RationalTape.Tape.write]
    · simpa [Event.rationals,RationalTape.Event.rational] using val_size n
  exact ⟨((number_run z i unit ne hz n q true).seq hm).mono (by omega),
    by simp [printed,RationalTape.Store.putRat,ne,hz]⟩

def dim (i : ℕ) : Program :=
  .seq (count (.seq (op (.bitWrite i)) (op (.bitMove i .right)))) (marchB i .left)

def dimWord (n : ℕ) := unary n ++ unary n

def header (n : ℕ) : Tape Bool := ⟨0,fun j ↦ decide (j < n)⟩

theorem dim_free (i : ℕ) : OracleFree (dim i) :=
  ⟨count_free ⟨trivial,trivial⟩,count_free trivial⟩

theorem dim_run (s : Store) (i : ℕ) (hi : s.bit i = header 0) (n : ℕ) (w : Word) (f : Bool) :
    Paid (dim i) (buf s (dimWord n ++ w) f) (buf (bit s i (header n)) w) (7+10*n) := by
  let v (j : ℕ) := bit s i {header j with pos := j}
  let p : Program := .seq (op (.bitWrite i)) (op (.bitMove i .right))
  have h (j : ℕ) (_ : j < n) (w : Word) :
      Paid p (buf (v j) w true) (buf (v (j+1)) w true) 3 := by
    have h₁ : Paid (op (.bitWrite i)) (buf (v j) w true)
        (buf (bit s i {header (j+1) with pos := j}) w true) 1 := by
      apply tick
      have he : Function.update (fun a : ℕ ↦ decide (a < j)) j true =
          (fun a : ℕ ↦ decide (a < j+1)) := by
        funext a
        by_cases ha : a=j
        · simp [ha]
        · simp [ha,show a < j ↔ a < j+1 by omega]
      simp [op,step,primitive,RationalTape.primitive,v,buf,bit,Tape.write,header,he,Function.update_idem]
    refine h₁.seq (tick ?_)
    simp [op,step,primitive,RationalTape.primitive,v,buf,bit,Tape.move,Function.update_idem]
  have hz : v 0 = s := by
    change bit s i (header 0) = s
    rw [← hi]
    simp [bit,Function.update_eq_self]
  have hf := counted v p n 3 h f (unary n ++ w)
  rw [hz] at hf
  have hh := hf.seq (marchB_run (v n) i .left n w false)
  simp only [v,bit,Function.update_self,shift,Nat.sub_self,Function.update_idem] at hh
  rw [dimWord,List.append_assoc]
  exact hh.mono (by omega)

/- A parked word lies to the left of its cursor. The adjacent tape
carries an origin mark. Reading back clears both tracks. -/

def saved (s : Store) (j : ℕ) (xs : Word) : Store :=
  bit (bit s j {strip xs false with pos := xs.length}) (j+1) {header 1 with pos := xs.length}

def dock (s : Store) (j : ℕ) : Store :=
  bit (bit s j (strip [] false)) (j+1) (header 0)

theorem dock_self (s : Store) (j : ℕ) (h : RationalTape.Fresh j s) : dock s j = s := by
  have h₀ (i) (le : j ≤ i) : s.bit i = strip [] false := by
    obtain ⟨hp,hc⟩ := h i le
    cases he : s.bit i with
    | mk p f =>
      rw [he] at hp hc
      exact congrArg₂ Tape.mk hp (funext hc)
  have e : header 0 = strip [] false := by
    simp [header,strip]
  rw [dock,← h₀ j le_rfl,e,← h₀ (j+1) (by omega)]
  simp [bit,Function.update_eq_self]

def putBit (s : Store) (j : ℕ) := bit s j ((s.bit j).write s.flag)
def walkBit (s : Store) (j : ℕ) (d : Dir) := bit s j ((s.bit j).move d)
def flag (s : Store) (v : Bool) := {s with flag := v}
def readBit (s : Store) (j : ℕ) := flag s (s.bit j).read

theorem put_run (s : Store) (j : ℕ) : Paid (op (.bitWrite j)) s (putBit s j) 1 := tick rfl
theorem walk_run (s : Store) (j : ℕ) (d : Dir) :
    Paid (op (.bitMove j d)) s (walkBit s j d) 1 := tick rfl
theorem flag_run (s : Store) (v : Bool) : Paid (op (.setFlag v)) s (flag s v) 1 := tick rfl
theorem read_run (s : Store) (j : ℕ) : Paid (op (.bitRead j)) s (readBit s j) 1 := tick rfl
theorem pending_run (s : Store) : Paid (op .pending) s (flag s (!s.queryRev.isEmpty)) 1 := tick rfl

def stowBody (j : ℕ) : Program := .seq (op .pop) (.seq (op (.bitWrite j))
  (.seq (op (.bitMove j .right)) (.seq (op (.bitMove (j+1) .right)) (op .pending))))

def stow (j : ℕ) : Program := .seq (.seq (op (.setFlag true)) (.seq (op (.bitWrite (j+1)))
  (op .pending))) (.loop (stowBody j))

theorem stow_free (j : ℕ) : OracleFree (stow j) := by repeat' constructor

private theorem store_bit (xs : Word) (x : Bool) :
    Function.update (strip xs false).cell xs.length x = (strip (xs++[x]) false).cell := by
  funext i
  rcases lt_trichotomy i xs.length with h|h|h
  · simp [strip,h.ne,List.getElem?_append_left h]
  · simp [strip,h]
  · simp [strip,h.ne',List.getElem?_eq_none (by omega : xs.length ≤ i),
      List.getElem?_eq_none (by simp; omega : (xs++[x]).length ≤ i)]

private theorem forget_bit (xs : Word) (x : Bool) :
    Function.update (strip (xs++[x]) false).cell xs.length false = (strip xs false).cell := by
  rw [← store_bit,Function.update_idem]
  have h : (strip xs false).cell xs.length = false := by simp [strip]
  exact (congrArg (Function.update (strip xs false).cell xs.length) h.symm).trans
    (Function.update_eq_self ..)

private theorem stow_loop (s : Store) (j : ℕ) (xs ys : Word) :
    Paid (.loop (stowBody j)) (buf (saved s j xs) ys (!ys.isEmpty))
      (buf (saved s j (xs++ys)) []) (1+10*ys.length) := by
  induction ys generalizing xs with
  | nil =>
    rw [List.append_nil]
    exact (Paid.stop _ rfl).mono (by simp)
  | cons y ys ih =>
    have ha : Paid (stowBody j) (buf (saved s j xs) (y::ys) true)
        (buf (saved s j (xs++[y])) ys (!ys.isEmpty)) 9 := by
      have run := (pop (saved s j xs) true y ys).seq ((put_run _ j).seq
        ((walk_run _ j .right).seq ((walk_run _ (j+1) .right).seq (pending_run _))))
      convert run using 1 <;> try rfl
      simp [flag,walkBit,putBit,buf,saved,bit,Tape.move,Tape.write,store_bit,Function.update_idem,
        Function.update_comm (show j ≠ j+1 by omega)]
    have hh := Paid.iter rfl ha (ih (xs++[y]))
    rw [List.append_assoc,List.singleton_append] at hh
    exact hh.mono (by simp; omega)

theorem stow_run (s : Store) (j : ℕ) (xs : Word) (f : Bool) :
    Paid (stow j) (buf (dock s j) xs f) (buf (saved s j xs) []) (7+10*xs.length) := by
  have hr := (flag_run (buf (dock s j) xs f) true).seq ((put_run _ (j+1)).seq (pending_run _))
  have e : flag (putBit (flag (buf (dock s j) xs f) true) (j+1)) (!xs.isEmpty) =
      buf (saved s j []) xs (!xs.isEmpty) := by
    have z : Function.update (header 0).cell 0 true = (header 1).cell := by
      funext i
      cases i <;> simp [header]
    simp only [flag,putBit,dock,saved,bit,buf,Function.update_self,Tape.write,Function.update_idem]
    rw [show (header 0).pos = 0 from rfl,z]
    rfl
  change Paid _ _ (flag _ (!xs.isEmpty)) _ at hr
  rw [e] at hr
  exact (hr.seq (stow_loop s j [] xs)).mono (by omega)

def pushed (s : Store) := {s with queryRev := s.flag :: s.queryRev}

theorem pushed_run (s : Store) : Paid (op .push) s (pushed s) 1 :=
  push s s.flag s.queryRev

def fetch (j : ℕ) : Program :=
  .seq (op (.bitMove (j+1) .left)) (.seq (op (.bitMove j .left))
    (.seq (op (.bitRead j)) (.seq (op .push) (.seq (op (.setFlag false))
      (.seq (op (.bitWrite j)) (op (.setFlag true)))))))

def unroll (j : ℕ) : Program := .seq (op (.bitRead (j+1)))
  (.branch (.seq (op (.setFlag false)) (op (.bitWrite (j+1)))) (fetch j))

def restore (j : ℕ) : Program := .seq (op (.setFlag true)) (.loop (unroll j))

theorem restore_free (j : ℕ) : OracleFree (restore j) := by repeat' constructor

private theorem fetch_run (s : Store) (j : ℕ) (xs : Word) (x : Bool) (w : Word) :
    Paid (fetch j) (buf (saved s j (xs++[x])) w)
      (buf (saved s j xs) (x::w) true) 13 := by
  have h := (walk_run (buf (saved s j (xs++[x])) w) (j+1) .left).seq
    ((walk_run _ j .left).seq ((read_run _ j).seq ((pushed_run _).seq
      ((flag_run _ false).seq ((put_run _ j).seq (flag_run _ true))))))
  convert h using 1 <;> try rfl
  have read : (strip (xs++[x]) false).cell xs.length = x := by simp [strip]
  simp [flag,readBit,pushed,walkBit,putBit,buf,saved,bit,Tape.move,Tape.read,Tape.write,read,
    forget_bit,Function.update_idem,Function.update_comm (show j ≠ j+1 by omega)]

private theorem unroll_run (s : Store) (j : ℕ) (xs : Word) (w : Word) :
    Paid (.loop (unroll j)) (buf (saved s j xs) w true)
      (buf (dock s j) (xs++w)) (8+17*xs.length) := by
  induction xs using List.reverseRecOn generalizing w with
  | nil =>
    have rd : Paid (op (.bitRead (j+1))) (buf (saved s j []) w true)
        (buf (saved s j []) w true) 1 := by
      apply tick
      simp [op,step,primitive,RationalTape.primitive,buf,saved,bit,header,Tape.read]
    have hd := (flag_run (buf (saved s j []) w true) false).seq (put_run _ (j+1))
    have he : putBit (flag (buf (saved s j []) w true) false) (j+1) = buf (dock s j) w := by
      have z : Function.update (header 1).cell 0 false = (header 0).cell := by
        funext i
        cases i <;> simp [header]
      simp only [flag,putBit,dock,saved,bit,buf,Function.update_self,Tape.write,Function.update_idem]
      rw [List.length_nil,z]
      rfl
    rw [he] at hd
    have hr : Paid (unroll j) (buf (saved s j []) w true) (buf (dock s j) w) 6 :=
      rd.seq (Paid.branch (p := .seq (op (.setFlag false)) (op (.bitWrite (j+1))))
        (q := fetch j) hd)
    exact (Paid.iter rfl hr (Paid.stop _ rfl)).mono (by decide)
  | append_singleton xs x ih =>
    have rd : Paid (op (.bitRead (j+1))) (buf (saved s j (xs++[x])) w true)
        (buf (saved s j (xs++[x])) w) 1 := by
      apply tick
      simp [op,step,primitive,RationalTape.primitive,buf,saved,bit,header,Tape.read]
    have hr : Paid (unroll j) (buf (saved s j (xs++[x])) w true)
        (buf (saved s j xs) (x::w) true) 16 :=
      rd.seq (Paid.branch (p := .seq (op (.setFlag false)) (op (.bitWrite (j+1))))
        (q := fetch j) (fetch_run ..))
    rw [List.append_assoc,List.singleton_append]
    exact (Paid.iter rfl hr (ih (x::w))).mono (by simp; omega)

theorem restore_run (s : Store) (j : ℕ) (xs : Word) (w : Word) (f : Bool) :
    Paid (restore j) (buf (saved s j xs) w f)
      (buf (dock s j) (xs++w)) (10+17*xs.length) :=
  ((flag_run _ true).seq (unroll_run s j xs w)).mono (by omega)

/- The space estimate is independent of the sizes and values of rational
intermediates. It applies also to the cursor tapes after redirection. -/

def Trim {α} (t : Tape α) (d : α) (n : ℕ) :=
  t.pos ≤ n ∧ ∀ j, n ≤ j → t.cell j = d

structure Room (s : Store) (n : ℕ) : Prop where
  rat : ∀ i, Trim (s.rat i) 0 n
  bit : ∀ i, Trim (s.bit i) false n
  query : s.queryRev.length ≤ n

theorem Trim.mono {α} {t : Tape α} {d} {n m} (h : Trim t d n) (le : n ≤ m) : Trim t d m :=
  ⟨h.1.trans le,fun i hi ↦ h.2 i (le.trans hi)⟩

theorem Trim.move {α} {t : Tape α} {d} {n} (h : Trim t d n) (m : Dir) :
    Trim (t.move m) d (n+1) := by
  refine ⟨?_,(h.mono (Nat.le_succ _)).2⟩
  have := h.1
  cases m <;> simp [Tape.move] <;> omega

theorem Trim.write {α} {t : Tape α} {d} {n} (h : Trim t d n) (x : α) :
    Trim (t.write x) d (n+1) := by
  refine ⟨(h.mono (Nat.le_succ _)).1,fun j hj ↦ ?_⟩
  have := h.1
  simp [Tape.write,Function.update_of_ne (show j ≠ t.pos by omega),h.2 j (by omega)]

variable {n : ℕ}

theorem Room.mono (h : Room s n) (le : n ≤ b) : Room s b :=
  ⟨fun i ↦ (h.rat i).mono le,fun i ↦ (h.bit i).mono le,h.query.trans le⟩

theorem Room.more (h : Room s n) : Room s (n+1) := h.mono (Nat.le_succ _)

theorem Room.rat_change (h : Room s n) (i : ℕ) (t : Tape ℚ) (ht : Trim t 0 (n+1)) :
    Room (Bus.rat s i t) (n+1) := by
  refine ⟨fun j ↦ ?_,h.more.bit,h.more.query⟩
  by_cases he : j=i
  · simpa [Bus.rat,he] using ht
  · simpa [Bus.rat,he] using h.more.rat j

theorem Room.bit_change (h : Room s n) (i : ℕ) (t : Tape Bool) (ht : Trim t false (n+1)) :
    Room (Bus.bit s i t) (n+1) := by
  refine ⟨h.more.rat,fun j ↦ ?_,h.more.query⟩
  by_cases he : j=i
  · simpa [Bus.bit,he] using ht
  · simpa [Bus.bit,he] using h.more.bit j

theorem Room.put (h : Room s n) (i) (x) : Room (s.putRat i x) (n+1) :=
  h.rat_change i _ ((h.rat i).write x)

theorem Room.instruction {ι} (h : Room s n) {k l : Stack ι} {e a}
    (hs : primitive none s k a = .next e u l) : Room u (n+2) := by
  cases a with
  | divmod =>
    simp only [primitive] at hs
    split at hs <;> cases hs
    exact (h.put ..).put ..
  | base i =>
    cases i with
    | field op j a b =>
      by_cases bad : op = .div ∧ (s.rat b).read = 0
      · simp [primitive,RationalTape.primitive,bad] at hs
      · simp [primitive,RationalTape.primitive,bad] at hs
        obtain ⟨rfl,rfl,rfl⟩ := hs
        exact (h.put ..).more
    | literal | copy => cases hs; exact (h.put ..).more
    | ratMove i d => cases hs; exact (h.rat_change i _ ((h.rat i).move d)).more
    | bitMove i d => cases hs; exact (h.bit_change i _ ((h.bit i).move d)).more
    | bitWrite i => cases hs; exact (h.bit_change i _ ((h.bit i).write _)).more
    | push =>
      cases hs
      exact ⟨h.more.more.rat,h.more.more.bit,(Nat.succ_le_succ h.query).trans (by omega)⟩
    | pop =>
      cases hs
      exact ⟨h.more.more.rat,h.more.more.bit,
        show s.queryRev.tail.length ≤ n+2 from by rw [List.length_tail]; have := h.query; omega⟩
    | _ => cases hs <;> exact ⟨h.more.more.rat,h.more.more.bit,h.more.more.query⟩

theorem Room.next {ι} (h : Room s n) {k l : Stack ι} {e}
    (hs : step none s k = .next e u l) : Room u (n+2) := by
  rcases k with _ | ⟨_ | p, k⟩
  · cases hs
  · cases hs; exact h.more.more
  cases p with
  | op a => exact h.instruction (a := a) (k := k) hs
  | _ => cases hs <;> exact h.more.more

theorem Trim.strip {α} (xs : List α) (d : α) (le : xs.length ≤ n) :
    Trim (Bus.strip xs d) d n := by
  refine ⟨Nat.zero_le _,fun j hj ↦ ?_⟩
  simp [Bus.strip,List.getElem?_eq_none (le.trans hj)]

theorem Room.initial (dims : List ℕ) (blocks : List (List ℚ))
    (hd : ∀ d ∈ dims, d ≤ n) (hb : ∀ b ∈ blocks, b.length ≤ n) :
    Room (IntegerTape.initial dims blocks) n := by
  refine ⟨fun i ↦ Trim.strip _ _ ?_,fun i ↦ ⟨Nat.zero_le _,fun j hj ↦ ?_⟩,Nat.zero_le _⟩
  · change (blocks[i]?.getD []).length ≤ _
    cases he : blocks[i]? with
    | none => exact Nat.zero_le _
    | some x => exact hb x (List.mem_of_getElem? he)
  · change decide (j < dims[i]?.getD 0) = false
    have le : dims[i]?.getD 0 ≤ n := by
      cases he : dims[i]? with
      | none => exact Nat.zero_le _
      | some x => exact hd x (List.mem_of_getElem? he)
    exact decide_eq_false (not_lt.mpr (le.trans hj))

def vacant {α} (d : α) : Tape α := ⟨0,fun _ ↦ d⟩

def swept {α} (t : Tape α) (d : α) (j : ℕ) : Tape α :=
  ⟨j,fun i ↦ if i < j then d else t.cell i⟩

theorem swept_step {α} (t : Tape α) (d : α) (j : ℕ) :
    ((swept t d j).write d).move .right = swept t d (j+1) := by
  unfold swept Tape.write Tape.move
  congr 1
  funext i
  by_cases h : i=j
  · simp [h]
  · simp [h,show i < j ↔ i < j+1 by omega]

theorem swept_end {α} {t : Tape α} {d} (ht : Trim t d n) :
    {(swept t d n) with pos := 0} = vacant d := by
  dsimp only [swept,vacant]
  congr 1
  funext j
  by_cases h : j < n
  · simp [h]
  · simp [h,ht.2 j (not_lt.mp h)]

def rinseWord (n : ℕ) := unary n ++ unary n ++ unary n

def rinseR (i : ℕ) : Program :=
  .seq (marchR i .left) (.seq (count (.seq (op (.literal i .zero)) (op (.ratMove i .right))))
    (marchR i .left))

def rinseB (i : ℕ) : Program :=
  .seq (marchB i .left) (.seq (count (.seq (op (.setFlag false))
    (.seq (op (.bitWrite i)) (.seq (op (.bitMove i .right)) (op (.setFlag true))))))
    (marchB i .left))

theorem rinseR_run (s : Store) (i : ℕ) (h : Trim (s.rat i) 0 n) (w : Word) (f : Bool) :
    Paid (rinseR i) (buf s (rinseWord n ++ w) f)
      (buf (rat s i (vacant 0)) w) (11+16*n) := by
  let v (j : ℕ) := rat s i (swept (s.rat i) 0 j)
  let P : Program := .seq (op (.literal i .zero)) (op (.ratMove i .right))
  have hh (j : ℕ) (_ : j < n) (q : Word) :
      Paid P (buf (v j) q true) (buf (v (j+1)) q true) 5 := by
    refine (lit _ i .zero).seq (tick ?_)
    simp [op,step,primitive,RationalTape.primitive,RationalTape.Store.putRat,rat,v,buf,RationalTape.Literal.value,
      Function.update_idem,swept_step]
  have ha := marchR_run s i .left n (unary n ++ (unary n ++ w)) f
  have hz : rat s i {s.rat i with pos := shift .left (s.rat i).pos n} = v 0 := by
    simp [v,swept,shift,Nat.sub_eq_zero_of_le h.1]
  rw [hz] at ha
  have hb := counted v _ _ _ hh false (unary n ++ w)
  have hc := marchR_run (v n) i .left n w false
  have he : rat (v n) i {(v n).rat i with pos := shift .left ((v n).rat i).pos n} =
      rat s i (vacant 0) := by
    rw [← swept_end h]
    simp [rat,v,shift,swept,Function.update_idem]
  rw [he] at hc
  simp only [rinseWord,List.append_assoc]
  exact (ha.seq (hb.seq hc)).mono (by omega)

theorem rinseB_run (s : Store) (i : ℕ) (h : Trim (s.bit i) false n) (w : Word) (f : Bool) :
    Paid (rinseB i) (buf s (rinseWord n ++ w) f)
      (buf (bit s i (vacant false)) w) (11+18*n) := by
  let v (j : ℕ) := bit s i (swept (s.bit i) false j)
  let P : Program := .seq (op (.setFlag false))
    (.seq (op (.bitWrite i)) (.seq (op (.bitMove i .right)) (op (.setFlag true))))
  have hh (j : ℕ) (_ : j < n) (q : Word) :
      Paid P (buf (v j) q true) (buf (v (j+1)) q true) 7 := by
    have run := (flag_run (buf (v j) q true) false).seq ((put_run _ i).seq
      ((walk_run _ i .right).seq (flag_run _ true)))
    convert run using 1 <;> try rfl
    simp [flag,walkBit,putBit,buf,bit,v,Function.update_idem,swept_step]
  have ha := marchB_run s i .left n (unary n ++ (unary n ++ w)) f
  have hz : bit s i {s.bit i with pos := shift .left (s.bit i).pos n} = v 0 := by
    simp [v,swept,shift,Nat.sub_eq_zero_of_le h.1]
  rw [hz] at ha
  have hb := counted v _ _ _ hh false (unary n ++ w)
  have hc := marchB_run (v n) i .left n w false
  have he : bit (v n) i {(v n).bit i with pos := shift .left ((v n).bit i).pos n} =
      bit s i (vacant false) := by
    rw [← swept_end h]
    simp [bit,v,shift,swept,Function.update_idem]
  rw [he] at hc
  simp only [rinseWord,List.append_assoc]
  exact (ha.seq (hb.seq hc)).mono (by omega)

def clear (s : Store) (j : ℕ) :=
  {s with rat := fun i ↦ if i < j then vacant 0 else s.rat i,
          bit := fun i ↦ if i < j then vacant false else s.bit i}

def wipeWord (n : ℕ) : ℕ → Word
  | 0 => []
  | j+1 => wipeWord n j ++ (rinseWord n ++ rinseWord n)

def wipe : ℕ → Program
  | 0 => op (.setFlag false)
  | j+1 => .seq (wipe j) (.seq (rinseR j) (rinseB j))

theorem wipe_free (j : ℕ) : OracleFree (wipe j) := by
  induction j with
  | zero => trivial
  | succ j ih =>
    exact ⟨ih,⟨count_free trivial,count_free ⟨trivial,trivial⟩,count_free trivial⟩,
      count_free trivial,count_free ⟨trivial,trivial,trivial,trivial⟩,count_free trivial⟩

def Sheltered (s : Store) (j n : ℕ) :=
  ∀ i < j, Trim (s.rat i) 0 n ∧ Trim (s.bit i) false n

theorem wipe_run (s : Store) (j : ℕ) (h : Sheltered s j n) (w : Word) (f : Bool) :
    Paid (wipe j) (buf s (wipeWord n j ++ w) f) (buf (clear s j) w) (1+j*(24+34*n)) := by
  induction j generalizing w with
  | zero =>
    have : clear s 0 = s := by simp [clear]
    rw [this,wipeWord,List.nil_append,Nat.zero_mul,Nat.add_zero]
    exact flag_run _ false
  | succ j ih =>
    have ha := ih (fun i hi ↦ h i (by omega)) (rinseWord n ++ (rinseWord n ++ w))
    have hb := rinseR_run (clear s j) j (n := n) (by simpa [clear] using (h j (by omega)).1)
      (rinseWord n ++ w) false
    have hc := rinseB_run (rat (clear s j) j (vacant 0)) j (n := n)
      (by simpa [rat,clear] using (h j (by omega)).2) w false
    have he : bit (rat (clear s j) j (vacant 0)) j (vacant false) = clear s (j+1) := by
      simp only [clear,rat,bit,RationalTape.Store.mk.injEq,and_true]
      constructor <;> funext i <;> by_cases eq : i=j
      all_goals first | simp [eq,show i < j ↔ i < j+1 by omega] | simp [eq]
    rw [he] at hc
    rw [wipeWord,List.append_assoc,List.append_assoc]
    exact (ha.seq (hb.seq hc)).mono (le_of_eq (by ring))

def flush : Program :=
  .seq (op .pending) (.loop (.seq (op .pop) (op .pending)))

theorem flush_run (s : Store) : Paid flush s (buf s []) (3+4*s.queryRev.length) := by
  have aux (w : Word) :
      Paid (.loop (.seq (op .pop) (op .pending))) (buf s w (!w.isEmpty)) (buf s [])
        (1+4*w.length) := by
    induction w with
    | nil => exact (Paid.stop _ rfl).mono (by decide)
    | cons b w ih =>
      exact (Paid.iter rfl ((pop s true b w).seq (pending_run _)) ih).mono (by simp; omega)
  exact ((pending_run s).seq (aux s.queryRev)).mono (by omega)

/- The SFM mask may be requested with its head anywhere. We can detect
the boundary without reserving a bit of the mask or disturbing its contents.
Replace the current cell by the opposite of its right neighbour. The
left-right round trip reads that neighbour exactly at the boundary. -/

def seek (s : Store) (i j : ℕ) := bit s i {s.bit i with pos := j}

@[simp] theorem seek_self (s : Store) (i : ℕ) : seek s i (s.bit i).pos = s := by
  simp [seek,bit,Function.update_eq_self]

@[simp] theorem seek_seek (s : Store) (i j k : ℕ) : seek (seek s i j) i k = seek s i k := by
  simp [seek,bit,Function.update_idem]

def casesBit (f : Bool → Program) := Code.branch (f true) (f false)

theorem cases_run (g : Bool → Program) {x : Bool} (h : s.flag = x)
    (r : Paid (g x) s z b) : Paid (casesBit g) s z (b+1) := by
  apply Paid.branch
  rw [h]
  cases x <;> exact r

def storeBit (i : ℕ) (x : Bool) := Code.seq (op (.setFlag x)) (op (.bitWrite i))
def changeBit (s : Store) (i : ℕ) (x : Bool) := putBit (flag s x) i

theorem change_run (s : Store) (i : ℕ) (x : Bool) :
    Paid (storeBit i x) s (changeBit s i x) 3 := (flag_run _ x).seq (put_run _ i)

def boundaryEnd (i : ℕ) (x y z : Bool) : Program :=
  .seq (if z=y then op (.bitMove i .left) else .skip)
    (.seq (storeBit i x) (op (.setFlag (z != y))))

def boundaryTest (i : ℕ) (x y : Bool) : Program :=
  .seq (op (.bitMove i .left)) (.seq (storeBit i (!y)) (.seq (op (.bitMove i .left))
    (.seq (op (.bitMove i .right)) (.seq (op (.bitRead i)) (casesBit (boundaryEnd i x y))))))

def boundary (i : ℕ) : Program :=
  .seq (op (.bitRead i)) (casesBit fun x ↦ .seq (op (.bitMove i .right))
    (.seq (op (.bitRead i)) (casesBit (boundaryTest i x))))

theorem boundary_free (i : ℕ) : OracleFree (boundary i) := by
  have endFree (x y z : Bool) : OracleFree (boundaryEnd i x y z) := by
    refine ⟨?_,⟨trivial,trivial⟩,trivial⟩
    split <;> trivial
  have testFree (x y : Bool) : OracleFree (boundaryTest i x y) :=
    ⟨trivial,⟨trivial,trivial⟩,trivial,trivial,trivial,endFree ..,endFree ..⟩
  exact ⟨trivial,⟨trivial,trivial,testFree ..,testFree ..⟩,trivial,trivial,testFree ..,testFree ..⟩

private def probed (s : Store) (i : ℕ) (y : Bool) :=
  readBit (walkBit (walkBit (changeBit s i (!y)) i .left) i .right) i

private theorem finish_probe (s : Store) (i : ℕ) (x y : Bool)
    (hx : (s.bit i).read = x) (hy : (s.bit i).cell ((s.bit i).pos+1) = y) :
    Paid (boundaryEnd i x y (probed s i y).flag) (probed s i y)
      (flag s (decide ((s.bit i).pos ≠ 0))) 7 := by
  let t := probed s i y
  have restore : flag (changeBit (changeBit s i (!y)) i x) (decide ((s.bit i).pos ≠ 0)) =
      flag s (decide ((s.bit i).pos ≠ 0)) := by
    rw [← hx]
    simp [flag,changeBit,putBit,bit,Tape.write,Tape.read,Function.update_idem,
      Function.update_eq_self]
  rw [← restore]
  by_cases h : (s.bit i).pos = 0
  · have ht : t.flag = y := by
      simp [t,probed,readBit,walkBit,changeBit,putBit,flag,bit,Tape.read,Tape.move,Tape.write,h]
      simpa [h] using hy
    change Paid (boundaryEnd i x y t.flag) t _ _
    rw [boundaryEnd,ht,if_pos rfl,bne_self_eq_false,decide_eq_false (not_not.mpr h)]
    have r := (walk_run t i .left).seq ((change_run _ i x).seq (flag_run _ false))
    convert r using 1 <;> try rfl
    simp [t,probed,readBit,walkBit,changeBit,putBit,flag,bit,Tape.move,Tape.write,h,
      Function.update_idem]
  · have hp : (s.bit i).pos - 1 + 1 = (s.bit i).pos := Nat.sub_add_cancel (by omega)
    have ht : t.flag = !y := by
      simp [t,probed,readBit,walkBit,changeBit,putBit,flag,bit,Tape.read,Tape.move,Tape.write,hp]
    change Paid (boundaryEnd i x y t.flag) t _ _
    rw [boundaryEnd,ht,if_neg (by simp),show ((!y) != y) = true by simp,decide_eq_true h]
    have r := (show Paid .skip t t 1 from tick rfl).seq
      ((change_run _ i x).seq (flag_run _ true))
    convert r using 1 <;> try rfl
    simp [t,probed,readBit,walkBit,changeBit,putBit,flag,bit,Tape.move,Tape.write,hp,
      Function.update_idem]

theorem boundary_run (s : Store) (i : ℕ) :
    Paid (boundary i) s (flag s (decide ((s.bit i).pos ≠ 0))) 28 := by
  let x := (s.bit i).read
  let y := (s.bit i).cell ((s.bit i).pos+1)
  let a := walkBit (readBit s i) i .right
  have ha : (readBit a i).flag = y := by
    simp [a,walkBit,readBit,flag,bit,Tape.read,Tape.move,y]
  have hb : walkBit (readBit a i) i .left = flag s y := by
    simp [a,walkBit,readBit,flag,bit,Tape.move,Tape.read,y,Function.update_idem,Function.update_eq_self]
  have hc : Paid (op (.bitMove i .left)) (readBit a i) (flag s y) 1 := hb ▸ walk_run (readBit a i) i .left
  have hd := cases_run (boundaryEnd i x y) rfl (finish_probe s i x y rfl rfl)
  have ht : Paid (boundaryTest i x y) (readBit a i) (flag s (decide ((s.bit i).pos ≠ 0))) 20 :=
    hc.seq ((change_run _ i (!y)).seq ((walk_run _ i .left).seq
      ((walk_run _ i .right).seq ((read_run _ i).seq hd))))
  have hm := (walk_run (readBit s i) i .right).seq
    ((read_run a i).seq (cases_run (boundaryTest i x) ha ht))
  exact ((read_run s i).seq (cases_run (fun v ↦ .seq (op (.bitMove i .right))
    (.seq (op (.bitRead i)) (casesBit (boundaryTest i v)))) rfl hm)).mono (by omega)

def digest (record : Bool) (xs : Word) : Word :=
  xs.flatMap fun b ↦ if record then [true,b] else [true]

def view (s : Store) (i n : ℕ) : Word := List.ofFn fun a : Fin n ↦ (s.bit i).cell a.val

theorem view_next (s : Store) (i n : ℕ) :
    view s i (n+1) = view s i n ++ [(s.bit i).cell n] :=
  by rw [view,List.ofFn_succ',List.concat_eq_append]; rfl

theorem digest_skip (xs : Word) : digest false xs = List.replicate xs.length true := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    rw [List.length_cons,List.replicate_succ,← ih]
    rfl

def recordBit (i : ℕ) (record : Bool) : Program :=
  .seq (op (.bitMove i .left)) (.seq (if record then .seq (op (.bitRead i)) (op .push) else .skip)
    (.seq (op (.setFlag true)) (op .push)))

def readBack (i : ℕ) (record : Bool) : Program :=
  .seq (boundary i) (.loop (.seq (recordBit i record) (boundary i)))

theorem back_free (i : ℕ) (r : Bool) : OracleFree (readBack i r) := by
  refine ⟨boundary_free _,⟨trivial,?_,trivial,trivial⟩,boundary_free _⟩
  cases r <;> repeat' constructor

theorem record_run (s : Store) (i n : ℕ) (r : Bool) (w : Word) :
    Paid (recordBit i r) (buf (seek s i (n+1)) w true)
      (buf (seek s i n) ((if r then [true,(s.bit i).cell n] else [true]) ++ w) true) 9 := by
  have a : Paid (op (.bitMove i .left)) (buf (seek s i (n+1)) w true)
      (buf (seek s i n) w true) 1 := by
    apply tick
    simp [op,step,primitive,RationalTape.primitive,seek,buf,bit,Tape.move,Function.update_idem]
  cases r with
  | false =>
    exact (a.seq ((show Paid .skip _ _ 1 from tick rfl).seq
      ((flag_run _ true).seq (pushed_run _)))).mono (by decide)
  | true =>
    have h : Paid (op (.bitRead i)) (buf (seek s i n) w true)
        (buf (seek s i n) w ((s.bit i).cell n)) 1 := by
      apply tick
      simp [op,step,primitive,RationalTape.primitive,seek,buf,bit,Tape.read]
    exact a.seq ((h.seq (pushed_run _)).seq ((flag_run _ true).seq (pushed_run _)))

theorem readBack_run (s : Store) (i : ℕ) (r : Bool) (w : Word) (f : Bool) :
    Paid (readBack i r) (buf s w f)
      (buf (seek s i 0) (digest r (view s i (s.bit i).pos) ++ w))
      (30+39*(s.bit i).pos) := by
  let P := (recordBit i r).seq (boundary i)
  have aux (n : ℕ) (w : Word) :
      Paid (.loop P) (buf (seek s i n) w (decide (n ≠ 0)))
        (buf (seek s i 0) (digest r (view s i n) ++ w)) (1+39*n) := by
    induction n generalizing w with
    | zero =>
      have e : view s i 0 = [] := List.ofFn_zero ..
      rw [e]
      exact (Paid.stop _ rfl).mono (by decide)
    | succ n ih =>
      let v := if r then [true,(s.bit i).cell n] else [true]
      have hb : Paid (boundary i) (buf (seek s i n) (v ++ w) true)
          (buf (seek s i n) (v ++ w) (decide (n ≠ 0))) 28 := by
        have h := boundary_run (buf (seek s i n) (v ++ w) true) i
        simpa only [buf,seek,bit,flag,Function.update_self] using h
      have hh := Paid.iter rfl ((record_run s i n r w).seq hb) (ih (v++w))
      rw [show digest r (view s i (n+1)) = digest r (view s i n) ++ v by
        simp [view_next,digest,v],List.append_assoc]
      exact hh.mono (by omega)
  have a := aux (s.bit i).pos w
  rw [seek_self] at a
  exact ((boundary_run (buf s w f) i).seq a).mono (by omega)

def remember (i : ℕ) : Program :=
  .seq (op .push) (.seq (op (.setFlag false)) (.seq (op .push) (readBack i false)))

theorem remember_run (s : Store) (i : ℕ) :
    Paid (remember i) s
      (buf (seek s i 0) (unary (s.bit i).pos ++ (s.flag :: s.queryRev)))
      (36+39*(s.bit i).pos) := by
  have h := readBack_run s i false (false :: s.flag :: s.queryRev) false
  rw [digest_skip,view,List.length_ofFn] at h
  rw [unary,List.append_assoc,List.singleton_append]
  exact ((pushed_run s).seq ((flag_run _ false).seq ((pushed_run _).seq h))).mono (by omega)

def retrace (i : ℕ) : Program := .seq (marchB i .right) (op .pop)

theorem retrace_run (s : Store) (i : ℕ) :
    Paid (retrace i) (buf (seek s i 0) (unary (s.bit i).pos ++ (s.flag :: s.queryRev)))
      s (5+4*(s.bit i).pos) := by
  have h := marchB_run (seek s i 0) i .right (s.bit i).pos (s.flag::s.queryRev) false
  have e : bit (seek s i 0) i
      {(seek s i 0).bit i with pos := shift .right ((seek s i 0).bit i).pos (s.bit i).pos} = s := by
    simp [bit,seek,shift,Function.update_idem,Function.update_eq_self]
  rw [e] at h
  exact (h.seq (pop s false s.flag s.queryRev)).mono (by omega)

open Turing.MultiTapeTM (frame)

def key (n : ℕ) (ctx : Word) : Word := unary n ++ (false::ctx)

theorem takeMask_run (s : Store) (i n : ℕ) (h : (s.bit i).pos = 0) (ctx : Word) :
    Paid (.seq (marchB i .right) (readBack i true)) (buf s (key n ctx))
      (buf s (frame (view s i n) ++ ctx)) (34+43*n) := by
  have a := marchB_run s i .right n (false::ctx) false
  have b := readBack_run (seek s i n) i true (false::ctx) false
  rw [show ((seek s i n).bit i).pos = n by simp [seek,bit],seek_seek,
    show seek s i 0 = s by rw [← h,seek_self],show view (seek s i n) i n = view s i n by
      simp [view,seek,bit]] at b
  have eq : frame (view s i n) ++ ctx = digest true (view s i n) ++ false :: ctx := by
    simp [frame,digest]
  rw [eq]
  rw [show shift .right (s.bit i).pos n = n by simp [shift,h]] at a
  exact (a.seq b).mono (by omega)

end Bus

open private Wire Wire.enc Fast fast_pair fast_comp fast_id fast_const fast_fst fast_snd
  fast_map fast_filter fast_flatMap fast_normalized fast_cons fast_append fast_replicate
  fast_length fast_range from GroupOptimization.TU.SignedFactorization

namespace FastCode
open Turing.MultiTapeTM ComputableTidilyInPolyTime
open IntegerTape Bus
open RationalSolve.Uniform (Rate)

variable {α β : Type} [Wire α] [Wire β]

abbrev raw (x : α) := Wire.enc x

@[fun_prop] theorem raw_fast : Fast (raw (α := α)) := bitsToList.comp (encode _)

@[fun_prop] theorem unary_fast : Fast unary := by unfold unary; fun_prop
@[fun_prop] theorem dim_fast : Fast dimWord := by unfold dimWord; fun_prop
@[fun_prop] theorem rinse_fast : Fast rinseWord := by unfold rinseWord; fun_prop
@[fun_prop] theorem wipe_fast (j : ℕ) : Fast (fun n ↦ wipeWord n j) := by
  induction j with
  | zero => exact fast_const []
  | succ j ih => simp only [wipeWord]; fun_prop
@[fun_prop] theorem stream_fast : Fast stream := by
  have he : stream = fun xs ↦ xs.flatMap (fun n ↦ true :: unary n) ++ [false] := by
    funext xs
    induction xs <;> simp [stream, *,List.append_assoc]
  rw [he]; fun_prop
@[fun_prop] theorem ribbon_fast : Fast ribbon := by unfold ribbon; fun_prop
@[fun_prop] theorem key_fast {f : α → ℕ} {g : α → Word} (hf : Fast f) (hg : Fast g) :
    Fast (fun x ↦ Bus.key (f x) (g x)) := by unfold Bus.key; fun_prop

theorem toBits {f : α → Word} (hf : Fast f) :
    ComputableTidilyInPolyTime f Wire.enc encBits := listToBits.comp hf

theorem num_bound {f : α → ℕ} (hf : Fast f) :
    ∃ r : Rate, ∀ x, f x ≤ r.eval (raw x).length := by
  obtain ⟨c,d,h⟩ := (polyBounded hf).exists_le
  refine ⟨.const c * Controller.power (.arg + 1) d,fun x ↦ ?_⟩
  simpa [raw] using h x

theorem compileBits {ei : α ↪ Word} {f : α → Word}
    (a : ℕ) (hf : ComputableTidilyInPolyTime f ei encBits) :
    ∃ (p : Program) (r : Rate), OracleFree p ∧ ∀ (s : Store) (x : α),
      RationalTape.Fresh a s → Paid p (buf s (ei x)) (buf s (f x)) (r.eval (ei x).length) := by
  have hc := (bitsReverse.comp hf).computableInPolyTime
  obtain ⟨p,r,hp,h⟩ := Controller.compile a hc
  refine ⟨p,3+r,hp,fun s x hs ↦ ?_⟩
  have hr := Paid.of_run (h (buf s (ei x)) x hs rfl)
  simpa [buf] using hr

theorem compile {f : α → Word} (a : ℕ) (hf : Fast f) :
    ∃ (p : Program) (r : Rate), OracleFree p ∧ ∀ (s : Store) (x : α),
      RationalTape.Fresh a s → Paid p (buf s (raw x)) (buf s (f x)) (r.eval (raw x).length) :=
  compileBits a (toBits hf)

theorem compilePair {f : Word × α → Word} (a : ℕ) (hf : Fast f) :
    ∃ (p : Program) (r : Rate), OracleFree p ∧ ∀ (s : Store) (xs : Word) (x : α),
      RationalTape.Fresh a s → Paid p (buf s (frame xs ++ raw x)) (buf s (f (xs,x)))
        (r.eval (2*xs.length+1+(raw x).length)) := by
  have h₁ := (bitsToList.comp (fst encBits (Wire.enc (α := α)))).prod (snd encBits Wire.enc)
  have h₂ := (toBits hf).comp h₁
  obtain ⟨p,r,hp,h⟩ := compileBits a h₂
  refine ⟨p,r,hp,fun s xs x hs ↦ ?_⟩
  have hr := h s (xs,x) hs
  rw [length_encPair] at hr
  exact hr

end FastCode

namespace Bus

open IntegerTape
variable {s t : Store} {j : ℕ} {xs : Word}

def Carries (s : Store) (j : ℕ) (xs : Word) :=
  s.bit j = {strip xs false with pos := xs.length} ∧ s.bit (j+1) = {header 1 with pos := xs.length}

theorem saved_carries (s : Store) (j : ℕ) (xs : Word) : Carries (saved s j xs) j xs := by
  simp [Carries,saved,bit]

theorem Carries.self (h : Carries s j xs) : saved s j xs = s := by
  rw [saved,← h.1,← h.2]
  simp [bit,Function.update_eq_self]

theorem Carries.fetch (h : Carries s j xs) (w : Word) (f : Bool) :
    Paid (restore j) (buf s w f) (buf (dock s j) (xs++w)) (10+17*xs.length) := by
  have r := restore_run s j xs w f
  rw [h.self] at r
  exact r

theorem saved_high (s : Store) (j : ℕ) (xs : Word) (i) (hi : j+2 ≤ i) :
    (saved s j xs).bit i = s.bit i := by
  simp [saved,bit,show i≠j by omega,show i≠j+1 by omega]

theorem dock_high (s : Store) (j : ℕ) (i) (hi : j+2 ≤ i) :
    (dock s j).bit i = s.bit i := by
  simp [dock,bit,show i≠j by omega,show i≠j+1 by omega]

theorem saved_low (s : Store) (j : ℕ) (xs : Word) (i) (hi : i < j) :
    (saved s j xs).bit i = s.bit i := by
  simp [saved,bit,show i≠j by omega,show i≠j+1 by omega]

theorem dock_low (s : Store) (j : ℕ) (i) (hi : i < j) :
    (dock s j).bit i = s.bit i := by
  simp [dock,bit,show i≠j by omega,show i≠j+1 by omega]

theorem stow_fresh (s : Store) {j : ℕ} (h : RationalTape.Fresh j s) (xs : Word) (f : Bool) :
    Paid (stow j) (buf s xs f) (buf (saved s j xs) []) (7+10*xs.length) := by
  have r := stow_run s j xs f
  rw [dock_self _ _ h] at r
  exact r

theorem push_limit {k l : Stack Empty} {e} (h : step none s k = .next e t l) :
    s.queryRev.length ≤ 1 + t.queryRev.length := by
  rcases k with _ | ⟨_ | p,k⟩
  · cases h
  · cases h; omega
  cases p with
  | hole i => nomatch i
  | op a =>
    cases a with
    | divmod => simp only [step,primitive] at h; split at h <;> cases h <;> simp [RationalTape.Store.putRat]
    | base i =>
      cases i with
      | field op j a b =>
        by_cases bad : op = .div ∧ (s.rat b).read = 0
        · simp [step,primitive,RationalTape.primitive,bad] at h
        · simp [step,primitive,RationalTape.primitive,bad] at h
          obtain ⟨rfl,rfl,rfl⟩ := h
          simp [RationalTape.Store.putRat]
      | _ => cases h <;> simp [RationalTape.Store.putRat] <;> omega
  | _ => cases h <;> omega

theorem pop_limit {k l : Stack Empty} {v} (h : Reach none noCalls k s v l t) :
    s.queryRev.length ≤ v.length + t.queryRev.length := by
  induction h with
  | refl => simp
  | next hs _ ih => have := push_limit hs; simp only [List.length_cons]; omega
  | call _ hc => nomatch hc

def Long (p : Program) (s z : Store) (floor cap : ℕ) : Prop :=
  ∃ t, Executes p s t z ∧ t.length ≤ cap ∧ WritesFit t cap ∧ floor ≤ t.length

theorem Paid.long {p s z b n} (h : Paid p s z b)
    (he : n + z.queryRev.length ≤ s.queryRev.length) : Long p s z n b := by
  obtain ⟨t,hr,hl,hf⟩ := h
  exact ⟨t,hr,hl,hf,by have := pop_limit hr; omega⟩

theorem Long.join {p q s u z a b n} (h : Paid p s u a) (g : Long q u z n b) :
    Long (.seq p q) s z n (1+a+b) := by
  obtain ⟨t,ht,hl,hw⟩ := h
  obtain ⟨v,hv,hm,hf,hg⟩ := g
  refine ⟨_,Embed.seq ht hv,by simp; omega,Embed.seq_fit ?_ ?_,by simp; omega⟩
  · exact fun e he x hx ↦ (hw e he x hx).trans (by omega)
  · exact fun e he x hx ↦ (hf e he x hx).trans (by omega)

theorem Long.seq {p q s u z a b n} (h : Long p s u n a) (g : Paid q u z b) :
    Long (.seq p q) s z n (1+a+b) := by
  obtain ⟨t,ht,hl,hw,hg⟩ := h
  obtain ⟨v,hv,hm,hf⟩ := g
  refine ⟨_,Embed.seq ht hv,by simp; omega,Embed.seq_fit ?_ ?_,by simp; omega⟩
  · exact fun e he x hx ↦ (hw e he x hx).trans (by omega)
  · exact fun e he x hx ↦ (hf e he x hx).trans (by omega)

end Bus

namespace ApplyMask

open IntegerTape Bus FastCode
open RationalSolve.Uniform (Rate)
open SignedSums.Tape (op)

def Plug (j unit : ℕ) (p : Program) : Program :=
  .seq (remember 1) (.seq (stow (j+2)) (.seq (restore j)
    (.seq (.seq (marchB 1 .right) (readBack 1 true))
      (.seq p (.seq (number 0 unit) (.seq (stow j) (.seq (restore (j+2)) (retrace 1))))))))

theorem plug_free {p : Program} (j unit : ℕ) (h : OracleFree p) : OracleFree (Plug j unit p) :=
  ⟨⟨trivial,trivial,trivial,back_free ..⟩,stow_free _,restore_free _,
    ⟨count_free trivial,back_free ..⟩,h,number_free ..,stow_free _,restore_free _,
    count_free trivial,trivial⟩

def replace (r z : Rate) : Rate :=
  match r with
  | .arg => z
  | .const c => .const c
  | .plus a b => replace a z + replace b z
  | .times a b => replace a z * replace b z

@[simp] theorem replace_eval (r z : Rate) (x : ℕ) : (replace r z).eval x = r.eval (z.eval x) := by
  induction r <;> simp [replace, *]

def cap (r : Rate) := replace r (3*.arg+1) + 500*(.arg+1)*(.arg+1)

def history (s : Store) := unary (s.bit 1).pos ++ (s.flag :: s.queryRev)

private theorem resume (s : Store) (j v : ℕ) (hj : 1 < j) (xs : Word)
    (hx : Carries s j xs) (hf : RationalTape.Fresh (j+2) s) :
    let z := saved (seek s 1 0) (j+2) (history s)
    Long (.seq (stow j) (.seq (restore (j+2)) (retrace 1)))
      (buf ((dock z j).putRat 0 (val v)) xs) (s.putRat 0 (val v)) xs.length
      (1+(7+10*xs.length)+(1+(10+17*(history s).length)+(5+4*(s.bit 1).pos))) := by
  intro z
  have hz : Carries z j xs := by
    simp only [Carries,z,saved_low _ _ _ _ (show j<j+2 by omega),
      saved_low _ _ _ _ (show j+1<j+2 by omega),seek,bit,
      Function.update_of_ne hj.ne',Function.update_of_ne (show j+1≠1 by omega)]
    exact hx
  have ha := stow_run (z.putRat 0 (val v)) j xs false
  have hs : saved (z.putRat 0 (val v)) j xs = z.putRat 0 (val v) :=
    Carries.self (show Carries (z.putRat 0 (val v)) j xs from hz)
  rw [hs] at ha
  have hb := restore_run ((seek s 1 0).putRat 0 (val v)) (j+2) (history s) [] false
  have ff : RationalTape.Fresh (j+2) ((seek s 1 0).putRat 0 (val v)) := by
    intro i hi
    simpa [RationalTape.Store.putRat,seek,bit,show i≠1 by omega] using hf i hi
  rw [dock_self _ _ ff,List.append_nil] at hb
  have hc := retrace_run (s.putRat 0 (val v)) 1
  exact (Paid.long ha (n := xs.length) (by simp [buf])).seq (hb.seq hc)

variable {α : Type} [Wire α]

def Form (a : ℕ) (x : α) := key a (raw x)

theorem ready {f : α → ℕ} {ev : Word × α → ℕ}
    (fastF : Fast f) (fastE : Fast ev) (j unit : ℕ) (hj : 1 < j) (hu : 0 < unit) :
    ∃ (p : Program) (r : Rate), OracleFree p ∧ ∀ (x : α) (s : Store) (N : ℕ),
      let a := f x
      let v := ev (view s 1 a,x)
      Carries s j (Form a x) → RationalTape.Fresh (j+2) s → (s.rat unit).read = 1 →
      (raw x).length ≤ N → a ≤ N → v ≤ N → (s.bit 1).pos ≤ N → s.queryRev.length ≤ N →
      Long p s (s.putRat 0 (val v)) (a+1) (r.eval N) := by
  let reply := fun y : Word × α ↦ unary (ev y) ++ Form (f y.2) y.2
  have fast : Fast reply := by unfold reply Form; fun_prop
  obtain ⟨p,r,hp,run⟩ := compilePair (j+4) fast
  refine ⟨Plug j unit p,cap r,plug_free _ _ hp,?_⟩
  intro x s N a v hs hf ho hx ha hv hpos hquery
  let z := saved (seek s 1 0) (j+2) (history s)
  let u := dock z j
  have hz : Carries z j (Form a x) := by
    simp only [Carries,z,saved_low _ _ _ _ (show j<j+2 by omega),
      saved_low _ _ _ _ (show j+1<j+2 by omega),seek,bit,
      Function.update_of_ne hj.ne',Function.update_of_ne (show j+1≠1 by omega)]
    exact hs
  have clean : RationalTape.Fresh (j+2) (seek s 1 0) := by
    intro i hi
    simpa [seek,bit,show i≠1 by omega] using hf i hi
  have fresh : RationalTape.Fresh (j+4) u := by
    intro i hi
    rw [show u.bit i = (seek s 1 0).bit i by
      rw [show u = dock z j from rfl,dock_high _ _ _ (by omega)]
      exact saved_high _ _ _ _ hi]
    exact clean i (by omega)
  have eq : u.bit 1 = {s.bit 1 with pos := 0} := by
    simp [u,z,dock_low _ _ _ hj,saved_low _ _ _ _ (show 1<j+2 by omega),seek,bit]
  have h₁ := remember_run s 1
  have h₂ := stow_fresh _ clean (history s) false
  have h₃ := hz.fetch [] false
  rw [List.append_nil] at h₃
  have h₄ := takeMask_run u 1 a (by rw [eq]) (raw x)
  rw [show view u 1 a = view s 1 a by simp [view,eq]] at h₄
  have h₅ := run u (view s 1 a) x fresh
  have h₆ := number_run u 0 unit hu.ne' ho v (Form a x) false
  have h₇ := resume s j v hj _ hs hf
  have hh := Long.join h₁ (Long.join h₂ (Long.join h₃ (Long.join h₄
    (Long.join h₅ (Long.join h₆ h₇)))))
  obtain ⟨t,ht,hl,hw,hmin⟩ := hh
  have len : (Form a x).length = a+2+(raw x).length := by simp only [Form,key,List.length_append,List.length_cons,unary_len]; omega
  have cv : (view s 1 a).length = a := List.length_ofFn
  have his : (history s).length = (s.bit 1).pos+1+(s.queryRev.length+1) := by simp [history]
  have hb := r.mono (show 2*(view s 1 a).length+1+(raw x).length ≤ 3*N+1 by omega)
  have upper : 1+(36+39*(s.bit 1).pos)+(1+(7+10*(history s).length)+
      (1+(10+17*(Form a x).length)+(1+(34+43*a)+
      (1+r.eval (2*(view s 1 a).length+1+(raw x).length)+(1+(7+v*(v+6))+
      (1+(7+10*(Form a x).length)+(1+(10+17*(history s).length)+(5+4*(s.bit 1).pos)))))))) ≤
      (cap r).eval N := by
    simp only [cap,Rate.eval_add,Rate.eval_mul,Rate.eval_num,replace_eval,Rate.eval]
    have hv' := Nat.mul_le_mul hv (Nat.add_le_add_right hv 6)
    rw [Nat.mul_add,Nat.mul_add] at hv'
    ring_nf at hb hv' ⊢
    omega
  exact ⟨t,ht,hl.trans upper,fun e he q hq ↦ (hw e he q hq).trans upper,by omega⟩

end ApplyMask

namespace ApplyMask

open IntegerTape Bus Embed FastCode
open RationalSolve.Uniform (Rate)
open SchrijverSFM (valueCall request IntegralOracle values)

variable {f : ℕ} {g : SchrijverSFM.ValueFunction f} {s z : Store} {k l : Stack ℕ} {t : Trace}

private def checked (g : SchrijverSFM.ValueFunction f) (N : ℕ) : Calls ℕ :=
  fun i s t u ↦ valueCall g i s t u ∧ Room s N

private theorem checked_reach {n N : ℕ} (h : Reach none (valueCall g) k s t l z)
    (hs : Room s n) (le : n+2*t.length ≤ N) : Reach none (checked g N) k s t l z := by
  induction h generalizing n with
  | refl => exact .refl ..
  | next hp _ ih =>
    exact .next hp (ih (hs.next hp) (by simp at le; omega))
  | call hp hc _ ih =>
    refine .call hp ⟨hc,hs.mono (by omega)⟩ (ih (n := n+2) ?_ ?_)
    · rw [hc.2.1]
      exact (hs.put ..).more
    · simp only [List.length_cons,List.length_append] at le
      omega

private theorem unchecked {p : Code ℕ} {w a b N : ℕ} {E : Execution}
    (h : Subrun E w a b (checked g N) p (initial [f] []) t z)
    (run : Runs none (valueCall g) p (initial [f] []) t z) (le : f+2*t.length ≤ N) :
    Subrun E w a b (valueCall g) p (initial [f] []) t z := by
  obtain ⟨_,he,clock,hc,hl,hr,hp⟩ := h
  refine ⟨run,he,clock,hc,hl,hr,fun j hj k s hs ↦ hp j hj k s ?_⟩
  exact checked_reach hs (Room.initial _ _ (n := f) (by simp) (by simp))
    (by rw [List.length_take]; omega)

def MatchingOracle {α : Type} (ev : Word × α → ℕ) (x : α) (g : SchrijverSFM.ValueFunction f)
    (N : ℕ) :=
  ∀ D : Finset (Fin f), let v := ev (List.ofFn (fun i ↦ decide (i ∈ D)),x)
    val v = g D ∧ v ≤ N

theorem view_request (s : Store) (f : ℕ) :
    view s 1 f = List.ofFn (fun i ↦ decide (i ∈ request f s)) := by
  unfold view
  apply congrArg
  funext i
  simp [request]

variable {α : Type} [Wire α]

def Evaluates (w : ℕ) (size : α → ℕ) (ev : Word × α → ℕ)
    (p : Program) (r : Rate) : Prop :=
  OracleFree p ∧ ∀ (x : α) (N B f : ℕ) (g : SchrijverSFM.ValueFunction f) (base : Store),
    size x = f → MatchingOracle ev x g N → (raw x).length ≤ N → f ≤ N → r.eval N ≤ B →
    Carries base (w+1) (Form f x) → RationalTape.Fresh (w+3) base → (base.rat (w+5)).read = 1 →
    Service w (checked g N) (fun _ ↦ p) base B (r.eval N)

theorem evaluates {size : α → ℕ} {ev : Word × α → ℕ}
    (hsize : Fast size) (hev : Fast ev) (w : ℕ) (hw : 5 ≤ w) :
    ∃ (p : Program) (r : Rate), Evaluates w size ev p r := by
  obtain ⟨p,r,hp,run⟩ := ready hsize hev (w+1) (w+5) (by omega) (by omega)
  refine ⟨p,r,hp,?_⟩
  intro x N B f g base hx hg hr hs hb hc hf hu i s t u z hcall hm
  obtain ⟨⟨_,rfl,rfl⟩,hn⟩ := hcall
  have eq := (hm.frame.2.2.1 1 (by omega)).2
  have he : ev (view z 1 (size x),x) =
      ev (List.ofFn (fun i ↦ decide (i ∈ request f s)),x) := by
    rw [hx,← view_request]
    simp only [view,eq]
  have hz : Carries z (w+1) (Form (size x) x) := by
    rw [hx]
    simpa only [Carries,hm.outside.bit _ (show w<w+1 by omega),
      hm.outside.bit _ (show w<w+1+1 by omega)] using hc
  have hf' : RationalTape.Fresh (w+1+2) z := by
    intro j hj
    rw [hm.outside.bit _ (by omega)]
    exact hf _ hj
  have ho : (z.rat (w+5)).read = 1 := by rw [hm.outside.rat _ (by omega),hu]
  have hq : z.queryRev.length ≤ N := hm.frame.2.1 ▸ hn.query
  have hpos : (z.bit 1).pos ≤ N := eq ▸ (hn.bit 1).1
  have h := run x z N hz hf' ho hr (hx ▸ hs) (by rw [he]; exact (hg _).2) hpos hq
  rw [he,(hg (request f s)).1,hx] at h
  obtain ⟨v,hv,hl,hf'',hmin⟩ := h
  exact ⟨_,_,hv,hm.put (by omega) _,fun e he q hq ↦ (hf'' e he q hq).trans hb,
    by simpa using hmin,hl⟩

def SFM (p : Code ℕ) (c d : ℕ) :=
  ∀ (n : ℕ) (F : IntegralOracle n),
    let g := values F
    SchrijverSFM.Submodular g → SchrijverSFM.LinearlyBounded 12 F →
    let input := initial [n] []
    ∃ t z D, Runs none (valueCall g) p input t z ∧
      Within input t (c*(n+1)^d) (c*(n+6)^d) ∧
      z.result = (List.ofFn (fun i : Fin n ↦ decide (i ∈ D)), []) ∧
      (∀ A, F D ≤ F A) ∧ SchrijverSFM.Checkpoints p g t D c 12

theorem sfm : ∃ p c d, SFM p c d := by
  obtain ⟨p,c,d,h⟩ := SchrijverSFM.main.2.2.2.2.2.2.2
  refine ⟨p,c,d,fun n F hg hb ↦ ?_⟩
  obtain ⟨t,z,D,hr,hb,_,_,hz,hd,hc,_⟩ := h n 12 F hg hb
  exact ⟨t,z,D,hr,hb,hz,hd,hc⟩

def Observed (r : Routines) (F : IntegralOracle f) (D : Finset (Fin f))
    (E : Execution) (lo stop : ℕ) : Prop :=
  ∃ t z, Subrun E r.width lo stop (valueCall (values F)) r.sfm
    (initial [f] []) t z ∧ SchrijverSFM.Checkpoints r.sfm (values F) t D r.coeff 12 ∧
    z.result = (List.ofFn (fun i : Fin f ↦ decide (i ∈ D)), [])

def askCode (r : Routines) (p : Program) :=
  runCode r.width (fun _ ↦ p) r.sfm

def allot (c d f m : ℕ) := f + 2*(c*(f+1)^d) + m + 12*(f+1)+1

theorem call {size : α → ℕ} {ev : Word × α → ℕ} {r : Routines} {p : Program} {d : ℕ}
    {rate : Rate} {x : α} {F : IntegralOracle f}
    (op : SFM r.sfm r.coeff d) (hw : space r.sfm ≤ r.width)
    (he : Evaluates r.width size ev p rate)
    (hg : SchrijverSFM.Submodular (values F)) (hb : SchrijverSFM.LinearlyBounded 12 F)
    (hx : size x = f)
    (hv : ∀ D : Finset (Fin f), val (ev (List.ofFn (fun i ↦ decide (i ∈ D)),x)) = values F D)
    (hm : Frame r.width (initial [f] []) z)
    (hc : Carries z (r.width+1) (Form f x)) (hf : RationalTape.Fresh (r.width+3) z)
    (hu : (z.rat (r.width+5)).read = 1) :
    let N := allot r.coeff d f (raw x).length
    let B := r.coeff*(f+6)^d + rate.eval N
    ∃ v y D, Executes (askCode r p) z v y ∧ WritesFit v B ∧
      v.length ≤ r.coeff*(f+1)^d * (rate.eval N+3) ∧
      Outside r.width z y ∧ (y.bit r.width).pos = f ∧
      view y r.width f = List.ofFn (fun i ↦ decide (i ∈ D)) ∧
      (∀ A, F D ≤ F A) ∧ ∀ E lo, Inside E lo (askCode r p) z v →
        Observed r F D E lo (lo+v.length) := by
  intro N B
  obtain ⟨t,u,D,hr,ht,ho,hd,cp⟩ := op f F hg hb
  have le : f+2*t.length ≤ N := by dsimp [N,allot]; have := ht.1; omega
  have matchV : MatchingOracle ev x (values F) N := by
    intro D
    refine ⟨hv D,?_⟩
    let n := ev (List.ofFn (fun i ↦ decide (i ∈ D)),x)
    have h : (n:ℚ)-1 = ((F D:ℤ):ℚ) := hv D
    have h' : (n:ℤ)-1 = F D := by exact_mod_cast h
    have := hb D
    change n ≤ N
    dsimp [N,allot]
    omega
  have serv := he.2 x N B f _ z hx matchV (by dsimp [N,allot]; omega)
    (by omega) (Nat.le_add_left ..) hc hf hu
  have safe := checked_reach hr (Room.initial _ _ (n := f) (by simp) (by simp)) le
  have unique : Unique (checked (values F) N) :=
    fun _ _ _ _ _ _ a b ↦ unique_value _ _ _ _ _ _ _ a.1 b.1
  obtain ⟨v,y,hv,hy,hwv,hl,hsub⟩ :=
    Embed.run hw unique serv safe hm (fun e h q hq ↦ (ht.2.2 e h q hq).trans (Nat.le_add_right ..))
  have pos := hy.frame.2.2.2.1
  have tags := hy.frame.2.2.2.2.2.1
  rw [ho] at pos
  simp only [List.length_ofFn] at pos
  refine ⟨v,y,D,hv,hwv,hl.trans (Nat.mul_le_mul_right _ ht.1),hy.outside,pos,?_,hd,
    fun E lo hi ↦ ⟨_,_,unchecked (hsub E lo hi) hr le,cp,ho⟩⟩
  unfold view
  apply congrArg
  funext i
  have htag := tags ⟨i.val,by rw [ho]; simp⟩
  simpa [ho] using htag

end ApplyMask

/-! ### The controller's rank and connectivity computations -/
namespace Data

open IntegerTape SignedSums
open private Cell Grid State GroupOptimization.SignedSums.Algorithm.cell grid pack val_pack
  GroupOptimization.SignedSums.Algorithm.val grid_at readCell packet_cell packet_mask GroupOptimization.SignedSums.Algorithm.shore normalized key
  fast_cell fast_grid finite_fast filter_ids ids ord source_entry map_range get_map_range
  dataBits maskBit tableWord rowWord prefixWord from GroupOptimization.TU.SignedFactorization

variable {α β : Type} [Wire α] [Wire β]

@[fun_prop] theorem fast_any {xs : α → List β} {p : α → β → Bool}
    (h : Fast xs) (g : Fast (fun v : α × β ↦ p v.1 v.2)) :
    Fast (fun x ↦ (xs x).any (p x)) := by
  have he : (fun x ↦ (xs x).any (p x)) = fun x ↦ decide (0 < ((xs x).filter (p x)).length) := by
    funext x
    apply Bool.eq_iff_iff.mpr
    simp [List.length_pos_iff_exists_mem]
  rw [he]
  fun_prop

@[fun_prop] theorem fast_mem [DecidableEq β] {xs : α → List β} {v : α → β}
    (h : Fast xs) (g : Fast v) : Fast (fun x ↦ decide (v x ∈ xs x)) := by
  have he : (fun x ↦ decide (v x ∈ xs x)) =
      fun x ↦ (xs x).any (fun y ↦ decide (y = v x)) := by funext x; apply Bool.eq_iff_iff.mpr; simp
  rw [he]; fun_prop

@[fun_prop] theorem fast_normal : Fast normalized := fast_normalized

abbrev MatData := ℕ × ℕ × Grid

def index {n m : ℕ} (g : Fin n → Fin m) := List.ofFn fun i ↦ (g i).val

noncomputable def bits {n : ℕ} (X : Set (Fin n)) : Word := List.ofFn fun i ↦ decide (i ∈ X)

def table {r n : ℕ} (A : Mat ℤ r n) : MatData :=
  (r,n,List.ofFn (fun i ↦ List.ofFn (fun j ↦ pack (A i j))))

def scan (A : MatData) (X : Word) : IO.Packet :=
  (A.1,A.2.1,X,A.2.2.flatMap fun row ↦ row.flatMap fun x ↦ [x.1,x.2])

theorem get_ofFn {α : Type} {n : ℕ} (g : Fin n → α) (i : Fin n) (d : α) :
    (List.ofFn g).getD i.val d = g i := by
  simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem
    (by simpa using i.isLt : i.val < (List.ofFn g).length)]

variable {r n : ℕ} {A : Mat ℤ r n} {M : Matroid (Fin n)}

theorem bit_at (X : Set (Fin n)) (i : Fin n) :
    (bits X).getD i.val false = decide (i ∈ X) := get_ofFn .. 

theorem cell_at (A : Mat ℤ r n) (i : Fin r) (j : Fin n) :
    GroupOptimization.SignedSums.Algorithm.cell (table A).2.2 i j = pack (A i j) := by
  simp only [GroupOptimization.SignedSums.Algorithm.cell,table,get_ofFn]

theorem flat_range {α : Type} (n : ℕ) (f : ℕ → List α) :
    (List.range n).flatMap f = (List.ofFn (fun i : Fin n ↦ f i)).flatten := by
  rw [List.flatMap_def,map_range]

theorem scan_eq (A : Mat ℤ r n) (X : Finset (Fin n)) :
    scan (table A) (bits (X : Set (Fin n))) = IO.packet A X := by
  have hm : (List.range n).map (maskBit (input A X)) = bits (X : Set (Fin n)) := by
    rw [map_range]
    apply congrArg List.ofFn
    funext i
    have h := packet_mask A X i
    simp only [GroupOptimization.SignedSums.Algorithm.shore,IO.packet,get_map_range _ _ _ i.isLt] at h
    exact h.trans (by apply Bool.eq_iff_iff.mpr; simp)
  have ht (i : Fin r) (j : Fin n) :
      dataBits (input A X) (i.val*n+j.val) = [(pack (A i j)).1,(pack (A i j)).2] := by
    have z : ((input A X).rat 2).read = 0 := rfl
    simp [dataBits,source_entry,z,pack]
  simp only [scan,table,IO.packet,hm,tableWord,prefixWord,rowWord,flat_range,
    List.flatMap_def,map_range,List.map_ofFn,Function.comp_def,ht]

@[fun_prop] theorem scan_fast {g : α → MatData} {h : α → Word} (hg : Fast g) (hh : Fast h) :
    Fast (fun x ↦ scan (g x) (h x)) := by unfold scan; fun_prop

def used (x : IO.Packet) (t : State) : List ℕ :=
  (List.range x.1).filter (fun i ↦ (List.range x.2.1).any fun j ↦
    x.2.2.1.getD j false && decide (t.1.getD i 0 = j+1))

@[fun_prop] theorem used_fast {x : α → IO.Packet} {t : α → State}
    (hx : Fast x) (ht : Fast t) : Fast (fun y ↦ used (x y) (t y)) := by
  unfold used; fun_prop

theorem used_eq (A : Mat ℤ r n) (X : Finset (Fin n)) :
    used (IO.packet A X) (normalized (IO.packet A X)) = ids (active A X) := by
  let x := IO.packet A X
  unfold used
  change (List.range r).filter _ = _
  apply filter_ids
  intro i
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true,List.mem_range,Bool.and_eq_true,decide_eq_true_eq,
    active,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨j,hj,hx,hk⟩
    let k : Fin n := ⟨j,hj⟩
    exact ⟨k,of_decide_eq_true ((packet_mask A X k).symm.trans hx),hk⟩
  · rintro ⟨k,hk,he⟩
    exact ⟨k.val,k.isLt,(packet_mask A X k).trans (decide_eq_true hk),he⟩

def rk (A : MatData) (X : Word) :=
  (used (scan A X) (normalized (scan A X))).length

@[fun_prop] theorem rk_fast {A : α → MatData} {X : α → Word}
    (ha : Fast A) (hx : Fast X) : Fast (fun x ↦ rk (A x) (X x)) := by unfold rk; fun_prop

theorem rk_eq (tu : TotallyUnimodular A) (rep : RepresentsAll A M) (X : Set (Fin n)) :
    rk (table A) (bits X) = rank M X := by
  have hh : ∀ Y : Finset (Fin n), rk (table A) (bits (Y : Set (Fin n))) = rank M Y := by
    intro Y
    rw [rk,scan_eq,used_eq,ids,List.length_ofFn,active_rank tu rep]
  simpa using hh X.toFinset

def conn (A : MatData) (X : Word) :=
  rk A X + rk A (X.map Bool.not) - rk A (List.replicate A.2.1 true)

@[fun_prop] theorem conn_fast {A : α → MatData} {X : α → Word}
    (ha : Fast A) (hx : Fast X) : Fast (fun x ↦ conn (A x) (X x)) := by unfold conn; fun_prop

theorem full_bits (n : ℕ) : bits (univ : Set (Fin n)) = List.replicate n true := by
  simp [bits,List.ofFn_const]

theorem not_bits (X : Set (Fin n)) : (bits X).map Bool.not = bits Xᶜ := by
  simp [bits,List.map_ofFn,Function.comp_def]

theorem conn_eq (tu : TotallyUnimodular A) (rep : RepresentsAll A M) (X : Set (Fin n)) :
    conn (table A) (bits X) = connectivity M X := by
  rw [conn,not_bits,show (table A).2.1 = n from rfl,← full_bits,
    rk_eq tu rep,rk_eq tu rep,rk_eq tu rep,connectivity,rep.1]
  rw [show (univ \ X) = Xᶜ by ext i; simp]

abbrev Query := MatData × List ℕ × Word × Word × List ℕ × ℕ

variable {a f : ℕ}

noncomputable def packQuery (A : Mat ℤ r n) (atom : Fin n → Fin a) (p : Anchors a)
    (free : Fin f ↪ Fin a) (h : ℕ) : Query :=
  (table A,index atom,bits (p.left : Set (Fin a)),bits (p.right : Set (Fin a)),index free,h)

def matrix (x : Query) := x.1
def atoms (x : Query) := x.2.1
def left (x : Query) := x.2.2.1
def right (x : Query) := x.2.2.2.1
def freeIds (x : Query) := x.2.2.2.2.1
def level (x : Query) := x.2.2.2.2.2
def size (x : Query) := (freeIds x).length

def includeAtom (x : Query) (D : Word) (i : ℕ) :=
  (left x).getD i false || (List.range (size x)).any fun j ↦
    D.getD j false && decide ((freeIds x).getD j 0 = i)

def side (x : Query) (D : Word) := (atoms x).map (includeAtom x D)

def eval (p : Word × Query) := conn (matrix p.2) (side p.2 p.1) + 1

@[fun_prop] theorem size_fast : Fast size := by unfold size freeIds; fun_prop
@[fun_prop] theorem level_fast : Fast level := by unfold level; fun_prop
@[fun_prop] theorem matrix_fast : Fast matrix := by unfold matrix; fun_prop

@[fun_prop] theorem side_fast {x : α → Query} {y : α → Word} (hx : Fast x) (hy : Fast y) :
    Fast (fun z ↦ side (x z) (y z)) := by unfold side includeAtom atoms left freeIds; fun_prop

@[fun_prop] theorem eval_fast : Fast eval := by unfold eval; fun_prop

theorem size_pack (A : Mat ℤ r n) (atom : Fin n → Fin a) (p : Anchors a)
    (free : Fin f ↪ Fin a) (h : ℕ) : size (packQuery A atom p free h) = f :=
  List.length_ofFn

def membership (D : Finset (Fin f)) : Word := List.ofFn fun i ↦ decide (i ∈ D)

theorem side_pack (A : Mat ℤ r n) (atom : Fin n → Fin a) (p : Anchors a)
    (free : Fin f ↪ Fin a) (h : ℕ) (D : Finset (Fin f)) :
    side (packQuery A atom p free h) (membership D) = bits (GroupOptimization.LaminarTrees.shore atom p free D) := by
  unfold side
  rw [show atoms (packQuery A atom p free h) = index atom from rfl,index,List.map_ofFn]
  apply congrArg List.ofFn
  funext i
  simp only [Function.comp_apply,includeAtom,size_pack]
  simp only [packQuery,left,freeIds,bit_at]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq,
    List.mem_range,GroupOptimization.LaminarTrees.shore,mem_preimage,mem_union,mem_image,Finset.mem_coe]
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨j,hj,hd,he⟩
    let b : Fin f := ⟨j,hj⟩
    change (membership D).getD b.val false = true at hd
    unfold membership at hd
    rw [get_ofFn] at hd
    have he := of_decide_eq_true he
    change (index free).getD b.val 0 = _ at he
    rw [index,get_ofFn] at he
    exact ⟨b,of_decide_eq_true hd,Fin.ext he⟩
  · rintro ⟨b,hb,he⟩
    exact ⟨b.val,b.isLt,by rw [membership,get_ofFn,decide_eq_true hb],
      by apply decide_eq_true; rw [index,get_ofFn,he]⟩

theorem eval_pack (tu : TotallyUnimodular A) (rep : RepresentsAll A M)
    (atom : Fin n → Fin a) (p : Anchors a) (free : Fin f ↪ Fin a) (h : ℕ)
    (D : Finset (Fin f)) :
    Bus.val (eval (membership D,packQuery A atom p free h)) =
      SchrijverSFM.values (oracle M atom p free) D := by
  simp only [eval,side_pack,Bus.val_succ]
  rw [show matrix (packQuery A atom p free h) = table A from rfl,conn_eq tu rep]
  simp [SchrijverSFM.values,oracle]

def numbers (xs : List ℕ) := xs.map (·+1)
def flags (xs : Word) := xs.map fun b ↦ if b then 2 else 1

def description (x : Query) :=
  [level x + 1,(left x).length+1] ++ numbers (atoms x) ++ flags (left x) ++ flags (right x) ++
    ((size x+1) :: numbers (freeIds x))

@[fun_prop] theorem numbers_fast : Fast numbers := by unfold numbers; fun_prop
@[fun_prop] theorem flags_fast : Fast flags := by unfold flags; fun_prop
@[fun_prop] theorem description_fast : Fast description := by
  unfold description atoms left right freeIds; fun_prop

theorem numbers_index {m : ℕ} (g : Fin n → Fin m) :
    (numbers (index g)).map Bus.val = idArray g := by
  simp [numbers,index,idArray,List.map_ofFn,Function.comp_def]

theorem flags_bits (X : Set (Fin n)) : (flags (bits X)).map Bus.val = mask X := by
  simp only [flags,bits,mask,List.map_ofFn,Function.comp_def]
  apply congrArg List.ofFn
  funext i
  by_cases h : i ∈ X <;> norm_num [h,Bus.val]

theorem describe_pack (A : Mat ℤ r n) (atom : Fin n → Fin a) (p : Anchors a)
    (free : Fin f ↪ Fin a) (h : ℕ) :
    (description (packQuery A atom p free h)).map Bus.val =
      ([(h : ℚ), (a : ℚ)] ++ idArray atom ++ mask (p.left : Set (Fin a)) ++
        mask (p.right : Set (Fin a)) ++ ((f : ℚ) :: idArray free)) := by
  simp only [description,size_pack,left,right,atoms,level,freeIds,packQuery,List.map_append,
    List.map_cons,List.map_nil,numbers_index,flags_bits,Bus.val_succ]
  simp [bits,size,freeIds,index]

end Data

/-! ### Composition with trace receipts -/
namespace Driver

open IntegerTape Embed Bus FastCode
open SignedSums.Tape (op)
open RationalSolve.Uniform (Rate)

abbrev Record := Execution → ℕ → ℕ → Prop

def idle : Record := fun _ _ _ ↦ True

def Then (P Q : Record) : Record :=
  fun E a b ↦ ∃ i, a ≤ i ∧ i ≤ b ∧ P E a i ∧ Q E i b

def Receipt (p : Program) (s z : Store) (n : ℕ) (P : Record) : Prop :=
  ∃ t, Executes p s t z ∧ t.length ≤ n ∧ WritesFit t n ∧
    ∀ E a b j, a ≤ j → j+t.length ≤ b → Inside E j p s t → P E a b

variable {p q : Program} {s u z : Store} {m n w : ℕ} {P Q R : Record}

theorem Receipt.mono (h : Receipt p s z n P) (hn : n ≤ m) :
    Receipt p s z m P := by
  obtain ⟨t,r,hl,hf,hp⟩ := h
  exact ⟨_,r,hl.trans hn,fun e he v hv ↦ (hf e he v hv).trans hn,hp⟩

theorem Receipt.map (h : Receipt p s z n P)
    (f : ∀ E a b, a < b → P E a b → Q E a b) : Receipt p s z n Q := by
  obtain ⟨t,r,hl,hf,hp⟩ := h
  refine ⟨_,r,hl,hf,fun E a b j hj hk he ↦ f E a b ?_ (hp E a b j hj hk he)⟩
  have pos : 0 < t.length := by
    cases t with
    | nil => cases r
    | cons => exact Nat.succ_pos _
  omega

theorem Receipt.cert (h : Receipt p s z n P) : ∃ E a b, P E a b := by
  obtain ⟨t,_,_,_,hp⟩ := h
  exact ⟨⟨p,s,t⟩,0,0+t.length,hp _ _ _ 0 le_rfl le_rfl
    ⟨[],[],[],rfl,by simp,.refl ..⟩⟩

theorem Receipt.paid (h : Receipt p s z n P) : Paid p s z n := by
  obtain ⟨t,r,hl,hf,_⟩ := h
  exact ⟨t,r,hl,hf⟩

theorem plain (h : Paid p s z n) : Receipt p s z n idle := by
  obtain ⟨t,r,hl,hf⟩ := h
  exact ⟨_,r,hl,hf,fun _ _ _ _ _ _ _ ↦ trivial⟩

theorem Receipt.seq (h : Receipt p s u n P) (g : Receipt q u z m Q) :
    Receipt (.seq p q) s z (1+n+m) (Then P Q) := by
  obtain ⟨t,hr,hl,hw,hp⟩ := h
  obtain ⟨v,hv,hj,hf,hq⟩ := g
  refine ⟨_,Embed.seq hr hv,by simp; omega,seq_fit ?_ ?_,?_⟩
  · exact fun e he x hx ↦ (hw e he x hx).trans (by omega)
  · exact fun e he x hx ↦ (hf e he x hx).trans (by omega)
  intro E a b j ha hb hi
  obtain ⟨ha',hb'⟩ := hi.parts hr
  simp only [List.length_cons,List.length_append] at hb
  exact ⟨_,by omega,by omega,hp E a _ _ (by omega) le_rfl ha',hq E _ b _ le_rfl (by omega) hb'⟩

theorem Receipt.pre (h : Paid p s u n) (g : Receipt q u z m P) :
    Receipt (.seq p q) s z (1+n+m) P := by
  obtain ⟨t,hr,hl,hw⟩ := h
  obtain ⟨v,hv,hj,hf,hq⟩ := g
  refine ⟨_,Embed.seq hr hv,by simp; omega,seq_fit ?_ ?_,?_⟩
  · exact fun e he x hx ↦ (hw e he x hx).trans (by omega)
  · exact fun e he x hx ↦ (hf e he x hx).trans (by omega)
  intro E a b j ha hb hi
  simp only [List.length_cons,List.length_append] at hb
  exact hq E a b _ (by omega) (by omega) (hi.parts hr).2

theorem Receipt.post (h : Receipt p s u n P) (g : Paid q u z m) :
    Receipt (.seq p q) s z (1+n+m) P := by
  obtain ⟨t,hr,hl,hw,hp⟩ := h
  obtain ⟨v,hv,hj,hf⟩ := g
  refine ⟨_,Embed.seq hr hv,by simp; omega,seq_fit ?_ ?_,?_⟩
  · exact fun e he x hx ↦ (hw e he x hx).trans (by omega)
  · exact fun e he x hx ↦ (hf e he x hx).trans (by omega)
  intro E a b j ha hb hi
  simp only [List.length_cons,List.length_append] at hb
  exact hp E a b _ (by omega) (by omega) (hi.parts hr).1

theorem Receipt.branch (h : Receipt (if s.flag then p else q) s z n P) :
    Receipt (.branch p q) s z (n+1) P := by
  obtain ⟨t,r,hl,hf,hp⟩ := h
  refine ⟨.base .tick :: t,.next rfl r,by simp; omega,?_,?_⟩
  · intro e he
    rcases List.mem_cons.mp he with rfl|he
    · simp [Event.rationals,RationalTape.Event.rational]
    exact fun x hx ↦ (hf e he x hx).trans (by omega)
  rintro E a b j ha hb ⟨xs,ys,k,rfl,he,hr⟩
  rw [List.length_cons] at hb
  exact hp E a b (xs.length+1) (by omega) (by omega)
    ⟨xs++[.base .tick],ys,k,by simp,by simp [he],reach_trans hr (.next rfl (.refl ..))⟩

theorem Receipt.iter (flag : s.flag = true) (h : Receipt p s u n P)
    (g : Receipt (.loop p) u z m Q) : Receipt (.loop p) s z (1+n+m) (Then P Q) := by
  obtain ⟨t,hr,hl,hw,hp⟩ := h
  obtain ⟨v,hv,hj,hf,hq⟩ := g
  refine ⟨.base .tick :: (t++v),.next (by simp [step,flag])
    (reach_trans (reach_suffix hr [some (.loop p)]) hv),by simp; omega,seq_fit ?_ ?_,?_⟩
  · exact fun e he x hx ↦ (hw e he x hx).trans (by omega)
  · exact fun e he x hx ↦ (hf e he x hx).trans (by omega)
  rintro E a b j ha hb ⟨xs,ys,k,rfl,he,hpre⟩
  have h1 : Reach none noCalls [some E.prog] E.start (xs ++ [.base .tick])
      (some p :: some (.loop p) :: k) s :=
    reach_trans hpre (.next (by simp [step,flag]) (.refl ..))
  have h2 := reach_trans h1 (reach_suffix hr (some (.loop p) :: k))
  simp only [List.length_cons,List.length_append] at hb
  refine ⟨xs.length+1+t.length,by omega,by omega,
    hp E _ _ (xs.length+1) (by omega) le_rfl ⟨_,v++ys,_,by simp,by simp [he],h1⟩,
    hq E _ _ _ le_rfl (by omega) ⟨_,ys,_,by simp; omega,by simp [he],h2⟩⟩

structure Clean (w : ℕ) (s : Store) : Prop where
  low : ∀ i ≤ w, s.rat i = vacant 0
  fresh : RationalTape.Fresh 0 s
  data : (s.rat (w+3)).pos = 0
  tree : (s.rat (w+4)).pos = 0
  one : (s.rat (w+5)).read = 1
  out : s.result = ([],[])

theorem Clean.inhabited (w : ℕ) : ∃ s, Clean w s := by
  let s := (initial [] []).putRat (w+5) 1
  refine ⟨s,fun i hi ↦ ?_,?_,?_,?_,?_,rfl⟩
  · simp [s,RationalTape.Store.putRat,show i ≠ w+5 by omega,initial,RationalTape.initial,vacant]
  · intro i _
    simp [s,RationalTape.Store.putRat,initial]
  · simp [s,RationalTape.Store.putRat,initial,RationalTape.initial]
  · simp [s,RationalTape.Store.putRat,initial,RationalTape.initial]
  · simp [s,RationalTape.Store.putRat,RationalTape.Tape.read,RationalTape.Tape.write]

theorem Clean.bits (hs : Clean w s) (i : ℕ) : s.bit i = header 0 := by
  obtain ⟨hp,hc⟩ := hs.fresh i (Nat.zero_le _)
  cases he : s.bit i with
  | mk p f =>
    rw [he] at hp hc
    exact congrArg₂ RationalTape.Tape.mk hp (funext (fun j ↦ by simpa [header] using hc j))

theorem Clean.data_put (h : Clean w s) {i : ℕ} (hi : w < i) (lt : i < w+5)
    (t : RationalTape.Tape ℚ) (ht : t.pos = (s.rat i).pos) : Clean w (rat s i t) := by
  refine ⟨fun j hj ↦ ?_,h.fresh,?_,?_,?_,h.out⟩
  · simp [rat,show j ≠ i by omega,h.low j hj]
  · by_cases he : w+3=i
    · subst i; simp [rat,ht,h.data]
    · simp [rat,he,h.data]
  · by_cases he : w+4=i
    · subst i; simp [rat,ht,h.tree]
    · simp [rat,he,h.tree]
  · simp [rat,lt.ne',h.one]

theorem Clean.put (h : Clean w s) {i : ℕ} (hi : w < i) (lt : i < w+5)
    (v : ℚ) : Clean w (s.putRat i v) := h.data_put hi lt _ rfl

def Action (w : ℕ) (p : Program) (x y : Word) (n : ℕ) (P : Record) : Prop :=
  ∀ s, Clean w s → ∃ z, Clean w z ∧ Receipt p (buf s x) (buf z y) n P

variable {x y t : Word}

theorem Action.mono (h : Action w p x y n P) (le : n ≤ m) : Action w p x y m P := by
  intro s hs
  obtain ⟨z,hz,hr⟩ := h s hs
  exact ⟨z,hz,hr.mono le⟩

theorem Action.map (h : Action w p x y n P)
    (f : ∀ E a b, a < b → P E a b → Q E a b) : Action w p x y n Q := by
  intro s hs
  obtain ⟨z,hz,hr⟩ := h s hs
  exact ⟨z,hz,hr.map f⟩

theorem Action.cert (h : Action w p x y n P) : ∃ E a b, P E a b := by
  obtain ⟨s,hs⟩ := Clean.inhabited w
  obtain ⟨_,_,hr⟩ := h s hs
  exact hr.cert

theorem Action.seq (h : Action w p x y n P) (g : Action w q y t m Q) :
    Action w (.seq p q) x t (1+n+m) (Then P Q) := by
  intro s hs
  obtain ⟨z,hz,hr⟩ := h s hs
  obtain ⟨v,hv,hq⟩ := g z hz
  exact ⟨v,hv,hr.seq hq⟩

theorem Action.pre (h : Action w p x y n P) (g : Action w q y t m Q) :
    Action w (.seq p q) x t (1+n+m) Q := by
  intro s hs
  obtain ⟨z,hz,hr⟩ := h s hs
  obtain ⟨v,hv,hq⟩ := g z hz
  exact ⟨v,hv,Receipt.pre hr.paid hq⟩

theorem Action.post (h : Action w p x y n P) (g : Action w q y t m Q) :
    Action w (.seq p q) x t (1+n+m) P := by
  intro s hs
  obtain ⟨z,hz,hr⟩ := h s hs
  obtain ⟨v,hv,hq⟩ := g z hz
  exact ⟨v,hv,hr.post hq.paid⟩

theorem skip (w : ℕ) (x : Word) : Action w .skip x x 1 idle :=
  fun s h ↦ ⟨s,h,plain (tick rfl)⟩

variable {α β : Type} [Wire α] [Wire β]

theorem pureCode (w : ℕ) {f : α → Word} (hf : Fast f) :
    ∃ p r, OracleFree p ∧ ∀ x, Action w p (raw x) (f x) (Rate.eval r (raw x).length) idle := by
  obtain ⟨p,r,hp,h⟩ := FastCode.compile 0 hf
  exact ⟨p,r,hp,fun x s hs ↦ ⟨s,hs,plain (h _ _ hs.fresh)⟩⟩

theorem loaded {s : Store} {i : ℕ} (xs : List ℕ) (w : Word) (h : (s.rat i).pos = 0) :
    Holds (buf (rat s i (laid (s.rat i) (xs.map val))) w) i (xs.map val) := by
  intro a
  simp only [buf,rat,Function.update_self,laid,spool_cell,h,not_lt_zero',↓reduceIte,Nat.sub_zero]
  simp [List.getElem?_eq_getElem a.isLt]

def marker (w i : ℕ) : Program := .seq (load i (w+5)) .skip
def Marked (i : ℕ) (q : List ℚ) : Record :=
  fun E a b ↦ ∃ j, a ≤ j ∧ j < b ∧ E.At j (fun z ↦ Holds z i q)

theorem marker_free (w i : ℕ) : OracleFree (marker w i) := ⟨load_free ..,trivial⟩

theorem marker_action (w i : ℕ) (h : i=w+3 ∨ i=w+4) (xs : List ℕ) (x : Word) :
    Action w (marker w i) (ribbon xs ++ x) x (2+30*((ribbon xs).length+1)^2)
      (Marked i (xs.map val)) := by
  intro s hs
  have pos : (s.rat i).pos = 0 := by rcases h with rfl|rfl; exact hs.data; exact hs.tree
  obtain ⟨t,hr,hl,hf⟩ := load_run s i (w+5) (by omega) hs.one pos xs x false
  let u := rat s i (laid (s.rat i) (xs.map val))
  have hu : Clean w u := hs.data_put (by omega) (by omega) _ pos.symm
  have hp : Executes .skip (buf u x) [.base .tick] (buf u x) := .next rfl (.refl ..)
  refine ⟨u,hu,_,Embed.seq hr hp,by simp; omega,seq_fit ?_ ?_,?_⟩
  · exact fun e he v hv ↦ (hf e he v hv).trans (by omega)
  · simp [WritesFit,Event.rationals,RationalTape.Event.rational]
  intro E a b j ha hb he
  simp only [List.length_cons,List.length_append,List.length_nil] at hb
  exact ⟨_,by omega,by omega,(he.parts hr).1.at_end hr _ (loaded xs x pos)⟩

def compare (w : ℕ) : Program :=
  .seq (load (w+3) (w+5)) (.seq (number (w+1) (w+5))
    (.seq (number (w+2) (w+5))
      (decision w (op (.setFlag false)) (op (.setFlag false)))))

theorem compare_free (w : ℕ) : OracleFree (compare w) :=
  ⟨load_free ..,number_free ..,number_free ..,decision_free trivial trivial⟩

def testWord (xs : List ℕ) (a b : ℕ) := ribbon xs ++ unary a ++ unary b

@[fun_prop] theorem testWord_fast {xs : α → List ℕ} {a b : α → ℕ}
    (hx : Fast xs) (ha : Fast a) (hb : Fast b) :
    Fast (fun x ↦ testWord (xs x) (a x) (b x)) := by unfold testWord; fun_prop

theorem compare_action (w : ℕ) (xs : List ℕ) (a b : ℕ) (x : Word) (P : Prop)
    (hp : val a = val b ↔ P) :
    Action w (compare w) (testWord xs a b ++ x) x (50*((testWord xs a b).length+1)^2)
      (fun E lo hi ↦ Compare E w lo hi (xs.map val) (val a) (val b) P) := by
  intro s hs
  let u := rat s (w+3) (laid (s.rat (w+3)) (xs.map val))
  let v := u.putRat (w+1) (val a)
  let z := v.putRat (w+2) (val b)
  have hu : Clean w u := hs.data_put (by omega) (by omega) _ hs.data.symm
  have hv : Clean w v := hu.put (by omega) (by omega) _
  have hz : Clean w z := hv.put (by omega) (by omega) _
  have h₁ := load_run s (w+3) (w+5) (by omega) hs.one hs.data xs
    (unary a ++ (unary b ++ x)) false
  have h₂ := number_run u (w+1) (w+5) (by omega) hu.one a (unary b ++ x) false
  have h₃ := number_run v (w+2) (w+5) (by omega) hv.one b x false
  have ha : ((buf z x).rat (w+1)).read = val a := by
    simp [z,v,buf,RationalTape.Store.putRat,RationalTape.Tape.read,RationalTape.Tape.write]
  have hb : ((buf z x).rat (w+2)).read = val b := by
    simp [z,buf,RationalTape.Store.putRat,RationalTape.Tape.read,RationalTape.Tape.write]
  have hm : Holds (buf z x) (w+3) (xs.map val) := by
    simpa only [Holds,z,v,u,RationalTape.Store.putRat,buf,
      Function.update_of_ne (show w+3 ≠ w+2 by omega),
      Function.update_of_ne (show w+3 ≠ w+1 by omega)] using loaded xs x hs.data
  let skipFlag := op (.setFlag false)
  have hr : Executes (chooseCode (val a) (val b) skipFlag skipFlag)
      {buf z x with flag := decide (val a = val b)} [.base .tick] (buf z x) := by
    rw [chooseCode,ite_self]
    exact .next rfl (.refl ..)
  obtain ⟨rd,hd⟩ := decision_run hm ha hb hp hr
  have h₄ : Receipt (decision w skipFlag skipFlag) (buf z x) (buf z x) 4
      (fun E lo hi ↦ Compare E w lo hi (xs.map val) (val a) (val b) P) := by
    refine ⟨_,rd,le_rfl,?_,?_⟩
    · simp [WritesFit,Event.rationals,RationalTape.Event.rational]
    intro E i j l h₀ h₁ he
    obtain ⟨k,hk,hk',rest⟩ := (hd E l he).1
    exact ⟨k,h₀.trans hk,hk'.trans_le h₁,rest⟩
  refine ⟨z,hz,?_⟩
  simp only [testWord,List.append_assoc]
  exact (Receipt.pre h₁ (Receipt.pre h₂ (Receipt.pre h₃ h₄))).mono
    (by simp only [List.length_append,unary_len]; ring_nf; omega)

/-- Bounds only on the call workspace. The master may have arbitrarily
long records on its own tapes. -/
structure LocalRoom (w : ℕ) (s : Store) (n : ℕ) : Prop where
  rat : ∀ i ≤ w, Trim (s.rat i) 0 n
  bit : ∀ i ≤ w, Trim (s.bit i) false n
  query : s.queryRev.length ≤ n

theorem LocalRoom.mono (h : LocalRoom w s n) (le : n ≤ m) : LocalRoom w s m :=
  ⟨fun i hi ↦ (h.rat i hi).mono le,fun i hi ↦ (h.bit i hi).mono le,h.query.trans le⟩

theorem LocalRoom.more (h : LocalRoom w s n) : LocalRoom w s (n+1) := h.mono (Nat.le_succ _)

theorem LocalRoom.rat_change (h : LocalRoom w s n) (i : ℕ) (t : RationalTape.Tape ℚ)
    (ht : i ≤ w → Trim t 0 (n+1)) : LocalRoom w (Bus.rat s i t) (n+1) := by
  refine ⟨fun j hj ↦ ?_,h.more.bit,h.more.query⟩
  by_cases he : j=i
  · subst j; simpa [Bus.rat] using ht hj
  · simpa [Bus.rat,he] using h.more.rat j hj

theorem LocalRoom.bit_change (h : LocalRoom w s n) (i : ℕ) (t : RationalTape.Tape Bool)
    (ht : i ≤ w → Trim t false (n+1)) : LocalRoom w (Bus.bit s i t) (n+1) := by
  refine ⟨h.more.rat,fun j hj ↦ ?_,h.more.query⟩
  by_cases he : j=i
  · subst j; simpa [Bus.bit] using ht hj
  · simpa [Bus.bit,he] using h.more.bit j hj

theorem LocalRoom.put (h : LocalRoom w s n) (i) (x) : LocalRoom w (s.putRat i x) (n+1) :=
  h.rat_change i _ (fun hi ↦ (h.rat i hi).write x)

theorem LocalRoom.instruction {ι} (h : LocalRoom w s n) {k l : Stack ι} {e a}
    (hs : primitive none s k a = .next e u l) : LocalRoom w u (n+2) := by
  cases a with
  | divmod =>
    simp only [primitive] at hs
    split at hs <;> cases hs
    exact (h.put ..).put ..
  | base i =>
    cases i with
    | field op j a b =>
      by_cases bad : op = .div ∧ (s.rat b).read = 0
      · simp [primitive,RationalTape.primitive,bad] at hs
      · simp [primitive,RationalTape.primitive,bad] at hs
        obtain ⟨rfl,rfl,rfl⟩ := hs
        exact (h.put ..).more
    | literal | copy => cases hs; exact (h.put ..).more
    | ratMove i d => cases hs; exact (h.rat_change i _ (fun hi ↦ (h.rat i hi).move d)).more
    | bitMove i d => cases hs; exact (h.bit_change i _ (fun hi ↦ (h.bit i hi).move d)).more
    | bitWrite i => cases hs; exact (h.bit_change i _ (fun hi ↦ (h.bit i hi).write _)).more
    | push =>
      cases hs
      exact ⟨h.more.more.rat,h.more.more.bit,(Nat.succ_le_succ h.query).trans (by omega)⟩
    | pop =>
      cases hs
      exact ⟨h.more.more.rat,h.more.more.bit,
        show s.queryRev.tail.length ≤ n+2 from by rw [List.length_tail]; have := h.query; omega⟩
    | _ => cases hs <;> exact ⟨h.more.more.rat,h.more.more.bit,h.more.more.query⟩

theorem LocalRoom.next {ι} (h : LocalRoom w s n) {k l : Stack ι} {e}
    (hs : step none s k = .next e u l) : LocalRoom w u (n+2) := by
  rcases k with _ | ⟨_ | p, k⟩
  · cases hs
  · cases hs; exact h.more.more
  cases p with
  | op a => exact h.instruction (a := a) (k := k) hs
  | _ => cases hs <;> exact h.more.more

theorem LocalRoom.reach {ι} {calls : Calls ι} {k l : Stack ι} {t}
    (h : LocalRoom w s n) (r : Reach none calls k s t l u)
    (hc : ∀ i s t z n, calls i s t z → LocalRoom w s n → LocalRoom w z (n+2)) :
    LocalRoom w u (n+2*t.length) := by
  induction r generalizing n with
  | refl => exact h
  | next hs _ ih =>
    exact (ih (h.next hs)).mono (by simp; omega)
  | call _ hc' _ ih =>
    exact (ih (hc _ _ _ _ _ hc' h)).mono (by simp; omega)

theorem LocalRoom.exec {t} (h : LocalRoom w s n) (r : Executes p s t u) :
    LocalRoom w u (n+2*t.length) := h.reach r (fun i ↦ nomatch i)

theorem LocalRoom.wipe (h : LocalRoom w s n) :
    Sheltered s (w+1) n := fun i hi ↦ ⟨h.rat i (by omega),h.bit i (by omega)⟩

structure Kept (w : ℕ) (s : Store) : Prop where
  data : (s.rat (w+3)).pos = 0
  tree : (s.rat (w+4)).pos = 0
  one : (s.rat (w+5)).read = 1
  out : s.result = ([],[])

structure Packed (w : ℕ) (s : Store) (x : Word) extends Kept w s : Prop where
  word : Carries s (w+1) x
  fresh : RationalTape.Fresh (w+3) s

theorem Packed.next (h : Packed w s x) (a : Outside w s u) : Packed w u x := by
  have he := a.rat
  have hb := a.bit
  refine ⟨⟨?_,?_,?_,a.result.trans h.out⟩,⟨?_,?_⟩,?_⟩
  · rw [he _ (by omega)]; exact h.data
  · rw [he _ (by omega)]; exact h.tree
  · rw [he _ (by omega)]; exact h.one
  · rw [hb _ (by omega)]; exact h.word.1
  · rw [hb _ (by omega)]; exact h.word.2
  · intro j hj; rw [hb _ (by omega)]; exact h.fresh _ hj

theorem Packed.free (h : Packed w s x) : RationalTape.Fresh (w+1) (dock s (w+1)) := by
  intro i hi
  rcases eq_or_ne i (w+1) with rfl|hi'
  · simp [dock,bit,strip]
  rcases eq_or_ne i (w+1+1) with rfl|hi''
  · simp [dock,bit,header]
  rw [dock_high _ _ _ (by omega)]
  exact h.fresh _ (by omega)

theorem Kept.clear (h : Kept w s) (hf : RationalTape.Fresh (w+1) s) : Clean w (Bus.clear s (w+1)) := by
  refine ⟨fun i hi ↦ ?_,?_,?_,?_,?_,h.out⟩
  · simp only [Bus.clear,if_pos (show i < w+1 by omega)]
  · intro i _
    by_cases hi : i < w+1
    · simp only [Bus.clear,if_pos hi,vacant]; simp
    · simpa only [Bus.clear,if_neg hi] using hf i (not_lt.mp hi)
  · simp [Bus.clear,h.data]
  · simp [Bus.clear,h.tree]
  · simp [Bus.clear,h.one]

def packHeader (w : ℕ) : Program := .seq (dim 0) (stow (w+1))

theorem packHeader_run (hs : Clean w s) (hw : 5 ≤ w) (f : ℕ) (x : Word) :
    ∃ u, Paid (packHeader w) (buf s (dimWord f ++ x)) u (15+10*f+10*x.length) ∧
      Packed w u x ∧ Frame w (initial [f] []) u ∧ LocalRoom w u f := by
  let v := bit s 0 (header f)
  let z := buf (saved v (w+1) x) []
  have hf : RationalTape.Fresh (w+1) v := by
    intro i hi
    simpa [v,bit,show i≠0 by omega] using hs.fresh i (Nat.zero_le _)
  have run := (dim_run s 0 (hs.bits _) f x false).seq (stow_fresh v hf x false)
  have hr (i : ℕ) (hi : i ≤ w) : z.rat i = vacant 0 := hs.low i hi
  have hb (i : ℕ) (hi : i ≤ w) : z.bit i = (initial [f] []).bit i := by
    change (saved v (w+1) x).bit i = _
    rw [saved_low _ _ _ _ (by omega)]
    cases i with
    | zero => simp [v,bit,header,initial]
    | succ i => simp [v,bit,hs.bits,header,initial]
  have er (i : ℕ) (hi : i ≤ w) : z.rat i = (initial [f] []).rat i := by
    rw [hr i hi]
    simp [initial,RationalTape.initial,vacant]
  have room := Room.initial [f] [] (n := f) (by simp) (by simp)
  refine ⟨z,run.mono (by omega),⟨⟨hs.data,hs.tree,hs.one,hs.out⟩,saved_carries v (w+1) x,?_⟩,
    frame_initial _ _ _ _ rfl rfl (fun i hi ↦ ⟨(er i hi.le).symm,(hb i hi.le).symm⟩) ?_ ?_,
    ⟨fun i hi ↦ (er i hi).symm ▸ room.rat i,fun i hi ↦ (hb i hi).symm ▸ room.bit i,Nat.zero_le _⟩⟩
  · intro i hi
    have he : z.bit i = v.bit i := saved_high _ _ _ _ hi
    rw [he]; exact hf i (by omega)
  · rw [hb w le_rfl]; rfl
  · rw [hr w le_rfl]; rfl

theorem loop_empty (f : ℕ) (x : Word) (s : Store) :
    Paid (count .skip) (buf s (unary f ++ x)) (buf s x) (3+4*f) :=
  (counted (fun _ ↦ s) .skip f 1 (fun _ _ _ ↦ tick rfl) false x).mono (by omega)

open Turing.MultiTapeTM (frame)
open ApplyMask (Form replace replace_eval)

def unpackBits (w : ℕ) := flush.seq ((restore (w+1)).seq
    ((count .skip).seq (readBack w true)))

theorem unpackBits_free (w : ℕ) : OracleFree (unpackBits w) :=
  ⟨⟨trivial,trivial,trivial⟩,restore_free _,count_free trivial,back_free ..⟩

theorem unpackBits_run {f : ℕ} {x : α} (hp : Packed w s (Form f x))
    (h : LocalRoom w s n) (pos : (s.bit w).pos = f) :
    ∃ z, Paid (unpackBits w) s (buf z (frame (view s w f) ++ raw x))
        (100+4*n+60*f+17*(raw x).length) ∧
      Kept w z ∧ RationalTape.Fresh (w+1) z ∧ Sheltered z (w+1) n := by
  let u := dock s (w+1)
  let z := seek u w 0
  have e : u.bit w = s.bit w := dock_low _ _ _ (by omega)
  have hr := hp.word.fetch [] false
  rw [List.append_nil] at hr
  have hb := readBack_run u w true (false::raw x) false
  have hh := (flush_run s).seq (hr.seq ((loop_empty f _ u).seq hb))
  have eq : view u w f = view s w f := by simp only [view,e]
  rw [e,pos,eq,show digest true (view s w f) ++ false :: raw x =
      frame (view s w f) ++ raw x by simp [frame,digest]] at hh
  refine ⟨z,hh.mono ?_,⟨hp.data,hp.tree,hp.one,hp.out⟩,?_,?_⟩
  · have := h.query
    simp only [Form,Bus.key,List.length_cons,List.length_append,unary_len]
    omega
  · intro i hi
    simpa only [z,seek,bit,Function.update_of_ne (show i ≠ w by omega)] using hp.free i hi
  · intro i hi
    refine ⟨h.rat i (by omega),?_⟩
    have hi' : u.bit i = s.bit i := dock_low _ _ _ hi
    by_cases he : i=w
    · subst i
      simp only [z,seek,bit,Function.update_self,e]
      exact ⟨Nat.zero_le _,(h.bit _ le_rfl).2⟩
    · simpa only [z,seek,bit,Function.update_of_ne he,hi'] using h.bit i (by omega)

theorem release (w : ℕ) {limit : α → ℕ} {out : Word × α → Word}
    (hl : Fast limit) (ho : Fast out) :
    ∃ p r, OracleFree p ∧ ∀ (x : α) (xs : Word) (s : Store),
      Kept w s → RationalTape.Fresh (w+1) s → Sheltered s (w+1) (limit x) →
      ∃ z, Clean w z ∧ Paid p (buf s (frame xs ++ raw x)) (buf z (out (xs,x)))
        (Rate.eval r (2*xs.length+1+(raw x).length)) := by
  let advice := fun y : Word × α ↦ wipeWord (limit y.2) (w+1) ++ out y
  have fast : Fast advice := by unfold advice; fun_prop
  obtain ⟨p,r,hp,run⟩ := compilePair (w+1) fast
  obtain ⟨a,ha⟩ := num_bound hl
  refine ⟨p.seq (wipe (w+1)),1+r+(1+Rate.const (w+1)*(24+34*a)),⟨hp,wipe_free _⟩,?_⟩
  intro x xs s kept fresh room
  have g := wipe_run s (w+1) room (out (xs,x)) false
  refine ⟨_,kept.clear fresh,((run s xs x fresh).seq g).mono ?_⟩
  simp only [Rate.eval_add,Rate.eval_mul,Rate.eval_num,Rate.eval]
  exact Nat.add_le_add_left (Nat.add_le_add_left
    (Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_left _
      ((ha x).trans (a.mono (Nat.le_add_left ..)))) _)) _) _

@[fun_prop] theorem rate_fast (r : Rate) : Fast r.eval := by
  induction r with
  | const n => exact fast_const n
  | arg => exact fast_id
  | plus a b h g | times a b h g =>
    simp only [Rate.eval]
    fun_prop

@[fun_prop] theorem pow_fast {f : α → ℕ} (hf : Fast f) (d : ℕ) :
    Fast (fun x ↦ (f x)^d) := by
  induction d with
  | zero => simpa using (fast_const (α := α) 1)
  | succ d ih =>
    simp only [pow_succ]
    fun_prop

open ApplyMask (SFM Evaluates askCode allot)
open SchrijverSFM (IntegralOracle values valueCall)
open Data (membership)

private theorem deterministic {ι} {c : Calls ι} (hc : Unique c) {k : Stack ι}
    {s u z : Store} {v t : Trace}
    (h : Reach none c k s v [] u) (r : Reach none c k s t [] z) : u = z := by
  generalize he : ([] : Stack ι) = l at h
  induction h generalizing t z with
  | refl => subst he; cases r <;> first | rfl | contradiction
  | next hs _ ih =>
    cases r with
    | refl => subst he; cases hs
    | next hs' hr => rw [hs] at hs'; cases hs'; exact ih hr he
    | call hs' => rw [hs] at hs'; contradiction
  | call hs ha _ ih =>
    cases r with
    | refl => subst he; cases hs
    | next hs' => rw [hs] at hs'; contradiction
    | call hs' hb hr =>
      rw [hs] at hs'
      cases hs'
      obtain ⟨_,rfl⟩ := hc _ _ _ _ _ _ ha hb
      exact ih hr he

private theorem same_mask {f : ℕ} {F : IntegralOracle f} {r : Routines} {D D' : Finset (Fin f)}
    {E : Execution} {lo stop : ℕ} {v t}
    (hr : Runs none (valueCall (values F)) r.sfm (initial [f] []) v t)
    (ho : t.result = (membership D,[])) (h : ApplyMask.Observed r F D' E lo stop) : D = D' := by
  obtain ⟨a,b,hs,_,he⟩ := h
  have eq := deterministic (unique_value _) hr hs.1
  rw [eq,he] at ho
  have e : membership D' = membership D := (Prod.mk.inj ho).1
  ext i
  have ee := congrArg (fun x : Word ↦ x.getD i.val false) e
  simp only [membership,Data.get_ofFn] at ee
  exact (decide_eq_decide.mp ee).symm

def Minimized {f : ℕ} (r : Routines) (F : IntegralOracle f) (D : Finset (Fin f)) : Record :=
  fun E a b ↦ ∃ stop ≤ b, ApplyMask.Observed r F D E a stop

theorem noticed {f} {r : Routines} {F : IntegralOracle f} {D : Finset (Fin f)}
    {E : Execution} {a i b : ℕ} (h : ApplyMask.Observed r F D E i b) (ha : a ≤ i) :
    ApplyMask.Observed r F D E a b := by
  obtain ⟨t,z,⟨hr,hl,c,hc,hlo,rest⟩,more⟩ := h
  exact ⟨t,z,⟨hr,hl,c,hc,ha.trans hlo,rest⟩,more⟩

def askStart (n : ℕ) (x : α) := dimWord n ++ Form n x

def askBound (c d : ℕ) (rate : Rate) (f m : ℕ) :=
  c*(f+1)^d * (rate.eval (allot c d f m)+3)

def askTime (c d : ℕ) (rate : Rate) (f m : ℕ) :=
  askBound c d rate f m + (c*(f+6)^d + rate.eval (allot c d f m))

def askSpace (c d : ℕ) (rate : Rate) (f m : ℕ) :=
  f + 2*askBound c d rate f m

def askFee (c d : ℕ) (rate : Rate) (f m : ℕ) :=
  1+(15+10*f+10*(f+2+m))+
    (1+askTime c d rate f m + (100+4*askSpace c d rate f m+60*f+17*m))

@[fun_prop] theorem askStart_fast {f : α → ℕ} {g : α → β} (hf : Fast f) (hg : Fast g) :
    Fast (fun x ↦ askStart (f x) (g x)) := by unfold askStart Form; fun_prop

theorem askSpace_fast {f : α → ℕ} (hf : Fast f) (c d : ℕ) (rate : Rate) :
    Fast (fun x ↦ askSpace c d rate (f x) (raw x).length) := by
  unfold askSpace askBound allot; fun_prop

theorem askFee_fast {f : α → ℕ} (hf : Fast f) (c d : ℕ) (rate : Rate) :
    Fast (fun x ↦ askFee c d rate (f x) (raw x).length) := by
  unfold askFee askSpace askTime askBound allot; fun_prop

variable {r : Routines} {d : ℕ} {size : α → ℕ} {ev : Word × α → ℕ}

theorem minimize (hw : 5 ≤ r.width) (op : SFM r.sfm r.coeff d)
    (fit : space r.sfm ≤ r.width) (hsize : Fast size) (hev : Fast ev)
    {out : Word × α → Word} (ho : Fast out) :
    ∃ p R, OracleFree p ∧ ∀ (x : α) (f : ℕ) (F : IntegralOracle f),
      size x = f → SchrijverSFM.Submodular (values F) → SchrijverSFM.LinearlyBounded 12 F →
      (∀ D, val (ev (membership D,x)) = values F D) →
      ∃ D, (∀ A, F D ≤ F A) ∧ Action r.width p (askStart f x) (out (membership D,x))
        (Rate.eval R (raw x).length) (Minimized r F D) := by
  obtain ⟨p,rate,he⟩ := ApplyMask.evaluates hsize hev r.width hw
  obtain ⟨q,rate',hq,free⟩ := release r.width (askSpace_fast hsize r.coeff d rate) ho
  obtain ⟨u,hu⟩ := num_bound (askFee_fast hsize r.coeff d rate)
  obtain ⟨v,hv⟩ := num_bound hsize
  let head := packHeader r.width
  let body := askCode r p
  let tail := unpackBits r.width
  let R := 1+u+replace rate' (2*v+1+.arg)
  have fr : OracleFree head := ⟨dim_free _,stow_free _⟩
  have fb : OracleFree body := runCode_free fit (fun _ ↦ he.1)
  refine ⟨(head.seq (body.seq tail)).seq q,R,⟨⟨fr,fb,unpackBits_free _⟩,hq⟩,?_⟩
  intro x f F hx hg hb valEq
  obtain ⟨t,tz,D,run,_,hout,hD,_⟩ := op f F hg hb
  refine ⟨D,hD,?_⟩
  intro s hs
  obtain ⟨a,ha,pack,hm,room⟩ := packHeader_run hs hw f (Form f x)
  obtain ⟨trace,b,D',hr,hfit,hl,hb',pos,eq,_,obs⟩ :=
    ApplyMask.call op fit he hg hb hx valEq hm pack.word pack.fresh pack.one
  have same : D = D' := same_mask run hout
    (obs ⟨body,a,trace⟩ 0 ⟨[],[],[],rfl,by simp,.refl ..⟩)
  subst D'
  let m := (raw x).length
  let B := askSpace r.coeff d rate f m
  have hcall : Receipt body a b (askTime r.coeff d rate f m) (Minimized r F D) := by
    refine ⟨_,hr,hl.trans (Nat.le_add_right ..),fun e he z hz ↦
      (hfit e he z hz).trans (Nat.le_add_left ..),?_⟩
    intro E i j k hi hj h
    exact ⟨_,hj,noticed (obs E k h) hi⟩
  have safe : LocalRoom r.width b B :=
    (room.exec hr).mono (Nat.add_le_add_left (Nat.mul_le_mul_left 2 hl) _)
  obtain ⟨c,hc,hk,hf,hrm⟩ := unpackBits_run (pack.next hb') safe pos
  rw [eq] at hc
  have hn : askSpace r.coeff d rate (size x) (raw x).length = B := by rw [hx]
  obtain ⟨z,hz,hq⟩ := free x (membership D) c hk hf (hn.symm ▸ hrm)
  have all := (Receipt.pre ha (hcall.post hc)).post hq
  refine ⟨z,hz,all.mono ?_⟩
  have hlen : (Form f x).length = f+2+m := by
    simp only [Form,Bus.key,List.length_cons,List.length_append,unary_len,m]; omega
  have h₁ := hu x
  have h₂ := hv x
  rw [hx] at h₁ h₂
  rw [hlen,show (membership D).length = f from List.length_ofFn]
  simp only [R,Rate.eval_add,Rate.eval_mul,Rate.eval_num,replace_eval,Rate.eval]
  exact Nat.add_le_add (Nat.add_le_add_left h₁ _) (rate'.mono (by omega))

open Turing.MultiTapeTM (length_encPair encPair encBool encList encList_cons length_frame encUnary)

@[simp] theorem raw_pair (x : α) (y : β) :
    (raw (x,y)).length = 2*(raw x).length+1+(raw y).length :=
  length_encPair (enc₁ := Wire.enc) (enc₂ := Wire.enc) _

@[simp] theorem raw_bool (x : Bool) : (raw x).length = 1 := rfl
@[simp] theorem raw_num (x : ℕ) : (raw x).length = x := List.length_replicate

@[simp] theorem raw_nil : (raw ([] : List α)).length = 0 := rfl

@[simp] theorem raw_cons (x : α) (xs : List α) :
    (raw (x::xs)).length = 2*(raw x).length+1+(raw xs).length := by
  change (encList Wire.enc (x::xs)).length = _
  rw [encList_cons,List.length_append,length_frame]
  rfl

@[simp] theorem raw_word (xs : Word) : (raw xs).length = 3*xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [raw_cons,raw_bool,ih,List.length_cons]; omega

theorem compare_more {E w i j b a q x y P} (h : Compare E w i j q x y P)
    (lo : a ≤ i) (hi : j ≤ b) : Compare E w a b q x y P := by
  obtain ⟨k,hk,hl,rest⟩ := h
  exact ⟨k,lo.trans hk,hl.trans_le hi,rest⟩

theorem trial_more {e a h i j b M p X E} {atom : Fin e → Fin a}
    (ht : Trial r E M atom h i j p X) (hi : j ≤ b) : Trial r E M atom h i b p X := by
  obtain ⟨ok,f,free,hf,ha,hg,hb,t,z,D,k,hs,cp,hz,hd,rfl,cmp⟩ := ht
  exact ⟨ok,f,free,hf,ha,hg,hb,t,z,D,k,hs,cp,hz,hd,rfl,compare_more cmp le_rfl hi⟩

def Done {n a : ℕ} (r : Routines) (M : Matroid (Fin n)) (atom : Fin n → Fin a)
    (h : ℕ) (p : Anchors a) (X : Set (Fin n)) : Record :=
  fun E lo hi ↦ ∃ j, lo ≤ j ∧ j < hi ∧ Trial r E M atom h j hi p X

theorem Done.more {e a h i j b c M p X E} {atom : Fin e → Fin a}
    (ht : Done r M atom h p X E i j) (hl : c ≤ i) (hi : j ≤ b) :
    Done r M atom h p X E c b := by
  obtain ⟨k,hk,hj,t⟩ := ht
  exact ⟨k,hl.trans hk,hj.trans_le hi,trial_more t hi⟩

open Data (Query packQuery bits)

def introWord (q : α → Query) (x : α) : Word :=
  ribbon (Data.description (q x)) ++ askStart (Data.size (q x)) x

def comparison (q : α → Query) (y : Word × α) :=
  let X := Data.side (q y.2) y.1
  testWord (Data.flags X) (Data.conn (Data.matrix (q y.2)) X+1) (Data.level (q y.2)+1)

def returnWord (q : α → Query) (cont : (Bool × Word) × α → Word) (y : Word × α) :=
  let X := Data.side (q y.2) y.1
  let h := Data.level (q y.2)
  comparison q y ++ cont ((decide (Data.conn (Data.matrix (q y.2)) X = h),X),y.2)

def trialEval (q : α → Query) (y : Word × α) := Data.eval (y.1,q y.2)

theorem trialEval_fast {q : α → Query} (hq : Fast q) : Fast (trialEval q) := by
  unfold trialEval; fun_prop

theorem comparison_fast {q : α → Query} (hq : Fast q) : Fast (comparison q) := by
  unfold comparison; fun_prop

theorem return_fast {q : α → Query} (hq : Fast q) {cont : (Bool × Word) × α → Word}
    (hc : Fast cont) : Fast (returnWord q cont) := by
  have hh := comparison_fast hq
  unfold returnWord; fun_prop

def headerCharge (q : α → Query) (x : α) :=
  2+30*((ribbon (Data.description (q x))).length+1)^2

def testCharge (q : α → Query) (y : Word × α) :=
  50*((comparison q y).length+1)^2

theorem trial_receipt {e a f h : ℕ} {M : Matroid (Fin e)} {atom : Fin e → Fin a} {p : Anchors a}
    {free : Fin f ↪ Fin a} {D : Finset (Fin f)} {i j E} {X : Set (Fin e)}
    (ok : Eligible M atom h p) (hf : Set.range free = (↑p.left ∪ ↑p.right)ᶜ)
    (hg : SchrijverSFM.Submodular (values (oracle M atom p free)))
    (hb : SchrijverSFM.LinearlyBounded 12 (oracle M atom p free))
    (hd : ∀ Y, oracle M atom p free D ≤ oracle M atom p free Y) (eq : X = shore atom p free D)
    (receipt : Then (Then (Marked (r.width+3)
      ([(h : ℚ), (a : ℚ)] ++ idArray atom ++ mask (p.left : Set (Fin a)) ++
        mask (p.right : Set (Fin a)) ++ ((f : ℚ) :: idArray free)))
      (Minimized r (oracle M atom p free) D))
      (fun E lo hi ↦ Compare E r.width lo hi (mask X) (connectivity M X) h
        (connectivity M X = h)) E i j) :
    Done r M atom h p X E i j := by
  obtain ⟨mid,_,hm,⟨start,_,hs,⟨time,ht,lt,ha⟩,stop,hk,obs⟩,cmp⟩ := receipt
  obtain ⟨t,z,hsub,cp,hz⟩ := noticed obs lt.le
  exact ⟨time,ht,by omega,ok,f,free,hf,ha,hg,hb,t,z,D,stop,hsub,cp,hz,hd,eq,
    compare_more cmp hk le_rfl⟩

def TryOne (r : Routines) (q : α → Query) (cont : (Bool × Word) × α → Word)
    (p : Program) (R : Rate) : Prop :=
  OracleFree p ∧ ∀ (x : α) (k e a f h : ℕ) (A : Mat ℤ k e) (M : Matroid (Fin e))
      (atom : Fin e → Fin a) (p₀ : Anchors a) (free : Fin f ↪ Fin a),
    TotallyUnimodular A → SignedSums.RepresentsAll A M → SmallFibres atom → h ≤ 2 →
    Eligible M atom h p₀ → Set.range free = (↑p₀.left ∪ ↑p₀.right)ᶜ →
    q x = packQuery A atom p₀ free h →
    ∃ X, Action r.width p (raw x)
      (cont ((decide (connectivity M X = h),bits X),x)) (R.eval (raw x).length)
      (Done r M atom h p₀ X)

set_option maxHeartbeats 1200000 in
theorem tryOne (hw : 5 ≤ r.width) (op : SFM r.sfm r.coeff d)
    (fit : space r.sfm ≤ r.width) {q : α → Query} (hq : Fast q)
    {cont : (Bool × Word) × α → Word} (hc : Fast cont) :
    ∃ p R, TryOne r q cont p R := by
  have hs : Fast (fun x ↦ Data.size (q x)) := by fun_prop
  obtain ⟨p,R,hp,run⟩ := minimize hw op fit hs (trialEval_fast hq) (return_fast hq hc)
  obtain ⟨v,V,hv,prepare⟩ := pureCode r.width (f := introWord q) (by unfold introWord; fun_prop)
  obtain ⟨L,hl⟩ := num_bound hs
  obtain ⟨K,hk⟩ := num_bound (f := headerCharge q) (by unfold headerCharge; fun_prop)
  have ff := comparison_fast hq
  obtain ⟨J,hj⟩ := num_bound (f := testCharge q) (by unfold testCharge; fun_prop)
  let fee := 1+V+(1+(1+K+R)+replace J (2*(3*L)+1+.arg))
  refine ⟨v.seq (((marker r.width (r.width+3)).seq p).seq (compare r.width)),fee,
    ⟨hv,⟨marker_free ..,hp⟩,compare_free _⟩,?_⟩
  intro x k e a f h A M atom pair free tu rep small hh ok hf hqeq
  have eq := hqeq.trans rfl
  let F := oracle M atom pair free
  have hsx : Data.size (q x) = f := by rw [eq,Data.size_pack]
  have hg := oracle_submodular rep.1 atom pair free
  have hb := oracle_bounded small hh ok free
  obtain ⟨D,hD,act⟩ := run x f F hsx hg hb (by
    intro D
    simp only [trialEval,eq]
    exact Data.eval_pack tu rep atom pair free h D)
  let X := shore atom pair free D
  let y := (membership D,x)
  let res := cont ((decide (connectivity M X = h),bits X),x)
  have he : comparison q y =
      testWord (Data.flags (bits X)) (connectivity M X+1) (h+1) := by
    simp only [comparison,y,eq,Data.side_pack]
    rw [show Data.matrix (packQuery A atom pair free h) = Data.table A from rfl,
      Data.conn_eq tu rep]
    rfl
  have hout : returnWord q cont (membership D,x) =
      testWord (Data.flags (bits X)) (connectivity M X+1) (h+1) ++ res := by
    change comparison q y ++ _ = _
    rw [he]
    simp only [eq,Data.side_pack]
    rw [show Data.matrix (packQuery A atom pair free h) = Data.table A from rfl,
      Data.conn_eq tu rep]
    rfl
  rw [hout] at act
  have check := compare_action r.width (Data.flags (bits X)) (connectivity M X+1) (h+1) res
    (connectivity M X = h) (by simp)
  rw [Data.flags_bits,val_succ,val_succ] at check
  have mark := marker_action r.width (r.width+3) (.inl rfl)
    (Data.description (q x)) (askStart f x)
  have hpre := prepare x
  rw [introWord,hsx] at hpre
  have proof := hpre.pre ((mark.seq act).seq check)
  have ht := hj y
  rw [testCharge,he] at ht
  have hn : (raw y).length ≤ (2*(3*L)+1+Rate.arg).eval (raw x).length := by
    have hle := hl x
    rw [hsx] at hle
    simp only [y,raw_pair,raw_word,membership,List.length_ofFn,Rate.eval_add,
      Rate.eval_mul,Rate.eval_num,Rate.eval]
    omega
  refine ⟨X,Action.mono (proof.map ?_) ?_⟩
  · intro E i j _ hrec
    rw [eq,Data.describe_pack] at hrec
    exact trial_receipt ok hf hg hb hD rfl hrec
  · simp only [fee,Rate.eval_add,Rate.eval_num,replace_eval]
    exact Nat.add_le_add_left (Nat.add_le_add
      (Nat.add_le_add_left (Nat.add_le_add_right (Nat.add_le_add_left (hk x) _) _) _)
      (ht.trans (J.mono hn))) _

end Driver

namespace Data

open IntegerTape
open Turing.MultiTapeTM.ComputableTidilyInPolyTime (listTail)
open private map_range filter_ids ids ord from GroupOptimization.TU.SignedFactorization

variable {α β : Type} [Wire α] [Wire β]

@[fun_prop] theorem tail_fast : Fast (List.tail (α := α)) := listTail _

def tuples (n : ℕ) : ℕ → List (List ℕ)
  | 0 => [[]]
  | k+1 => (List.range n).flatMap fun a ↦ (tuples n k).map (a :: ·)

@[fun_prop] theorem tuples_fast (k : ℕ) : Fast (fun n ↦ tuples n k) := by
  induction k with
  | zero => exact fast_const _
  | succ k ih =>
    simp only [tuples]
    fun_prop

theorem tuple_mem (n : ℕ) (k : ℕ) (u : Fin k → ℕ) (h : ∀ i, u i < n) :
    List.ofFn u ∈ tuples n k := by
  induction k with
  | zero => simp [tuples]
  | succ k ih =>
    rw [List.ofFn_succ,tuples]
    exact List.mem_flatMap.mpr ⟨u 0,List.mem_range.mpr (h _),
      List.mem_map.mpr ⟨_,ih (fun i ↦ u i.succ) (fun i ↦ h _),rfl⟩⟩

def first [DecidableEq β] (d : β) (xs : List β) (i : ℕ) :=
  !((List.range i).any fun j ↦ decide (xs.getD j d = xs.getD i d))

def distinct [DecidableEq β] (d : β) (xs : List β) :=
  ((List.range xs.length).filter (first d xs)).map (fun i ↦ xs.getD i d)

@[fun_prop] theorem distinct_fast [DecidableEq β] (d : β) : Fast (distinct d) := by
  unfold distinct first; fun_prop

section Distinct
variable {B : Type} [DecidableEq B]

theorem distinct_nodup (d : B) (xs : List B) : (distinct d xs).Nodup := by
  refine List.Nodup.map_on ?_ (List.nodup_range.filter _)
  intro i hi j hj eq
  have none {a b} (h : b ∈ (List.range xs.length).filter (first d xs))
      (lt : a < b) (he : xs.getD a d = xs.getD b d) : False := by
    have h₁ := (List.mem_filter.mp h).2
    have h₂ : ((List.range b).any fun j ↦ decide (xs.getD j d = xs.getD b d)) = true :=
      List.any_eq_true.mpr ⟨a,List.mem_range.mpr lt,decide_eq_true he⟩
    simp only [first,h₂,Bool.not_true,Bool.false_eq_true] at h₁
  exact le_antisymm (le_of_not_gt fun h ↦ none hi h eq.symm)
    (le_of_not_gt fun h ↦ none hj h eq)

@[simp] theorem distinct_mem (d : B) (xs : List B) (x : B) : x ∈ distinct d xs ↔ x ∈ xs := by
  have get (j) (h : j < xs.length) : xs.getD j d = xs[j] := by simp [List.getD_eq_getElem?_getD,h]
  constructor
  · intro h
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
    rw [get _ (List.mem_range.mp (List.mem_filter.mp hi).1)]
    exact List.getElem_mem ..
  · intro h
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp h
    have hex : ∃ j, j < xs.length ∧ xs.getD j d = xs[i] := ⟨i,hi,get i hi⟩
    obtain ⟨hj,he⟩ := Nat.find_spec hex
    refine List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨List.mem_range.mpr hj,?_⟩,he⟩
    simp only [first,Bool.not_eq_true',List.any_eq_false]
    intro k hk
    have lt := List.mem_range.mp hk
    rw [decide_eq_true_eq]
    intro eh
    exact Nat.find_min hex lt ⟨lt.trans hj,eh.trans he⟩
end Distinct

def pick (a : ℕ) (xs : List ℕ) : Word :=
  (List.range a).map fun i ↦ decide (i ∈ xs)

def small (a : ℕ) : List Word := (tuples (a+1) 4).map (pick a)

@[fun_prop] theorem small_fast : Fast small := by unfold small pick; fun_prop

variable {a : ℕ}

theorem pick_bits (a : ℕ) (xs : List ℕ) :
    pick a xs = bits (↑(Finset.univ.filter fun i : Fin a ↦ i.val ∈ xs) : Set (Fin a)) := by
  rw [pick,map_range,bits]
  apply congrArg List.ofFn
  funext i
  apply Bool.eq_iff_iff.mpr
  simp

theorem bits_small (D : Finset (Fin a)) (h : D.card ≤ 4) :
    bits (D : Set (Fin a)) ∈ small a := by
  obtain ⟨u,hu⟩ := padded_side D h
  let v (i) := ((u i).map Fin.val).getD a
  have hv : ∀ i, v i < a+1 := by
    intro i
    unfold v
    cases u i with
    | none => exact Nat.lt_succ_self _
    | some i => exact i.isLt.trans (Nat.lt_succ_self _)
  refine List.mem_map.mpr ⟨_,tuple_mem _ _ v hv,?_⟩
  rw [pick_bits]
  congr 1
  ext j
  simp only [Finset.mem_coe,Finset.mem_filter,Finset.mem_univ,true_and,hu,List.mem_ofFn,
    Set.mem_range]
  apply exists_congr
  intro i
  dsimp [v]
  cases u i with
  | none => simp [j.isLt.ne']
  | some k => simp [Fin.ext_iff]

abbrev Pair := Word × Word
abbrev ScanData := MatData × List ℕ × ℕ × ℕ

noncomputable def pairData (p : Anchors a) : Pair :=
  (bits (p.left : Set (Fin a)),bits (p.right : Set (Fin a)))

def countTrue (xs : Word) := (xs.filter fun x ↦ x).length

def columns (atom : List ℕ) (D : Word) : Word := atom.map (fun i ↦ D.getD i false)

def possible (x : ScanData) (D : Word) : Bool :=
  let h := x.2.2.2
  if h = 0 then decide (countTrue D = 1) else
    decide (countTrue D ≤ 2*h) && decide (2*h ≤ rk x.1 (columns x.2.1 D))

def qualify (x : ScanData) (p : Pair) : Bool :=
  !((List.range x.2.2.1).any fun i ↦ p.1.getD i false && p.2.getD i false) &&
    (possible x p.1 && possible x p.2)

def trials (x : ScanData) : List Pair :=
  let sets := small x.2.2.1
  distinct ([],[]) ((sets.flatMap fun l ↦ sets.map fun h ↦ (l,h)).filter (qualify x))

def unused (n : ℕ) (p : Pair) : List ℕ :=
  (List.range n).filter fun i ↦ !(p.1.getD i false || p.2.getD i false)

def ask (x : ScanData) (p : Pair) : Query :=
  (x.1,x.2.1,p.1,p.2,unused x.2.2.1 p,x.2.2.2)

@[fun_prop] theorem countTrue_fast : Fast countTrue := by unfold countTrue; fun_prop
@[fun_prop] theorem possible_fast {x : α → ScanData} {p : α → Word} (hx : Fast x) (hp : Fast p) :
    Fast (fun i ↦ possible (x i) (p i)) := by unfold possible columns; fun_prop
@[fun_prop] theorem qualify_fast {x : α → ScanData} {p : α → Pair} (hx : Fast x) (hp : Fast p) :
    Fast (fun i ↦ qualify (x i) (p i)) := by unfold qualify; fun_prop
@[fun_prop] theorem trials_fast : Fast trials := by unfold trials; fun_prop
@[fun_prop] theorem ask_fast {x : α → ScanData} {p : α → Pair} (hx : Fast x) (hp : Fast p) :
    Fast (fun i ↦ ask (x i) (p i)) := by unfold ask unused; fun_prop

theorem count_eq (D : Finset (Fin a)) :
    countTrue (bits (D : Set (Fin a))) = D.card := by
  let f (i : ℕ) := (bits (D : Set (Fin a))).getD i false
  have hf : (List.range a).filter f = ids D := by
    apply filter_ids
    intro i
    unfold f
    rw [bit_at]
    apply Bool.eq_iff_iff.mpr
    simp
  have hmap : bits (D : Set (Fin a)) = (List.range a).map f := by
    rw [map_range]
    exact congrArg List.ofFn (funext fun i ↦ (bit_at _ i).symm)
  rw [countTrue,hmap,List.filter_map]
  change ((List.range a).filter f |>.map f).length = _
  rw [List.length_map,hf,ids,List.length_ofFn]

variable {r n : ℕ} {A : Mat ℤ r n} {M : Matroid (Fin n)} {atom : Fin n → Fin a} {h : ℕ}

def setup (A : Mat ℤ r n) (atom : Fin n → Fin a) (h : ℕ) : ScanData :=
  (table A,index atom,a,h)

theorem columns_eq (atom : Fin n → Fin a) (X : Set (Fin a)) :
    columns (index atom) (bits X) = bits (atom ⁻¹' X) := by
  simp only [columns,index,List.map_ofFn,Function.comp_def,bit_at]
  rfl

theorem possible_eq (tu : TotallyUnimodular A) (rep : SignedSums.RepresentsAll A M)
    (atom : Fin n → Fin a) (h : ℕ) (D : Finset (Fin a)) :
    possible (setup A atom h) (bits (D : Set (Fin a))) = true ↔ GoodSide M atom h D := by
  simp only [possible,setup,columns_eq,rk_eq tu rep,count_eq,GoodSide]
  split <;> simp

theorem qualify_eq (tu : TotallyUnimodular A) (rep : SignedSums.RepresentsAll A M)
    (atom : Fin n → Fin a) (h : ℕ) (p : Anchors a) :
    qualify (setup A atom h) (pairData p) = true ↔ Eligible M atom h p := by
  simp only [qualify,pairData,Bool.and_eq_true,possible_eq tu rep]
  apply and_congr _ Iff.rfl
  simp only [setup,Bool.not_eq_true',List.any_eq_false,List.mem_range,Bool.and_eq_true,
    Finset.disjoint_left]
  have aux (D : Finset (Fin a)) (i : Fin a) : (bits (D : Set (Fin a))).getD i.val false = true ↔ i ∈ D := by
    rw [bit_at]; simp
  constructor
  · intro hn i hi hj
    exact hn i.val i.isLt ⟨(aux _ i).mpr hi,(aux _ i).mpr hj⟩
  · intro dis k hk he
    let i : Fin a := ⟨k,hk⟩
    exact dis (a := i) ((aux _ i).mp he.1) ((aux _ i).mp he.2)

theorem bits_injective : Function.Injective (bits (n := n)) := by
  intro X Y h
  ext i
  have e := (bit_at X i).symm.trans ((congrArg (fun l : Word ↦ l.getD i.val false) h).trans
    (bit_at Y i))
  exact decide_eq_decide.mp e

theorem pair_inj : Function.Injective (pairData (a := a)) := by
  rintro ⟨l,r⟩ ⟨l',r'⟩ he
  obtain ⟨hl,hr⟩ := Prod.mk.inj he
  exact congrArg₂ Anchors.mk (Finset.coe_injective (bits_injective hl))
    (Finset.coe_injective (bits_injective hr))

theorem side_card {D : Finset (Fin a)} (hh : h ≤ 2) (g : GoodSide M atom h D) : D.card ≤ 4 := by
  unfold GoodSide at g
  split at g <;> omega

theorem trials_iff (tu : TotallyUnimodular A) (rep : SignedSums.RepresentsAll A M)
    (atom : Fin n → Fin a) (hh : h ≤ 2) (x : Pair) :
    x ∈ trials (setup A atom h) ↔ ∃ p, Eligible M atom h p ∧ pairData p = x := by
  rw [trials,distinct_mem,List.mem_filter]
  constructor
  · rintro ⟨h1,h2⟩
    obtain ⟨l,hl,hr⟩ := List.mem_flatMap.mp h1
    obtain ⟨r,hr',rfl⟩ := List.mem_map.mp hr
    obtain ⟨xs,_,rfl⟩ := List.mem_map.mp hl
    obtain ⟨ys,_,rfl⟩ := List.mem_map.mp hr'
    rw [pick_bits,pick_bits] at h2 ⊢
    exact ⟨⟨_,_⟩,(qualify_eq tu rep atom h _).mp h2,rfl⟩
  · rintro ⟨p,hp,rfl⟩
    exact ⟨List.mem_flatMap.mpr ⟨_,bits_small _ (side_card hh hp.2.1),
      List.mem_map.mpr ⟨_,bits_small _ (side_card hh hp.2.2),rfl⟩⟩,
      (qualify_eq tu rep _ _ _).mpr hp⟩

theorem enumerate {U V : Type} {f : U → V} (P : U → Prop) (g : Function.Injective f)
    (xs : List V) (nd : xs.Nodup) (mem : ∀ v, v ∈ xs ↔ ∃ u, P u ∧ f u = v) :
    ∃ us : List U, xs = us.map f ∧ us.Nodup ∧ ∀ u, u ∈ us ↔ P u := by
  have inv (ys : List V) (sub : ys ⊆ xs) : ∃ us, ys = List.map f us := by
    induction ys with
    | nil => exact ⟨[],rfl⟩
    | cons y ys ih =>
      obtain ⟨u,_,rfl⟩ := (mem y).mp (sub List.mem_cons_self)
      obtain ⟨us,rfl⟩ := ih (fun _ h ↦ sub (.tail _ h))
      exact ⟨u::us,rfl⟩
  obtain ⟨us,he⟩ := inv xs (fun _ h ↦ h)
  subst xs
  refine ⟨us,rfl,List.Nodup.of_map f nd,fun u ↦ ?_⟩
  simpa [g.eq_iff] using mem (f u)

theorem trial_list (tu : TotallyUnimodular A) (rep : SignedSums.RepresentsAll A M)
    (atom : Fin n → Fin a) (hh : h ≤ 2) :
    ∃ ps : List (Anchors a), trials (setup A atom h) = ps.map pairData ∧
      ps.Nodup ∧ ∀ p, p ∈ ps ↔ Eligible M atom h p :=
  enumerate _ pair_inj _ (distinct_nodup _ _) (trials_iff tu rep atom hh)

theorem ask_eq (A : Mat ℤ r n) (atom : Fin n → Fin a) (h : ℕ) (p : Anchors a) :
    ∃ (f : ℕ) (free : Fin f ↪ Fin a), Set.range free = (↑p.left ∪ ↑p.right)ᶜ ∧
      ask (setup A atom h) (pairData p) = packQuery A atom p free h := by
  let S := (p.left ∪ p.right)ᶜ
  let free : Fin S.card ↪ Fin a := (S.orderEmbOfFin rfl).toEmbedding
  refine ⟨S.card,free,?_,?_⟩
  · change Set.range (S.orderEmbOfFin rfl) = _
    rw [Finset.range_orderEmbOfFin]
    simp [S]
  · have he : unused a (pairData p) = ids S := by
      apply filter_ids
      intro i
      apply Bool.eq_iff_iff.mpr
      simp only [pairData,bit_at]; simp [S]
    change (table A,index atom,_,_,unused a (pairData p),h) = _
    rw [he]
    rfl
end Data

namespace Driver

open IntegerTape Bus Embed FastCode
open Data (bits Pair ScanData pairData trials setup)
open SignedSums.Tape (op)
open RationalSolve.Uniform (Rate)
open ApplyMask (replace replace_eval SFM)

variable {n a h : ℕ} {r : Routines} {E : Execution} {M : Matroid (Fin n)}
    {atom : Fin n → Fin a} {ps : List (Anchors a)} {p : Anchors a}
    {lo hi mid : ℕ} {X : Set (Fin n)} {answer : Option (Set (Fin n))}

/-- Scan certificate for an arbitrary suffix of the eligible list. -/
def Batch (r : Routines) (M : Matroid (Fin n)) (atom : Fin n → Fin a) (h : ℕ)
    (ps : List (Anchors a)) (ans : Option (Set (Fin n))) : Record :=
  fun E lo hi ↦ ∃ (m : ℕ) (pair : Fin m → Anchors a) (cut : Fin m → Set (Fin n))
      (time : Fin (m + 1) → ℕ),
    Function.Injective pair ∧ StrictMono time ∧ lo ≤ time 0 ∧ time (Fin.last m) ≤ hi ∧
    (∀ i, pair i ∈ ps) ∧
    (∀ i, Trial r E M atom h (time i.castSucc) (time i.succ) (pair i) (cut i)) ∧
    match ans with
    | none => (∀ p ∈ ps, p ∈ Set.range pair) ∧ ∀ i, connectivity M (cut i) ≠ h
    | some X => ∃ i : Fin m, i.val + 1 = m ∧ cut i = X ∧ connectivity M X = h ∧
        ∀ j < i, connectivity M (cut j) ≠ h

theorem Batch.all (b : Batch r M atom h ps answer E lo hi)
    (eligible : ∀ p, p ∈ ps ↔ Eligible M atom h p) : Search r E M atom h lo hi answer := by
  obtain ⟨m,pair,cut,time,inj,mono,index,fin,_,each,result⟩ := b
  refine ⟨m,pair,cut,time,inj,mono,index,fin,each,?_⟩
  cases answer with
  | none => exact ⟨fun p hp ↦ result.1 p ((eligible p).mpr hp),result.2⟩
  | some => exact result

theorem Batch.nil (he : lo ≤ hi) : Batch r M atom h [] none E lo hi :=
  ⟨0,Fin.elim0,Fin.elim0,fun _ ↦ lo,fun i ↦ Fin.elim0 i,Fin.strictMono_iff_lt_succ.mpr (fun i ↦ Fin.elim0 i),le_rfl,he,fun i ↦ Fin.elim0 i,fun i ↦ Fin.elim0 i,
    fun _ hp ↦ (List.not_mem_nil hp).elim,fun i ↦ Fin.elim0 i⟩

theorem Batch.success (done : Done r M atom h p X E lo hi) (hit : connectivity M X = h) :
    Batch r M atom h (p::ps) (some X) E lo hi := by
  obtain ⟨i,le,lt,tr⟩ := done
  refine ⟨1,fun _ ↦ p,fun _ ↦ X,Fin.cons i (fun _ ↦ hi),fun _ _ _ ↦ Subsingleton.elim ..,
    Fin.strictMono_cons.mpr ⟨fun _ ↦ lt,fun a b h ↦ (not_lt_of_ge (Subsingleton.elim a b).ge h).elim⟩,
    by simpa,?_,fun _ ↦ List.mem_cons_self,?_,0,rfl,rfl,hit,?_⟩
  · rw [← Fin.succ_last,Fin.cons_succ]
  · intro j
    have : j = 0 := Subsingleton.elim _ _
    subst j; simpa using tr
  · intro j hj; exact (Fin.not_lt_zero _ hj).elim

theorem Batch.miss (done : Done r M atom h p X E lo mid) (miss : connectivity M X ≠ h)
    (hn : p ∉ ps) (tail : Batch r M atom h ps answer E mid hi) :
    Batch r M atom h (p::ps) answer E lo hi := by
  obtain ⟨i,le,lt,tr⟩ := done
  obtain ⟨m,pair,cut,time,inj,mono,index,fin,mem,each,result⟩ := tail
  refine ⟨m+1,Fin.cons p pair,Fin.cons X cut,Fin.cons i time,?_,
    Fin.strictMono_cons.mpr ⟨fun j ↦ lt.trans_le (index.trans (mono.monotone (Fin.zero_le j))),mono⟩,
    by simpa,?_,?_,?_,?_⟩
  · intro a b he
    cases a using Fin.cases <;> cases b using Fin.cases
    · rfl
    · simp only [Fin.cons_zero,Fin.cons_succ] at he
      exact (hn (he.symm ▸ mem _)).elim
    · simp only [Fin.cons_zero,Fin.cons_succ] at he
      exact (hn (he ▸ mem _)).elim
    · rw [Fin.cons_succ,Fin.cons_succ] at he
      exact congrArg _ (inj he)
  · simpa only [← Fin.succ_last,Fin.cons_succ] using fin
  · intro j
    cases j using Fin.cases with
    | zero => simp
    | succ j => simpa using (List.mem_cons_of_mem p (mem j))
  · intro j
    cases j using Fin.cases with
    | zero => simpa using trial_more tr index
    | succ j => simpa only [Fin.castSucc_succ,Fin.cons_succ] using each j
  cases answer with
  | none =>
    obtain ⟨covers,all⟩ := result
    constructor
    · intro p' hp
      rcases List.mem_cons.mp hp with rfl|hp
      · exact ⟨0,Fin.cons_zero ..⟩
      obtain ⟨j,rfl⟩ := covers p' hp
      exact ⟨j.succ,Fin.cons_succ ..⟩
    · intro j
      cases j using Fin.cases with
      | zero => simpa using miss
      | succ j => simpa using all j
  | some Y =>
    obtain ⟨j,hj,hy,hit,first⟩ := result
    refine ⟨j.succ,by simpa using congrArg Nat.succ hj,by simpa using hy,hit,?_⟩
    intro k hk
    cases k using Fin.cases with
    | zero => simpa using miss
    | succ k => simpa using first k (Fin.succ_lt_succ_iff.mp hk)

def stepBody (p : Program) : Program := .seq (op (.setFlag false)) (.seq p (op .pop))
def drive (p : Program) : Program := .seq (op .pop) (.loop (stepBody p))

theorem drive_free {p : Program} (hp : OracleFree p) : OracleFree (drive p) :=
  ⟨trivial,trivial,hp,trivial⟩

def Loop (w : ℕ) (p : Program) (b : Bool) (x y : Word) (n : ℕ) (P : Record) : Prop :=
  ∀ s, Clean w s → ∃ z, Clean w z ∧ Receipt (.loop (stepBody p)) (buf s x b) (buf z y) n P

section Loop
variable {w b c : ℕ} {p : Program} {x y z : Word} {f : Bool} {P Q : Record}

theorem Loop.mono (h : Loop w p f x y b P) (hle : b ≤ c) : Loop w p f x y c P := by
  intro s hs
  obtain ⟨t,ht,r⟩ := h s hs
  exact ⟨t,ht,r.mono hle⟩

theorem Loop.map (h : Loop w p f x y b P)
    (g : ∀ E i j, i < j → P E i j → Q E i j) : Loop w p f x y b Q := by
  intro s hs
  obtain ⟨t,ht,r⟩ := h s hs
  exact ⟨t,ht,r.map g⟩

theorem Loop.run (h : Loop w p f x y b P) : Action w (drive p) (f::x) y (2+b) P := by
  intro s hs
  obtain ⟨t,ht,r⟩ := h s hs
  exact ⟨t,ht,Receipt.pre (pop s false f x) r⟩

theorem Loop.stop (w : ℕ) (p : Program) (x : Word) : Loop w p false x x 1 idle :=
  fun s hs ↦ ⟨s,hs,plain (Paid.stop _ rfl)⟩

theorem Loop.succ (h : Action w p x (f::y) b P) (g : Loop w p f y z c Q) :
    Loop w p true x z (5+b+c) (Then P Q) := by
  intro s hs
  obtain ⟨u,hu,hr⟩ := h s hs
  obtain ⟨t,ht,hq⟩ := g u hu
  have hh := Receipt.pre (flag_run (buf s x true) false) (hr.post (pop u false f y))
  exact ⟨t,ht,(Receipt.iter rfl hh hq).mono (by omega)⟩
end Loop

abbrev Agenda (α : Type) := List Pair × α

variable {α : Type} [Wire α]

def nextQuery (s : α → ScanData) (y : Agenda α) : Data.Query :=
  Data.ask (s y.2) (y.1.getD 0 ([],[]))

def beginScan (cont : (Bool × Word) × α → Word) (y : Agenda α) :=
  if y.1.length = 0 then false :: cont ((false,[]),y.2) else true :: raw y

def nextScan (cont : (Bool × Word) × α → Word) (v : (Bool × Word) × Agenda α) :=
  if v.1.1 then false :: cont (v.1,v.2.2) else beginScan cont (v.2.1.tail,v.2.2)

def entry (s : α → ScanData) (x : α) : Agenda α := (trials (s x),x)

@[fun_prop] theorem nextQuery_fast {s : α → ScanData} (hs : Fast s) :
    Fast (nextQuery s) := by unfold nextQuery; fun_prop

@[fun_prop] theorem beginScan_fast {cont : (Bool × Word) × α → Word} (hc : Fast cont) :
    Fast (beginScan cont) := by unfold beginScan; fun_prop

@[fun_prop] theorem nextScan_fast {cont : (Bool × Word) × α → Word} (hc : Fast cont) :
    Fast (nextScan cont) := by unfold nextScan; fun_prop

@[fun_prop] theorem entry_fast {s : α → ScanData} (hs : Fast s) : Fast (entry s) := by
  unfold entry; fun_prop

noncomputable def result (cont : (Bool × Word) × α → Word) (x : α) :
    Option (Set (Fin n)) → Word
  | none => cont ((false,[]),x)
  | some X => cont ((true,bits X),x)

noncomputable def Agenda.state (x : α) (ps : List (Anchors a)) : Agenda α := (ps.map pairData,x)

def Agenda.tick (xs : List (Anchors a)) := decide (xs.length ≠ 0)
noncomputable def Agenda.word (cont : (Bool × Word) × α → Word) (x : α) (xs : List (Anchors a)) :=
  if xs.length = 0 then cont ((false,[]),x) else raw (Agenda.state x xs)

theorem Agenda.start (cont : (Bool × Word) × α → Word) (x : α) (xs : List (Anchors a)) :
    beginScan cont (Agenda.state x xs) = tick xs :: word cont x xs := by
  cases xs <;> simp [state,beginScan,word,tick]

theorem Agenda.tail (x : α) (p : Anchors a) (ps : List (Anchors a)) :
    (raw (state x ps)).length ≤ (raw (state x (p::ps))).length := by
  simp only [state,List.map_cons,raw_pair,raw_cons]; omega

variable {k : ℕ} {A : Mat ℤ k n} {s : α → ScanData} {cont : (Bool × Word) × α → Word}

theorem scan_loop {prog : Program} {R : Rate}
    (hc : TryOne r (nextQuery s) (nextScan cont) prog R) (x : α)
    (tu : TotallyUnimodular A) (rep : SignedSums.RepresentsAll A M)
    (small : SmallFibres atom) (hh : h ≤ 2) (hs : s x = setup A atom h)
    (b : ℕ) (nd : ps.Nodup) (all : ∀ p ∈ ps, Eligible M atom h p)
    (bound : (raw (Agenda.state x ps)).length ≤ b) :
    ∃ ans : Option (Set (Fin n)), Loop r.width prog (Agenda.tick ps) (Agenda.word cont x ps)
      (result cont x ans) (ps.length*(5+R.eval b)+1) (Batch r M atom h ps ans) := by
  induction ps with
  | nil =>
    refine ⟨none,?_⟩
    simp only [Agenda.tick,Agenda.word,result,List.length_nil,ne_eq,not_true_eq_false,
      decide_false,↓reduceIte,Nat.zero_mul,Nat.zero_add]
    exact (Loop.stop _ _ _).map (fun _ _ _ h _ ↦ Batch.nil h.le)
  | cons p ps ih =>
    obtain ⟨f,free,hf,he⟩ := Data.ask_eq A atom h p
    let u := Agenda.state x (p::ps)
    have hu : nextQuery s u = Data.packQuery A atom p free h := by
      change Data.ask (s x) (pairData p) = _
      rw [hs,he]
    obtain ⟨X,step⟩ := hc.2 u k n a f h A M atom p free tu rep small hh
      (all p List.mem_cons_self) hf hu
    have ha := step.mono (R.mono bound)
    have eq₀ : Agenda.tick (p::ps) = true := by simp [Agenda.tick]
    have eq₁ : Agenda.word cont x (p::ps) = raw u := by simp [Agenda.word,u]
    rw [eq₀,eq₁,List.length_cons,Nat.succ_mul]
    by_cases hit : connectivity M X = h
    · rw [decide_eq_true hit] at ha
      change Action _ _ _ (false :: cont ((true,bits X),x)) _ _ at ha
      have g := Loop.succ ha (Loop.stop _ _ _)
      refine ⟨some X,Loop.mono (g.map ?_) (by omega)⟩
      rintro E i j lt ⟨m,_,hm,done,_⟩
      exact Batch.success (Done.more done le_rfl hm) hit
    · rw [decide_eq_false hit] at ha
      change Action _ _ _ (beginScan cont (Agenda.state x ps)) _ _ at ha
      rw [Agenda.start] at ha
      obtain ⟨hn,nd⟩ := List.nodup_cons.mp nd
      obtain ⟨ans,tail⟩ := ih nd (fun q hq ↦ all q (.tail _ hq)) ((Agenda.tail x p ps).trans bound)
      have g := Loop.succ ha tail
      refine ⟨ans,Loop.mono (g.map ?_) (by omega)⟩
      rintro E i j lt ⟨m,_,_,done,rest⟩
      exact Batch.miss done hit hn rest

def Scans (r : Routines) (s : α → ScanData) (cont : (Bool × Word) × α → Word)
    (p : Program) (R : Rate) : Prop :=
  OracleFree p ∧ ∀ x k n a h (A : Mat ℤ k n) (M : Matroid (Fin n)) (atom : Fin n → Fin a),
    TotallyUnimodular A → SignedSums.RepresentsAll A M → SmallFibres atom → h ≤ 2 →
    s x = setup A atom h → ∃ ans, Action r.width p (raw x) (result cont x ans)
      (R.eval (raw x).length) (fun E lo hi ↦ Search r E M atom h lo hi ans)

theorem scans {d : ℕ} (hw : 5 ≤ r.width) (op : SFM r.sfm r.coeff d)
    (fit : space r.sfm ≤ r.width) (hs : Fast s) (hc : Fast cont) :
    ∃ p R, Scans r s cont p R := by
  obtain ⟨p,R,hp⟩ := tryOne hw op fit (nextQuery_fast hs) (nextScan_fast hc)
  obtain ⟨q,V,hq,hprep⟩ := pureCode r.width (f := fun x ↦ beginScan cont (entry s x)) (by fun_prop)
  obtain ⟨b,hb⟩ := num_bound (f := fun x ↦ (raw (entry s x)).length) (by fun_prop)
  obtain ⟨c,hl⟩ := num_bound (f := fun x ↦ (trials (s x)).length) (by fun_prop)
  refine ⟨q.seq (drive p),1+V+(2+(c*(5+replace R b)+1)),⟨hq,drive_free hp.1⟩,?_⟩
  intro x k n a h A N atom tu rep small hh hx
  obtain ⟨ps,he,nd,eligible⟩ := Data.trial_list tu rep atom hh
  have hx' : entry s x = Agenda.state x ps := by rw [entry,hx,he]; rfl
  have bd := hb x
  rw [hx'] at bd
  obtain ⟨ans,g⟩ := scan_loop hp x tu rep small hh hx _ nd (fun p ↦ (eligible p).mp) bd
  have prep := hprep x
  rw [hx',Agenda.start] at prep
  have le := hl x
  rw [hx,he,List.length_map] at le
  refine ⟨ans,Action.mono ((prep.pre g.run).map (fun _ _ _ _ r ↦ r.all eligible)) ?_⟩
  simp only [Rate.eval_add,Rate.eval_mul,Rate.eval_num,replace_eval]
  gcongr <;> exact le_rfl

end Driver

namespace Ten

open IntegerTape Data BinaryMatroids TableauTests
open private same_class no_loop_of_connected from GroupOptimization.TU.RankWitness
open private map_range filter_ids ids ord from GroupOptimization.TU.SignedFactorization
open Turing.MultiTapeTM.ComputableTidilyInPolyTime (listHeadDWithInput)
variable {α : Type} [Wire α] {r n : ℕ} {A : Mat ℤ r n} {M : Matroid (Fin n)}

/-- Equality of nonloop classes as a two-column rank test. -/
def linked (Q : MatData) (i j : ℕ) :=
  decide (i=j) || !decide (rk Q (pick Q.2.1 [i,j]) = 2)

def keep (Q : MatData) (i : ℕ) := !((List.range i).any (linked Q i))
def kept (Q : MatData) := (List.range Q.2.1).filter (keep Q)
def retained (Q : MatData) := (List.range Q.2.1).map (keep Q)

@[fun_prop] theorem linked_fast {g : α → MatData} {i j : α → ℕ}
    (hg : Fast g) (hi : Fast i) (hj : Fast j) :
    Fast (fun x ↦ linked (g x) (i x) (j x)) := by unfold linked pick; fun_prop
@[fun_prop] theorem keep_fast {g : α → MatData} {i : α → ℕ}
    (hg : Fast g) (hi : Fast i) : Fast (fun x ↦ keep (g x) (i x)) := by unfold keep; fun_prop
@[fun_prop] theorem kept_fast : Fast kept := by unfold kept; fun_prop
@[fun_prop] theorem retained_fast : Fast retained := by unfold retained; fun_prop

structure Setting (A : Mat ℤ r n) (M : Matroid (Fin n)) : Prop where
  tu : TotallyUnimodular A
  rep : SignedSums.RepresentsAll A M
  red : Reduced M
  many : 2 ≤ M.E.ncard
  regular : Regular M

theorem Setting.nonloop (h : Setting A M) (i : Fin n) : M.IsNonloop i :=
  M.isNonloop_of_not_isLoop (h.rep.1.symm ▸ mem_univ _)
    (no_loop_of_connected h.red.1 h.many _)

theorem Setting.link (h : Setting A M) (i j : Fin n) :
    linked (table A) i j = true ↔ M.closure {i} = M.closure {j} := by
  have eq : pick n [i.val,j.val] = bits {i,j} := by
    rw [pick_bits]
    congr 1
    ext k
    simp [Fin.ext_iff]
  rw [linked,show (table A).2.1 = n from rfl,eq,rk_eq h.tu h.rep,
    (h.nonloop i).closure_eq_closure_iff_eq_or_dep (h.nonloop j)]
  by_cases ne : i=j
  · simp [ne]
  · simp [ne,Fin.val_injective.ne ne,indep_iff_rank,ncard_pair ne]

def chosen (A : Mat ℤ r n) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ keep (table A) i

@[simp] theorem chosen_eq (A : Mat ℤ r n) (i : Fin n) :
    keep (table A) i = true ↔ i ∈ chosen A := by simp [chosen]

theorem kept_eq (A : Mat ℤ r n) : kept (table A) = ids (chosen A) := by
  change (List.range n).filter _ = _
  apply filter_ids
  intro i
  apply Bool.eq_iff_iff.mpr
  simp

theorem retained_eq (A : Mat ℤ r n) :
    retained (table A) = bits (chosen A : Set (Fin n)) := by
  change (List.range n).map _ = _
  rw [map_range,bits]
  apply congrArg List.ofFn
  funext i
  apply Bool.eq_iff_iff.mpr
  simp

theorem Setting.least (h : Setting A M) (i : Fin n) :
    i ∈ chosen A ↔ ∀ j, M.closure {i} = M.closure {j} → i ≤ j := by
  rw [← chosen_eq,keep,Bool.not_eq_true',List.any_eq_false]
  constructor
  · intro he j eq
    exact le_of_not_gt (fun lt ↦ he j.val (List.mem_range.mpr lt) ((h.link i j).mpr eq))
  · intro he j hj hl
    let k : Fin n := ⟨j,(List.mem_range.mp hj).trans i.isLt⟩
    exact (not_lt.mpr (he k ((h.link i k).mp hl))) (List.mem_range.mp hj)

theorem Setting.reps (h : Setting A M) :
    Representatives M (chosen A : Set (Fin n)) := by
  refine ⟨h.rep.1.symm ▸ subset_univ _,fun i _ ↦ (h.nonloop i).not_isLoop,?_⟩
  intro i _ _
  let S := Finset.univ.filter fun j ↦ M.closure {i} = M.closure {j}
  have hn : S.Nonempty := ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩⟩
  let j := S.min' hn
  have he : M.closure {i} = M.closure {j} := (Finset.mem_filter.mp (S.min'_mem hn)).2
  have small (k) (hk : M.closure {i} = M.closure {k}) : j ≤ k :=
    S.min'_le k (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk⟩)
  refine ⟨j,⟨(h.least _).mpr (fun k e ↦ small k (he.trans e)),
    (same_class (h.nonloop i)).mpr he⟩,?_⟩
  rintro k ⟨hk,eq⟩
  have h' := (same_class (h.nonloop i)).mp eq
  exact le_antisymm ((h.least _).mp hk j (h'.symm.trans he)) (small k h')

def info (Q : MatData) :=
  [(kept Q).length+1,rk Q (retained Q)+1] ++ flags (retained Q)

@[fun_prop] theorem info_fast : Fast info := by unfold info; fun_prop

theorem info_eq (h : Setting A M) :
    (info (table A)).map Bus.val =
    [((chosen A : Set (Fin n)).ncard : ℚ), (rank M (chosen A) : ℚ)] ++
      mask (chosen A : Set (Fin n)) := by
  rw [info,kept_eq,retained_eq,rk_eq h.tu h.rep,ids,List.length_ofFn]
  simp only [List.map_append,List.map_cons,List.map_nil,Bus.val_succ,flags_bits,ncard_coe_finset]

abbrev Perm := Equiv.Perm (Fin 10)

def order (s : Finset (Fin n)) (hs : s.card = 10) (π : Perm) : Fin 10 ↪ Fin n :=
  π.toEmbedding.trans (s.orderEmbOfFin hs).toEmbedding

theorem enumerate (s : Finset (Fin n)) (hs : s.card = 10) (π : Perm) :
    Set.range (order s hs π) = (s : Set (Fin n)) := by
  change Set.range ((s.orderEmbOfFin hs) ∘ π) = _
  rw [Set.range_comp,π.surjective.range_eq,Set.image_univ,Finset.range_orderEmbOfFin]

theorem enumerate_all (s : Finset (Fin n)) (hs : s.card = 10) (p : Fin 10 → Fin n)
    (inj : Function.Injective p) (he : Set.range p = (s : Set (Fin n))) :
    ∃ π, ⇑(order s hs π) = p := by
  let g (i) : s := ⟨p i,show p i ∈ (s : Set (Fin n)) from he ▸ mem_range_self i⟩
  have bij : Function.Bijective g := by
    refine ⟨fun i j e ↦ inj (congrArg Subtype.val e),fun j ↦ ?_⟩
    have hj : j.val ∈ Set.range p := he.symm ▸ j.property
    obtain ⟨i,h⟩ := hj
    exact ⟨i,Subtype.ext h⟩
  let u := s.orderIsoOfFin hs
  refine ⟨(Equiv.ofBijective g bij).trans u.toEquiv.symm,?_⟩
  funext i
  exact congrArg Subtype.val (u.apply_symm_apply (g i))

theorem ids_at {m : ℕ} (s : Finset (Fin n)) (hs : s.card = m) (i : Fin m) :
    (ids s).getD i.val 0 = (s.orderEmbOfFin hs i).val := by
  subst m
  exact get_ofFn (fun i ↦ ((ord s i).val).val) _ _

def permute (Q : MatData) (π : Perm) :=
  List.ofFn fun i ↦ (kept Q).getD (π i).val 0

theorem permute_eq (A : Mat ℤ r n) (h : (chosen A).card = 10) (π : Perm) :
    permute (table A) π = index (order (chosen A) h π) := by
  rw [permute,kept_eq,index]
  exact congrArg List.ofFn (funext fun i ↦ ids_at (chosen A) h (π i))

theorem fixed_list {B C : Type} [Wire C] (xs : List B) {f : α → B → C}
    (hf : ∀ j, Fast (fun x ↦ f x j)) : Fast (fun x ↦ xs.map (f x)) := by
  induction xs with
  | nil => exact fast_const []
  | cons i xs ih =>
    simp only [List.map_cons]
    exact fast_cons (hf i) ih

theorem fixed_array {B : Type} [Wire B] {m : ℕ} {f : α → Fin m → B}
    (hf : ∀ j, Fast (fun x ↦ f x j)) : Fast (fun x ↦ List.ofFn (f x)) := by
  simpa [List.map_ofFn,Function.comp_def] using fixed_list (List.ofFn (id : Fin m → Fin m)) hf

theorem fixed_sum {B : Type} (xs : Finset B) {f : α → B → ℕ}
    (hf : ∀ j, Fast (fun x ↦ f x j)) : Fast (fun x ↦ ∑ j ∈ xs, f x j) := by
  induction xs using Finset.induction_on with
  | empty => simp; exact fast_const _
  | @insert i xs hi ih =>
    simp only [Finset.sum_insert hi]
    have := hf i
    fun_prop

@[fun_prop] theorem permute_fast (π : Perm) : Fast (fun Q ↦ permute Q π) := by
  unfold permute
  apply fixed_array
  intro i
  fun_prop

noncomputable def subsetWord (Q : MatData) (p : List ℕ) (D : Finset (Fin 10)) : Word :=
  pick Q.2.1 (D.toList.map fun j ↦ p.getD j.val 0)

theorem subset_eq (A : Mat ℤ r n) (p : Fin 10 → Fin n) (D : Finset (Fin 10)) :
    subsetWord (table A) (index p) D = bits (p '' (D : Set (Fin 10))) := by
  change pick n _ = _
  rw [pick_bits]
  congr 1
  ext i
  simp only [Finset.mem_coe,Finset.mem_filter,Finset.mem_univ,true_and,
    List.mem_map,Finset.mem_toList,index,get_ofFn,Fin.val_inj,mem_image]

def place (D : Finset (Fin 10)) : ℕ := (2:ℕ) ^ (∑ i ∈ D, (2:ℕ)^i.val)

noncomputable def code (Q : MatData) (p : List ℕ) : ℕ :=
  ∑ D : Finset (Fin 10),
    if D.card = 5 ∧ rk Q (subsetWord Q p D) = 5 then place D else 0

noncomputable def modelCode (R : Matroid (Fin 10)) : ℕ :=
  ∑ D : Finset (Fin 10), if D ∈ bases R id then place D else 0

theorem model_cast (R : Matroid (Fin 10)) : (modelCode R : ℚ) = basisWord (bases R id) := by
  simp only [modelCode,place,basisWord,Nat.cast_sum,Nat.cast_ite,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_zero]

theorem code_cast (h : Setting A M) (h5 : rank M (chosen A) = 5)
    (p : Fin 10 → Fin n) (inj : Function.Injective p) :
    (code (table A) (index p) : ℚ) = basisWord (bases M p) := by
  have hf : rank M M.E = 5 :=
    (same_rank h.red.1 h.many h.reps h.regular).2.symm.trans h5
  unfold code basisWord
  rw [Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro D _
  have he : D.card = 5 ∧ rk (table A) (subsetWord (table A) (index p) D) = 5 ↔
      D ∈ bases M p := by
    rw [subset_eq,rk_eq h.tu h.rep]
    change _ ↔ D.card = 5 ∧ _
    rw [base_iff,indep_iff_rank,ncard_image_of_injective _ inj,ncard_coe_finset,hf]
    omega
  simp [he,place]

@[fun_prop] theorem code_fast {Q : α → MatData} {p : α → List ℕ} (hq : Fast Q) (hp : Fast p) :
    Fast (fun x ↦ code (Q x) (p x)) := by
  unfold code
  apply fixed_sum
  intro D
  have hd : Fast (fun x ↦ subsetWord (Q x) (p x) D) := by
    have sel : Fast (fun x ↦ D.toList.map fun j ↦ (p x).getD j.val 0) := by
      apply fixed_list
      intro j
      fun_prop
    have funP : Fast (fun v : ℕ × List ℕ ↦ pick v.1 v.2) := by unfold pick; fun_prop
    exact fast_comp (g := fun x ↦ ((Q x).2.1,D.toList.map fun j ↦ (p x).getD j.val 0)) funP
      (fast_pair (by fun_prop) sel)
  by_cases h : D.card = 5 <;> simp only [h, false_and, true_and,↓reduceIte] <;> fun_prop

def classify (Q : MatData) (p : List ℕ) :=
  (List.range Q.2.1).map fun i ↦
    ((List.range 10).filter (fun j ↦ linked Q i (p.getD j 0)) ++ [0]).getD 0 0

@[fun_prop] theorem classify_fast {Q : α → MatData} {p : α → List ℕ}
    (hq : Fast Q) (hp : Fast p) : Fast (fun x ↦ classify (Q x) (p x)) := by
  unfold classify; fun_prop

theorem first_match {xs : List ℕ} {k : ℕ} (h : ∀ j, j ∈ xs ↔ j=k) :
    (xs ++ [0]).getD 0 0 = k := by
  cases xs with
  | nil => exact (List.not_mem_nil ((h k).mpr rfl)).elim
  | cons x xs => exact (h x).mp List.mem_cons_self

theorem Setting.class_eq (h : Setting A M) {cls : Fin n → Fin 10} (par : ParallelR10 M cls)
    (p : Fin 10 ↪ Fin n) (he : Set.range p = (chosen A : Set (Fin n)))
    (back : ∀ i, cls (p i) = i) : classify (table A) (index p) = index cls := by
  change (List.range n).map _ = _
  rw [map_range,index]
  apply congrArg List.ofFn
  funext i
  have hi : M.closure {i} = M.closure {p (cls i)} := by
    rw [(h.nonloop i).closure_eq_closure_iff_eq_or_dep (h.nonloop _)]
    by_cases e : i = p (cls i)
    · exact .inl e
    right
    intro indep
    have hcol : tenMatrix.col (cls i) = tenMatrix.col (cls (p (cls i))) := by rw [back]
    exact e (((par.2 _ indep.subset_ground).mp indep).injOn (mem_insert ..) (by simp) hcol)
  have good (j) : p j ∈ (chosen A : Set (Fin n)) := he ▸ mem_range_self _
  apply first_match
  intro j
  rw [List.mem_filter,List.mem_range]
  constructor
  · rintro ⟨lt,test⟩
    let t : Fin 10 := ⟨j,lt⟩
    change linked (table A) i ((index p).getD t.val 0) = true at test
    rw [index,get_ofFn] at test
    have e := (h.link i (p t)).mp test
    have uniq := representative (h.nonloop i).mem_ground h.red.1 h.many h.reps
    exact congrArg Fin.val (p.injective (uniq.unique ⟨good _,e⟩ ⟨good _,hi⟩))
  · rintro rfl
    rw [get_ofFn]
    exact ⟨(cls i).isLt,(h.link ..).mpr hi⟩

noncomputable def candidates : List Perm := Finset.univ.toList

noncomputable def choose (R : Matroid (Fin 10)) (Q : MatData) : List Perm → Bool × List ℕ
  | [] => (false,[])
  | π :: ls =>
    let p := permute Q π
    if code Q p = modelCode R then (true,classify Q p) else choose R Q ls

def shape (Q : MatData) :=
  decide ((kept Q).length = 10) && decide (rk Q (retained Q) = 5)

noncomputable def decideTen (R : Matroid (Fin 10)) (Q : MatData) : Bool × List ℕ :=
  if shape Q then choose R Q candidates else (false,[])

@[fun_prop] theorem shape_fast : Fast shape := by unfold shape; fun_prop

open private fast_ite fast_eq from GroupOptimization.TU.SignedFactorization
theorem choose_fast (R : Matroid (Fin 10)) (ls : List Perm) :
    Fast (fun Q ↦ choose R Q ls) := by
  induction ls with
  | nil => exact fast_const _
  | cons π ls ih =>
    simp only [choose]
    have hm : Fast (fun _ : MatData ↦ modelCode R) := fast_const _
    have hi : Fast (fun Q ↦ code Q (permute Q π)) := code_fast (by fun_prop) (permute_fast π)
    exact fast_ite (fast_eq hi hm) (fast_pair (fast_const true)
      (classify_fast fast_id (permute_fast π))) ih

@[fun_prop] theorem decideTen_fast (R : Matroid (Fin 10)) : Fast (decideTen R) := by
  have hc := choose_fast R candidates
  unfold decideTen; fun_prop

def output {n : ℕ} : Option (Fin n → Fin 10) → Bool × List ℕ
  | none => (false,[])
  | some cls => (true,index cls)

theorem shape_iff (h : Setting A M) :
    shape (table A) = true ↔ (chosen A : Set (Fin n)).ncard = 10 ∧ rank M (chosen A) = 5 := by
  rw [shape,kept_eq,ids,List.length_ofFn,retained_eq,rk_eq h.tu h.rep,ncard_coe_finset]
  simp

theorem code_iff (h : Setting A M) (h5 : rank M (chosen A) = 5)
    (p : Fin 10 → Fin n) (inj : Function.Injective p) (R : Matroid (Fin 10)) :
    code (table A) (index p) = modelCode R ↔ bases M p = bases R id := by
  rw [← Nat.cast_inj (R := ℚ),code_cast h h5 p inj,model_cast,basisWord_injective.eq_iff]

def Recognized (M : Matroid (Fin n)) (S : Set (Fin n)) (R : Matroid (Fin 10))
    (ls : List Perm) (s : Finset (Fin n)) (hs : s.card = 10)
    (answer : Option (Fin n → Fin 10)) :=
  match answer with
  | none => ∀ π ∈ ls, bases M (order s hs π) ≠ bases R id
  | some cls => ParallelR10 M cls ∧
      ∃ p : Fin 10 → Fin n, (Function.Injective p ∧ Set.range p = S) ∧
        bases M p = bases R id ∧ ∀ i, cls (p i) = i

theorem choose_spec (h : Setting A M) (h10 : (chosen A).card = 10)
    (h5 : rank M (chosen A) = 5) {R : Matroid (Fin 10)} (hr : IsR10 R)
    (ls : List Perm) :
    ∃ answer, choose R (table A) ls = output answer ∧
      Recognized M (chosen A) R ls (chosen A) h10 answer := by
  induction ls with
  | nil => exact ⟨none,rfl,fun π h ↦ (List.not_mem_nil h).elim⟩
  | cons π ls ih =>
    let p := order (chosen A) h10 π
    have he := enumerate _ h10 π
    simp only [choose,permute_eq A h10]
    by_cases test : code (table A) (index p) = modelCode R
    · rw [if_pos test]
      have hb := (code_iff h h5 p p.injective R).mp test
      obtain ⟨cls,par,back⟩ := of_bijection h.rep.1 h.red h.many h.reps h.regular hr p he h5 hb
      exact ⟨some cls,congrArg (true,·) (h.class_eq par p he back),
        par,p,⟨p.injective,he⟩,hb,back⟩
    · rw [if_neg test]
      obtain ⟨answer,ha,hb⟩ := ih
      refine ⟨answer,ha,?_⟩
      cases answer with
      | some => exact hb
      | none =>
        intro t ht
        rcases List.mem_cons.mp ht with rfl|ht
        · exact fun h' ↦ test ((code_iff h h5 p p.injective R).mpr h')
        exact hb t ht

end Ten

namespace Driver
open IntegerTape Bus FastCode
open RationalSolve.Uniform (Rate)
open SignedSums.Tape (op)
variable {α : Type} [Wire α]

def switch (p q : Program) : Program := .seq (op .pop)
  (.branch (.seq (op (.setFlag false)) p) (.seq (op (.setFlag false)) q))

theorem switch_free {p q} (hp : OracleFree p) (hq : OracleFree q) :
    OracleFree (switch p q) := ⟨trivial,⟨trivial,hp⟩,trivial,hq⟩

theorem switched {p q : Program} {b : Bool} {x y : Word} {w n : ℕ} {P : Record}
    (h : Action w (if b then p else q) x y n P) :
    Action w (switch p q) (b::x) y (5+n) P := by
  intro s hs
  obtain ⟨t,ht,r⟩ := h s hs
  have g := Receipt.pre (flag_run (buf s x b) false) r
  refine ⟨t,ht,(Receipt.pre (pop s false b x) (Receipt.branch (p := .seq (op (.setFlag false)) p)
    (q := .seq (op (.setFlag false)) q) (n := 1+1+n) ?_)).mono (by omega)⟩
  cases b <;> exact g

theorem stamp (w i : ℕ) (hi : i=w+3 ∨ i=w+4)
    {f : α → List ℕ} (hf : Fast f) {g : α → Word} (hg : Fast g) :
    ∃ p R, OracleFree p ∧ ∀ x, Action w p (raw x) (g x) (Rate.eval R (raw x).length)
      (Marked i ((f x).map val)) := by
  obtain ⟨p,R,hp,r⟩ := pureCode w (f := fun x ↦ ribbon (f x) ++ g x) (by fun_prop)
  obtain ⟨B,hb⟩ := num_bound (f := fun x ↦ 2+30*((ribbon (f x)).length+1)*((ribbon (f x)).length+1))
    (by fun_prop)
  refine ⟨p.seq (marker w i),1+R+B,⟨hp,marker_free ..⟩,fun x ↦ ?_⟩
  apply ((r x).pre (marker_action w i hi (f x) (g x))).mono
  simp only [Rate.eval_add,Rate.eval_num,sq,← mul_assoc]
  exact Nat.add_le_add_left (hb x) _

end Driver

namespace Ten
open IntegerTape Data BinaryMatroids TableauTests Driver Bus FastCode
open RationalSolve.Uniform (Rate)
variable {α : Type} [Wire α] {r n : ℕ} {A : Mat ℤ r n} {M : Matroid (Fin n)}

noncomputable def checks (w : ℕ) (R : Matroid (Fin 10)) (Q : MatData)
    (ls : List Perm) : Record :=
  fun E a b ↦ ∀ π ∈ ls, Compare E w a b ((numbers (permute Q π)).map val)
    (code Q (permute Q π)) (modelCode R) (code Q (permute Q π) = modelCode R)

theorem checkAll (w : ℕ) (R : Matroid (Fin 10)) {f : α → MatData} (hf : Fast f)
    (ls : List Perm) :
    ∃ p B, OracleFree p ∧ ∀ x, Action w p (raw x) (raw x) (Rate.eval B (raw x).length)
      (checks w R (f x) ls) := by
  induction ls with
  | nil => exact ⟨.skip,1,trivial,fun x ↦ (Driver.skip _ _).map
      (fun _ _ _ _ _ _ h ↦ (List.not_mem_nil h).elim)⟩
  | cons π ls ih =>
    obtain ⟨q,C,hq,g⟩ := ih
    let U := fun x ↦ permute (f x) π
    let V := fun x ↦ code (f x) (U x)
    let test := fun x ↦ testWord (numbers (U x)) (V x+1) (modelCode R+1)
    have hu : Fast U := fast_comp (g := f) (permute_fast π) hf
    have hv : Fast V := code_fast hf hu
    have he : Fast test := testWord_fast (by fun_prop) (by fun_prop) (fast_const _)
    obtain ⟨p,B,hp,h⟩ := pureCode w (f := fun x ↦ test x ++ raw x) (by fun_prop)
    obtain ⟨F,hF⟩ := num_bound (f := fun x ↦ 50*((test x).length+1)*((test x).length+1))
      (by fun_prop)
    refine ⟨(p.seq (compare w)).seq q,1+(1+B+F)+C,⟨⟨hp,compare_free _⟩,hq⟩,fun x ↦ ?_⟩
    have c := compare_action w (numbers (U x)) (V x+1) (modelCode R+1) (raw x)
      (V x = modelCode R) (by simp only [val_succ,Nat.cast_inj])
    rw [val_succ,val_succ] at c
    refine Action.mono ((((h x).pre c).seq (g x)).map ?_) ?_
    · rintro E a b _ ⟨j,ha,hb,first,tail⟩ σ hσ
      rcases List.mem_cons.mp hσ with rfl|mem
      · exact compare_more first le_rfl hb
      exact compare_more (tail _ mem) ha le_rfl
    · simp only [Rate.eval_add,Rate.eval_num,sq,← mul_assoc]
      exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.add_le_add_left (hF x) _) _) _

theorem accept {u : Routines} {E : Execution} {a j b : ℕ} {R : Matroid (Fin 10)}
    (hR : IsR10 R) (h : Setting A M)
    (mark : Marked (u.width+3) ((info (table A)).map val) E a j)
    (run : shape (table A) = true → checks u.width R (table A) candidates E j b)
    (le : j ≤ b) :
    ∃ ans, decideTen R (table A) = output ans ∧ R10Test u E a b M ans := by
  rw [info_eq h] at mark
  obtain ⟨k,hk,hj,marked⟩ := mark
  by_cases ok : shape (table A) = true
  · obtain ⟨ten,five⟩ := (shape_iff h).mp ok
    have ht : (chosen A).card = 10 := by simpa using ten
    obtain ⟨ans,ha,hb⟩ := choose_spec h ht five hR candidates
    refine ⟨ans,by rw [decideTen,if_pos ok,ha],chosen A,k,h.reps,hk,hj.trans_le le,marked,?_⟩
    rw [if_pos ⟨ten,five⟩]
    refine ⟨R,hR,?_,?_⟩
    · intro p hp
      obtain ⟨π,rfl⟩ := enumerate_all (chosen A) ht p hp.1 hp.2
      have c := run ok π (by simp [candidates])
      rw [permute_eq A ht,numbers_index,code_cast h five _ (order _ ht π).injective,
        model_cast,code_iff h five _ (order _ ht π).injective R] at c
      exact compare_more c hj le_rfl
    · cases ans with
      | some => exact hb
      | none =>
        intro p hp
        obtain ⟨π,rfl⟩ := enumerate_all (chosen A) ht p hp.1 hp.2
        exact hb π (by simp [candidates])
  · refine ⟨none,by rw [decideTen,if_neg ok]; rfl,chosen A,k,h.reps,hk,hj.trans_le le,marked,?_⟩
    rw [if_neg (mt (shape_iff h).mpr ok)]

def Runs (u : Routines) (f : α → MatData) (cont : (Bool × List ℕ) × α → Word)
    (p : Program) (B : Rate) : Prop :=
  OracleFree p ∧ ∀ x r n (A : Mat ℤ r n) (M : Matroid (Fin n)), Setting A M → f x = table A →
    ∃ ans, Action u.width p (raw x) (cont (output ans,x)) (B.eval (raw x).length)
      (fun E a b ↦ R10Test u E a b M ans)

theorem test (u : Routines) {f : α → MatData} (hf : Fast f)
    {cont : (Bool × List ℕ) × α → Word} (hc : Fast cont) :
    ∃ p B, Runs u f cont p B := by
  obtain ⟨R,hR,_⟩ := exists_column_matroid tenMatrix univ
  obtain ⟨p,B,hp,g⟩ := stamp u.width (u.width+3) (.inl rfl) (f := fun x ↦ info (f x))
    (g := fun x ↦ shape (f x) :: raw x) (by fun_prop) (by fun_prop)
  obtain ⟨q,C,hq,h⟩ := checkAll u.width R hf candidates
  obtain ⟨v,V,hv,l⟩ := pureCode u.width (f := fun x ↦ cont (decideTen R (f x),x)) (by fun_prop)
  refine ⟨(p.seq (switch q .skip)).seq v,1+(1+B+(5+(C+1)))+V,
    ⟨⟨hp,switch_free hq trivial⟩,hv⟩,?_⟩
  intro x r n A M setting eq
  have c : Action u.width (if shape (f x) then q else .skip) (raw x) (raw x)
      (C.eval (raw x).length+1) (fun E a b ↦ shape (f x) = true →
        checks u.width R (f x) candidates E a b) := by
    split
    · exact ((h x).map (fun _ _ _ _ t _ ↦ t)).mono (by omega)
    · rename_i neg
      exact ((Driver.skip _ _).map (fun _ _ _ _ _ yes ↦ (neg yes).elim)).mono (by omega)
  have proof := ((g x).seq (switched c)).post (l x)
  rw [eq] at proof
  obtain ⟨E,a,b,j,_,le,mark,ch⟩ := proof.cert
  obtain ⟨ans,ha,_⟩ := accept (u := u) hR setting mark ch le
  rw [ha] at proof
  refine ⟨ans,?_⟩
  simp only [Rate.eval_add,Rate.eval_num]
  apply proof.map
  rintro E' a' b' _ ⟨j',_,le',mark',ch'⟩
  obtain ⟨ans',ha',run⟩ := accept (u := u) hR setting mark' ch' le'
  have hi : Function.Injective (@output n) := by
    intro i j he
    cases i <;> cases j <;> simp [output] at he ⊢
    rename_i i j
    funext t
    apply Fin.ext
    simpa [index,get_ofFn] using congrArg (fun l ↦ l.getD t.val 0) he
  rwa [hi (ha.symm.trans ha')] 

end Ten

/-! ### Reading a finite rational reply

The cursor is just past the reply. Write a value below the signed
alphabet, then step left. A saturated move at zero is the only way to
read this sentinel. The returned naturals use the same offset as load. -/
namespace Driver
open IntegerTape Bus FastCode RationalSolve.Uniform
open SignedSums.Tape (op)
open Turing.MultiTapeTM (frame encList encList_cons)
variable {α : Type} [Wire α] {s : Store} {w : ℕ}

def sentinel (w : ℕ) : Program :=
  .seq (op (.literal w .negOne)) (.seq (op (.field .add w w w))
    (.seq (op (.ratMove w .left)) (.seq (op (.literal (w+2) .negOne))
       (op (.compare .le (w+2) w)))))

def delayed (s : Store) (w : ℕ) :=
  (rat s w (((s.rat w).write (-2)).move .left)).putRat (w+2) (-1)

theorem sentinel_run (s : Store) (w : ℕ) (x : Word) (b : Bool) :
    let z := delayed s w
    Paid (sentinel w) (buf s x b) (buf z x (decide (-1 ≤ (z.rat w).read))) 17 := by
  let t := s.putRat w (-1)
  let u := s.putRat w (-2)
  let v := rat s w (((s.rat w).write (-2)).move .left)
  let z := delayed s w
  have ha : Paid (op (.field .add w w w)) (buf t x b) (buf u x b) 5 := by
    refine Paid.one (e := .base (.field .add (-2))) ?_ ?_
    · norm_num [op,step,primitive,RationalTape.primitive,RationalTape.FieldOp.value,RationalTape.Store.putRat,buf,t,u,
        RationalTape.Tape.read,RationalTape.Tape.write,Function.update_idem]
    · simp only [Event.rationals,RationalTape.Event.rational,Option.toList_some,List.mem_singleton]
      rintro _ rfl; decide
  have hm : Paid (op (.ratMove w .left)) (buf u x b) (buf v x b) 1 := by
    apply tick
    simp [op,step,primitive,RationalTape.primitive,RationalTape.Store.putRat,buf,u,v,rat,Function.update_idem]
  have hc : Paid (op (.compare .le (w+2) w)) (buf z x b)
      (buf z x (decide (-1 ≤ (z.rat w).read))) 1 := by
    have h : (z.rat (w+2)).read = -1 := by
      simp [z,delayed,RationalTape.Store.putRat,RationalTape.Tape.write,RationalTape.Tape.read]
    refine Paid.one (e := .base (.comparison (decide (-1 ≤ (z.rat w).read)))) ?_
      (by simp [Event.rationals,RationalTape.Event.rational])
    simp [op,step,primitive,RationalTape.primitive,buf,RationalTape.Test.value,h]
  exact ((lit (buf s x b) w .negOne).seq (ha.seq (hm.seq
    ((lit (buf v x b) (w+2) .negOne).seq hc)))).mono (by decide)

def stampBit : Program := .seq (op (.setFlag false)) (.seq (op .push)
    (.seq (op (.setFlag true)) (op .push)))

def inc4 (w : ℕ) : Program :=
  .seq (op .push) (.seq (op .push) (.seq (op .push) (.seq (op .push)
    (.seq (op (.field .add (w+2) (w+2) (w+5))) (op (.compare .lt (w+2) w))))))

def readCell (w : ℕ) : Program :=
  .seq stampBit (.seq (op (.compare .lt (w+2) w)) (.loop (inc4 w)))

def parse (w : ℕ) := (sentinel w).seq (.loop ((readCell w).seq (sentinel w)))

theorem inc_run (s : Store) (w n : ℕ) (one : (s.rat (w+5)).read = 1)
    (read : (s.rat w).read = val n) (j : ℕ) (hj : j ≤ n) (x : Word) :
    let t := fun m ↦ s.putRat (w+2) (val m)
    Paid (.loop (inc4 w)) (buf (t j) x (decide (j<n)))
      (buf (t n) (List.replicate (4*(n-j)) true ++ x)) (1+(n-j)*(n+16)) := by
  let t := fun m ↦ s.putRat (w+2) (val m)
  change Paid _ (buf (t j) _ _) (buf (t n) _) _
  induction hj using Nat.decreasingInduction generalizing x with
  | self => simp only [Nat.sub_self,mul_zero,zero_mul,add_zero,List.replicate_zero,
      List.nil_append,lt_self_iff_false,decide_false]; exact Paid.stop _ rfl
  | of_succ j hj ih =>
    let y := true::true::true::true::x
    have add : Paid (op (.field .add (w+2) (w+2) (w+5))) (buf (t j) y true)
        (buf (t (j+1)) y true) (n+3) := by
      refine Paid.one (e := .base (.field .add (val (j+1)))) ?_ ?_ (by omega)
      · have ha : val j + 1 = val (j+1) := by simp [val]
        have hb : (s.rat (w+5)).cell (s.rat (w+5)).pos = 1 := one
        simp [t,op,step,primitive,RationalTape.primitive,RationalTape.FieldOp.value,RationalTape.Store.putRat,buf,
          RationalTape.Tape.read,RationalTape.Tape.write,hb,ha,Function.update_idem]
      · simp only [Event.rationals,RationalTape.Event.rational,Option.toList_some,List.mem_singleton]
        rintro _ rfl
        exact (val_size _).trans (by omega)
    have cmp : Paid (op (.compare .lt (w+2) w)) (buf (t (j+1)) y true)
        (buf (t (j+1)) y (decide (j+1<n))) 1 := by
      refine Paid.one (e := .base (.comparison (decide (j+1<n)))) ?_
        (by simp [Event.rationals,RationalTape.Event.rational])
      have he : ((t (j+1)).rat (w+2)).read = val (j+1) := by
        simp [t,RationalTape.Store.putRat,RationalTape.Tape.read,RationalTape.Tape.write]
      have hz : ((t (j+1)).rat w).read = val n := by simp [t,RationalTape.Store.putRat,read]
      have lt : val (j+1) < val n ↔ j+1<n := by simp only [val,sub_lt_sub_iff_right,Nat.cast_lt]
      simp only [op,step,primitive,RationalTape.primitive,RationalTape.Test.value,buf,he,hz,lt]
    have start := (push (t j) true x).seq ((push _ _ _).seq ((push _ _ _).seq
      ((push _ _ _).seq (add.seq cmp))))
    have eq : n-j = n-(j+1)+1 := by omega
    have hs := Paid.iter (p := inc4 w) rfl start (ih y)
    rw [decide_eq_true (show j<n by omega),eq,Nat.mul_succ,List.replicate_add,
      List.append_assoc,Nat.succ_mul (n-(j+1))]
    exact hs.mono (by omega)

theorem readCell_run (s : Store) (w n : ℕ) (one : (s.rat (w+5)).read = 1)
    (read : (s.rat w).read = val n) (init : (s.rat (w+2)).read = -1) (x : Word) :
    Paid (readCell w) (buf s x true)
      (buf (s.putRat (w+2) (val n)) (List.replicate (4*n) true ++ true::false::x))
      (12+n*(n+16)) := by
  have st : Paid stampBit (buf s x true) (buf s (true::false::x) true) 7 :=
    (flag_run (buf s x true) false).seq ((push s false x).seq
      ((flag_run (buf s (false::x)) true).seq (push s true (false::x))))
  have cmp : Paid (op (.compare .lt (w+2) w)) (buf s (true::false::x) true)
      (buf (s.putRat (w+2) (val 0)) (true::false::x) (decide (0<n))) 1 := by
    have he : s.putRat (w+2) (val 0) = s := by
      rw [val_zero,← init]
      simp [RationalTape.Store.putRat,RationalTape.Tape.write,RationalTape.Tape.read]
    rw [he]
    refine Paid.one (e := .base (.comparison (decide (0<n)))) ?_
      (by simp [Event.rationals,RationalTape.Event.rational])
    have lt : -1 < val n ↔ 0<n := by simp [val]
    simp only [op,step,primitive,RationalTape.primitive,buf,RationalTape.Test.value,init,read,lt]
  exact (st.seq (cmp.seq (inc_run s w n one read 0 (by omega) _))).mono (by simp; omega)

def front (xs : List ℕ) (x : Word) : Word := (raw xs).flatMap (fun b ↦ [true,b]) ++ x

theorem front_snoc (xs : List ℕ) (n : ℕ) (x : Word) :
    front (xs ++ [n]) x = front xs (List.replicate (4*n) true ++ true::false::x) := by
  have aux (n : ℕ) : ((frame (List.replicate n true)).flatMap (fun b ↦ [true,b])) =
      List.replicate (4*n) true ++ [true,false] := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Nat.mul_succ,add_comm,List.replicate_add]
      simp [frame,List.replicate_succ] at ih ⊢
      exact ih
  have eq : raw (xs ++ [n]) = raw xs ++ frame (List.replicate n true) := by
    change encList Wire.enc _ = encList Wire.enc _ ++ _
    induction xs with
    | nil => simp [encList_cons]; rfl
    | cons z xs ih => rw [List.cons_append,encList_cons,ih,encList_cons,List.append_assoc]
  rw [front,front,eq]
  unfold frame at aux ⊢
  simp [List.flatMap_append,aux]

theorem raw_snoc (xs : List ℕ) (n : ℕ) :
    (raw (xs ++ [n])).length = (raw xs).length + (2*n+1) := by
  induction xs with
  | nil => simp
  | cons z xs ih => rw [List.cons_append,raw_cons,raw_cons,ih]; omega

theorem delayed_rat (s : Store) (w : ℕ) :
    (delayed s w).rat w = ((s.rat w).write (-2)).move .left := by
  simp [delayed,RationalTape.Store.putRat,rat]

structure Through (w : ℕ) (s t : Store) : Prop where
  rat : ∀ i, w < i ∧ i ≠ w+2 → t.rat i = s.rat i
  bit : t.bit = s.bit
  out : t.result = s.result

theorem Through.pass {t : Store} (h : Through w s t) (k : Kept w s) : Kept w t := by
  refine ⟨?_,?_,?_,h.out.trans k.out⟩
  · rw [h.rat _ (by omega)]; exact k.data
  · rw [h.rat _ (by omega)]; exact k.tree
  · rw [h.rat _ (by omega)]; exact k.one

theorem Through.one {t : Store} (h : Through w s t) (k : (s.rat (w+5)).read = 1) :
    (t.rat (w+5)).read = 1 := by rw [h.rat _ (by omega),k]

theorem through_delay (s : Store) (w : ℕ) : Through w s (delayed s w) := by
  refine ⟨fun i hi ↦ ?_,rfl,rfl⟩
  simp [delayed,RationalTape.Store.putRat,rat,show i≠w+2 by omega,show i≠w by omega]

def nextCell (s : Store) (w n : ℕ) := (delayed s w).putRat (w+2) (val n)

theorem through_next (s : Store) (w n : ℕ) : Through w s (nextCell s w n) := by
  refine ⟨fun i hi ↦ ?_,rfl,rfl⟩
  simp [nextCell,RationalTape.Store.putRat,show i≠w+2 by omega,(through_delay s w).rat i hi]

theorem parse_run (s : Store) (w : ℕ) (one : (s.rat (w+5)).read = 1)
    (xs : List ℕ) (h : Holds s w (xs.map val)) (pos : (s.rat w).pos = xs.length)
    (x : Word) (b : Bool) :
    ∃ z, Through w s z ∧ Paid (parse w) (buf s x b) (buf z (front xs x))
      (50*((raw xs).length+1)^2) := by
  let body := (readCell w).seq (sentinel w)
  have aux (s : Store) (one : (s.rat (w+5)).read = 1)
      (xs : List ℕ) (h : Holds s w (xs.map val)) (pos : (s.rat w).pos = xs.length)
      (x : Word) :
      let t := delayed s w
      ∃ z, Through w s z ∧ Paid (.loop body) (buf t x (decide (-1 ≤ (t.rat w).read)))
        (buf z (front xs x)) (1 + 50*(raw xs).length^2) := by
    induction xs using List.reverseRecOn generalizing s x with
    | nil =>
      have he : ((delayed s w).rat w).read = -2 := by
        simp [delayed_rat,RationalTape.Tape.read,RationalTape.Tape.move,RationalTape.Tape.write,pos]
      refine ⟨_,through_delay s w,?_⟩
      simp only [he,show ¬(-1 : ℚ) ≤ -2 by norm_num,decide_false,raw_nil]
      exact Paid.stop _ rfl
    | append_singleton xs n ih =>
      rw [List.length_append,List.length_singleton] at pos
      have read : ((delayed s w).rat w).read = val n := by
        have hn : xs.length < ((xs++[n]).map val).length := by simp
        have hv := h ⟨xs.length,hn⟩
        simpa [delayed_rat,RationalTape.Tape.read,RationalTape.Tape.move,RationalTape.Tape.write,pos,
          List.getElem_append_right] using hv
      have init : ((delayed s w).rat (w+2)).read = -1 := by
        simp [delayed,RationalTape.Store.putRat,RationalTape.Tape.read,RationalTape.Tape.write]
      have he : -1 ≤ ((delayed s w).rat w).read := by rw [read,val]; simp
      let u := nextCell s w n
      have eu : u.rat w = ((s.rat w).write (-2)).move .left := by
        simp [u,nextCell,RationalTape.Store.putRat,delayed_rat]
      have hu : Holds u w (xs.map val) := by
        intro i
        have hi : i.val < xs.length := by simpa using i.isLt
        have hv := h ⟨i.val,by simp; omega⟩
        simpa [eu,RationalTape.Tape.move,RationalTape.Tape.write,pos,List.getElem_append_left hi,List.getElem_append_left i.isLt,
          show i.val ≠ xs.length+1 by omega] using hv
      have pu : (u.rat w).pos = xs.length := by simp [eu,RationalTape.Tape.move,RationalTape.Tape.write,pos]
      let y := List.replicate (4*n) true ++ true::false::x
      have gu := through_next s w n
      obtain ⟨z,hz,r⟩ := ih u (gu.one one) hu pu y
      have c := readCell_run (delayed s w) w n ((through_delay s w).one one) read init x
      have bdy := c.seq (sentinel_run u w y false)
      refine ⟨z,⟨fun i hi ↦ (hz.rat i hi).trans (gu.rat i hi),hz.bit,hz.out⟩,?_⟩
      rw [decide_eq_true he,front_snoc,raw_snoc]
      exact (Paid.iter (p := body) rfl bdy r).mono (by ring_nf; omega)
  obtain ⟨z,hz,r⟩ := aux s one xs h pos x
  exact ⟨z,hz,((sentinel_run s w x b).seq r).mono (by ring_nf; omega)⟩

theorem tidy (w : ℕ) {lim : α → ℕ} {out : α → Word} (hl : Fast lim) (ho : Fast out) :
    ∃ p R, OracleFree p ∧ ∀ x s,
      Kept w s → RationalTape.Fresh (w+1) s → Sheltered s (w+1) (lim x) →
      ∃ z, Clean w z ∧ Paid p (buf s (raw x)) (buf z (out x))
        (Rate.eval R (raw x).length) := by
  let advice := fun x ↦ wipeWord (lim x) (w+1) ++ out x
  have fast : Fast advice := by unfold advice; fun_prop
  obtain ⟨p,r,hp,run⟩ := FastCode.compile (w+1) fast
  obtain ⟨a,ha⟩ := num_bound hl
  refine ⟨p.seq (wipe (w+1)),1+r+(1+Rate.const (w+1)*(24+34*a)),⟨hp,wipe_free _⟩,?_⟩
  intro x s kept fresh room
  have g := wipe_run s (w+1) room (out x) false
  refine ⟨_,kept.clear fresh,((run s x fresh).seq g).mono ?_⟩
  simp only [Rate.eval_add,Rate.eval_mul,Rate.eval_num,Rate.eval]
  exact Nat.add_le_add_left (Nat.add_le_add_left
    (Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_left _ (ha x)) _)) _) _

def unlock (w : ℕ) := flush.seq ((restore (w+1)).seq (parse w))

theorem unlock_free (w : ℕ) : OracleFree (unlock w) := by
  refine ⟨⟨trivial,trivial,trivial⟩,restore_free _,?_⟩
  repeat' constructor

def unlockCost (limit : α → ℕ) (y : List ℕ × α) :=
  1+(3+4*limit y.2)+(1+(10+17*(1+(raw y.2).length))+50*((raw y.1).length+1)^2)

@[fun_prop] theorem unlockCost_fast {limit : α → ℕ} (hl : Fast limit) :
    Fast (unlockCost limit) := by unfold unlockCost; fun_prop

theorem unlock_run {x : α} {limit : α → ℕ} (hp : Packed w s (false::raw x))
    (h : LocalRoom w s (limit x)) (xs : List ℕ) (hold : Holds s w (xs.map val))
    (pos : (s.rat w).pos = xs.length) :
    ∃ z, Paid (unlock w) s (buf z (raw (xs,x))) (unlockCost limit (xs,x)) ∧
      Kept w z ∧ RationalTape.Fresh (w+1) z := by
  let u := dock s (w+1)
  obtain ⟨z,hz,hr⟩ := parse_run u w hp.one xs hold pos (false::raw x) false
  have g := hp.word.fetch [] false
  rw [List.append_nil] at g
  have e : front xs (false::raw x) = raw (xs,x) := by
    change _ = frame (raw xs) ++ raw x
    simp [frame,front]
  rw [e] at hr
  refine ⟨z,((flush_run s).seq (g.seq hr)).mono ?_,
    hz.pass ⟨hp.data,hp.tree,hp.one,hp.out⟩,?_⟩
  · have := h.query
    simp only [unlockCost,List.length_cons]; omega
  · intro i hi
    rw [hz.bit]
    exact hp.free i hi

theorem recover (w : ℕ) {limit : α → ℕ} (hl : Fast limit) {out : List ℕ × α → Word}
    (ho : Fast out) :
    ∃ p R, OracleFree p ∧ ∀ (x : α) (s : Store) (xs : List ℕ),
      Packed w s (false::raw x) → LocalRoom w s (limit x) →
      Holds s w (xs.map val) → (s.rat w).pos = xs.length →
      ∃ z, Clean w z ∧ Paid p s (buf z (out (xs,x))) (Rate.eval R (raw (xs,x)).length) := by
  obtain ⟨p,R,hp,g⟩ := tidy w (lim := fun y ↦ limit y.2 + 2*unlockCost limit y)
    (by fun_prop) ho
  obtain ⟨S,hS⟩ := num_bound (unlockCost_fast hl)
  refine ⟨(unlock w).seq p,1+S+R,⟨unlock_free w,hp⟩,?_⟩
  intro x s xs pack room hold pos
  obtain ⟨v,hv,hk,hf⟩ := unlock_run (limit := limit) pack room xs hold pos
  have h : Sheltered v (w+1) (limit x + 2*unlockCost limit (xs,x)) := by
    obtain ⟨t,et,lt,_⟩ := hv
    exact ((room.exec et).mono (by omega : limit x + 2*t.length ≤ limit x +
      2*unlockCost limit (xs,x))).wipe
  obtain ⟨z,hz,r⟩ := g (xs,x) _ hk hf h
  refine ⟨z,hz,(hv.seq r).mono ?_⟩
  simp only [Rate.eval_add,Rate.eval_num]
  exact Nat.add_le_add_right (Nat.add_le_add_left (hS _) _) _

end Driver

namespace Data
open IntegerTape Bus
open private Cell Grid pack finite_fast from GroupOptimization.TU.SignedFactorization
variable {r n : ℕ} {A : Mat ℤ r n}

def digit (c : Cell) := if c.1 then 0 else if c.2 then 2 else 1

def entries (Q : MatData) := Q.2.2.flatten.map digit

@[fun_prop] theorem fast_digit : Fast digit := finite_fast _
@[fun_prop] theorem fast_entries : Fast entries := by
  have eq : entries = fun Q ↦ Q.2.2.flatMap (fun row ↦ row.map digit) := by
    funext Q
    simp [entries,List.flatMap_def,List.map_flatten]
  rw [eq]
  fun_prop

theorem digit_eq {x : ℤ} (h : Ternary x) : val (digit (pack x)) = (x : ℚ) := by
  rcases h with rfl|rfl|rfl <;> norm_num [digit,pack,val]

theorem entries_eq (h : ∀ i j, Ternary (A i j)) :
    (entries (table A)).map val = TreePaths.entries A := by
  simp only [entries,table,TreePaths.entries,RationalSolve.rowMajor,List.map_flatten,List.map_ofFn,
    Function.comp_def,Matrix.map_apply,digit_eq (h _ _)]
  rfl

theorem entries_len (A : Mat ℤ r n) : (entries (table A)).length = r*n := by
  simp [entries,table,List.length_flatten,List.map_ofFn,Function.comp_def,List.ofFn_const]

end Data

namespace Driver
open IntegerTape Embed Bus FastCode Data
open RationalSolve.Uniform (Rate)
variable {α : Type} [Wire α] {s : Store} {w : ℕ}

theorem park {dims : List ℕ} {blocks : List (List ℚ)} {b : ℕ} (x : Word)
    (hs : Kept w s) (hf : RationalTape.Fresh (w+1) s)
    (he : ∀ i ≤ w, s.rat i = (initial dims blocks).rat i ∧
      s.bit i = (initial dims blocks).bit i)
    (room : Room (initial dims blocks) b) :
    ∃ u, Paid (stow (w+1)) (buf s x) u (7+10*x.length) ∧ Packed w u x ∧
      Frame w (initial dims blocks) u ∧ LocalRoom w u b := by
  let z := buf (saved s (w+1) x) []
  have er (i) (hi : i ≤ w) : z.rat i = (initial dims blocks).rat i := (he i hi).1
  have eb (i) (hi : i ≤ w) : z.bit i = (initial dims blocks).bit i :=
    (saved_low s _ x i (by omega : i < w+1)).trans (he i hi).2
  refine ⟨z,stow_fresh s hf x false,⟨⟨hs.data,hs.tree,hs.one,hs.out⟩,saved_carries ..,?_⟩,
    frame_initial _ _ _ _ rfl rfl (fun i hi ↦ ⟨(er i hi.le).symm,(eb i hi.le).symm⟩) ?_ ?_,
    ⟨fun i hi ↦ (er i hi).symm ▸ room.rat i,fun i hi ↦ (eb i hi).symm ▸ room.bit i,Nat.zero_le _⟩⟩
  · intro i hi
    have e : z.bit i = s.bit i := saved_high _ _ _ _ hi
    rw [e]; exact hf i (by omega)
  · rw [eb w le_rfl]; rfl
  · rw [er w le_rfl]; rfl

def netInput (w : ℕ) := (load 0 (w+5)).seq ((load 1 (w+5)).seq (stow (w+1)))

def dims (Q : MatData) := [Q.1+1,Q.2.1+1]

def netWord (Q : MatData) (x : Word) :=
  ribbon (dims Q) ++ (ribbon (entries Q) ++ (false :: x))

def netFee (Q : MatData) (m : ℕ) :=
  1+30*((ribbon (dims Q)).length+1)^2 +
    (1+30*((ribbon (entries Q)).length+1)^2+(7+10*(1+m)))

@[fun_prop] theorem dims_fast : Fast dims := by unfold dims; fun_prop
@[fun_prop] theorem netWord_fast {f : α → MatData} {g : α → Word} (hf : Fast f) (hg : Fast g) :
    Fast (fun x ↦ netWord (f x) (g x)) := by unfold netWord; fun_prop
@[fun_prop] theorem netFee_fast {f : α → MatData} {g : α → ℕ} (hf : Fast f) (hg : Fast g) :
    Fast (fun x ↦ netFee (f x) (g x)) := by unfold netFee; fun_prop

variable {r n : ℕ} {A : Mat ℤ r n}

theorem enterNet (hw : 5 ≤ w) (hs : Clean w s) (x : Word) (h : ∀ i j, Ternary (A i j)) :
    ∃ u, Paid (netInput w) (buf s (netWord (table A) x)) u (netFee (table A) x.length) ∧
      Packed w u (false::x) ∧ Frame w (TreePaths.input A) u ∧ LocalRoom w u (2+r*n) := by
  let a := [(r:ℚ),(n:ℚ)]
  let v := rat s 0 (strip a 0)
  let z := rat v 1 (strip (TreePaths.entries A) 0)
  have k : Kept w z := by
    refine ⟨?_,?_,?_,hs.out⟩ <;> simp [z,v,rat,hs.data,hs.tree,hs.one]
  have h₀ : s.rat 0 = strip [] 0 := hs.low 0 (by omega)
  have h₁ : v.rat 1 = strip [] 0 := by simp [v,rat,hs.low 1 (by omega)]; rfl
  have f : RationalTape.Fresh (w+1) z := fun i _ ↦ hs.fresh i (Nat.zero_le _)
  have e (i) (hi : i ≤ w) :
      z.rat i = (TreePaths.input A).rat i ∧ z.bit i = (TreePaths.input A).bit i := by
    refine ⟨?_,?_⟩
    · rcases i with _|_|i
      · simp [z,v,rat]; rfl
      · simp [z,v,rat]; rfl
      · simp [z,v,rat,hs.low _ hi,TreePaths.input,initial,RationalTape.initial,vacant]
    · change s.bit i = _
      simp [hs.bits,TreePaths.input,initial,header]
  have le : (TreePaths.entries A).length = r*n := by
    rw [← entries_eq h,List.length_map,entries_len]
  have room : Room (TreePaths.input A) (2+r*n) :=
    Room.initial _ _ (by simp) (by simp [le])
  obtain ⟨u,g,pack,frame,lim⟩ := park (false::x) k f e room
  have one : (v.rat (w+5)).read = 1 := by simp [v,rat,hs.one]
  have l := load_run s 0 (w+5) (by omega) hs.one (by rw [h₀]; rfl) (dims (table A))
    (ribbon (entries (table A)) ++ (false::x)) false
  have t := load_run v 1 (w+5) (by omega) one (by rw [h₁]; rfl) (entries (table A)) (false::x) false
  have eq : (dims (table A)).map val = a := by simp [dims,table,a]
  rw [eq,h₀,laid_strip] at l
  rw [entries_eq h,h₁,laid_strip] at t
  exact ⟨u,(l.seq (t.seq g)).mono (by simp only [netFee,List.length_cons]; omega),pack,frame,lim⟩

end Driver

theorem NetworkTest.lift {r E a b c d e m} {B : Mat ℤ e m} {yes yes' no no'}
    (h : NetworkTest r E a b B yes no) (lo : c ≤ a) (hi : b ≤ d)
    (pos : ∀ T P, T.Tree → Polyhedra.pathMatrix T P = B → yes T P → yes' T P)
    (neg : ¬TreePaths.Realizable B → no → no') : NetworkTest r E c d B yes' no' := by
  obtain ⟨t,mid,u,halt,hand,stop,j,⟨hr,hl,f,hf,hlo,rest⟩,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := h
  refine ⟨t,mid,u,halt,hand,stop,j,⟨hr,hl,f,hf,lo.trans hlo,rest⟩,
    h₁,h₂,h₃,h₄.trans_le hi,h₅,h₆,h₇,?_⟩
  rcases h₈ with ⟨T,P,out,tree,eq,h⟩|⟨out,fail,h⟩
  · exact .inl ⟨T,P,out,tree,eq,pos T P tree eq h⟩
  exact .inr ⟨out,fail,neg fail h⟩

namespace Net
open IntegerTape Embed Bus Driver FastCode Data
open RationalSolve.Uniform (Rate)
open TreePaths (TreeEdges ColumnPairs)
variable {α : Type} [Wire α] {r n : ℕ} {A : Mat ℤ r n} {u : Routines}

abbrev Result (r n : ℕ) := Option (TreeEdges r × ColumnPairs r n)

def endList : Result r n → List ℕ
  | none => []
  | some (T,P) => numbers (index T.tail) ++ numbers (index T.head) ++
    numbers (index P.tail) ++ numbers (index P.head)

def View (u : Routines) (A : Mat ℤ r n) (a : Result r n) : Record :=
  fun E i j ↦ NetworkTest u E i j A (fun T P ↦ a = some (T,P)) (a = none)

def Valid (A : Mat ℤ r n) (a : Result r n) : Prop :=
  match a with
  | none => ¬TreePaths.Realizable A
  | some (T,P) => T.Tree ∧ Polyhedra.pathMatrix T P = A

theorem analyze {t v mid halt}
    (h : TreePaths.PhaseResult A u.support u.signs t v mid halt) :
    ∃ a : Result r n, Valid A a ∧ halt.2 = (endList a).map val ∧
      PhaseAnswer A halt (fun T P ↦ a = some (T,P)) (a = none) := by
  have yes (T : TreeEdges r) (P : ColumnPairs r n) (tree : T.Tree)
      (eq : Polyhedra.pathMatrix T P = A) (out : halt = ([true],TreePaths.endpoints T P)) :
      Valid A (some (T,P)) ∧ halt.2 = (endList (some (T,P))).map val ∧
      PhaseAnswer A halt (fun X Y ↦ some (T,P) = some (X,Y)) (some (T,P) = none) := by
    refine ⟨⟨tree,eq⟩,?_,.inl ⟨T,P,out,tree,eq,rfl⟩⟩
    simp only [out,endList,List.map_append,numbers_index,TreePaths.endpoints]
  have no (out : halt = TreePaths.rejected) : Valid A none ∧ halt.2 = (endList (r:=r) (n:=n)
      none).map val ∧ PhaseAnswer A halt (fun X Y ↦ none = some (X,Y)) (none = (none : Result r n)) :=
    ⟨h.1 out,by rw [out]; rfl,.inr ⟨out,h.1 out,rfl⟩⟩
  obtain ⟨_,finish,⟨_,_,_,_,out⟩|⟨T,P,_,_,_,ready,last,_,_,rest⟩⟩ := h
  · exact ⟨none,no out⟩
  rcases rest with ⟨x,y,_,tree,eq,out⟩|⟨_,out⟩
  · exact ⟨_,yes _ _ tree eq out⟩
  exact ⟨none,no out⟩

theorem raw_le (xs : List ℕ) (b : ℕ) (h : ∀ x ∈ xs, x ≤ b) :
    (raw xs).length ≤ xs.length*(2*b+1) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := h x List.mem_cons_self
    have ht := ih (fun y hy ↦ h y (List.mem_cons_of_mem x hy))
    rw [raw_cons,raw_num,List.length_cons,Nat.succ_mul xs.length]
    omega

def maxReply (Q : MatData) := (2*Q.1+2*Q.2.1)*(2*(Q.1+1)+1)

@[fun_prop] theorem maxReply_fast : Fast maxReply := by unfold maxReply; fun_prop

theorem end_len (a : Result r n) :
    (raw (endList a)).length ≤ maxReply (table A) := by
  cases a with
  | none => exact Nat.zero_le _
  | some v =>
    obtain ⟨T,P⟩ := v
    have each {m : ℕ} (p : Fin m → Fin (r+1)) (t : ℕ) (h : t ∈ numbers (index p)) : t ≤ r+1 := by
      simp [numbers,index] at h
      obtain ⟨i,rfl⟩ := h
      exact (p i).isLt
    apply (raw_le _ (r+1) ?_).trans
    · simp only [maxReply,table,endList,List.length_append,numbers,List.length_map,index,
        List.length_ofFn]
      exact le_of_eq (by ring)
    · simp only [endList,List.mem_append]
      rintro t (((h|h)|h)|h) <;> exact each _ _ h

def CallsFit (u : Routines) (c d : ℕ) : Prop :=
  5 ≤ u.width ∧ space u.support ≤ u.width ∧ space u.signs ≤ u.width ∧
  ∀ r n (A : Mat ℤ r n), (∀ i j, Ternary (A i j)) →
    ∃ t mid v halt, Executes u.support (TreePaths.input A) t mid ∧ Executes u.signs mid v halt ∧
      Within (TreePaths.input A) (t++v) (c*(1+r+n)^d) (c*(1+(TreePaths.inputBits A).length)^d) ∧
      TreePaths.PhaseResult A u.support u.signs t v mid halt.result

def phaseCost (c d : ℕ) (Q : MatData) :=
  c*(1+Q.1+Q.2.1)^d*3+8+c*(1+40*(1+Q.1+Q.2.1)^2)^d

@[fun_prop] theorem phaseCost_fast (c d : ℕ) : Fast (phaseCost c d) := by
  unfold phaseCost; fun_prop

def phaseLimit (c d : ℕ) (Q : MatData) := 2+Q.1*Q.2.1 + 2*phaseCost c d Q

@[fun_prop] theorem phaseLimit_fast (c d : ℕ) : Fast (phaseLimit c d) := by
  unfold phaseLimit; fun_prop

variable {c d : ℕ}

theorem runPhases (ok : CallsFit u c d) {s : Store} (h : ∀ i j, Ternary (A i j))
    {t mid v halt} {a : Result r n}
    (hs : Executes u.support (TreePaths.input A) t mid) (hg : Executes u.signs mid v halt)
    (hb : Within (TreePaths.input A) (t++v) (c*(1+r+n)^d) (c*(1+(TreePaths.inputBits A).length)^d))
    (hp : TreePaths.PhaseResult A u.support u.signs t v mid halt.result)
    (he : halt.result.2 = (endList a).map val)
    (ans : PhaseAnswer A halt.result (fun T P ↦ a = some (T,P)) (a = none))
    (frame : Frame u.width (TreePaths.input A) s) :
    ∃ z : Store, Outside u.width s z ∧
      Holds z u.width ((endList a).map val) ∧ (z.rat u.width).pos = (endList a).length ∧
      Receipt (testCode u .skip .skip) s z (phaseCost c d (table A)) (View u A a) := by
  obtain ⟨y,len,hy,le,run⟩ := call_test ok.2.1 ok.2.2.1 frame hs hg hb hp ans .skip .skip
  let z := decided y u.width (halt.result.1.headD false)
  have skip : Executes (if halt.result.1.headD false then .skip else .skip) z
      [.base .tick] z := by rw [ite_self]; exact .next rfl (.refl ..)
  obtain ⟨x,hx,fit,eq,obs⟩ := run _ _ skip (by simp [WritesFit,Event.rationals,RationalTape.Event.rational])
  have pos : (y.rat u.width).pos = (endList a).length := by
    rw [hy.frame.2.2.2.2.1,he,List.length_map]
  have holds := hy.frame.2.2.2.2.2.2
  rw [he] at holds
  refine ⟨z,⟨hy.outside.result,hy.outside.rat,?_⟩,holds,pos,x,hx,?_,?_,?_⟩
  · intro i hi
    simpa only [z,decided,rewind,Function.update_of_ne hi.ne'] using hy.outside.bit i hi
  · simp only [phaseCost,table]
    simp at eq; omega
  · intro e he a ha
    exact (fit e he a ha).trans ((Nat.mul_le_mul_left c (Nat.pow_le_pow_left
      (Nat.add_le_add_left (TreePaths.inputBits_bound h) 1) d)).trans (Nat.le_add_left ..))
  · intro E i j k lo hi here
    exact (obs E _ here).1.lift lo (by omega) (fun _ _ _ _ v ↦ v) (fun _ v ↦ v)

def Tests (u : Routines) (f : α → MatData) (cont : List ℕ × α → Word)
    (p : Program) (B : Rate) : Prop :=
  OracleFree p ∧ ∀ x r n (A : Mat ℤ r n), (∀ i j, Ternary (A i j)) → f x = table A →
    ∃ a, Valid A a ∧ Action u.width p (raw x) (cont (endList a,x)) (B.eval (raw x).length)
      (View u A a)

open ApplyMask (replace replace_eval)

theorem test (ok : CallsFit u c d) {f : α → MatData} (hf : Fast f)
    {cont : List ℕ × α → Word} (hc : Fast cont) :
    ∃ p B, Tests u f cont p B := by
  obtain ⟨p,B,hp,start⟩ := pureCode u.width (f := fun x ↦ netWord (f x) (raw x)) (by fun_prop)
  obtain ⟨q,C,hq,finish⟩ := recover u.width (limit := fun x ↦ phaseLimit c d (f x))
    (by fun_prop) hc
  obtain ⟨G,hg⟩ := num_bound (f := fun x ↦ netFee (f x) (raw x).length) (by fun_prop)
  obtain ⟨K,hk⟩ := num_bound (f := fun x ↦ phaseCost c d (f x)) (by fun_prop)
  obtain ⟨L,hl⟩ := num_bound (f := fun x ↦ maxReply (f x)) (by fun_prop)
  let fee := 1+B+(1+G+(1+K+replace C (2*L+1+.arg)))
  refine ⟨p.seq ((netInput u.width).seq ((testCode u .skip .skip).seq q)),fee,
    ⟨hp,⟨load_free ..,load_free ..,stow_free _⟩,testCode_free ok.2.1 ok.2.2.1 trivial trivial,hq⟩,?_⟩
  intro x r n A h eq
  have g := hg x
  have k := hk x
  have l := hl x
  have init := start x
  rw [eq] at g k l init

  obtain ⟨t,mid,v,halt,hs,ht,hb,hw⟩ := ok.2.2.2 r n A h
  obtain ⟨a,ha,ans,cert⟩ := analyze (u := u) hw
  refine ⟨a,ha,?_⟩
  have bound : (raw (endList a,x)).length ≤ (2*L+1+Rate.arg).eval (raw x).length := by
    have := (end_len a (A := A)).trans l
    simp only [raw_pair,Rate.eval_add,Rate.eval_mul,Rate.eval_num,Rate.eval]; omega
  simp only [fee,Rate.eval_add,Rate.eval_num,replace_eval]
  apply init.pre
  intro s clean
  obtain ⟨s',h₁,pack,fr,room⟩ := enterNet ok.1 clean (raw x) h
  obtain ⟨z,out,hold,pos,rec⟩ := runPhases ok h hs ht hb hw ans cert fr
  have extent : LocalRoom u.width z (phaseLimit c d (f x)) := by
    rw [eq]
    obtain ⟨t,exec,le,_⟩ := rec.paid
    exact (room.exec exec).mono (Nat.add_le_add_left (Nat.mul_le_mul_left _ le) _)
  obtain ⟨z',clean',h₂⟩ := finish x z _ (pack.next out) extent hold pos
  exact ⟨z',clean',Receipt.pre (h₁.mono g) ((rec.mono k).post (h₂.mono (C.mono bound)))⟩

end Net

namespace Data
open IntegerTape BinaryMatroids StarRefinement FastCode
open private Cell Grid grid fast_grid pack GroupOptimization.SignedSums.Algorithm.cell map_range finite_fast
  from GroupOptimization.TU.SignedFactorization
open private entries_ternary from GroupOptimization.TU.RankWitness

variable {α β : Type} [Wire α] [Wire β] {r n : ℕ} {A : Mat ℤ r n}

theorem table_grid {f : ℕ → ℕ → Cell} (h : ∀ i j, f i.val j.val = pack (A i j)) :
    (r,n,grid r n f) = table A := by
  simp [grid,map_range,table,h]

def transposed (Q : MatData) : MatData :=
  (Q.2.1,Q.1,grid Q.2.1 Q.1 fun i j ↦
    let c := GroupOptimization.SignedSums.Algorithm.cell Q.2.2 j i
    (c.2,c.1))

@[fun_prop] theorem transposed_fast : Fast transposed := by unfold transposed; fun_prop

theorem transposed_eq (A : Mat ℤ r n) : transposed (table A) = table (-A.transpose) := by
  apply table_grid (A := -A.transpose)
  intro i j
  rw [cell_at A j i]
  simp [pack]

def full (Q : MatData) : MatData :=
  (Q.1,Q.1+Q.2.1, grid Q.1 (Q.1+Q.2.1) fun i j ↦
    if j < Q.1 then (false,decide (i=j)) else GroupOptimization.SignedSums.Algorithm.cell Q.2.2 i (j-Q.1))

@[fun_prop] theorem full_fast : Fast full := by unfold full; fun_prop

theorem full_eq (A : Mat ℤ r n) : full (table A) = table (tableau A) := by
  apply table_grid (A := tableau A)
  intro i j
  rw [show (table A).1 = r from rfl]
  induction j using Fin.addCases with
  | left j =>
    simp only [Fin.coe_castAdd,tableau,Fin.addCases_left,Matrix.one_apply]
    rw [if_pos j.isLt]
    by_cases h : i=j <;> simp [pack,h,Fin.val_inj]
  | right j =>
    simp only [Fin.val_natAdd,tableau,Fin.addCases_right]
    rw [if_neg (Nat.not_lt.mpr (Nat.le_add_right ..)),Nat.add_sub_cancel_left,cell_at A i j]

def slice (xs : List ℕ) (off len : ℕ) :=
  (List.range len).map (fun j ↦ xs.getD (off+j) 0)

@[fun_prop] theorem slice_fast {f : α → List ℕ} {a b : α → ℕ}
    (hf : Fast f) (ha : Fast a) (hb : Fast b) : Fast (fun x ↦ slice (f x) (a x) (b x)) := by
  unfold slice; fun_prop

theorem slice_eq (x y z : List ℕ) :
    slice (x ++ y ++ z) x.length y.length = y := by
  unfold slice
  rw [map_range,← List.ofFn_get y]
  simp [List.getD_eq_getElem?_getD,List.getElem?_append_right,List.getElem?_append_left]

theorem join_index {m : ℕ} (p : Fin r → Fin m) (q : Fin n → Fin m) :
    index (Fin.addCases p q) = index p ++ index q := by
  simp [index,List.ofFn_add]
  funext i
  change (Fin.addCases (motive := fun _ ↦ Fin m) p q (Fin.castAdd n i)).val = _
  simp

def graphData {v m : ℕ} (tag : ℕ) (G : Graph v m) :=
  [tag,v+1] ++ numbers (index G.tail) ++ numbers (index G.head)

def payload {m : ℕ} : Display m → List ℕ
  | .graphic _ G => graphData 1 G
  | .cographic _ G => graphData 2 G
  | .matrix a B => [3,a+1] ++ entries (table B)

def prefixData (id : ℕ) (l : List ℕ) (s : Word) :=
  [id+1,l.length+1] ++ numbers l ++ flags s

def bag (b : Bag) :=
  prefixData b.id (List.ofFn b.label) (List.ofFn b.neg) ++ payload b.rep

theorem bag_eq (b : Bag) (tu : ∀ r (A : Mat ℤ r b.edges), b.rep = .matrix r A →
    TotallyUnimodular A) :
    (bag b).map Bus.val = b.encode := by
  have bits (x : Bool) : Bus.val (if x then 2 else 1) = if x then 1 else 0 := by
    cases x <;> norm_num [Bus.val]
  simp only [bag,Bag.encode,prefixData,numbers,flags,List.map_append,List.map_ofFn,
    List.length_ofFn,List.map_cons,List.map_nil,Function.comp_def,Bus.val_succ,bits]
  cases e : b.rep with
  | graphic | cographic =>
    simp only [payload,graphData,List.map_append,numbers_index,List.map_cons,List.map_nil,
      Bus.val_succ,Nat.cast_zero,Nat.cast_one]
  | matrix r B =>
    simp only [payload,List.map_append,List.map_cons,List.map_nil,
      entries_eq (entries_ternary (tu _ _ e)),Bus.val_succ,Nat.cast_ofNat,TreePaths.entries]

end Data

namespace Driver
open IntegerTape Bus
variable {p q : Program} {w n m : ℕ} {x y z : Word} {P Q : Record}

theorem Action.more (h : Action w p x (true::y) n P) (g : Action w q y z m Q) :
    Action w (p.seq (switch q .skip)) x z (1+n+(5+m)) (Then P Q) :=
  h.seq (switched (b := true) g)

theorem Action.leave (h : Action w p x (false::y) n P) (q : Program) :
    Action w (p.seq (switch q .skip)) x y (1+n+(5+1)) P :=
  h.post (switched (b := false) (Driver.skip _ _))

end Driver

namespace Basic
open IntegerTape BinaryMatroids TableauTests StarRefinement Driver Data FastCode
open RationalSolve.Uniform (Rate)
open private graphic_display cographic_display from GroupOptimization.TU.RankWitness

variable {α : Type} [Wire α] {u : Routines} {b : Node} {N : Matroid (Fin b.size)}
    {p : Palette} {S : SumTree} {n : ℕ} {ls : List Link}

def small {e : ℕ} : Display e → Prop
  | .graphic v _ | .cographic v _ => v ≤ e+1
  | .matrix r _ => r ≤ e

def tag {e : ℕ} (p : Palette) (id : ℕ) : Display e → List ℕ
  | .matrix .. => index (fun i : Fin e ↦ p id i.val)
  | _ => []

abbrev Offer (b : Node) := Option (Display b.size × Palette)
abbrev Notice := Bool × List ℕ × List ℕ

def notice (b : Node) : Offer b → Notice
  | none => (false,[],[])
  | some (d,q) => (true,payload d,tag q b.id d)

def Answer (u : Routines) (ls : List Link) (b : Node) (N : Matroid (Fin b.size))
    (p : Palette) (a : Offer b) : Record :=
  fun E i j ↦ match a with
  | none => ∀ o, Dispatch u E o i j b N none
  | some (d,q) => small d ∧ (∀ i, i ≠ b.id → q i = p i) ∧ Decision u E ls b N q i j d

def single (Q : MatData) : Notice :=
  (true,[if Q.1 = 0 then 2 else 1,3,1,2],[])

def graph (dual : Bool) (Q : MatData) (xs : List ℕ) : Notice :=
  let r := Q.1
  let s := Q.2.1
  let merge := fun a b : List ℕ ↦ if dual then b ++ a else a ++ b
  (true,[if dual then 2 else 1,r+2] ++ merge (slice xs 0 r) (slice xs (2*r) s) ++
    merge (slice xs r r) (slice xs (2*r+s) s),[])

def ten (Q : MatData) (x : Bool × List ℕ) : Notice :=
  if x.1 then (true,[3,Q.1+1] ++ entries (full Q),x.2) else (false,[],[])

@[fun_prop] theorem single_fast : Fast single := by unfold single; fun_prop
@[fun_prop] theorem graph_fast (dual : Bool) {f : α → MatData} {g : α → List ℕ}
    (hf : Fast f) (hg : Fast g) : Fast (fun x ↦ graph dual (f x) (g x)) := by
  unfold graph; fun_prop
@[fun_prop] theorem ten_fast {f : α → MatData} {g : α → Bool × List ℕ}
    (hf : Fast f) (hg : Fast g) : Fast (fun x ↦ ten (f x) (g x)) := by
  unfold ten; fun_prop

theorem single_data {e : ℕ} (h : e = 1) (t : ℕ) :
    graphData t (oneEdge e) = [t,3,1,2] := by subst e; rfl

theorem small_case (u : Routines) (p : Palette) (live : Live ls b N) (hn : b.size = 1) :
    ∃ a : Offer b, single (table b.B) = notice b a ∧ ∀ E i j, i ≤ j → Answer u ls b N p a E i j := by
  by_cases z : b.r = 0
  · refine ⟨some (.cographic _ (oneEdge _),p),?_,fun _ _ _ le ↦
      ⟨show 2 ≤ b.size+1 by omega,fun _ _ ↦ rfl,single_zero live hn z,trivial,
        fun _ _ ↦ .inl ⟨hn,le,_,one_loopless,.inl ⟨z,rfl⟩⟩⟩⟩
    simp only [notice,payload,tag,single,single_data hn,show (table b.B).1 = 0 from z,if_true]
  · have h1 : b.r = 1 := by unfold Node.size at hn; omega
    refine ⟨some (.graphic _ (oneEdge _),p),?_,fun _ _ _ le ↦
      ⟨show 2 ≤ b.size+1 by omega,fun _ _ ↦ rfl,single_one live hn h1,trivial,
        fun _ _ ↦ .inl ⟨hn,le,_,one_loopless,.inr ⟨h1,rfl⟩⟩⟩⟩
    simp only [notice,payload,tag,single,single_data hn,if_neg (show (table b.B).1 ≠ 0 from z)]

theorem slices (a b c d : List ℕ) (r s : ℕ) (ha : a.length = r) (hb : b.length = r)
    (hc : c.length = s) (hd : d.length = s) :
    let x := a ++ b ++ c ++ d
    slice x 0 r = a ∧ slice x r r = b ∧ slice x (2*r) s = c ∧ slice x (2*r+s) s = d := by
  refine ⟨?_,?_,?_,?_⟩
  · simpa [List.append_assoc,ha] using slice_eq [] a (b++c++d)
  · simpa [List.append_assoc,ha,hb] using slice_eq a b (c++d)
  · simpa [ha,hb,hc,two_mul] using slice_eq (a++b) c d
  · simpa [ha,hb,hc,hd,two_mul,Nat.add_assoc] using slice_eq (a++b++c) d []

variable {r s : ℕ}

theorem graph_eq (B : Mat ℤ r s) (T : TreePaths.TreeEdges r) (P : TreePaths.ColumnPairs r s) :
    let xs := Net.endList (some (T,P))
    graph false (table B) xs = (true,graphData 1 (appendGraph T P),[]) ∧
    graph true (table B) xs = (true,graphData 2 (appendGraph P T),[]) ∧
    xs.length = r+r+s+s := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := slices (numbers (index T.tail)) (numbers (index T.head))
    (numbers (index P.tail)) (numbers (index P.head)) r s
    (by simp [numbers,index]) (by simp [numbers,index]) (by simp [numbers,index]) (by simp [numbers,index])
  have e {m : ℕ} (a : Fin r → Fin m) (b : Fin s → Fin m) :
      numbers (index (Fin.addCases a b)) = numbers (index a) ++ numbers (index b) := by
    rw [join_index,numbers,List.map_append]; rfl
  have f {m : ℕ} (a : Fin s → Fin m) (b : Fin r → Fin m) :
      numbers (index (Fin.addCases a b)) = numbers (index a) ++ numbers (index b) := by
    rw [join_index,numbers,List.map_append]; rfl
  simp only [graph,table,Net.endList,h₁,h₂,h₃,h₄,graphData,appendGraph,↓reduceIte,e,f]
  simp [numbers,index,Nat.add_assoc]

variable {E : Execution} {a i j k : ℕ}

theorem primal (live : Live S.links b N) (lab : S.labelling n) (hb : b.bag ∈ S.bags)
    (hn : 2 ≤ b.size) (red : Reduced N) (T : TreePaths.TreeEdges b.r) (P : TreePaths.ColumnPairs b.r b.s)
    (valid : Net.Valid b.B (some (T,P))) (v : Net.View u b.B (some (T,P)) E i j) :
    Answer u S.links b N p (some (.graphic _ (appendGraph T P),p)) E i j := by
  have gd := graphic_display live.2.1 red.1 hn valid.1 valid.2
  refine ⟨show b.r+1 ≤ b.size+1 by unfold Node.size; omega,fun _ _ ↦ rfl,
    graphic_ok live lab hb gd,trivial,fun o _ ↦ .inr ⟨hn,j,le_rfl,?_⟩⟩
  apply NetworkTest.lift v le_rfl le_rfl
  · rintro X Y _ _ h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
    exact ⟨gd,rfl⟩
  · simp

theorem dual (live : Live S.links b N) (hn : 2 ≤ b.size) (red : Reduced N)
    (T : TreePaths.TreeEdges b.s) (P : TreePaths.ColumnPairs b.s b.r)
    (ng : ¬TreePaths.Realizable b.B) (valid : Net.Valid (-b.B.transpose) (some (T,P)))
    (v : Net.View u b.B none E a i) (ij : i ≤ j)
    (w : Net.View u (-b.B.transpose) (some (T,P)) E i j) :
    Answer u S.links b N p (some (.cographic _ (appendGraph P T),p)) E a j := by
  obtain ⟨rep,hg,_⟩ := (TableauTests.main.2.2.1.2 _ _ b.B live.1).2.2.2.2 N live.2.1
  have gd := cographic_display rep red.1 hn valid.1 valid.2
  refine ⟨show b.s+1 ≤ b.size+1 by unfold Node.size; omega,fun _ _ ↦ rfl,
    cographic_ok live red hn (mt hg.mp ng) gd,trivial,fun o _ ↦ .inr ⟨hn,i,ij,?_⟩⟩
  apply NetworkTest.lift v le_rfl le_rfl (by simp)
  intro _ _
  refine ⟨j,le_rfl,?_⟩
  apply NetworkTest.lift w le_rfl le_rfl
  · rintro X Y _ _ h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
    exact ⟨gd,rfl⟩
  · simp

noncomputable def endOffer (b : Node) (p : Palette) : Option (Fin b.size → Fin 10) → Offer b
  | none => none
  | some cls => some (.matrix _ (tableau b.B),charge p b cls)

theorem ten_eq (b : Node) (p : Palette) (result : Option (Fin b.size → Fin 10)) :
    ten (table b.B) (Ten.output result) = notice b (endOffer b p result) := by
  cases result with
  | none => rfl
  | some cls =>
    simp only [Ten.output,ten,if_true,endOffer,notice,payload,tag,full_eq]
    exact congrArg (fun xs ↦ (true,[3,b.r+1] ++ entries (table (tableau b.B)),index xs))
      (charge_classes p b cls).symm

theorem par_of_test {cls} (test : R10Test u E j k N (some cls)) : ParallelR10 N cls := by
  obtain ⟨S,_,_,_,_,_,h⟩ := test
  split at h
  · obtain ⟨_,_,_,par,_⟩ := h; exact par
  contradiction

theorem finalCase (live : Live S.links b N) (lab : S.labelling n) (hb : b.bag ∈ S.bags)
    (hn : 2 ≤ b.size) (v : Net.View u b.B none E a i)
    (w : Net.View u (-b.B.transpose) none E i j)
    (ij : i ≤ j) (jk : j ≤ k) {res} (test : R10Test u E j k N res) :
    Answer u S.links b N p (endOffer b p res) E a k := by
  have go (o : Output) (answer : Option Bag)
      (ha : match res with
        | none => answer = none
        | some cls => answer = some b.bag ∧ o.HasClasses b cls) :
      Dispatch u E o a k b N answer := by
    refine .inr ⟨hn,i,ij.trans jk,?_⟩
    apply NetworkTest.lift v le_rfl le_rfl (by simp)
    intro _ _
    refine ⟨j,jk,?_⟩
    apply NetworkTest.lift w le_rfl le_rfl (by simp)
    exact fun _ _ ↦ ⟨res,test,by cases res <;> exact ha⟩
  cases res with
  | none => exact fun o ↦ go o none rfl
  | some cls =>
    have par := par_of_test test
    refine ⟨show b.r ≤ b.size by unfold Node.size; omega,fun i hi ↦ ?_,matrix_ok live lab hb par,
      charge_track live lab hb par p,?_⟩
    · simp [charge,hi]
    · intro o has
      refine go o _ ⟨rfl,?_⟩
      simpa only [charge_classes] using has b rfl

def netExit (dual : Bool) (f : α → MatData) (cont : Notice × α → Word)
    (y : List ℕ × α) :=
  if y.1.length = 0 then true::raw y.2 else false::cont (graph dual (f y.2) y.1,y.2)

def chooseStart (f : α → MatData) (cont : Notice × α → Word) (x : α) :=
  if (f x).1+(f x).2.1 = 1 then false :: cont (single (f x),x) else true :: raw x

@[fun_prop] theorem netExit_fast (dual : Bool) {f : α → MatData} {cont : Notice × α → Word}
    (hf : Fast f) (hc : Fast cont) : Fast (netExit dual f cont) := by unfold netExit; fun_prop

@[fun_prop] theorem chooseStart_fast {f : α → MatData} {cont : Notice × α → Word}
    (hf : Fast f) (hc : Fast cont) : Fast (chooseStart f cont) := by unfold chooseStart; fun_prop

def Decides (u : Routines) (f : α → MatData) (cont : Notice × α → Word)
    (prog : Program) (B : Rate) : Prop :=
  OracleFree prog ∧ ∀ x n (S : SumTree) (b : Node) (N : Matroid (Fin b.size)) (p : Palette),
    f x = table b.B → Live S.links b N → S.labelling n → b.bag ∈ S.bags → Reduced N →
    ∃ a, Action u.width prog (raw x) (cont (notice b a,x)) (B.eval (raw x).length)
      (Answer u S.links b N p a)

def branchFee (a b : Rate) := 1+a+(5+(b+1))

theorem branch_more {a b : Rate} {m n k : ℕ} (hm : m ≤ a.eval k) (hn : n ≤ b.eval k) :
    1+m+(5+n) ≤ (branchFee a b).eval k := by
  change _ ≤ 1+a.eval k+(5+(b.eval k+1)); omega

theorem branch_leave {a b : Rate} {m k : ℕ} (hm : m ≤ a.eval k) :
    1+m+(5+1) ≤ (branchFee a b).eval k := by
  change _ ≤ 1+a.eval k+(5+(b.eval k+1)); omega

set_option maxHeartbeats 1600000 in
theorem dispatch {c d} (net : Net.CallsFit u c d) {f : α → MatData} (hf : Fast f)
    {cont : Notice × α → Word} (hc : Fast cont) :
    ∃ prog B, Decides u f cont prog B := by
  let g := fun x ↦ transposed (f x)
  obtain ⟨v,V,hv,beginning⟩ := pureCode u.width (chooseStart_fast hf hc)
  obtain ⟨l,L,hl,left⟩ := Net.test net hf (netExit_fast false hf hc)
  have hg : Fast g := by unfold g; fun_prop
  obtain ⟨q,Q,hq,right⟩ := Net.test net hg (netExit_fast true hg hc)
  obtain ⟨t,D,ht,last⟩ := Ten.test u (f := fun x ↦ full (f x)) (by fun_prop)
    (cont := fun y ↦ cont (ten (f y.2) y.1,y.2)) (by fun_prop)
  let second := q.seq (switch t .skip)
  let big := l.seq (switch second .skip)
  refine ⟨v.seq (switch big .skip),branchFee V (branchFee L (branchFee Q D)),
    ⟨hv,switch_free ⟨hl,switch_free ⟨hq,switch_free ht trivial⟩ trivial⟩ trivial⟩,?_⟩
  intro x n S b N p eq live lab hb red
  have enter := beginning x
  rw [chooseStart,eq] at enter
  by_cases only : b.size = 1
  · obtain ⟨ans,he,ans_ok⟩ := small_case u p live only
    rw [if_pos (show (table b.B).1+(table b.B).2.1 = 1 from only),he] at enter
    exact ⟨ans,((enter.leave big).map (fun E i j h _ ↦ ans_ok E i j h.le)).mono (branch_leave le_rfl)⟩
  have hn : 2 ≤ b.size := by have := live.2.2.1; omega
  rw [if_neg (show (table b.B).1+(table b.B).2.1 ≠ 1 from only)] at enter
  suffices hbig : ∃ a, Action u.width big (raw x) (cont (notice b a,x))
      ((branchFee L (branchFee Q D)).eval (raw x).length) (Answer u S.links b N p a) by
    obtain ⟨a,run⟩ := hbig
    exact ⟨a,(enter.pre (switched (b := true) run)).mono (branch_more le_rfl le_rfl)⟩
  obtain ⟨tn,td,_⟩ := TableauTests.main.2.2.1.2 _ _ b.B live.1
  obtain ⟨a,ok,pr⟩ := left x _ _ b.B tn eq
  cases a with
  | some v =>
    obtain ⟨T,P⟩ := v
    have h := graph_eq b.B T P
    have ne : (Net.endList (some (T,P))).length ≠ 0 := by rw [h.2.2]; unfold Node.size at hn; omega
    rw [netExit,if_neg ne,eq,h.1] at pr
    refine ⟨some (.graphic _ (appendGraph T P),p),?_⟩
    exact ((pr.leave second).map (fun _ _ _ _ v ↦ primal live lab hb hn red T P ok v)).mono
      (branch_leave le_rfl)
  | none =>
    change Action _ _ _ (true::raw x) _ _ at pr
    have he : g x = table (-b.B.transpose) := by unfold g; rw [eq,transposed_eq]
    obtain ⟨a,ok',du⟩ := right x _ _ _ td he
    cases a with
    | some v =>
      obtain ⟨T,P⟩ := v
      have h := graph_eq (-b.B.transpose) T P
      have ne : (Net.endList (some (T,P))).length ≠ 0 := by rw [h.2.2]; unfold Node.size at hn; omega
      rw [netExit,if_neg ne,he,h.2.1] at du
      refine ⟨some (.cographic _ (appendGraph P T),p),?_⟩
      have seq := pr.more (du.leave t)
      refine Action.mono (seq.map ?_) (branch_more le_rfl (branch_leave le_rfl))
      rintro E i j _ ⟨a,_,aj,v,w⟩
      exact dual live hn red T P ok ok' v aj w
    | none =>
      change Action _ _ _ (true::raw x) _ _ at du
      have many : 2 ≤ N.E.ncard := by rw [live.2.1.1,ncard_univ,Nat.card_fin]; exact hn
      obtain ⟨res,z⟩ := last x _ _ (tableau b.B) N
        ⟨live.1,live.2.1,red,many,_,_,live.1,live.2.1.2⟩ (by dsimp; rw [eq,full_eq])
      dsimp only at z
      rw [eq,ten_eq b p] at z
      refine ⟨endOffer b p res,?_⟩
      have seq := pr.more (du.more z)
      refine Action.mono (seq.map ?_) (branch_more le_rfl (branch_more le_rfl le_rfl))
      rintro E i j _ ⟨a,_,_,v,k,ak,kj,w,test⟩
      exact finalCase live lab hb hn v w ak kj test

end Basic

/-! ### Executing tableau normalization -/

namespace Data
open IntegerTape SignedSums FastCode
open private Cell Grid grid fast_grid pack GroupOptimization.SignedSums.Algorithm.cell map_range finite_fast
  GroupOptimization.SignedSums.Algorithm.val normalized filter_ids ids ord key GroupOptimization.SignedSums.Algorithm.table
  from GroupOptimization.TU.SignedFactorization

variable {α β : Type} [Wire α] [Wire β] {r n : ℕ} {A : Mat ℤ r n}

def canon (c : Cell) := pack (GroupOptimization.SignedSums.Algorithm.val c)

@[fun_prop] theorem canon_fast : Fast canon := finite_fast _

def allCols (Q : MatData) := scan Q (List.replicate Q.2.1 true)
def rows (Q : MatData) := used (allCols Q) (normalized (allCols Q))
def pivots (Q : MatData) := (rows Q).map fun i ↦ (normalized (allCols Q)).1.getD i 0 - 1
def remain (Q : MatData) :=
  (List.range Q.2.1).filter fun i ↦ !decide (i ∈ pivots Q)
def ordering (Q : MatData) := pivots Q ++ remain Q

def reduceGrid (Q : MatData) : MatData :=
  ((rows Q).length,(remain Q).length,(rows Q).map fun i ↦
    (remain Q).map fun j ↦ canon (GroupOptimization.SignedSums.Algorithm.cell (normalized (allCols Q)).2 i j))

@[fun_prop] theorem allCols_fast : Fast allCols := by unfold allCols; fun_prop
@[fun_prop] theorem rows_fast : Fast rows := by unfold rows; fun_prop
@[fun_prop] theorem pivots_fast : Fast pivots := by unfold pivots; fun_prop
@[fun_prop] theorem remain_fast : Fast remain := by unfold remain; fun_prop
@[fun_prop] theorem ordering_fast : Fast ordering := by unfold ordering; fun_prop
@[fun_prop] theorem reduceGrid_fast : Fast reduceGrid := by unfold reduceGrid; fun_prop

theorem allCols_eq (A : Mat ℤ r n) : allCols (table A) = IO.packet A Finset.univ := by
  rw [allCols,← scan_eq]
  simp [table,bits,List.ofFn_const]

theorem rows_eq (A : Mat ℤ r n) : rows (table A) = ids (active A Finset.univ) := by
  rw [rows,allCols_eq,used_eq]

theorem pivots_eq (A : Mat ℤ r n) : pivots (table A) = index (pivotAt A Finset.univ) := by
  rw [pivots,rows_eq,ids,List.map_ofFn,allCols_eq]
  rfl

theorem remain_eq (A : Mat ℤ r n) : remain (table A) = index (otherCol A) := by
  rw [remain,pivots_eq]
  change (List.range n).filter _ = ids (remaining A)
  apply filter_ids
  intro i
  apply Bool.eq_iff_iff.mpr
  simp [remaining,index,Fin.val_inj]

theorem ordering_eq (A : Mat ℤ r n) :
    ordering (table A) = index (ordered A) := by
  rw [ordering,pivots_eq,remain_eq]
  exact (join_index (pivotAt A Finset.univ) (otherCol A)).symm

theorem reduceGrid_eq (tu : TotallyUnimodular A) :
    reduceGrid (table A) = table (normalize A tu).block := by
  rw [reduceGrid,rows_eq,remain_eq,allCols_eq]
  simp only [index,ids,List.length_ofFn,List.map_ofFn]
  rfl

def perm {β : Type} (d : β) (xs : List β) (is : List ℕ) :=
  is.map fun i ↦ xs.getD i d

@[fun_prop] theorem perm_fast (d : β) {xs : α → List β} {is : α → List ℕ}
    (hx : Fast xs) (hi : Fast is) : Fast (fun x ↦ perm d (xs x) (is x)) := by unfold perm; fun_prop

theorem perm_eq (d : β) (xs : Fin n → β) (f : Fin r → Fin n) :
    perm d (List.ofFn xs) (index f) = List.ofFn (xs ∘ f) := by
  simp [perm,index,List.map_ofFn,Function.comp_def,get_ofFn]

abbrev Pending := ℕ × MatData × List ℕ × Word
def node (b : Node) : Pending := (b.id,table b.B,List.ofFn b.label,List.ofFn b.neg)

def arrange (id : ℕ) (Q : MatData) (label : List ℕ) (neg : Word) : Pending :=
  (id,reduceGrid Q,perm 0 label (ordering Q),perm false neg (ordering Q))

@[fun_prop] theorem arrange_fast {id : α → ℕ} {Q : α → MatData} {l : α → List ℕ} {b : α → Word}
    (hi : Fast id) (hq : Fast Q) (hl : Fast l) (hb : Fast b) :
    Fast (fun x ↦ arrange (id x) (Q x) (l x) (b x)) := by unfold arrange; fun_prop

theorem arrange_eq (id : ℕ) (tu : TotallyUnimodular A) (l : Fin n → ℕ) (z : Fin n → Bool) :
    arrange id (table A) (List.ofFn l) (List.ofFn z) = node ((normalize A tu).node id l z) := by
  rw [arrange,reduceGrid_eq tu,ordering_eq,perm_eq,perm_eq]; rfl

def origin (Q : MatData) := arrange 0 Q (List.range Q.2.1) (List.replicate Q.2.1 false)
@[fun_prop] theorem origin_fast : Fast origin := by unfold origin; fun_prop

theorem origin_eq (tu : TotallyUnimodular A) : origin (table A) = node (root (normalize A tu)) := by
  have eq : List.ofFn (@Fin.val n) = List.range n := by apply List.ext_getElem <;> simp
  simpa [origin,table,List.ofFn_const,eq,root] using
    arrange_eq 0 tu Fin.val (fun _ ↦ false)

open private asRows qval factorRows blocks fast_blocks twoGrids fast_twoGrids grids_two
  threeGrids fast_threeGrids grids_three from GroupOptimization.TU.SignedFactorization

def selectIds (x : Word) := (List.range x.length).filter (fun i ↦ x.getD i false)

@[fun_prop] theorem selectIds_fast : Fast selectIds := by unfold selectIds; fun_prop

theorem select_eq (X : Finset (Fin n)) : selectIds (bits (X : Set (Fin n))) = ids X := by
  rw [selectIds,show (bits (X : Set (Fin n))).length = n by simp [bits]]
  apply filter_ids
  intro i
  rw [bit_at]
  simp

def sideOrd (X : Finset (Fin n)) (s : ℕ) : Fin (X.card+s) ≃ (↥X ⊕ Fin s) :=
  finSumFinEquiv.symm.trans (((X.orderIsoOfFin rfl).toEquiv).sumCongr (Equiv.refl _))

def sideMat {X : Finset (Fin n)} {s : ℕ} (F : Factor X s) :=
  F.matrix.submatrix id (sideOrd X s)

def fromRows (m : ℕ) (g : Grid) : MatData := (g.length,m,g.map (List.map canon))

@[fun_prop] theorem fromRows_fast {m : α → ℕ} {g : α → Grid}
    (hm : Fast m) (hg : Fast g) : Fast (fun x ↦ fromRows (m x) (g x)) := by
  unfold fromRows; fun_prop

theorem sideCols {J : Type} {s : ℕ} (X : Finset (Fin n)) (f : (↥X ⊕ Fin s) → J) :
    List.ofFn (f ∘ sideOrd X s) =
      (List.ofFn fun i ↦ f (.inl (ord X i))) ++ (List.ofFn fun j ↦ f (.inr j)) := by
  rw [List.ofFn_add]
  have eq (i : Fin X.card) : finSumFinEquiv.symm (Fin.castLE (Nat.le_add_right X.card s) i) =
      Sum.inl i := finSumFinEquiv_symm_apply_castAdd i
  simp [sideOrd,eq,ord]

theorem fromRows_eq {s : ℕ} {X : Finset (Fin n)} (F : Factor X s) {g : Grid}
    (h : asRows g = factorRows F) : fromRows (X.card+s) g = table (sideMat F) := by
  have hr : g.length = F.rows := by simpa [asRows,factorRows] using congrArg List.length h
  let read := fun q : ℚ ↦ pack q.num
  have eq : g.map (List.map canon) = (factorRows F).map (List.map read) := by
    rw [← h]
    simp [asRows,List.map_map,Function.comp_def,read,qval,canon]
  rw [fromRows,hr,eq,table]
  simp only [factorRows,List.map_ofFn,Function.comp_def,List.map_append,read,Rat.num_intCast]
  congr 2
  apply congrArg List.ofFn
  funext i
  exact (sideCols X (fun j ↦ pack (F.matrix i j))).symm

def project (Q : MatData) (x : Word) : MatData :=
  (Q.1,(selectIds x).length,
    (List.range Q.1).map fun i ↦ (selectIds x).map (GroupOptimization.SignedSums.Algorithm.cell Q.2.2 i))

@[fun_prop] theorem project_fast {Q : α → MatData} {x : α → Word} (hq : Fast Q) (hx : Fast x) :
    Fast (fun y ↦ project (Q y) (x y)) := by unfold project; fun_prop

theorem project_eq (A : Mat ℤ r n) (X : Finset (Fin n)) :
    project (table A) (bits (X : Set (Fin n))) = table (sideMat (direct A X)) := by
  rw [project,select_eq,ids,List.length_ofFn,map_range]
  conv => rhs; unfold table
  congr 2
  apply congrArg List.ofFn
  funext i
  have e := sideCols (s := 0) X (fun j ↦ pack ((direct A X).matrix i j))
  rw [List.ofFn_zero,List.append_nil] at e
  rw [List.map_ofFn]
  simp only [Function.comp_def]
  refine Eq.trans ?_ e.symm
  exact congrArg List.ofFn (funext fun j ↦ cell_at A i (ord X j).val)

def splitGrids (h : ℕ) (x : IO.Packet) :=
  if h = 1 then twoGrids (blocks x) else threeGrids (blocks x)

@[fun_prop] theorem splitGrids_fast {h : α → ℕ} {x : α → IO.Packet}
    (hh : Fast h) (hx : Fast x) : Fast (fun y ↦ splitGrids (h y) (x y)) := by
  have ht := fast_twoGrids
  have hu := fast_threeGrids
  have hv := fast_blocks
  unfold splitGrids; fun_prop

def sidePair (h : ℕ) (Q : MatData) (x : Word) : MatData × MatData :=
  if h=0 then (project Q x,project Q (x.map Bool.not))
  else
    let pair := splitGrids h (scan Q x)
    (fromRows ((selectIds x).length + arity h) pair.1,
     fromRows ((selectIds (x.map Bool.not)).length + arity h) pair.2)

@[fun_prop] theorem arity_fast : Fast arity := by unfold arity; fun_prop

@[fun_prop] theorem sidePair_fast {h : α → ℕ} {Q : α → MatData} {x : α → Word}
    (hh : Fast h) (hq : Fast Q) (hx : Fast x) : Fast (fun y ↦ sidePair (h y) (Q y) (x y)) := by
  unfold sidePair; fun_prop

open BinaryMatroids StarRefinement

variable {b : Node} {N : Matroid (Fin b.size)} {ls : List Link} {a h s : ℕ}
    {X : Finset (Fin b.size)} {atom : Fin b.size → Fin a}

theorem sidePair_eq (live : Live ls b N) (hh : h ≤ 2) (prior : Prior N h)
    (hw : Admissible N atom h X) (he : IsExactSeparation (h+1) N X) :
    ∃ q : Factorization b N h X (arity h),
      sidePair h (table (tableau b.B)) (bits (X : Set (Fin b.size))) =
        (table (sideMat q.L),table (sideMat q.R)) := by
  have ht := table_rows _ live.1
  have ex : (bits (X : Set (Fin b.size))).map Bool.not = bits (↑(Xᶜ) : Set (Fin b.size)) := by
    rw [not_bits,Finset.coe_compl]
  rcases (show h=0 ∨ h=1 ∨ h=2 by omega) with rfl|rfl|rfl
  · have hc : connectivity N X = 0 := Nat.succ.inj he.2
    refine ⟨direct_pair b live.1 live.2.1 X hc,?_⟩
    rw [sidePair,if_pos rfl,ex,project_eq,project_eq]; rfl
  · have two : TwoSeparation N X := ⟨he,hw.2.1.2,hw.2.2.2⟩
    obtain ⟨L,R,hl,hr,tL,tR,sum,ker⟩ := grids_two (X := X) ht live.2.1 two
    obtain ⟨q,l,r⟩ := two_pair (b := b) live.1 live.2.1 tL.1 tR.1 sum ker
    subst L; subst R
    refine ⟨q,?_⟩
    simp only [sidePair,one_ne_zero,↓reduceIte,ex,scan_eq,select_eq,ids,List.length_ofFn,
      splitGrids]
    exact Prod.ext (fromRows_eq _ hl) (fromRows_eq _ hr)
  · have red := prior.2 le_rfl
    have hx := hw.2.1.2
    have hy := hw.2.2.2
    have three : ThreeSeparation N ∅ X :=
      ⟨red.1,fun Z hz _ ↦ red.2 Z hz.1 hz.2.1 hz.2.2,⟨he.1.1,by simp⟩,he,
        hx.trans (rank_card _ _),hy.trans (rank_card _ _),by omega,by omega⟩
    have empty : VirtualSeparators N ∅ := ⟨by simp,by simp⟩
    obtain ⟨L,R,hl,hr,tL,tR,sum,lp,rp,ker⟩ := grids_three (X := X) ht live.2.1 empty three
    obtain ⟨q,l,r⟩ := three_pair (b := b) live.1 live.2.1 tL.1 tR.1 sum lp rp ker
    subst L; subst R
    refine ⟨q,?_⟩
    simp only [sidePair,OfNat.ofNat_ne_zero,↓reduceIte,ex,scan_eq,select_eq,ids,List.length_ofFn,
      splitGrids,show ¬(2:ℕ)=1 by decide]
    exact Prod.ext (fromRows_eq _ hl) (fromRows_eq _ hr)

def child (b : Pending) (x : Word) (Q : MatData) (keys : List ℕ) (flag : Bool) (id : ℕ) :=
  arrange id Q (perm 0 b.2.2.1 (selectIds x) ++ keys)
    (perm false b.2.2.2 (selectIds x) ++ List.replicate keys.length flag)

@[fun_prop] theorem child_fast {b : α → Pending} {x : α → Word} {Q : α → MatData}
    {g : α → List ℕ} (flag : Bool) {id : α → ℕ} (hb : Fast b) (hx : Fast x)
    (hq : Fast Q) (hg : Fast g) (hi : Fast id) :
    Fast (fun y ↦ child (b y) (x y) (Q y) (g y) flag (id y)) := by unfold child; fun_prop

theorem child_eq (L : Factor X s) (tu : TotallyUnimodular L.matrix)
    (g : Fin s ↪ ℕ) (flag : Bool) (id : ℕ) :
    child (node b) (bits (X : Set (Fin b.size))) (table (sideMat L)) (List.ofFn g) flag id =
      node (newNode b L tu g flag id) := by
  have t : TotallyUnimodular (sideMat L) := tu.submatrix _ _
  let label := sideLab b X g
  let neg := sideNeg b X s flag
  have l : perm 0 (List.ofFn b.label) (ids X) ++ List.ofFn g =
      List.ofFn (label ∘ sideOrd X s) := by
    rw [sideCols]
    simp [perm,ids,List.map_ofFn,Function.comp_def,get_ofFn,label,sideLab]
  have z : perm false (List.ofFn b.neg) (ids X) ++ List.replicate s flag =
      List.ofFn (neg ∘ sideOrd X s) := by
    rw [sideCols]
    simp [perm,ids,List.map_ofFn,Function.comp_def,get_ofFn,neg,sideNeg,List.ofFn_const]
  rw [child,select_eq,List.length_ofFn]
  change arrange id _ (_ ++ _) (_ ++ _) = _
  rw [show (node b).2.2.1 = List.ofFn b.label from rfl,
    show (node b).2.2.2 = List.ofFn b.neg from rfl,l,z,arrange_eq id t]
  rfl

end Data

/-! ### Stages and the routing computation -/

namespace Machine
open IntegerTape StarRefinement Data Driver FastCode Basic
open private map_range ids ord filter_ids from GroupOptimization.TU.SignedFactorization
variable {α : Type} [Wire α]

@[fun_prop] theorem max_fast {f g : α → ℕ} (hf : Fast f) (hg : Fast g) :
    Fast (fun x ↦ max (f x) (g x)) := by
  simp only [max_def]; fun_prop

theorem fold_range (xs : List ℕ) (a : ℕ) :
    (xs.foldl max a = a ∨ xs.foldl max a ∈ xs) ∧ a ≤ xs.foldl max a ∧
    ∀ b ∈ xs, b ≤ xs.foldl max a := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨top,le,rest⟩ := ih (max a x)
    rw [List.foldl_cons]
    have := le_max_left a x
    have := le_max_right a x
    refine ⟨?_,by omega,?_⟩
    · rcases top with h|h
      · rw [h]
        rcases le_total a x with lt|lt
        · rw [max_eq_right lt]; exact .inr List.mem_cons_self
        · rw [max_eq_left lt]; exact .inl rfl
      exact .inr (.tail _ h)
    · intro b hb
      rcases List.mem_cons.mp hb with rfl|h
      · omega
      exact rest b h

@[fun_prop] theorem next_fast : Fast nextLabel := by
  let top := fun xs : List ℕ ↦
    ((0::xs).filter (fun i ↦ !(xs.any (fun j ↦ decide (i<j))))).getD 0 0 + 1
  have eq : nextLabel = top := by
    funext xs
    let k := xs.foldl max 0
    change k+1 = _
    have spec : ∀ i, i ∈ (0::xs).filter (fun i ↦ !(xs.any (fun j ↦ decide (i<j)))) ↔ i=k := by
      intro i
      have e := fold_range xs 0
      simp only [List.mem_filter,List.mem_cons,Bool.not_eq_true',List.any_eq_false,
        decide_eq_true_eq,decide_eq_false_iff_not,not_lt]
      constructor
      · rintro ⟨hi,up⟩
        apply le_antisymm
        · exact hi.elim (fun h ↦ h ▸ e.2.1) (fun h ↦ e.2.2 i h)
        exact e.1.elim (fun h ↦ le_trans (le_of_eq h) (Nat.zero_le _)) (up _)
      · rintro rfl
        exact ⟨e.1,e.2.2⟩
    unfold top
    generalize (0::xs).filter _ = ys at spec ⊢
    cases ys with
    | nil => exact (List.not_mem_nil ((spec k).mpr rfl)).elim
    | cons x xs => exact congrArg Nat.succ ((spec x).mp List.mem_cons_self).symm
  rw [eq]
  unfold top
  fun_prop

abbrev Edge := ℕ × ℕ × ℕ × List ℕ
abbrev Closed := ℕ × List ℕ × List ℕ
abbrev Work := ℕ × List Pending × List Closed × List Edge

def edge (l : Link) : Edge := (l.id,l.left,l.right,l.keys)
def done (p : Palette) (b : Bag) : Closed := (b.id,bag b,tag p b.id b.rep)
def state (n : ℕ) (p : Palette) (w : Stage) : Work :=
  (n,w.pending.map node,w.closed.map (done p),w.links.map edge)

def top (x : Work) : Pending := x.2.1.getD 0 (0,(0,0,[]),[],[])
def tab (x : Work) := (top x).2.1

def newId (x : Work) :=
  nextLabel (x.2.1.map Prod.fst ++ x.2.2.1.map Prod.fst)
def newEdge (x : Work) := nextLabel (x.2.2.2.map Prod.fst)
def newKeys (x : Work) (h : ℕ) := (List.range (arity h)).map fun j ↦
  max x.1 (nextLabel (x.2.2.2.flatMap (fun l ↦ l.2.2.2))) + j

def misses (b : Pending) (cut : Word) (l : Edge) :=
  (List.range b.2.2.1.length).any (fun i ↦
    decide (b.2.2.1.getD i 0 ∈ l.2.2.2) && !cut.getD i false)

def redirect (b : Pending) (cut : Word) (id : ℕ) (l : Edge) : Edge :=
  let act := fun i ↦ if decide (i=b.1) && misses b cut l then id else i
  (l.1,act l.2.1,act l.2.2.1,l.2.2.2)

def split (x : Work) (h : ℕ) (cut : Word) : Work :=
  let b := top x
  let y := sidePair h (full (tab x)) cut
  let fresh := newKeys x h
  let j := newId x
  let l := (newEdge x,b.1,j,fresh)
  let c := child b cut y.1 fresh false b.1
  let d := child b (cut.map Bool.not) y.2 fresh true j
  (x.1,c::d::x.2.1.tail,x.2.2.1,l::x.2.2.2.map (redirect b cut j))

@[fun_prop] theorem top_fast : Fast top := by unfold top; fun_prop
@[fun_prop] theorem tab_fast : Fast tab := by unfold tab; fun_prop
@[fun_prop] theorem newId_fast : Fast newId := by unfold newId; fun_prop
@[fun_prop] theorem newEdge_fast : Fast newEdge := by unfold newEdge; fun_prop
@[fun_prop] theorem newKeys_fast {x : α → Work} {h : α → ℕ} (hx : Fast x) (hh : Fast h) :
    Fast (fun y ↦ newKeys (x y) (h y)) := by unfold newKeys; fun_prop
@[fun_prop] theorem misses_fast {b : α → Pending} {x : α → Word} {l : α → Edge}
    (hb : Fast b) (hx : Fast x) (hl : Fast l) :
    Fast (fun y ↦ misses (b y) (x y) (l y)) := by unfold misses; fun_prop
@[fun_prop] theorem redirect_fast {b : α → Pending} {x : α → Word} {id : α → ℕ} {l : α → Edge}
    (hb : Fast b) (hx : Fast x) (hi : Fast id) (hl : Fast l) :
    Fast (fun y ↦ redirect (b y) (x y) (id y) (l y)) := by unfold redirect; dsimp only; fun_prop

@[fun_prop] theorem split_fast {x : α → Work} {h : α → ℕ} {m : α → Word}
    (hx : Fast x) (hh : Fast h) (hm : Fast m) :
    Fast (fun y ↦ split (x y) (h y) (m y)) := by unfold split; fun_prop

variable {n a h : ℕ} {b : Node} {N : Matroid (Fin b.size)} {X : Finset (Fin b.size)}
  {p q : Palette} {rest : List Node} {closed : List Bag} {ls : List Link}
  {S : SumTree}

theorem misses_eq (l : Link) :
    misses (node b) (bits (X : Set (Fin b.size))) (edge l) = true ↔ ¬ goes b X l := by
  simp only [misses,List.any_eq_true,List.mem_range,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true']
  simp only [node,List.length_ofFn,edge]
  constructor
  · rintro ⟨i,hi,inL,out⟩ hs
    let j : Fin b.size := ⟨i,hi⟩
    change (List.ofFn b.label).getD j.val 0 ∈ l.keys at inL
    rw [get_ofFn] at inL
    have hj : j ∈ X := hs inL
    have hx := bit_at (X : Set (Fin b.size)) j
    rw [hx] at out
    have h' : j ∉ X := by simpa using out
    exact h' hj
  · intro h
    obtain ⟨i,hi,hn⟩ := Set.not_subset.mp h
    exact ⟨i.val,i.isLt,by rw [get_ofFn]; exact hi,by rw [bit_at]; simpa using hn⟩

theorem redirect_eq (j : ℕ) (l : Link) :
    redirect (node b) (bits (X : Set (Fin b.size))) j (edge l) = edge (route b X j l) := by
  unfold redirect route send
  simp only [Bool.and_eq_true,decide_eq_true_eq,misses_eq]
  rfl

theorem newKeys_eq (w : Stage) (h : ℕ) (p : Palette) (n : ℕ) :
    newKeys (state n p w) h = List.ofFn (keys n w.links (arity h)) := by
  simp only [newKeys,state,List.flatMap_map,Function.comp_def,edge,map_range]
  rfl

theorem newId_eq :
    newId (state n p ⟨b::rest,closed,ls⟩) = nextId b (rest.map Node.bag ++ closed) := by
  simp only [newId,state,nextId,List.map_append,List.map_cons,List.map_map,List.cons_append,
    Function.comp_def]
  rfl

theorem newEdge_eq (w : Stage) (p : Palette) (n : ℕ) :
    newEdge (state n p w) = nextLabel (w.links.map Link.id) := by
  simp only [newEdge,state,List.map_map,Function.comp_def]
  rfl

theorem top_eq : top (state n p ⟨b::rest,closed,ls⟩) = node b := rfl
theorem tab_eq : tab (state n p ⟨b::rest,closed,ls⟩) = table b.B := rfl

theorem split_eq (f : Factorization b N h X (arity h)) (n : ℕ) (p : Palette)
    (rest : List Node) (closed : List Bag) (ls : List Link)
    (eq : sidePair h (table (BinaryMatroids.tableau b.B)) (bits (X : Set (Fin b.size))) =
      (table (sideMat f.L),table (sideMat f.R))) :
    split (state n p ⟨b::rest,closed,ls⟩) h (bits (X : Set (Fin b.size))) =
      state n p (f.step n rest closed ls) := by
  have ex : (bits (X : Set (Fin b.size))).map Bool.not = bits (↑(Xᶜ) : Set (Fin b.size)) := by
    rw [not_bits,Finset.coe_compl]
  simp only [split,top_eq,tab_eq,full_eq,eq,newKeys_eq,newId_eq,newEdge_eq,ex]
  rw [child_eq f.L f.left.1,child_eq f.R f.right.1]
  simp only [Factorization.step,state,fork,after,List.map_cons,List.tail_cons,List.map_map,
    Function.comp_def,redirect_eq]
  rfl

def close (x : Work) (v : Notice) : Work :=
  let b := top x
  let tail := (b.1,prefixData b.1 b.2.2.1 b.2.2.2 ++ v.2.1,v.2.2)
  (x.1,x.2.1.tail,tail::x.2.2.1,x.2.2.2)

@[fun_prop] theorem prefixData_fast {id : α → ℕ} {l : α → List ℕ} {sg : α → Word}
    (hi : Fast id) (hl : Fast l) (hs : Fast sg) :
    Fast (fun y ↦ prefixData (id y) (l y) (sg y)) := by unfold prefixData; fun_prop

@[fun_prop] theorem close_fast {x : α → Work} {v : α → Notice} (hx : Fast x) (hv : Fast v) :
    Fast (fun y ↦ close (x y) (v y)) := by unfold close; fun_prop

theorem close_eq (d : Display b.size)
    (topo : (Stage.mk (b::rest) closed ls).tree.topology)
    (copy : ∀ i, i ≠ b.id → q i = p i) :
    close (state n p ⟨b::rest,closed,ls⟩) (notice b (some (d,q))) =
      state n q ⟨rest,b.display d::closed,ls⟩ := by
  have hp : closed.map (done p) = closed.map (done q) := by
    apply List.map_congr_left
    intro a ha
    have ne : a.id ≠ b.id := by
      intro e
      apply (List.nodup_cons.mp topo.2.1).1
      change b.id ∈ List.map Bag.id (rest.map Node.bag ++ closed)
      rw [← e]
      exact List.mem_map_of_mem (List.mem_append_right _ ha)
    unfold done tag
    cases a.rep <;> simp [copy _ ne]
  simp only [close,top_eq,state,List.map_cons,List.tail_cons,hp]
  rfl

def together (x : Work) (i j : ℕ) :=
  let b := top x
  decide (i=j) || x.2.2.2.any fun l ↦
    (decide (b.1=l.2.1) || decide (b.1=l.2.2.1)) && decide (l.2.2.2.length=3) &&
      decide (b.2.2.1.getD i 0 ∈ l.2.2.2) && decide (b.2.2.1.getD j 0 ∈ l.2.2.2)

def reps (x : Work) := (List.range (top x).2.2.1.length).filter fun i ↦
  !((List.range i).any (together x i))

def group (x : Work) (i : ℕ) :=
  (((List.range (reps x).length).filter fun j ↦ together x i ((reps x).getD j 0)) ++ [0]).getD 0 0

def request (x : Work) (h : ℕ) : ScanData :=
  (full (tab x),(List.range (top x).2.2.1.length).map (group x),(reps x).length,h)

@[fun_prop] theorem together_fast {x : α → Work} {i j : α → ℕ}
    (hx : Fast x) (hi : Fast i) (hj : Fast j) :
    Fast (fun y ↦ together (x y) (i y) (j y)) := by unfold together; fun_prop
@[fun_prop] theorem reps_fast : Fast reps := by unfold reps; fun_prop
@[fun_prop] theorem group_fast {x : α → Work} {i : α → ℕ} (hx : Fast x) (hi : Fast i) :
    Fast (fun y ↦ group (x y) (i y)) := by unfold group; fun_prop
@[fun_prop] theorem request_fast (h : ℕ) : Fast (fun x ↦ request x h) := by
  unfold request; fun_prop

def ReadyTop (n : ℕ) (p : Palette) (w : Stage) (b : Node) :=
  ∃ rest, w.pending = b :: rest

theorem together_eq {w : Stage} (ht : ReadyTop n p w b) (i j : Fin b.size) :
    together (state n p w) i j = true ↔ SameAtom b.bag w.links i j := by
  have top' : top (state n p w) = node b := by
    obtain ⟨r,h⟩ := ht
    unfold top state; rw [h]; rfl
  simp only [together,top',Bool.or_eq_true,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq]
  simp [SameAtom,state,node,edge,get_ofFn,Node.bag,Node.display,Link.incident,Link.labels,
    Fin.val_inj,and_assoc]

theorem representative_min (w : Stage) (b : Node) (i : Fin b.size) :
    SameAtom b.bag w.links i (repIndex b.bag w.links i) ∧
    ∀ j, SameAtom b.bag w.links i j → repIndex b.bag w.links i ≤ j :=
  ⟨(Finset.mem_filter.mp (Finset.min'_mem _ _)).2,fun j h ↦
    Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)⟩

def fixedRep (b : Node) (ls : List Link) (i : Fin b.size) := repIndex b.bag ls i = i
noncomputable def initials (b : Node) (ls : List Link) :=
  Finset.univ.filter (fixedRep b ls)

theorem reps_eq {w : Stage} (ht : ReadyTop n p w b) :
    reps (state n p w) = ids (initials b w.links) := by
  have top' : top (state n p w) = node b := by
    obtain ⟨r,h⟩ := ht
    unfold top state; rw [h]; rfl
  rw [reps,top',show (node b).2.2.1.length = b.size by simp [node]]
  apply filter_ids
  intro i
  apply Bool.eq_iff_iff.mpr
  simp only [initials,Finset.mem_filter,Finset.mem_univ,true_and,Bool.not_eq_true',List.any_eq_false,decide_eq_true_eq]
  unfold fixedRep
  have m := representative_min w b i
  constructor
  · intro h
    refine le_antisymm (m.2 _ (.inl rfl)) (le_of_not_gt fun lt ↦ ?_)
    exact h _ (List.mem_range.mpr lt) ((together_eq ht _ _).mpr m.1)
  · intro he j hj hj'
    let k : Fin b.size := ⟨j,(List.mem_range.mp hj).trans i.isLt⟩
    have le := m.2 k ((together_eq ht i k).mp hj')
    rw [he] at le
    exact not_lt.mpr le (List.mem_range.mp hj)

theorem request_eq {w : Stage} (ht : ReadyTop n p w b) (lab : w.tree.labelling n) :
    ∃ (a : ℕ) (u : Fin b.size → Fin a), Atoms b.bag w.links u ∧
      ∀ h, request (state n p w) h = setup (BinaryMatroids.tableau b.B) u h := by
  let S := initials b w.links
  let v : Fin b.size → Fin b.size := repIndex b.bag w.links
  let e := S.orderIsoOfFin rfl
  have spec (i j : Fin b.size) : v i = v j ↔ SameAtom b.bag w.links i j :=
    repIndex_iff (b := b.bag) lab i j
  have mem (i) : v i ∈ S := by
    have he : v (v i) = v i := ((spec i _).mpr (representative_min w b i).1).symm
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,show fixedRep b w.links (v i) from he⟩
  let u := fun i ↦ e.symm ⟨v i,mem i⟩
  have ve (j) : v (e j).val = (e j).val := (Finset.mem_filter.mp (e j).property).2
  have back (j) : u (e j).val = j := by
    apply e.injective
    simp [u,Subtype.ext_iff,ve]
  have gu (i : Fin b.size) :
      group (state n p w) i = (u i).val := by
    rw [group,reps_eq ht]
    apply Ten.first_match
    intro j
    rw [List.mem_filter,show (ids (initials b w.links)).length = S.card by
      simp [ids,S],List.mem_range]
    have test (j : Fin S.card) :
        together (state n p w) i ((ids S).getD j.val 0) = true ↔ j.val = (u i).val := by
      have eq : (ids S).getD j.val 0 = (e j).val.val := get_ofFn _ j 0
      rw [eq,together_eq ht,← spec,ve,Fin.val_inj]
      have ee : (e (u i)).val = v i := congrArg Subtype.val (e.apply_symm_apply _)
      rw [← ee]
      exact ⟨fun he ↦ (e.injective (Subtype.ext he)).symm,fun he ↦ by rw [he]⟩
    constructor
    · rintro ⟨hj,t⟩
      exact (test ⟨j,hj⟩).mp t
    · rintro rfl
      exact ⟨(u i).isLt,(test _).mpr rfl⟩
  refine ⟨S.card,u,⟨fun j ↦ ⟨_,back j⟩,?_⟩,?_⟩
  · intro i j
    change u i = u j ↔ SameAtom b.bag w.links i j
    refine Iff.trans ?_ (spec i j)
    exact ⟨fun eq ↦ congrArg Subtype.val (e.symm.injective eq),fun eq ↦ congrArg e.symm (Subtype.ext eq)⟩
  · have top' : top (state n p w) = node b := by
      obtain ⟨r,h⟩ := ht
      unfold top state; rw [h]; rfl
    intro h
    unfold request Data.setup
    rw [reps_eq ht,tab,top',show (node b).2.1 = table b.B from rfl,
      full_eq,show (node b).2.2.1.length = b.size by simp [node],map_range]
    simp only [index,gu,ids,List.length_ofFn]

    rfl

/-- The two forms of change, retaining the fresh-name policy to
control the lengths of later encodings. -/
inductive Growth (n : ℕ) : Stage → Stage → Prop
  | split {b : Node} {N : Matroid (Fin b.size)} {h X} {rest closed ls}
      (f : Factorization b N h X (arity h)) (hh : h ≤ 2) :
      Growth n ⟨b::rest,closed,ls⟩ (f.step n rest closed ls)
  | close {b : Node} {rest closed ls} {d : Display b.size} (hd : small d) :
      Growth n ⟨b::rest,closed,ls⟩ ⟨rest,b.display d::closed,ls⟩

open RationalSolve.Uniform (Rate)
open BinaryMatroids

variable {r : Routines} {k : ℕ} {A : Mat ℤ k n} {M : Matroid (Fin n)}
  {prog : Program} {B : Rate} {atom : Fin b.size → Fin a} {w : Stage}

def TakesStep (r : Routines) (A : Mat ℤ k n) (M : Matroid (Fin n))
    (w : Stage) (p : Palette) (prog : Program) (fee : ℕ) : Prop :=
  ∃ v q, Growth n w v ∧ Action r.width prog (raw (state n p w)) (raw (state n q v)) fee
    (fun E lo hi ↦ Transition r E A M lo hi w v p q)

theorem cut_step (ready : Stage.Ready ⟨b::rest,closed,ls⟩ A M p)
    (live : Live ls b N) (ha : Atoms b.bag ls atom) (hh : h ≤ 2) (prior : Prior N h)
    (X : Set (Fin b.size)) {m : ℕ}
    (act : let x := state n p ⟨b::rest,closed,ls⟩
      Action r.width prog (raw x) (raw (split x h (bits X))) m
        (fun E i j ↦ CutVisit r E b N atom h i j X)) :
    TakesStep r A M ⟨b::rest,closed,ls⟩ p prog m := by
  obtain ⟨t,rfl⟩ : ∃ t : Finset (Fin b.size), X = t := ⟨X.toFinset,by simp⟩
  obtain ⟨E,i,j,hit⟩ := act.cert
  obtain ⟨hw,he,_⟩ := hit.facts live.2.1.1 ha.1 hh prior
  obtain ⟨f,hf⟩ := sidePair_eq live hh prior hw he
  dsimp only at act
  rw [split_eq f n p rest closed ls hf] at act
  exact ⟨_,p,.split f hh,act.map (fun _ _ _ lt v ↦ split_transition ready live lt ha v hh prior f)⟩

def onCut (h : ℕ) (y : (Bool × Word) × Work) :=
  if y.1.1 then false::raw (split y.2 h y.1.2) else true::raw y.2

def onDecide (y : Notice × Work) :=
  if y.1.1 then false::raw (close y.2 y.1) else true::raw y.2

def onLast (y : (Bool × Word) × Work) := raw (split y.2 2 y.1.2)

@[fun_prop] theorem onCut_fast (h : ℕ) : Fast (onCut h) := by unfold onCut; fun_prop
@[fun_prop] theorem onDecide_fast : Fast onDecide := by unfold onDecide; fun_prop
@[fun_prop] theorem onLast_fast : Fast onLast := by unfold onLast; fun_prop

def VisitProgram (r : Routines) (prog : Program) (B : Rate) :=
  OracleFree prog ∧ ∀ k n (A : Mat ℤ k n) (M : Matroid (Fin n)) (w : Stage) (p : Palette),
    w.Ready A M p → w.pending ≠ [] →
    TakesStep r A M w p prog (B.eval (raw (state n p w)).length)

open private label_preimage_size from GroupOptimization.TU.StarRefinement in
theorem visit_context (ready : Stage.Ready ⟨b::rest,closed,ls⟩ A M p) :
    ∃ (N : Matroid (Fin b.size)) (a : ℕ) (atom : Fin b.size → Fin a),
      Live ls b N ∧ SearchContext n (Stage.mk (b::rest) closed ls).tree b.bag N atom ∧
      ∀ h, request (state n p ⟨b::rest,closed,ls⟩) h = Data.setup (tableau b.B) atom h := by
  let w : Stage := ⟨b::rest,closed,ls⟩
  obtain ⟨N,live⟩ := ready.1.1.2.1 b List.mem_cons_self
  have lab : w.tree.labelling n := ready.1.1.1.1.2.1
  have hb : b.bag ∈ w.tree.bags := List.mem_cons_self
  obtain ⟨a,u,ha,request⟩ := request_eq (n := n) (p := p) (b := b) ⟨rest,rfl⟩ lab
  refine ⟨N,a,u,live,⟨lab,hb,live.2.1.1,ha,marks_family lab hb live.2.1.1 ?_⟩,request⟩
  exact fun l hl hi ↦ (live.2.2.2 l hl hi).proper live.1 live.2.1 (label_preimage_size lab hb hl hi)

def next (p q : Program) := p.seq (switch q .skip)

theorem next_free {p q} (hp : OracleFree p) (hq : OracleFree q) :
    OracleFree (next p q) := ⟨hp,switch_free hq trivial⟩

variable {x y z : Word} {P Q : Record} {C : Rate} {t : ℕ} {d : Program}

theorem go (h : Action r.width prog x (true::y) (B.eval t) P)
    (g : Action r.width d y z (C.eval t) Q) :
    Action r.width (next prog d) x z ((branchFee B C).eval t) (Then P Q) :=
  (h.more g).mono (branch_more le_rfl le_rfl)

theorem stay (d : Program) (C : Rate) (h : Action r.width prog x (false::y) (B.eval t) P) :
    Action r.width (next prog d) x y ((branchFee B C).eval t) P :=
  (h.leave d).mono (branch_leave le_rfl)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 3000 in
theorem visit {c d e : ℕ} (net : Net.CallsFit r c d) (sfm : ApplyMask.SFM r.sfm r.coeff e)
    (fit : Embed.space r.sfm ≤ r.width) : ∃ prog B, VisitProgram r prog B := by
  obtain ⟨t,T,ht,three⟩ := scans net.1 sfm fit (request_fast 2) onLast_fast
  obtain ⟨v,V,hv,dec⟩ := Basic.dispatch net tab_fast onDecide_fast
  obtain ⟨q,Q,hq,two⟩ := scans net.1 sfm fit (request_fast 1) (onCut_fast 1)
  obtain ⟨z,Z,hz,one⟩ := scans net.1 sfm fit (request_fast 0) (onCut_fast 0)
  refine ⟨next z (next q (next v t)),branchFee Z (branchFee Q (branchFee V T)),
    next_free hz (next_free hq (next_free hv ht)),?_⟩
  rintro k n A M ⟨pending,closed,ls⟩ p ready nonempty
  cases pending with
  | nil => exact (nonempty rfl).elim
  | cons b rest =>
    let w : Stage := ⟨b::rest,closed,ls⟩
    let x := state n p w
    obtain ⟨N,a,atom,live,ctx,eq⟩ := visit_context ready
    have small := ctx.atoms.small ctx.lab ctx.bag
    obtain ⟨ans,first⟩ := one x _ _ _ _ _ _ _ live.1 live.2.1 small (by decide : 0 ≤ 2) (eq 0)
    cases ans with
    | some X =>
      change Action _ _ _ (false::raw (split x 0 (bits X))) _ _ at first
      refine cut_step ready live ctx.atoms (by decide : 0 ≤ 2) ⟨by simp,by simp⟩ X ?_
      exact (stay _ _ first).map (fun _ _ _ _ scan ↦ .inl ⟨rfl,scan⟩)
    | none =>
      change Action _ _ _ (true::raw x) _ _ at first
      obtain ⟨_,_,_,miss⟩ := first.cert
      have con := Search.connected miss ctx
      obtain ⟨ans,second⟩ := two x _ _ _ _ _ _ _ live.1 live.2.1 small (by decide : 1 ≤ 2) (eq 1)
      cases ans with
      | some X =>
        change Action _ _ _ (false::raw (split x 1 (bits X))) _ _ at second
        refine cut_step ready live ctx.atoms (by decide : 1 ≤ 2) ⟨fun _ ↦ con,by simp⟩ X ?_
        have run := go first (stay (next v t) (branchFee V T) second)
        apply run.map
        rintro _ _ _ _ ⟨i,_,_,h₀,h₁⟩
        exact .inr ⟨i,h₀,.inl ⟨rfl,h₁⟩⟩
      | none =>
        change Action _ _ _ (true::raw x) _ _ at second
        obtain ⟨_,_,_,miss'⟩ := second.cert
        have red := Search.reduced miss' ctx con
        obtain ⟨ans,basic⟩ := dec x n w.tree b N p rfl live ctx.lab ctx.bag red
        cases ans with
        | some val =>
          obtain ⟨d,q'⟩ := val
          change Action _ _ _ (false::raw (close x (notice b (some (d,q'))))) _ _ at basic
          obtain ⟨_,_,_,short,copy,_⟩ := basic.cert
          have run := go first (go second (stay t T basic))
          have he : close x (notice b (some (d,q'))) =
              state n q' ⟨rest,b.display d::closed,ls⟩ := close_eq d ready.1.1.1.1.1 copy
          rw [he] at run
          refine ⟨_,q',.close short,run.map ?_⟩
          rintro E i j lt ⟨a,_,_,h₀,b,_,_,h₁,_,cop,ans⟩
          exact close_transition ready live lt ctx.atoms h₀ h₁ red ans cop
        | none =>
          change Action _ _ _ (true::raw x) _ _ at basic
          obtain ⟨ans,last⟩ := three x _ _ _ _ _ _ _ live.1 live.2.1 small (by decide : 2 ≤ 2) (eq 2)
          obtain ⟨E,i,j,l,_,_,failure,scan⟩ := (go basic last).cert
          let dummy : Output := ⟨⟨[],[]⟩,fun i ↦ Fin.elim0 i⟩
          obtain ⟨X,rfl,_⟩ := Search.order_two scan ctx red live.1 live.2.1 (failure dummy)
          change Action _ _ _ (raw (split x 2 (bits X))) _ _ at last
          refine cut_step ready live ctx.atoms le_rfl ⟨fun _ ↦ con,fun _ ↦ red⟩ X ?_
          apply (go first (go second (go basic last))).map
          rintro _ _ _ _ ⟨i,_,_,h₀,j,_,_,h₁,k,_,_,hd,h₂⟩
          exact .inr ⟨i,h₀,.inr ⟨j,h₁,red,k,rfl,hd,h₂⟩⟩

/-! ### Bounds maintained by the visit loop -/

structure Compact (n : ℕ) (w : Stage) : Prop where
  bags : ∀ i ∈ w.tree.bags.map Bag.id, i ≤ w.work
  links : ∀ i ∈ w.links.map Link.id, i ≤ w.work
  keys : ∀ i ∈ w.links.flatMap Link.keys, i ≤ n+3*w.work
  closed : ∀ b ∈ w.closed, Basic.small b.rep

theorem compact_start (ord : TableOrder A) : Compact n (start ord) := by
  constructor <;> simp [start,root,TableOrder.node,Stage.tree,Node.bag,Node.display]

theorem next_le {xs : List ℕ} {m : ℕ} (h : ∀ i ∈ xs, i ≤ m) : nextLabel xs ≤ m+1 := by
  rcases (fold_range xs 0).1 with he|he
  · simp [nextLabel,he]
  exact Nat.succ_le_succ (h _ he)

theorem Growth.compact {v : Stage} (step : Growth n w v) (h : Compact n w)
    (inc : v.work = w.work+1) : Compact n v := by
  cases step with
  | @close b rest closed ls d hd =>
    constructor
    · intro i hi
      rw [inc]
      apply Nat.le_succ_of_le
      apply h.bags
      simp only [Stage.tree,List.map_cons,List.map_append,List.mem_cons,List.mem_append,
        Node.bag,Node.display] at hi ⊢
      tauto
    · intro i hi
      rw [inc]
      exact Nat.le_succ_of_le (h.links _ hi)
    · intro i hi
      rw [inc]
      exact (h.keys _ hi).trans (by omega)
    · intro a ha
      rcases List.mem_cons.mp ha with rfl|ha
      · exact hd
      exact h.closed _ ha
  | @split b N h₀ X rest closed ls f hh =>
    let bs := rest.map Node.bag ++ closed
    let j := nextId b bs
    let D := (Stage.mk (b::rest) closed ls).work
    have id : j ≤ D+1 := next_le h.bags
    have link : nextLabel (ls.map Link.id) ≤ D+1 := next_le h.links
    have key : nextLabel (ls.flatMap Link.keys) ≤ n+3*D+1 := next_le h.keys
    have ar : arity h₀ ≤ 3 := by unfold arity; split <;> omega
    constructor
    · intro i hi
      rw [inc]
      change i ∈ b.id :: j :: bs.map Bag.id at hi
      rcases List.mem_cons.mp hi with rfl|hi
      · exact Nat.le_succ_of_le (h.bags _ List.mem_cons_self)
      rcases List.mem_cons.mp hi with rfl|hi
      · exact id
      exact Nat.le_succ_of_le (h.bags _ (.tail _ hi))
    · intro i hi
      rw [inc]
      have he : (f.step n rest closed ls).links.map Link.id =
          nextLabel (ls.map Link.id) :: ls.map Link.id := by
        simp only [Factorization.step,fork,after,List.map_cons,List.map_map]; rfl
      rw [he] at hi
      rcases List.mem_cons.mp hi with rfl|hi
      · exact link
      exact Nat.le_succ_of_le (h.links _ hi)
    · intro i hi
      rw [inc]
      have he : (f.step n rest closed ls).links.flatMap Link.keys =
          List.ofFn (keys n ls (arity h₀)) ++ ls.flatMap Link.keys := by
        simp only [Factorization.step,fork,after,List.flatMap_cons,List.flatMap_map]; rfl
      rw [he] at hi
      rcases List.mem_append.mp hi with hi|hi
      · obtain ⟨t,rfl⟩ := List.mem_ofFn.mp hi
        have ht := t.isLt
        change max n (nextLabel (ls.flatMap Link.keys)) + t.val ≤ n+3*(D+1)
        omega
      exact (h.keys _ hi).trans (by omega)
    · exact h.closed

theorem raw_map {β γ : Type} [Wire γ] {xs : List β} {f : β → γ} {m : ℕ}
    (h : ∀ x ∈ xs, (raw (f x)).length ≤ m) :
    (raw (xs.map f)).length ≤ xs.length*(2*m+1) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons,raw_cons,List.length_cons,Nat.succ_mul xs.length]
    have hx := h x List.mem_cons_self
    have ht := ih (fun y hy ↦ h y (List.mem_cons_of_mem _ hy))
    omega

theorem raw_list {β : Type} [Wire β] {xs : List β} {m : ℕ}
    (h : ∀ x ∈ xs, (raw x).length ≤ m) :
    (raw xs).length ≤ xs.length*(2*m+1) := by simpa using raw_map (f := id) h

theorem raw_table {r s : ℕ} (B : Mat ℤ r s) :
    (raw (table B)).length ≤ 2*r+1+(2*s+1+r*(2*(s*9)+1)) := by
  have row (i : Fin r) :
      (raw ((table B).2.2.getD i.val [])).length ≤ s*9 := by
    simp only [table,get_ofFn]
    apply le_trans (raw_list (m := 4) ?_)
    · simp
    · intro x _
      rw [← Prod.eta x,raw_pair,raw_bool,raw_bool]
  have grid : (raw (table B).2.2).length ≤ r*(2*(s*9)+1) := by
    apply le_trans (raw_list (m := s*9) ?_)
    · simp [table]
    · intro x hx
      change x ∈ List.ofFn _ at hx
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
      simpa only [table,get_ofFn] using row i
  change (raw (r,s,(table B).2.2)).length ≤ _
  rw [raw_pair,raw_pair,raw_num,raw_num]
  omega

theorem Compact.label (h : Compact n w) (lab : w.tree.labelling n) {b : Bag}
    (hb : b ∈ w.tree.bags) (i : Fin b.edges) : b.label i ≤ n+3*w.work := by
  by_cases lo : b.label i < n
  · omega
  obtain ⟨l,hl,_,hi⟩ := (lab.2.2.2.2 b hb _ (le_of_not_gt lo)).mp (Set.mem_range_self i)
  exact h.keys _ (List.mem_flatMap.mpr ⟨l,hl,hi⟩)

theorem card_le {T : SumTree} {b : Bag} (hb : b ∈ T.bags) : b.edges ≤ T.occurrences := by
  exact List.single_le_sum (fun _ _ ↦ Nat.zero_le _) _ (List.mem_map_of_mem hb)

theorem raw_append (x y : List ℕ) : (raw (x++y)).length = (raw x).length + (raw y).length := by
  induction x with
  | nil => simp
  | cons a x ih => rw [List.cons_append,raw_cons,raw_cons,ih]; omega

theorem raw_index {e v : ℕ} (f : Fin e → Fin v) :
    (raw (index f)).length ≤ e*(2*v+1) := by
  have le : ∀ i ∈ index f, i ≤ v := by
    intro i hi
    obtain ⟨a,rfl⟩ := List.mem_ofFn.mp hi
    exact (f a).isLt.le
  simpa only [index,List.length_ofFn] using Net.raw_le _ _ le

theorem raw_numbered {e v : ℕ} (f : Fin e → Fin v) :
    (raw (numbers (index f))).length ≤ e*(2*v+1) := by
  have le : ∀ i ∈ numbers (index f), i ≤ v := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
    obtain ⟨a,rfl⟩ := List.mem_ofFn.mp hj
    exact (f a).isLt
  simpa only [numbers,List.length_map,index,List.length_ofFn] using Net.raw_le _ _ le

theorem raw_entries {e v : ℕ} (B : Mat ℤ v e) :
    (raw (entries (table B))).length ≤ v*e*5 := by
  have le : ∀ i ∈ entries (table B), i ≤ 2 := by
    intro i hi
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hi
    unfold digit; split_ifs <;> omega
  simpa only [entries_len] using Net.raw_le _ _ le

theorem raw_payload {e m : ℕ} {d : Display e} (hd : Basic.small d) (he : e ≤ m) :
    (raw (payload d)).length ≤ 20*(m+1)^2 := by
  have graph {v : ℕ} (G : Graph v e) (hv : v ≤ e+1) (t : ℕ) (ht : t ≤ 2) :
      (raw (graphData t G)).length ≤ 20*(m+1)^2 := by
    have le := Nat.mul_le_mul he (show 2*v+1 ≤ 2*(m+1)+1 by omega)
    have a := (raw_numbered G.tail).trans le
    have b := (raw_numbered G.head).trans le
    rw [graphData,raw_append,raw_append]
    simp only [raw_cons,raw_num,raw_nil]
    ring_nf at a b ⊢
    omega
  cases d with
  | graphic _ G => exact graph G hd 1 (by decide)
  | cographic _ G => exact graph G hd 2 (by decide)
  | matrix v B =>
    have le := (raw_entries B).trans (Nat.mul_le_mul_right 5
      (Nat.mul_le_mul ((show v ≤ e from hd).trans he) he))
    simp only [payload,raw_append,raw_cons,raw_num,raw_nil]
    change v ≤ e at hd
    ring_nf at le ⊢; omega

theorem raw_tag (p : Palette) (b : Bag) : (raw (tag p b.id b.rep)).length ≤ b.edges*21 := by
  cases b.rep with
  | matrix => exact raw_index _
  | _ => exact Nat.zero_le _

theorem raw_done (p : Palette) (b : Bag) (m : ℕ) (hd : Basic.small b.rep) (id : b.id ≤ m)
    (he : b.edges ≤ m) (hl : ∀ i, b.label i ≤ m) :
    (raw (done p b)).length ≤ 150*(m+1)^2 := by
  have a := raw_payload hd he
  have b' := raw_tag p b
  have c : (raw (numbers (List.ofFn b.label))).length ≤ b.edges*(2*(m+1)+1) := by
    apply le_trans (Net.raw_le _ (m+1) ?_)
    · simp [numbers]
    intro i hi
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
    obtain ⟨k,rfl⟩ := List.mem_ofFn.mp hj
    exact Nat.succ_le_succ (hl _)
  have e : (raw (flags (List.ofFn b.neg))).length ≤ b.edges*5 := by
    apply le_trans (Net.raw_le _ 2 ?_)
    · simp [flags]
    intro i hi
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hi
    split <;> omega
  have l := c.trans (Nat.mul_le_mul_right _ he)
  simp only [done,raw_pair,raw_num,bag,raw_append,prefixData,raw_cons,raw_nil,List.length_ofFn]
  ring_nf at l a ⊢
  omega

theorem raw_pending (b : Node) (m : ℕ) (id : b.id ≤ m) (he : b.size ≤ m)
    (hl : ∀ i, b.label i ≤ m) :
    (raw (node b)).length ≤ 150*(m+1)^2 := by
  have table := raw_table b.B
  have r : b.r ≤ m := (Nat.le_add_right _ b.s).trans he
  have s : b.s ≤ m := (Nat.le_add_left _ b.r).trans he
  have D := Nat.mul_le_mul r s
  rw [← sq] at D
  have l : (raw (List.ofFn b.label)).length ≤ m*(2*m+1) := by
    apply (Net.raw_le _ m ?_).trans
    · rw [List.length_ofFn]
      exact Nat.mul_le_mul_right _ he
    intro i hi
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hi
    exact hl j
  simp only [node,raw_pair,raw_num,raw_word,List.length_ofFn]
  ring_nf at table l ⊢
  omega

theorem raw_edge (l : Link) (m : ℕ) (id : l.id ≤ m) (left : l.left ≤ m) (right : l.right ≤ m)
    (num : l.keys.length ≤ 3) (hl : ∀ i ∈ l.keys, i ≤ m) :
    (raw (edge l)).length ≤ 150*(m+1)^2 := by
  have h := (Net.raw_le _ m hl).trans (Nat.mul_le_mul_right _ num)
  simp only [edge,raw_pair,raw_num]
  ring_nf at h ⊢; omega

def stateBound (n : ℕ) :=
  let m := 13*n
  2*n+3+5*(m*(2*(150*(m+1)^2)+1))

@[fun_prop] theorem stateBound_fast : Fast stateBound := by unfold stateBound; fun_prop

open private tree_count_iff from GroupOptimization.TU.StarRefinement in
theorem state_bound (hn : 1 ≤ n) (good : w.Good A M) (h : Compact n w) (p : Palette) :
    (raw (state n p w)).length ≤ stateBound n := by
  let m := 13*n
  let bnd := 150*(m+1)^2
  have hw := Stage.work_le good hn
  have hm : w.work ≤ m := by unfold m; omega
  have hk : n+3*w.work ≤ m := by unfold m; omega
  have hp := good.1.1
  have ht := hp.1
  have count := (tree_count_iff ht.1 ht.2.1 ht.2.2.1
    (fun l hl ↦ ⟨(ht.2.2.2.1 l hl).1,(ht.2.2.2.1 l hl).2.1⟩) ht.2.2.2.2).mp ht
  obtain ⟨num,occ⟩ := proper_size hn hp
  have info (b : Bag) (hb : b ∈ w.tree.bags) :
      b.id ≤ m ∧ b.edges ≤ m ∧ ∀ i, b.label i ≤ m :=
    ⟨(h.bags _ (List.mem_map_of_mem hb)).trans hm,(card_le hb).trans occ,
      fun i ↦ (h.label hp.2.1 hb i).trans hk⟩
  simp only [Stage.tree,List.length_append,List.length_map] at count num
  have l : w.pending.length ≤ m := by unfold m; omega
  have c : w.closed.length ≤ m := by unfold m; omega
  have j : w.links.length ≤ m := by unfold m; omega
  have first : (raw (w.pending.map node)).length ≤ m*(2*bnd+1) := by
    apply le_trans (raw_map ?_) (Nat.mul_le_mul_right _ l)
    intro b hb
    obtain ⟨id,he,hl⟩ := info b.bag (List.mem_append_left _ (List.mem_map_of_mem hb))
    exact raw_pending b m id he hl
  have second : (raw (w.closed.map (done p))).length ≤ m*(2*bnd+1) := by
    apply le_trans (raw_map ?_) (Nat.mul_le_mul_right _ c)
    intro b hb
    obtain ⟨id,he,hl⟩ := info b (List.mem_append_right _ hb)
    exact raw_done p b m (h.closed b hb) id he hl
  have third : (raw (w.links.map edge)).length ≤ m*(2*bnd+1) := by
    apply le_trans (raw_map ?_) (Nat.mul_le_mul_right _ j)
    intro l hl
    obtain ⟨left,right,_⟩ := ht.2.2.2.1 l hl
    obtain ⟨b,hb,he⟩ := List.mem_map.mp left
    exact raw_edge l m ((h.links _ (List.mem_map_of_mem hl)).trans hm) ((h.bags _ left).trans hm)
      ((h.bags _ right).trans hm) (port_size hp hb (port_mem.mpr ⟨hl,.inl he⟩)).2
      (fun i hi ↦ (h.keys _ (List.mem_flatMap.mpr ⟨l,hl,hi⟩)).trans hk)
  simp only [state,raw_pair,raw_num]
  change _ ≤ 2*n+3+5*(m*(2*bnd+1))
  omega

def pendingData (b : Pending) :=
  prefixData b.1 b.2.2.1 b.2.2.2 ++ ([3,b.2.1.1+1] ++ entries (full b.2.1))

def edgeData (l : Edge) :=
  [l.1+1,l.2.1+1,l.2.2.1+1,l.2.2.2.length+1] ++ numbers l.2.2.2

def treeData (x : Work) :=
  [x.1+1,x.2.1.length+x.2.2.1.length+1,x.2.2.2.length+1] ++
    (x.2.1.flatMap pendingData ++ x.2.2.1.flatMap (fun c ↦ c.2.1)) ++
    x.2.2.2.flatMap edgeData

def report (x : Work) := (x.2.1.length+1)::treeData x

def guard (x : Work) := decide (x.2.1.length ≠ 0) :: raw x

@[fun_prop] theorem pendingData_fast : Fast pendingData := by unfold pendingData; fun_prop
@[fun_prop] theorem edgeData_fast : Fast edgeData := by unfold edgeData; fun_prop
@[fun_prop] theorem treeData_fast : Fast treeData := by unfold treeData; fun_prop
@[fun_prop] theorem report_fast : Fast report := by unfold report; fun_prop
@[fun_prop] theorem guard_fast : Fast guard := by unfold guard; fun_prop

theorem edgeData_eq (l : Link) : (edgeData (edge l)).map Bus.val = l.encode := by
  simp [edgeData,edge,Link.encode,numbers,List.map_map,Function.comp_def]

theorem pendingData_eq (b : Node) : pendingData (node b) = bag b.bag := by
  unfold pendingData node bag Node.bag Node.display
  simp only [full_eq,payload]
  rfl

theorem flat_eq {β γ : Type} (xs : List β) (f g : β → List γ) (h : ∀ i ∈ xs, f i = g i) :
    xs.flatMap f = xs.flatMap g := by
  simp only [List.flatMap_def,List.map_congr_left h]

theorem treeData_eq (hp : w.Ready A M p) :
    (treeData (state n p w)).map Bus.val = w.tree.encode n := by
  have tu (a : Bag) (ha : a ∈ w.tree.bags) (k : ℕ) (B : Mat ℤ k a.edges)
      (he : a.rep = .matrix k B) : TotallyUnimodular B := by
    rcases List.mem_append.mp ha with ha | ha
    · obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
      obtain ⟨N,h⟩ := hp.1.1.2.1 b hb
      change Display.matrix _ (tableau b.B) = _ at he
      cases he
      exact h.1
    · have c := hp.1.2 a ha
      unfold ClosedDisplay at c
      rw [he] at c
      exact c.1
  have bags : (w.tree.bags.flatMap bag).map Bus.val = w.tree.bags.flatMap Bag.encode := by
    rw [List.map_flatMap]
    exact flat_eq _ _ _ (fun a ha ↦ Data.bag_eq a (tu a ha))
  have links : (w.links.flatMap (edgeData ∘ edge)).map Bus.val = w.links.flatMap Link.encode := by
    rw [List.map_flatMap]
    exact flat_eq _ _ _ (fun l _ ↦ edgeData_eq l)
  rw [SumTree.encode,← bags]
  simp only [treeData,state,Stage.tree,List.length_map,List.length_append,List.map_append,
    List.map_cons,List.map_nil,Bus.val_succ,List.flatMap_append,List.flatMap_map,
    Function.comp_def,pendingData_eq,done]
  exact congrArg (_ ++ ·) links

def tick (w : Stage) := decide (w.pending.length ≠ 0)
def Seen (r : Routines) (n : ℕ) (w : Stage) : Record :=
  fun E a b ↦ ∃ i, a ≤ i ∧ i < b ∧ w.Seen r E n i

def Stamps (r : Routines) (prog : Program) (B : Rate) :=
  OracleFree prog ∧ ∀ k n (A : Mat ℤ k n) (M : Matroid (Fin n)) (w : Stage) (p : Palette),
    w.Ready A M p → Action r.width prog (raw (state n p w)) (tick w::raw (state n p w))
      (B.eval (raw (state n p w)).length) (Seen r n w)

theorem stamps (r : Routines) : ∃ prog B, Stamps r prog B := by
  obtain ⟨prog,B,hp,run⟩ := stamp r.width (r.width+4) (.inr rfl) report_fast guard_fast
  refine ⟨prog,B,hp,?_⟩
  intro k n A M w p ready
  have h := run (state n p w)
  rw [guard,report,List.map_cons,treeData_eq ready,Bus.val_succ] at h
  simp only [state,List.length_map] at h
  exact h

def Extended (P : Record) : Record := fun E a b ↦ ∀ i j, i ≤ a → b ≤ j → P E i j

theorem extend {i m : ℕ} (h : Action i prog x y m P) : Action i prog x y m (Extended P) := by
  intro s hs
  obtain ⟨z,hz,t,run,le,writes,rec⟩ := h s hs
  exact ⟨z,hz,t,run,le,writes,fun E a b j ha hb hi l u hl hu ↦
    rec E l u j (hl.trans ha) (hb.trans hu) hi⟩

def Thread (r : Routines) (A : Mat ℤ k n) (M : Matroid (Fin n)) (w v : Stage)
    (p q : Palette) : Record :=
  fun E a b ↦ ∀ i, i ≤ a → w.Seen r E n i →
    ∃ j ≤ b, v.Seen r E n j ∧ ∀ o, Suffix r E A M o j v q → Suffix r E A M o i w p

def visitFee (B C : Rate) (n : ℕ) := 5+(1+B.eval (stateBound n)+C.eval (stateBound n))

theorem cycle (body : VisitProgram r prog B) (st : Stamps r d C) (hn : 1 ≤ n)
    (m : ℕ) (ready : w.Ready A M p) (h : Compact n w) (enough : 4*n ≤ w.work+m) :
    ∃ v q, v.Ready A M q ∧ Compact n v ∧ v.pending = [] ∧
      Loop r.width (prog.seq d) (tick w) (raw (state n p w)) (raw (state n q v))
        (m*visitFee B C n+1) (Thread r A M w v p q) := by
  have stop (w : Stage) (p : Palette) (h : w.pending = []) (m : ℕ) :
      Loop r.width (prog.seq d) (tick w) (raw (state n p w)) (raw (state n p w))
        (m*visitFee B C n+1) (Thread r A M w w p p) := by
    rw [tick,h]
    apply (Loop.stop _ _ _).mono (by omega) |>.map
    exact fun E a b lt _ i le seen ↦ ⟨i,le.trans lt.le,seen,fun _ tail ↦ tail⟩
  induction m generalizing w p with
  | zero =>
    by_cases done : w.pending = []
    · exact ⟨_,_,ready,h,done,stop w p done _⟩
    obtain ⟨v,q,_,run⟩ := body.2 _ _ A M w p ready done
    obtain ⟨_,_,_,hv,_,inc,_⟩ := run.cert
    have := Stage.work_le hv.1.1 hn
    omega
  | succ m ih =>
    by_cases done : w.pending = []
    · exact ⟨_,_,ready,h,done,stop w p done _⟩
    obtain ⟨v,q,growth,run⟩ := body.2 _ _ A M w p ready done
    obtain ⟨_,_,_,hv,_,inc,_⟩ := run.cert
    have fit := growth.compact h inc
    obtain ⟨u,g,hu,hg,last,tail⟩ := ih hv fit (by omega)
    have price := B.mono (state_bound hn ready.1.1 h p)
    have price' := C.mono (state_bound hn hv.1.1 fit q)
    have step := (extend (run.mono price)).seq ((st.2 _ _ _ _ _ _ hv).mono price')
    have yes : tick w = true := decide_eq_true (by simpa using done)
    refine ⟨u,g,hu,hg,last,?_⟩
    rw [yes]
    refine Loop.mono ((Loop.succ step tail).map ?_) ?_
    · rintro E i j _ ⟨k,_,_,⟨l,_,_,act,t,lt,tk,seen⟩,more⟩ a ai start
      obtain ⟨z,zj,endSeen,endSuffix⟩ := more t tk.le seen
      exact ⟨z,zj,endSeen,fun o suffix ↦ (act a t (by omega) lt).cons start ready (endSuffix o suffix)⟩
    · rw [Nat.succ_mul,visitFee]; omega

def processFee (B C : Rate) (n : ℕ) :=
  1+C.eval (stateBound n)+(2+(4*n*visitFee B C n+1))

@[fun_prop] theorem processFee_fast (B C : Rate) : Fast (processFee B C) := by
  unfold processFee visitFee; fun_prop

def StartTree (r : Routines) (A : Mat ℤ k n) (M : Matroid (Fin n)) (w v : Stage)
    (p q : Palette) : Record :=
  fun E a b ↦ ∃ i j, j ≤ b ∧ v.Seen r E n j ∧
    ∀ o, Suffix r E A M o j v q → Suffix r E A M o i w p

theorem process (body : VisitProgram r prog B) (st : Stamps r d C) (hn : 1 ≤ n)
    (ready : w.Ready A M p) (h : Compact n w) :
    ∃ v q, v.Ready A M q ∧ Compact n v ∧ v.pending = [] ∧
      Action r.width (d.seq (drive (prog.seq d))) (raw (state n p w)) (raw (state n q v))
        (processFee B C n) (StartTree r A M w v p q) := by
  obtain ⟨v,q,hv,hq,done,loop⟩ := cycle body st hn (4*n) ready h (by omega)
  have begin := (st.2 _ _ _ _ _ _ ready).mono (C.mono (state_bound hn ready.1.1 h p))
  refine ⟨v,q,hv,hq,done,(begin.seq loop.run).map ?_⟩
  rintro E a b _ ⟨k,_,_,⟨i,_,ik,seen⟩,tail⟩
  exact ⟨i,tail i ik.le seen⟩

end Machine

/-! ### Calling star refinement

For reading the resulting tree in unary we also use the range guarantee
of the StarRefinement construction. Every output word is a copied input, zero, or
an ordinal bounded by the size of the finite computation table. -/
namespace Star
open IntegerTape StarRefinement Embed
open StarRefinement.Playback
open private GroupOptimization.StarRefinement.Query.limit GroupOptimization.StarRefinement.Query.uniform_columns
  GroupOptimization.StarRefinement.Calc.wordPalette GroupOptimization.StarRefinement.Calc.rawRead GroupOptimization.StarRefinement.Calc.rawRead_spec
  GroupOptimization.StarRefinement.Calc.rawInput GroupOptimization.StarRefinement.Calc.WordsFit GroupOptimization.StarRefinement.Calc.bounded_run
  GroupOptimization.StarRefinement.Calc.column_paid GroupOptimization.StarRefinement.Calc.column GroupOptimization.StarRefinement.Calc.tagColumn GroupOptimization.StarRefinement.Calc.valColumn
  GroupOptimization.StarRefinement.Calc.final_at_rest GroupOptimization.StarRefinement.Calc.commands_spec GroupOptimization.StarRefinement.Calc.route_zero
  GroupOptimization.StarRefinement.Calc.Vec.Shows.room GroupOptimization.StarRefinement.Calc.code_at GroupOptimization.StarRefinement.Playback.fits_mono from GroupOptimization.TU.StarRefinement

def Range (xs ys : List ℚ) :=
  ys.length ≤ Query.span xs ∧
    ∀ q ∈ ys, q = 0 ∨ q ∈ xs ∨ ∃ i : ℕ, i ≤ Query.span xs ∧ ↑i = q

open StarRefinement.Calc in
theorem copied {xs ys : List ℚ}
    (h : GroupOptimization.StarRefinement.Calc.WordsFit (GroupOptimization.StarRefinement.Calc.wordPalette.get (GroupOptimization.StarRefinement.Calc.rawInput xs)) ys)
    (le : ys.length ≤ Query.span xs) : Range xs ys := by
  refine ⟨le,?_⟩
  intro q hq
  have eq := h q hq
  unfold GroupOptimization.StarRefinement.Query.limit at eq
  split at eq
  · rename_i test
    rcases test with ⟨i,j,rfl⟩|⟨i,rfl⟩
    · have e : GroupOptimization.StarRefinement.Calc.wordPalette.get (GroupOptimization.StarRefinement.Calc.rawInput xs) i j =
          if i.val = 0 then xs[j.val]?.getD 0 else (Query.span xs : ℚ) := by
        simp only [GroupOptimization.StarRefinement.Calc.wordPalette,grid,Matrix.of_apply,choose,same,num,rat,dim,
          Map.comp,pair,fst,snd,GroupOptimization.StarRefinement.Calc.rawRead_spec xs j.isLt]
      rw [e]
      split
      · cases h : xs[j.val]? with
        | none => exact .inl rfl
        | some z => exact .inr (.inl (List.mem_of_getElem? h))
      · exact .inr (.inr ⟨_,le_rfl,rfl⟩)
    · exact .inr (.inr ⟨i.val,i.isLt.le,rfl⟩)
  · exact .inl eq.symm

def Sharp (p : Program) (C d : ℕ) : Prop :=
  OracleFree p ∧ ∀ (n k : ℕ) (A : Mat ℤ k n) (M : Matroid (Fin n)) (T : SumTree),
    T.decomposes A M → T.inputPromise →
    let bound := C * (1 + RationalTape.entriesSize (T.encode n))^d
    ∃ t y U, Executes p (refineStart n T) t y ∧ Within (refineStart n T) t bound bound ∧
      y.result = ([], U.encode n) ∧ U.decomposes A M ∧
      StarRefinement.Refinement n T U (StarRefinement.Checkpoint n p (refineStart n T) t) ∧ Range (T.encode n) (U.encode n)

open StarRefinement.Calc in
theorem sharp : ∃ p C d, Sharp p C d := by
  obtain ⟨g,C,d,hg,go⟩ := GroupOptimization.StarRefinement.Query.uniform_columns _ _
    (GroupOptimization.StarRefinement.Calc.column_paid GroupOptimization.StarRefinement.Calc.tagColumn)
    (GroupOptimization.StarRefinement.Calc.column_paid GroupOptimization.StarRefinement.Calc.valColumn)
  refine ⟨g.seq program,17*C+4,d,⟨hg,oracleFree⟩,?_⟩
  intro n k A M T hd hi
  obtain ⟨trees,U,s,h,trace,halt,time⟩ := GroupOptimization.StarRefinement.Calc.bounded_run hd.1 hi
  have read := GroupOptimization.StarRefinement.Calc.commands_spec hd.1 h trace halt time
  obtain ⟨route,common,shows,words,budget⟩ := h
  obtain ⟨proper,stars⟩ := GroupOptimization.StarRefinement.Calc.final_at_rest shows common halt
  have unchanged (z : T.triangleIncidences=0) : U=T :=
    GroupOptimization.StarRefinement.Calc.route_zero route z (Nat.eq_zero_of_le_zero (budget.1.trans_eq z))
  have room := GroupOptimization.StarRefinement.Calc.Vec.Shows.room read
  have range : Range (T.encode n) (U.encode n) := by
    apply copied words
    have len := room
    simp only [script,List.length_map,List.length_append] at len
    omega
  obtain ⟨t,z,ex,bd,bs,p1,p2,p3,z4,z5,ht,ho,arr⟩ := go (T.encode n)
  have loaded : Loaded z (script n trees U) := by
    refine ⟨⟨z4,z5,?_⟩,p3,ht,ho⟩
    intro j hj
    obtain ⟨op,arg⟩ := arr j (lt_of_le_of_lt hj room)
    obtain ⟨oc,ac⟩ := GroupOptimization.StarRefinement.Calc.code_at read j
    simpa [p1,p2] using And.intro (op.trans oc) (fun h ↦ arg.trans (ac h))
  obtain ⟨t',z',j,rc,bc,out,hist⟩ := compile_route route ex bd loaded
    (by intro i; change ((refineStart n T).rat 0).cell i.val = _; simp [refineStart,initial,RationalTape.initial])
  let b := (1+RationalTape.entriesSize (T.encode n))^d
  have pos : 0 < b := pow_pos (by omega) _
  have exp : (17*C+4)*b = 17*(C*b)+4*b := by ring
  have bl : C*b ≤ (17*C+4)*b := by omega
  have cl : (script n trees U).length ≤ C*b := room.le.trans bs
  have op : C*b+16*(script n trees U).length+4 ≤ (17*C+4)*b := by omega
  exact ⟨t',z',U,rc,⟨bc.1.trans op,GroupOptimization.StarRefinement.Playback.fits_mono bc.2.1 bl,
    fun e he q hq ↦ (bc.2.2 e he q hq).trans bl⟩,out,
    hist.decomposes hd proper,hist.refinement hd.1.1 hd.1.2.1 stars unchanged budget.1,range⟩

open Bus Driver FastCode Machine
open RationalSolve.Uniform (Rate)

def answer (n : ℕ) (U : SumTree) :=
  [n+1,U.bags.length+1,U.links.length+1] ++ U.bags.flatMap Data.bag ++
    U.links.flatMap (edgeData ∘ edge)

variable {n k : ℕ} {A : Mat ℤ k n} {M : Matroid (Fin n)} {w : Stage} {p : Palette}
  {U : SumTree} {r : Routines} {s : Store}

theorem old {a : Bag} (star : StarOutput w.tree U) (empty : w.pending = []) (ha : a ∈ U.bags)
    {m} {B : Mat ℤ m a.edges} (eq : a.rep = .matrix m B) : a ∈ w.closed := by
  have g := star.2 _ ha
  rw [eq] at g
  simpa [Stage.tree,empty] using g

theorem answer_eq (ready : w.Ready A M p) (empty : w.pending = []) (star : StarOutput w.tree U) :
    (answer n U).map val = U.encode n := by
  have bags : (U.bags.flatMap Data.bag).map val = U.bags.flatMap Bag.encode := by
    rw [List.map_flatMap]
    apply flat_eq
    intro a ha
    apply Data.bag_eq
    intro m B eq
    have h := ready.1.2 a (old star empty ha eq)
    unfold ClosedDisplay at h
    rw [eq] at h
    exact h.1
  have links : (U.links.flatMap (edgeData ∘ edge)).map val = U.links.flatMap Link.encode := by
    rw [List.map_flatMap]
    exact flat_eq _ _ _ (fun l _ ↦ edgeData_eq l)
  simp only [answer,List.map_append,bags,links,List.map_cons,List.map_nil,val_succ,SumTree.encode]

theorem val_inj : Function.Injective val := by
  intro a b e
  simpa [val] using e

theorem at_most {i : ℕ} {xs : List ℕ} (h : i ∈ xs) : i ≤ (raw xs).length := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    rw [raw_cons,raw_num]
    rcases List.mem_cons.mp h with rfl|h
    · omega
    exact (ih h).trans (by omega)

def outputLimit (xs : List ℕ) := (xs.length+4)^8 * (2*((raw xs).length+(xs.length+4)^8+1)+1)
@[fun_prop] theorem outputLimit_fast : Fast outputLimit := by unfold outputLimit; fun_prop

theorem range_length {xs ys : List ℕ} (h : Range (xs.map val) (ys.map val)) :
    (raw ys).length ≤ outputLimit xs := by
  have span : Query.span (xs.map val) = (xs.length+4)^8 := by simp [Query.span]
  obtain ⟨le,all⟩ := h
  rw [List.length_map,span] at le
  apply (Net.raw_le _ _ ?_).trans (Nat.mul_le_mul_right _ le)
  intro i hi
  rcases all _ (List.mem_map_of_mem hi) with eq|hm|⟨j,hj,eq⟩
  · have : i = 1 := val_inj (eq.trans (by simp))
    omega
  · obtain ⟨j,hj,e⟩ := List.mem_map.mp hm
    have := val_inj e
    have := at_most hj
    omega
  · have : j+1 = i := val_inj ((val_succ j).trans eq)
    rw [span] at hj
    omega

theorem bitSize (xs : List ℕ) : RationalTape.entriesSize (xs.map val) ≤ 4*(raw xs).length := by
  unfold RationalTape.entriesSize
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.length_cons,List.sum_cons,raw_cons,raw_num]
    have := val_size x
    omega

def openTree (w : ℕ) := (dim 0).seq ((load 0 (w+5)).seq (stow (w+1)))

def opening (x : Work) := dimWord (treeData x).length ++ (ribbon (treeData x) ++ (false :: raw x))
def loadCost (x : Work) :=
  1+(7+10*(treeData x).length)+(1+30*((ribbon (treeData x)).length+1)^2+(7+10*(1+(raw x).length)))

@[fun_prop] theorem opening_fast : Fast opening := by unfold opening; fun_prop
@[fun_prop] theorem loadCost_fast : Fast loadCost := by unfold loadCost; fun_prop

theorem open_run (hw : 5 ≤ r.width) (hs : Clean r.width s) (ready : w.Ready A M p) :
    let x := state n p w
    ∃ z, Paid (openTree r.width) (buf s (opening x)) z (loadCost x) ∧
      Packed r.width z (false::raw x) ∧ Frame r.width (refineStart n w.tree) z ∧
      LocalRoom r.width z (treeData x).length := by
  let x := state n p w
  let xs := treeData x
  let a := w.tree.encode n
  have he : xs.map val = a := treeData_eq ready
  have el : a.length = xs.length := by rw [← he,List.length_map]
  let v := bit s 0 (header xs.length)
  let u := Bus.rat v 0 (strip a 0)
  have k : Kept r.width u := by
    refine ⟨?_,?_,?_,hs.out⟩ <;> simp [u,v,Bus.rat,bit,hs.data,hs.tree,hs.one]
  have f : RationalTape.Fresh (r.width+1) u := by
    intro i hi
    simpa only [u,v,Bus.rat,bit,Function.update_of_ne (show i≠0 by omega)] using
      hs.fresh i (Nat.zero_le _)
  have same (i) (hi : i ≤ r.width) : u.rat i = (initial [a.length] [a]).rat i ∧
      u.bit i = (initial [a.length] [a]).bit i := by
    cases i with
    | zero => simp [u,v,Bus.rat,bit,el,initial,RationalTape.initial,strip,header]
    | succ i => simp [u,v,Bus.rat,bit,hs.low _ hi,hs.bits,initial,RationalTape.initial,vacant,header]
  have room : Room (initial [a.length] [a]) xs.length := Room.initial _ _ (by simp [el]) (by simp [el])
  obtain ⟨z,g,pack,frame,room⟩ := park (false::raw x) k f same room
  have h₀ : v.rat 0 = strip [] 0 := hs.low 0 (by omega)
  have d := dim_run s 0 (hs.bits 0) xs.length (ribbon xs ++ (false::raw x)) false
  have l := load_run v 0 (r.width+5) (by omega) hs.one (by rw [h₀]; rfl) xs (false::raw x) false
  rw [he,h₀,laid_strip] at l
  exact ⟨z,(d.seq (l.seq g)).mono (by simp only [loadCost,List.length_cons,xs,x]; omega),
    pack,frame,room⟩

def chargeCost (c d : ℕ) (x : Work) := c * (1+4*(raw (treeData x)).length)^d * 3
def extent (c d : ℕ) (x : Work) := (treeData x).length + 2*chargeCost c d x
def spaceCost (x : Work) := 2*outputLimit (treeData x)+1+(raw x).length

@[fun_prop] theorem chargeCost_fast (c d : ℕ) : Fast (chargeCost c d) := by unfold chargeCost; fun_prop
@[fun_prop] theorem extent_fast (c d : ℕ) : Fast (extent c d) := by unfold extent; fun_prop
@[fun_prop] theorem spaceCost_fast : Fast spaceCost := by unfold spaceCost; fun_prop

def ReadyReturn (r : Routines) (out : List ℕ × Work → Word) (prog : Program) (B : Rate) :=
  OracleFree prog ∧ ∀ k n (A : Mat ℤ k n) (M : Matroid (Fin n)) (w : Stage) (p : Palette),
    w.Ready A M p → w.pending = [] →
      let x := state n p w
      ∃ U, U.decomposes A M ∧ (∃ seen, Refinement n w.tree U seen) ∧
        Action r.width prog (raw x) (out (answer n U,x)) (B.eval (raw x).length)
          (fun E i _ ↦ Refine r E n i w.tree U)

theorem before {E : Execution} {i j : ℕ} {T U : SumTree} (h : Refine r E n j T U)
    (le : i ≤ j) : Refine r E n i T U := by
  obtain ⟨promise,t,z,stop,⟨run,len,clock,strict,lo,rest⟩,more⟩ := h
  exact ⟨promise,t,z,stop,⟨run,len,clock,strict,le.trans lo,rest⟩,more⟩

open ApplyMask (replace replace_eval)

set_option maxHeartbeats 1500000 in
theorem refine_action {c d : ℕ} (hr : Sharp r.refine c d) (hw : 5 ≤ r.width)
    (fit : space r.refine ≤ r.width) {out : List ℕ × Work → Word} (ho : Fast out) :
    ∃ prog B, ReadyReturn r out prog B := by
  obtain ⟨P,B,hP,begin⟩ := pureCode r.width opening_fast
  obtain ⟨q,R,hq,back⟩ := recover r.width (extent_fast c d) ho
  obtain ⟨G,hg⟩ := num_bound loadCost_fast
  obtain ⟨L,hl⟩ := num_bound (chargeCost_fast c d)
  obtain ⟨V,hv⟩ := num_bound spaceCost_fast
  refine ⟨P.seq ((openTree r.width).seq ((closed r.width r.refine).seq q)),
    1+B+(1+G+(1+L+replace R V)),⟨hP,⟨dim_free _,load_free ..,stow_free _⟩,closed_free fit,hq⟩,?_⟩
  intro k n A M w p ready empty
  let x := state n p w
  have promise := ready.1.promise empty
  obtain ⟨t,z,U,run,within,result,hu,spec,small⟩ := hr.2 n k A M w.tree ready.1.1.1 promise
  have eq := answer_eq ready empty spec.1
  have tEq := treeData_eq ready
  rw [← eq,← tEq] at small
  have ol : (raw (answer n U,x)).length ≤ V.eval (raw x).length := by
    refine le_trans ?_ (hv x)
    rw [raw_pair,spaceCost]
    exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left _ (range_length small)) _) _
  let budget := c*(1+RationalTape.entriesSize (w.tree.encode n))^d
  have le : budget*3 ≤ chargeCost c d x := by
    unfold budget
    rw [← tEq]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
      (Nat.add_le_add_left (bitSize _) _) _))
  refine ⟨U,hu,⟨_,spec⟩,?_⟩
  simp only [Rate.eval_add,Rate.eval_num,replace_eval]
  apply (begin x).pre
  intro s clean
  obtain ⟨v,enter,pack,frame,room⟩ := open_run hw clean ready
  obtain ⟨a,y,exec,match',writes,len,observed⟩ := run_closed fit run frame within.2.2
  have length : a.length ≤ chargeCost c d x :=
    len.trans ((Nat.mul_le_mul_right 3 within.1).trans le)
  have logged : Receipt (closed r.width r.refine) v y (chargeCost c d x)
      (fun E i _ ↦ Refine r E n i w.tree U) := by
    refine ⟨a,exec,length,fun e he q hq ↦ (writes e he q hq).trans (le_trans
      (show budget ≤ budget*3 by omega) le),?_⟩
    intro E i j l il _ inside
    exact before ⟨promise,t,z,_,observed E _ inside,result,spec,
      inside.at_end exec _ (match'.outside.result.trans pack.out)⟩ il
  have hold := match'.frame.2.2.2.2.2.2
  have pos := match'.frame.2.2.2.2.1
  rw [result,← eq] at hold pos
  rw [List.length_map] at pos
  have lim : LocalRoom r.width y (extent c d x) :=
    (room.exec exec).mono (Nat.add_le_add_left (Nat.mul_le_mul_left _ length) _)
  obtain ⟨t,ht,h⟩ := back x y (answer n U) (pack.next match'.outside) lim hold pos
  exact ⟨t,ht,Receipt.pre (enter.mono (hg x)) ((logged.mono (hl x)).post (h.mono (R.mono ol)))⟩

end Star

/-! ### Supplementary matrices and records -/

namespace Extra
open IntegerTape StarRefinement TableauTests Data Driver Machine FastCode Bus
open Turing.MultiTapeTM ComputableTidilyInPolyTime
open private Cell Grid grid fast_grid pack GroupOptimization.SignedSums.Algorithm.cell map_range finite_fast
  from GroupOptimization.TU.SignedFactorization
open private entries_ternary from GroupOptimization.TU.RankWitness

variable {α β : Type} [Wire α] [Wire β] {e v r s : ℕ}

@[fun_prop] theorem drop_fast {xs : α → List β} {m : α → ℕ} (h : Fast xs) (hm : Fast m) :
    Fast (fun x ↦ (xs x).drop (m x)) := listDropWithInput h hm

@[fun_prop] theorem take_fast {xs : α → List β} {m : α → ℕ} (h : Fast xs) (hm : Fast m) :
    Fast (fun x ↦ (xs x).take (m x)) := listTakeWithInput h hm

def arc (t h i : ℕ) : Cell :=
  (decide (t=i) && decide (h≠i), decide (h=i) && decide (t≠i))

def incidence (v e : ℕ) (t h : List ℕ) : MatData :=
  (v,e,grid v e fun i j ↦ arc (t.getD j 0) (h.getD j 0) (i+1))

@[fun_prop] theorem incidence_fast {v e : α → ℕ} {t h : α → List ℕ}
    (hv : Fast v) (he : Fast e) (ht : Fast t) (hh : Fast h) :
    Fast (fun x ↦ incidence (v x) (e x) (t x) (h x)) := by unfold incidence arc; fun_prop

theorem get_number (f : Fin e → Fin v) (i : Fin e) :
    (numbers (index f)).getD i.val 0 = (f i).val+1 := by
  simp only [numbers,index,List.map_ofFn,get_ofFn]; rfl

theorem incidence_eq (G : Graph v e) :
    incidence v e (numbers (index G.tail)) (numbers (index G.head)) = table G.incidence := by
  apply table_grid (A := G.incidence)
  intro i j
  rw [get_number,get_number]
  by_cases h : G.head j = i <;> by_cases t : G.tail j = i <;>
    simp [arc,Polyhedra.Digraph.incidence,pack,Fin.val_inj,h,t]

def dualGrid (Q : MatData) : MatData :=
  (Q.2.1,Q.1+Q.2.1,grid Q.2.1 (Q.1+Q.2.1) fun i j ↦
    if j < Q.1 then GroupOptimization.SignedSums.Algorithm.cell (transposed Q).2.2 i j
    else (false,decide (i = j-Q.1)))

@[fun_prop] theorem dualGrid_fast : Fast dualGrid := by unfold dualGrid; fun_prop

theorem dualGrid_eq (B : Mat ℤ r s) : dualGrid (table B) = table (dualTableau B) := by
  apply table_grid (A := dualTableau B)
  intro i j
  rw [show (table B).1 = r from rfl,transposed_eq]
  induction j using Fin.addCases with
  | left j =>
    simp only [Fin.coe_castAdd,dualTableau,Fin.addCases_left]
    rw [if_pos j.isLt,cell_at _ i j]
  | right j =>
    simp only [Fin.val_natAdd,dualTableau,Fin.addCases_right,Matrix.one_apply]
    simp only [if_neg (Nat.not_lt.mpr (Nat.le_add_right ..)),Nat.add_sub_cancel_left]
    by_cases h : i=j <;> simp [pack,h,Fin.val_inj]

def locate (xs : List ℕ) (j : ℕ) :=
  (((List.range xs.length).filter fun i ↦ decide (xs.getD i 0 = j)) ++ [0]).getD 0 0

@[fun_prop] theorem locate_fast {xs : α → List ℕ} {j : α → ℕ} (hx : Fast xs) (hj : Fast j) :
    Fast (fun x ↦ locate (xs x) (j x)) := by unfold locate; fun_prop

theorem locate_eq (p : Fin r ≃ Fin e) (i : Fin e) :
    locate (index p) i.val = (p.symm i).val := by
  apply Ten.first_match
  intro j
  rw [List.mem_filter,List.mem_range,show (index p).length = r by simp [index]]
  have h (k : Fin r) : decide ((index p).getD k.val 0 = i.val) = true ↔
      k.val = (p.symm i).val := by
    simp [index,get_ofFn,Fin.val_inj,Equiv.eq_symm_apply]
  constructor
  · rintro ⟨lt,eq⟩
    exact (h ⟨j,lt⟩).mp eq
  rintro rfl
  exact ⟨(p.symm i).isLt,(h _).mpr rfl⟩

def rearrange (Q : MatData) (n : ℕ) (u : List ℕ) : MatData :=
  (Q.1,n,grid Q.1 n fun i j ↦ GroupOptimization.SignedSums.Algorithm.cell Q.2.2 i (locate u j))

@[fun_prop] theorem rearrange_fast {Q : α → MatData} {n : α → ℕ} {u : α → List ℕ}
    (hq : Fast Q) (hn : Fast n) (hu : Fast u) :
    Fast (fun x ↦ rearrange (Q x) (n x) (u x)) := by unfold rearrange; fun_prop

theorem rearrange_eq (A : Mat ℤ s r) (p : Fin r ≃ Fin e) :
    rearrange (table A) e (index p) = table (A.submatrix id p.symm) := by
  apply table_grid (A := A.submatrix id p.symm)
  intro i j
  rw [locate_eq,cell_at A i (p.symm j)]
  rfl

def tension (Q : MatData) := rearrange (dualGrid (reduceGrid Q)) Q.2.1 (ordering Q)
@[fun_prop] theorem tension_fast : Fast tension := by unfold tension; fun_prop

theorem tension_eq (G : Graph v e) : tension (table G.incidence) = table (tensionBlock G).matrix := by
  let h := Polyhedra.incidence_tu G
  let u := normalize G.incidence h
  rw [tension,reduceGrid_eq h,dualGrid_eq,ordering_eq]
  exact rearrange_eq (dualTableau u.block) u.order

def blockData (Q : MatData) := (Q.1+1)::entries Q
@[fun_prop] theorem blockData_fast : Fast blockData := by unfold blockData; fun_prop

theorem blockData_eq (B : Mat ℤ r e) (h : TotallyUnimodular B) :
    (blockData (table B)).map val = (r:ℚ)::TreePaths.entries B := by
  rw [blockData,List.map_cons,val_succ,entries_eq (entries_ternary h)]; rfl

def num (xs : List ℕ) (i : ℕ) := xs.getD i 0 - 1
def body (xs : List ℕ) := xs.drop (2+2*num xs 1)
def advance (xs : List ℕ) :=
  let b := body xs
  let width := if b.getD 0 0 = 3 then num b 1 else 2
  b.drop (2+width*num xs 1)

@[fun_prop] theorem num_fast {xs : α → List ℕ} {i : α → ℕ} (hx : Fast xs) (hi : Fast i) :
    Fast (fun x ↦ num (xs x) (i x)) := by unfold num; fun_prop
@[fun_prop] theorem body_fast : Fast body := by unfold body; fun_prop
@[fun_prop] theorem advance_fast : Fast advance := by unfold advance; fun_prop

def nth (xs : List ℕ) (i : ℕ) := (List.range i).foldl (fun acc _ ↦ advance acc) xs

theorem drop_le (xs : List ℕ) (n : ℕ) : (raw (xs.drop n)).length ≤ (raw xs).length := by
  have h := raw_append (xs.take n) (xs.drop n)
  rw [List.take_append_drop] at h
  omega

theorem nth_pair : Fast (fun p : List ℕ × ℕ ↦ nth p.1 p.2) := by
  unfold nth
  apply foldlWith_of_bounded_growth (encA := encUnary) (encL := encList encUnary)
    (step := fun (_ : List ℕ) acc (_ : ℕ) ↦ advance acc)
    (fast_fst : Fast (Prod.fst : List ℕ × ℕ → List ℕ))
    (fast_comp (g := Prod.snd) fast_range fast_snd) fast_fst
    (show Fast (fun p : (List ℕ × List ℕ) × ℕ ↦ advance p.1.2) by fun_prop)
    (growth := fun _ ↦ 0)
  · exact polyBounded (fast_const _ : Fast (fun _ : List ℕ × ℕ ↦ (0:ℕ)))
  · intro x acc i hi
    exact (drop_le (body acc) _).trans (drop_le acc _)

@[fun_prop] theorem nth_fast {xs : α → List ℕ} {i : α → ℕ} (hx : Fast xs) (hi : Fast i) :
    Fast (fun x ↦ nth (xs x) (i x)) := fast_comp (g := fun x ↦ (xs x,i x)) nth_pair (fast_pair hx hi)

theorem nth_step (xs : List ℕ) (i : ℕ) : nth xs (i+1) = nth (advance xs) i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have aux (x : List ℕ) (j : ℕ) : nth x (j+1) = advance (nth x j) := by
      simp [nth,List.range_succ,List.foldl_append]
    rw [aux xs,ih,aux (advance xs)]

theorem id_at (b : Bag) (ys : List ℕ) : num (Data.bag b ++ ys) 0 = b.id :=
  Nat.add_sub_cancel _ _

theorem size_at (b : Bag) (ys : List ℕ) : num (Data.bag b ++ ys) 1 = b.edges := by
  simp [num,Data.bag,prefixData,List.getD_eq_getElem?_getD]

theorem body_at (b : Bag) (ys : List ℕ) :
    body (Data.bag b ++ ys) = payload b.rep ++ ys := by
  let pre := prefixData b.id (List.ofFn b.label) (List.ofFn b.neg)
  have le : pre.length = 2+2*b.edges := by
    simp [pre,prefixData,numbers,flags]; omega
  rw [body,size_at,← le,Data.bag,List.append_assoc]
  exact List.drop_left

theorem advance_at (b : Bag) (ys : List ℕ) : advance (Data.bag b ++ ys) = ys := by
  have len : 2+(if (payload b.rep ++ ys).getD 0 0 = 3
      then num (payload b.rep ++ ys) 1 else 2)*b.edges = (payload b.rep).length := by
    cases b.rep <;>
      simp [payload,graphData,num,entries_len,numbers,index,List.getD_eq_getElem?_getD] <;> omega
  unfold advance
  rw [body_at,size_at]
  dsimp only
  rw [len]
  exact List.drop_left

theorem nth_at (bags : List Bag) (ys : List ℕ) (i : Fin bags.length) :
    ∃ zs, nth (bags.flatMap Data.bag ++ ys) i.val = Data.bag (bags.get i) ++ zs := by
  induction bags with
  | nil => exact Fin.elim0 i
  | cons b bs ih =>
    rw [List.flatMap_cons,List.append_assoc]
    cases i using Fin.cases with
    | zero => exact ⟨_,rfl⟩
    | succ i =>
      rw [Fin.val_succ,nth_step,advance_at]
      exact ih i

def lookup (cs : List Closed) (id : ℕ) :=
  ((cs.filter fun a ↦ decide (a.1 = id)).map fun a ↦ a.2.2).getD 0 []

@[fun_prop] theorem lookup_fast {cs : α → List Closed} {id : α → ℕ}
    (hc : Fast cs) (hi : Fast id) : Fast (fun x ↦ lookup (cs x) (id x)) := by
  unfold lookup; fun_prop

def augment (cs : List Closed) (xs : List ℕ) :=
  let e := num xs 1
  let b := body xs
  let v := num b 1
  let a := b.drop 2
  let G := incidence v e (a.take e) ((a.drop e).take e)
  if b.getD 0 0 = 3 then numbers (lookup cs (num xs 0))
  else blockData (if b.getD 0 0 = 1 then G else tension G)

@[fun_prop] theorem augment_fast {cs : α → List Closed} {xs : α → List ℕ}
    (hc : Fast cs) (hx : Fast xs) : Fast (fun x ↦ augment (cs x) (xs x)) := by
  unfold augment; fun_prop

def render (v : List ℕ × Work) :=
  let xs := v.1
  let cs := v.2.2.2.1
  let ys := xs.drop 3
  stream (xs ++ (List.range (num xs 1)).flatMap fun i ↦ augment cs (nth ys i))

@[fun_prop] theorem render_fast : Fast render := by unfold render; fun_prop

theorem lookup_eq {bs : List Bag} (p : Palette) (b : Bag) (hb : b ∈ bs)
    (nd : (bs.map Bag.id).Nodup) : lookup (bs.map (done p)) b.id = Basic.tag p b.id b.rep := by
  induction bs with
  | nil => contradiction
  | cons a bs ih =>
    obtain ⟨hn,nd⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp hb with rfl|hb
    · simp [lookup,done]
    have ne : a.id ≠ b.id := fun e ↦ hn (e.symm ▸ List.mem_map_of_mem hb)
    simpa only [lookup,List.map_cons,List.filter_cons,done,decide_eq_true_eq,
      if_neg ne] using ih hb nd

def arcData (e : ℕ) (xs : List ℕ) :=
  let a := xs.drop 2
  incidence (num xs 1) e (a.take e) ((a.drop e).take e)

theorem arcData_eq (t : ℕ) (G : Graph v e) (ys : List ℕ) :
    arcData e (graphData t G ++ ys) = table G.incidence := by
  let a := numbers (index G.tail)
  let b := numbers (index G.head)
  have ha : a.length = e := by simp [a,numbers,index]
  have hb : b.length = e := by simp [b,numbers,index]
  have ea : (a ++ (b ++ ys)).take e = a := by rw [← ha]; exact List.take_left
  have eb : ((a ++ (b ++ ys)).drop e).take e = b := by
    rw [← ha,List.drop_left,ha,← hb,List.take_left]
  have first : (graphData t G ++ ys).drop 2 = a ++ (b ++ ys) := by
    simp [graphData,a,b]
  have second : num (graphData t G ++ ys) 1 = v := by
    simp [num,graphData,List.getD_eq_getElem?_getD]
  simp only [arcData,first,second,ea,eb]
  exact incidence_eq G

variable {n k : ℕ} {A : Mat ℤ k n} {M : Matroid (Fin n)} {w : Stage} {p : Palette}
    {U : SumTree}

theorem augment_eq (ready : w.Ready A M p) (empty : w.pending = []) (star : StarOutput w.tree U)
    (b : Bag) (hb : b ∈ U.bags) (ys : List ℕ) :
    (augment (w.closed.map (done p)) (Data.bag b ++ ys)).map val =
      encodeExtra b.rep (supplement p b.id b.rep) := by
  have need (m : ℕ) (B : Mat ℤ m b.edges) (he : b.rep = .matrix m B) :
      lookup (w.closed.map (done p)) b.id = index (fun i : Fin b.edges ↦ p b.id i.val) := by
    have nd : (w.closed.map Bag.id).Nodup := by
      simpa [Stage.tree,empty] using ready.1.1.1.1.1.2.1
    rw [lookup_eq p b (Star.old star empty hb he) nd,he]; rfl
  unfold augment
  rw [id_at,size_at,body_at]
  change (if (payload b.rep ++ ys).getD 0 0 = 3 then numbers (lookup _ b.id)
    else blockData (if (payload b.rep ++ ys).getD 0 0 = 1
      then arcData b.edges (payload b.rep ++ ys) else tension (arcData b.edges (payload b.rep ++ ys)))).map
    val = _
  cases he : b.rep with
  | graphic v G =>
    rw [payload,if_neg (by simp [graphData,List.getD_eq_getElem?_getD]),if_pos (by rfl),arcData_eq]
    exact blockData_eq _ (Polyhedra.incidence_tu G)
  | cographic v G =>
    rw [payload,if_neg (by simp [graphData,List.getD_eq_getElem?_getD]),if_neg (by simp [graphData,List.getD_eq_getElem?_getD]),arcData_eq,tension_eq]
    exact blockData_eq _ ((dual_tu (normalize_tu (Polyhedra.incidence_tu G))).submatrix _ _)
  | matrix m B =>
    rw [payload,if_pos (by rfl),need m B he]
    exact numbers_index _

theorem render_eq (ready : w.Ready A M p) (empty : w.pending = []) (star : StarOutput w.tree U) :
    ∃ xs, render (Star.answer n U,state n p w) = stream xs ∧
      (finish U p).encode n = ([], xs.map val) := by
  let z := U.bags.flatMap Data.bag ++ U.links.flatMap (edgeData ∘ edge)
  let f := fun i ↦ augment (w.closed.map (done p)) (nth z i)
  let xs := Star.answer n U ++ (List.range U.bags.length).flatMap f
  refine ⟨xs,?_,?_⟩
  · have numeq : num (Star.answer n U) 1 = U.bags.length := by
      simp [num,Star.answer,List.getD_eq_getElem?_getD]
    have drop : (Star.answer n U).drop 3 = z := by simp [Star.answer,z]
    simp only [render,numeq,drop]
    rfl
  · rw [show xs = _ ++ _ from rfl,List.map_append,Star.answer_eq ready empty star]
    rw [Data.flat_range,List.map_flatten,List.map_ofFn]
    refine Prod.ext rfl ?_
    unfold Output.encode finish
    dsimp only
    apply congrArg (U.encode n ++ ·)
    apply congrArg List.flatten
    apply congrArg List.ofFn
    funext i
    obtain ⟨ys,h⟩ := nth_at U.bags (U.links.flatMap (edgeData ∘ edge)) i
    change encodeExtra _ (supplement p _ _) =
      (augment _ (nth (U.bags.flatMap Data.bag ++ _) i.val)).map val
    rw [h]
    exact (augment_eq ready empty star _ (List.get_mem ..) ys).symm

end Extra

/-! ### Input from the two TreePaths rational tapes -/
namespace Input
open IntegerTape Bus Data Driver FastCode Machine
open RationalSolve.Uniform (Rate)
open SignedSums.Tape (op)
open Turing.MultiTapeTM (frame)
open private Cell Grid grid fast_grid pack from GroupOptimization.TU.SignedFactorization

variable {k n w : ℕ} {A : Mat ℤ k n}

abbrev Pair := List ℕ × List ℕ
def dims (k n : ℕ) := [k+1,n+1]
def header (k n : ℕ) : Pair := (dims k n,[])
def matrix (A : Mat ℤ k n) : Pair := (entries (table A),dims k n)
def height (xs : List ℕ) := xs.getD 0 0 - 1
def width (xs : List ℕ) := xs.getD 1 0 - 1
def stepWord (x : Pair) := unary (height x.1 * width x.1) ++ (false::raw x.1)
def decode (x : Pair) : MatData :=
  let n := width x.2
  (height x.2,n,grid (height x.2) n fun i j ↦
    let d := x.1.getD (i*n+j) 0
    (decide (d=0),decide (d=2)))

@[fun_prop] theorem height_fast : Fast height := by unfold height; fun_prop
@[fun_prop] theorem width_fast : Fast width := by unfold width; fun_prop
@[fun_prop] theorem stepWord_fast : Fast stepWord := by unfold stepWord; fun_prop
@[fun_prop] theorem decode_fast : Fast decode := by unfold decode; fun_prop

@[simp] theorem height_dims (k n : ℕ) : height (dims k n) = k := Nat.add_sub_cancel _ _
@[simp] theorem width_dims (k n : ℕ) : width (dims k n) = n := Nat.add_sub_cancel _ _

theorem get_entry (ht : ∀ i j, Ternary (A i j)) (i : Fin k) (j : Fin n) :
    (entries (table A)).getD (i.val*n+j.val) 0 = digit (pack (A i j)) := by
  apply Star.val_inj
  rw [digit_eq (ht i j)]
  have he := RationalSolve.rowMajor_at (A.map Int.cast) i j
  change ((TreePaths.entries A)[i.val*n+j.val]?).getD 0 = (A i j : ℚ) at he
  rw [← entries_eq ht] at he
  have lt : i.val*n+j.val < (entries (table A)).length := by
    rw [entries_len]
    have hb := (Fin.mkDivMod i j).isLt
    simpa [Nat.mul_comm n i.val] using hb
  simpa [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem lt] using he

theorem decode_eq (ht : ∀ i j, Ternary (A i j)) : decode (matrix A) = table A := by
  simp only [decode,matrix,height_dims,width_dims]
  apply table_grid
  intro i j
  rw [get_entry ht i j]
  rcases ht i j with h|h|h <;> simp [h,digit,pack]

def initialWork (x : Pair) : Work := (width x.2,[origin (decode x)],[],[])
@[fun_prop] theorem initialWork_fast : Fast initialWork := by unfold initialWork; fun_prop

theorem initialWork_eq (ht : ∀ i j, Ternary (A i j)) (tu : TotallyUnimodular A) (p : Palette) :
    initialWork (matrix A) = state n p (start (normalize A tu)) := by
  rw [initialWork,decode_eq ht,origin_eq tu,show (matrix A).2 = dims k n from rfl,width_dims]
  rfl

def prepareInput (w : ℕ) : Program := .seq (op (.literal 5 .one)) (.seq (op (.literal 6 .one))
  (.seq (op (.literal (w+5) .one)) (.seq (op (.ratMove 0 .right))
    (.seq (op (.ratMove 0 .right)) (op .push)))))

def prepared (s : Store) (w : ℕ) :=
  let z := ((s.putRat 5 1).putRat 6 1).putRat (w+5) 1
  rat z 0 (((z.rat 0).move .right).move .right)

theorem prepareInput_run (s : Store) (hf : s.flag = false) (hq : s.queryRev = []) (w : ℕ) :
    Paid (prepareInput w) s (buf (prepared s w) [false]) 17 := by
  let t := ((s.putRat 5 1).putRat 6 1).putRat (w+5) 1
  let u := rat t 0 ((t.rat 0).move .right)
  have h₁ : Paid (op (.ratMove 0 .right)) t u 1 := Bus.tick rfl
  have h₂ : Paid (op (.ratMove 0 .right)) u (prepared s w) 1 := by
    apply Bus.tick
    simp [op,step,primitive,RationalTape.primitive,u,t,rat,prepared,Function.update_idem]
  have hp : Paid (op .push) (prepared s w) (buf (prepared s w) [false]) 1 := by
    have h := pushed_run (prepared s w)
    simpa only [pushed,buf,prepared,rat,RationalTape.Store.putRat,hf,hq] using h
  exact (lit s 5 .one).seq ((lit _ 6 .one).seq ((lit _ (w+5) .one).seq
    (h₁.seq (h₂.seq hp))))

theorem parse_free (w : ℕ) : OracleFree (parse w) := by repeat' constructor

def readHeader (w : ℕ) := (prepareInput w).seq (parse 0)

theorem readHeader_free (w : ℕ) : OracleFree (readHeader w) := by
  refine ⟨?_,parse_free _⟩; repeat' constructor

def headerPrice (k n : ℕ) := 1+17+50*((raw (dims k n)).length+1)^2

theorem readHeader_run (w : ℕ) (hw : 5 ≤ w) (A : Mat ℤ k n) :
    ∃ z, Paid (readHeader w) (TreePaths.input A) (buf z (raw (header k n))) (headerPrice k n) ∧
      (z.rat 6).read = 1 ∧ z.rat 1 = strip (TreePaths.entries A) 0 ∧
      Kept w z ∧ RationalTape.Fresh 0 z := by
  let s := prepared (TreePaths.input A) w
  have one : (s.rat (0+5)).read = 1 := by
    simp [s,prepared,rat,RationalTape.Store.putRat,RationalTape.Tape.read,RationalTape.Tape.write,Function.update_of_ne (show 5 ≠ w+5 by omega)]
  have hold : Holds s 0 ((dims k n).map val) := by
    simp only [dims,List.map_cons,List.map_nil,val_succ]
    intro i
    fin_cases i <;> simp [s,prepared,rat,RationalTape.Store.putRat,RationalTape.Tape.move,TreePaths.input,initial,RationalTape.initial]
  have pos : (s.rat 0).pos = (dims k n).length := by
    simp [s,prepared,rat,RationalTape.Store.putRat,RationalTape.Tape.move,TreePaths.input,initial,RationalTape.initial,dims]
  obtain ⟨z,hz,run⟩ := parse_run s 0 one (dims k n) hold pos [false] false
  have eq : front (dims k n) [false] = raw (header k n) := by
    change _ = frame (raw (dims k n)) ++ []
    simp [frame,front]
  rw [eq] at run
  refine ⟨z,(prepareInput_run (TreePaths.input A) rfl rfl w).seq run,?_,?_,⟨?_,?_,?_,hz.out⟩,?_⟩
  · rw [hz.rat _ (by omega)]
    simp [s,prepared,rat,RationalTape.Store.putRat,RationalTape.Tape.read,RationalTape.Tape.write,Function.update_of_ne (show 6 ≠ w+5 by omega)]
  · rw [hz.rat _ (by omega)]
    simp [s,prepared,rat,RationalTape.Store.putRat]; rfl
  · rw [hz.rat _ (by omega)]
    simp [s,prepared,rat,RationalTape.Store.putRat,show w+3≠5 by omega,show w+3≠6 by omega,
      TreePaths.input,initial,RationalTape.initial]
  · rw [hz.rat _ (by omega)]
    simp [s,prepared,rat,RationalTape.Store.putRat,show w+4≠5 by omega,show w+4≠6 by omega,
      TreePaths.input,initial,RationalTape.initial]
  · rw [hz.rat _ (by omega)]
    simp [s,prepared,rat,RationalTape.Store.putRat,RationalTape.Tape.read,RationalTape.Tape.write]
  · intro i _
    rw [hz.bit]
    simp [s,prepared,rat,RationalTape.Store.putRat,TreePaths.input,initial]

def readEntries := (marchR 1 .right).seq (parse 1)
def entryPrice (k n : ℕ) := 1+(3+4*(k*n))+50*(k*n*5+1)^2

theorem readEntries_run {s : Store} (hw : 5 ≤ w)
    (h : ∀ i j, Ternary (A i j)) (one : (s.rat 6).read = 1) (data : s.rat 1 = strip (TreePaths.entries A) 0)
    (kept : Kept w s) (fresh : RationalTape.Fresh 0 s) :
    ∃ z, Paid readEntries (buf s (stepWord (header k n))) (buf z (raw (matrix A))) (entryPrice k n) ∧
      Kept w z ∧ RationalTape.Fresh (w+1) z := by
  let u := rat s 1 {s.rat 1 with pos := k*n}
  have he : (s.rat 1).pos = 0 := by rw [data]; rfl
  have a := marchR_run s 1 .right (k*n) (false::raw (dims k n)) false
  rw [show shift .right (s.rat 1).pos (k*n) = k*n by simp [shift,he]] at a
  have one' : (u.rat (1+5)).read = 1 := by simp [u,rat,one]
  have hold : Holds u 1 ((entries (table A)).map val) := by
    rw [entries_eq h]
    intro i
    simp [u,rat,data,strip,List.getElem?_eq_getElem i.isLt]
  have pos : (u.rat 1).pos = (entries (table A)).length := by simp [u,rat,entries_len]
  obtain ⟨z,hz,b⟩ := parse_run u 1 one' _ hold pos (false::raw (dims k n)) false
  have eq : front (entries (table A)) (false::raw (dims k n)) = raw (matrix A) := by
    change _ = frame (raw (entries (table A))) ++ raw (dims k n)
    simp [frame,front]
  rw [eq] at b
  have le := Machine.raw_entries A
  have price : 50*((raw (entries (table A))).length+1)^2 ≤ 50*(k*n*5+1)^2 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ le) _)
  simp only [stepWord,header,height_dims,width_dims]
  refine ⟨z,(a.seq b).mono (Nat.add_le_add_left price _),⟨?_,?_,?_,hz.out.trans kept.out⟩,?_⟩
  · rw [hz.rat _ (by omega)]; simp [u,rat,kept.data]
  · rw [hz.rat _ (by omega)]; simp [u,rat,kept.tree]
  · rw [hz.rat _ (by omega)]; simp [u,rat,kept.one]
  · intro i _
    rw [hz.bit]; exact fresh i (Nat.zero_le _)

def firstPrice (R : Rate) (k n : ℕ) :=
  1+headerPrice k n+(1+R.eval (raw (header k n)).length + entryPrice k n)

def room (R : Rate) (x : Pair) :=
  let k := height x.2
  let n := width x.2
  2+k*n+2*firstPrice R k n

def size (k n : ℕ) := 2*(k*n*5)+1+(raw (dims k n)).length
def price (R S : Rate) (v : ℕ × ℕ) :=
  1+firstPrice R v.1 v.2+S.eval (size v.1 v.2)

@[fun_prop] theorem firstPrice_fast (R : Rate) {α} [Wire α] {k n : α → ℕ}
    (hk : Fast k) (hn : Fast n) : Fast (fun x ↦ firstPrice R (k x) (n x)) := by
  unfold firstPrice headerPrice entryPrice header dims; fun_prop
@[fun_prop] theorem room_fast (R : Rate) : Fast (room R) := by unfold room; fun_prop
@[fun_prop] theorem price_fast (R S : Rate) : Fast (price R S) := by
  unfold price size dims; fun_prop

def Starts (w : ℕ) (prog : Program) (cost : ℕ × ℕ → ℕ) : Prop :=
  OracleFree prog ∧ Fast cost ∧ ∀ k n (A : Mat ℤ k n), (∀ i j, Ternary (A i j)) →
    ∀ (tu : TotallyUnimodular A) (p : Palette), ∃ s, Clean w s ∧
      Paid prog (TreePaths.input A) (buf s (raw (state n p (start (normalize A tu))))) (cost (k,n))

theorem starts (w : ℕ) (hw : 5 ≤ w) : ∃ prog cost, Starts w prog cost := by
  obtain ⟨a,R,ha,f⟩ := FastCode.compile 0 stepWord_fast
  obtain ⟨b,S,hb,g⟩ := tidy w (room_fast R) (out := fun x ↦ raw (initialWork x)) (by fun_prop)
  refine ⟨((readHeader w).seq (a.seq readEntries)).seq b,price R S,
    ⟨⟨readHeader_free _,ha,count_free trivial,parse_free _⟩,hb⟩,price_fast ..,?_⟩
  intro k n A ht tu p
  obtain ⟨s,init,one,data,keep,fresh⟩ := readHeader_run w hw A
  obtain ⟨z,read,hz,hf⟩ := readEntries_run hw ht one data keep fresh
  have startRun := init.seq ((f s _ fresh).seq read)
  have room' : LocalRoom w (TreePaths.input A) (2+k*n) := by
    have len : (TreePaths.entries A).length = k*n := by rw [← entries_eq ht,List.length_map,entries_len]
    have small : Room (TreePaths.input A) (2+k*n) := Room.initial _ _ (by simp) (by simp [len])
    exact ⟨fun i _ ↦ small.rat i,fun i _ ↦ small.bit i,small.query⟩
  have sheltered : Sheltered z (w+1) (room R (matrix A)) := by
    obtain ⟨t,exec,le,_⟩ := startRun
    have bound : 2+k*n + 2*t.length ≤ room R (matrix A) := by
      simp only [room,matrix,height_dims,width_dims]
      exact Nat.add_le_add_left (Nat.mul_le_mul_left 2 le) _
    exact ((room'.exec exec).mono bound).wipe
  obtain ⟨u,hu,run⟩ := g _ _ hz hf sheltered
  rw [initialWork_eq ht tu p] at run
  have sizeLe : (raw (matrix A)).length ≤ size k n := by
    rw [matrix,raw_pair,size]
    exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left _ (raw_entries A)) _) _
  exact ⟨u,hu,startRun.seq (run.mono (S.mono sizeLe))⟩

end Input

/-! ### Assembly and the common polynomial -/

namespace Assembly
open IntegerTape Bus Embed Driver Machine FastCode
open RationalSolve.Uniform (Rate)

def send (w : ℕ) := feed (printOne 0 (w+5))

theorem send_free (w : ℕ) : OracleFree (send w) :=
  ⟨trivial,⟨number_free ..,trivial⟩,trivial⟩

def ReadyToEmit (r : Routines) (prog : Program) (fee : ℕ × ℕ → ℕ) : Prop :=
  OracleFree prog ∧ Fast fee ∧
  ∀ k n (A : Mat ℤ k n), 1 ≤ n → (∀ i j, Ternary (A i j)) → TotallyUnimodular A →
    ∃ (M : Matroid (Fin n)) (ord : TableOrder A) (p : Palette) (o : Output) (s : Store)
      (xs : List ℕ), SignedSums.RepresentsAll A M ∧ Clean r.width s ∧ o.encode n = ([],xs.map val) ∧
      Receipt prog (TreePaths.input A) (buf s (stream xs)) (fee (k,n))
        (fun E _ _ ↦ ∃ i, Suffix r E A M o i (start ord) p)

variable {r : Routines} {d c e i j : ℕ} {prog : Program} {fee : ℕ × ℕ → ℕ}

set_option maxHeartbeats 1500000 in
theorem build (net : Net.CallsFit r c d) (sfm : ApplyMask.SFM r.sfm r.coeff e)
    (fit : space r.sfm ≤ r.width) (sharp : Star.Sharp r.refine i j)
    (useTree : space r.refine ≤ r.width) :
    ∃ prog fee, ReadyToEmit r prog fee := by
  obtain ⟨init,cost,hinit,hcost,begin⟩ := Input.starts _ net.1
  obtain ⟨visit,B,hb⟩ := Machine.visit net sfm fit
  obtain ⟨mark,C,hc⟩ := stamps r
  obtain ⟨final,R,hfinal,rewrite⟩ := Star.refine_action sharp net.1 useTree Extra.render_fast
  let total := fun y : ℕ × ℕ ↦ 1+cost y+(1+processFee B C y.2+R.eval (stateBound y.2))
  have free := drive_free (p := .seq visit mark) ⟨hb.1,hc.1⟩
  refine ⟨init.seq ((mark.seq (drive (visit.seq mark))).seq final),total,
    ⟨hinit,⟨hc.1,free⟩,hfinal⟩,by unfold total; fun_prop,?_⟩
  intro k n A hn tern tu
  obtain ⟨M,rep,_⟩ := BinaryMatroids.exists_column_matroid (A.map (Int.castRingHom ℚ)) univ
  let ord := normalize A tu
  let p : Palette := fun _ _ ↦ 0
  have ready : (start ord).Ready A M p := start_ready hn tu rep p
  obtain ⟨s,hs,startRun⟩ := begin k n A tern tu p
  obtain ⟨v,q,hv,hq,empty,loop⟩ := process hb hc hn ready (compact_start ord)
  obtain ⟨U,hu,⟨seen,spec⟩,finishRun⟩ := rewrite k n A M v q hv empty
  obtain ⟨xs,render,out⟩ := Extra.render_eq hv empty spec.1
  rw [render] at finishRun
  have run := loop.seq (finishRun.mono (R.mono (state_bound hn hv.1.1 hq q)))
  obtain ⟨z,hz,history⟩ := run s hs
  refine ⟨M,ord,p,finish U q,z,xs,rep,hz,out,Receipt.pre startRun (history.map ?_)⟩
  rintro E a b lt ⟨middle,_,_,⟨i,j,le,atEnd,chain⟩,refine⟩
  exact ⟨i,chain _ (Suffix.finalize atEnd hv empty (Star.before refine le) hu spec)⟩

def price (fee : ℕ × ℕ → ℕ) (x : ℕ × ℕ) :=
  let m := fee x
  1 + m + 20*((2+x.1*x.2+2*m)+1)^2 + (40*(1+x.1+x.2)^2+3)

theorem price_fast (h : Fast fee) : Fast (price fee) := by unfold price; fun_prop

open Turing.MultiTapeTM ComputableTidilyInPolyTime in
theorem polynomial {f : ℕ × ℕ → ℕ} (h : Fast f) :
    ∃ C d : ℕ, ∀ k n, f (k,n) ≤ C*(1+k+n)^d := by
  obtain ⟨C,d,hc⟩ := (polyBounded h).exists_le
  refine ⟨C*2^d,d,fun k n ↦ ?_⟩
  have he : f (k,n) ≤ C*((raw (k,n)).length + 1)^d := hc (k,n)
  rw [mul_assoc,← mul_pow]
  exact he.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by rw [raw_pair,raw_num,raw_num]; omega) _))

theorem complete (h : ReadyToEmit r prog fee) (hw : 5 ≤ r.width)
    (hs : OracleFree r.support) (hg : OracleFree r.signs) (hr : OracleFree r.refine) :
    Arithmetic := by
  obtain ⟨C,d,hc⟩ := polynomial (price_fast h.2.1)
  refine ⟨prog.seq (send r.width),r,C,d,⟨h.1,send_free _⟩,hw,hs,hg,hr,?_⟩
  intro k n A hn tern tu
  obtain ⟨M,ord,p,o,s,xs,rep,clean,he,session⟩ := h.2.2 k n A hn tern tu
  have len : (stream xs).length ≤ 2+k*n+2*fee (k,n) := by
    have l : (TreePaths.entries A).length = k*n := by
      rw [← Data.entries_eq tern,List.length_map,Data.entries_len]
    have room : Room (TreePaths.input A) (2+k*n) := Room.initial _ _ (by simp) (by simp [l])
    have h₀ : LocalRoom r.width (TreePaths.input A) (2+k*n) :=
      ⟨fun i _ ↦ room.rat i,fun i _ ↦ room.bit i,room.query⟩
    obtain ⟨t,exec,le,_⟩ := session.paid
    exact (h₀.exec exec).query.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ le) _)
  have publicRun := print_run s 0 (r.width+5) (by omega) clean.one xs [] false
  rw [List.append_nil] at publicRun
  let z := buf (xs.foldl (printed 0) s) []
  have ho : z.result = o.encode n := by
    change (xs.foldl (printed 0) s).result = _
    rw [print_all,clean.out,he]
    rfl
  have emit : Paid (send r.width) (buf s (stream xs)) z (20*((2+k*n+2*fee (k,n))+1)^2) :=
    publicRun.mono (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ len) _))
  have bound := hc k n
  simp only [price] at bound
  have f : Fits (TreePaths.input A) (C*(1+k+n)^d) := by
    have fit := TreePaths.input_fits tern
    have bits := TreePaths.inputBits_bound tern
    exact ⟨fun a b ↦ (fit.1 a b).trans (by omega),fun q hq ↦ (fit.2 q hq).trans (by omega)⟩
  have good := (session.post emit).mono ((Nat.le_add_right ..).trans bound)
  obtain ⟨t,run,le,writes,rec'⟩ := good
  let E : Execution := ⟨prog.seq (send r.width),TreePaths.input A,t⟩
  obtain ⟨i,suffix⟩ := rec' E 0 (0+t.length) 0 le_rfl le_rfl
    ⟨[],[],[],rfl,by simp [E],.refl ..⟩
  exact ⟨o,t,z,Suffix.root rep ord run ho suffix,le,f,writes⟩

theorem arithmetic : Arithmetic := by
  obtain ⟨sf,coef,deg,sfm⟩ := ApplyMask.sfm
  obtain ⟨support,signs,emit,binary,check,C,d,hs,hg,_,net⟩ := TreePaths.main
  obtain ⟨refineProg,i,j,sharp⟩ := Star.sharp
  let width := 5+space sf+space support+space signs+space refineProg
  let r : Routines := ⟨width,sf,coef,support,signs,refineProg⟩
  have hn : Net.CallsFit r C d := by
    refine ⟨by dsimp [r,width]; omega,by dsimp [r,width]; omega,by dsimp [r,width]; omega,?_⟩
    intro a b A tern
    obtain ⟨_,t,mid,v,z,s,g,within,result,_⟩ := net a b A tern
    exact ⟨t,mid,v,z,s,g,within,result⟩
  obtain ⟨p,f,h⟩ := build hn (e := deg) sfm (by dsimp [r,width]; omega) sharp
    (by dsimp [r,width]; omega)
  exact complete h hn.1 hs hg sharp.1

end Assembly

theorem main : Statement := statement_of_arithmetic Assembly.arithmetic

end GroupOptimization.LaminarTrees
