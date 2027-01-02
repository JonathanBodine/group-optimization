import GroupOptimization.DeltaModularIP.BinaryReductionAndRegularity.LayersAndPacking
import GroupOptimization.DeltaModularIP.LargeCliquesGridsAndWalls.WallsFromGridsHelpers
import GroupOptimization.DeltaModularIP.Shared.BoxGrid.BoxProjection
import GroupOptimization.DeltaModularIP.Shared.Subdivision.PathSum

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Module Function Filter
open scoped Classical
local notation "𝔽₂" => ZMod 2
open Cliques Shared

section

open Shared.Binary Shared.Block Shared.Prune

variable {E I J : Type} [Fintype E] [Fintype I] [Fintype J]

private def wallsFromGrids_aux_witness : Prop :=
  ∀ {X : Type} [Fintype X] (V : BinarySpace X), ¬ Binary.Regular V →
    ∃ (S : Set X) (f : Fin 7 → X), ¬ Binary.Regular (Grid.pinRead V S f)

/-- Add pins while retaining a nonregular seven-element reading. At a
maximal pin set this reading detects every nonzero vector. -/
private theorem wallsFromGrids_aux_maximal (small : wallsFromGrids_aux_witness) (V : BinarySpace E) (bad : ¬ Binary.Regular V) :
    ∃ D : Set E, ¬ Binary.Regular (center V D) ∧ finrank 𝔽₂ (center V D) ≤ 6 := by
  obtain ⟨S, f, fail⟩ := small V bad
  let family := {D | ¬ Binary.Regular (Grid.pinRead V D f)}
  obtain ⟨D, mem, best⟩ := family.toFinset.exists_max_image Set.ncard ⟨S, Set.mem_toFinset.mpr fail⟩
  have hd := Set.mem_toFinset.mp mem
  refine ⟨D, fun h ↦ hd (Replication.regular f h), ?_⟩
  let g := Replication.read 𝔽₂ f
  have ker : center V D ⊓ LinearMap.ker g = ⊥ := by
    apply eq_bot_iff.mpr
    rintro x ⟨hx, hz⟩
    obtain ⟨hv, zero⟩ := Wing.mem_center_iff.mp hx
    rw [Submodule.mem_bot]
    funext e
    change x e = 0
    by_contra nz
    have fresh : e ∉ D := fun h ↦ nz (zero e h)
    have same : Grid.pinRead V (insert e D) f = Grid.pinRead V D f := by
      ext y
      rw [Grid.mem_pinRead, Grid.mem_pinRead]
      constructor
      · rintro ⟨z, h, hD, rfl⟩
        exact ⟨z, h, fun i hi ↦ hD i (.inr hi), rfl⟩
      rintro ⟨z, h, hD, rfl⟩
      let a := z e / x e
      refine ⟨z - a • x, V.sub_mem h (V.smul_mem a hv), ?_, ?_⟩
      · rintro i (rfl | hi)
        · rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, div_mul_cancel₀ _ nz, sub_self]
        simp [hD i hi, zero i hi]
      change g (z - a • x) = g z
      rw [map_sub, map_smul, LinearMap.mem_ker.mp hz, smul_zero, sub_zero]
    have more := best (insert e D) (Set.mem_toFinset.mpr (show insert e D ∈ family from
      fun h ↦ hd (same ▸ h)))
    rw [Set.ncard_insert_of_notMem fresh] at more
    omega
  have rank := finrank_map_add_finrank_inf_ker (center V D) g
  rw [ker, finrank_bot, add_zero] at rank
  rw [← rank]
  have lt : (center V D).map g < ⊤ := by
    apply lt_top_iff_ne_top.mpr
    intro top
    apply hd
    change Binary.Regular ((center V D).map g)
    rw [top, ← show Binary.dual (⊥ : BinarySpace (Fin 7)) = ⊤ by ext; simp [Binary.mem_dual]]
    exact Binary.regular_dual_iff.mpr Binary.regular_bot
  have h := Submodule.finrank_lt_finrank_of_lt lt
  simp at h
  omega

private theorem wallsFromGrids_aux_pins (small : wallsFromGrids_aux_witness) (U : BinarySpace E) (W : Set E)
    (bad : ¬ Binary.Regular (project U W)) :
    ∃ D ⊆ W, ¬ Binary.Regular (project (center U D) W) ∧
      finrank 𝔽₂ (project (center U D) W) ≤ 6 := by
  obtain ⟨P, fail, dim⟩ := wallsFromGrids_aux_maximal small (project U W) bad
  let D := Subtype.val '' P
  have eq : project (center U D) W = center (project U W) P := by
    ext x
    rw [Wing.mem_center_iff, mem_project, mem_project]
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨h, z⟩ := Wing.mem_center_iff.mp hy
      exact ⟨⟨_, h, rfl⟩, fun i hi ↦ z i.val ⟨i,hi,rfl⟩⟩
    rintro ⟨⟨y, hy, rfl⟩, hz⟩
    refine ⟨y, Wing.mem_center_iff.mpr ⟨hy, ?_⟩, rfl⟩
    rintro _ ⟨i, hi, rfl⟩
    exact hz i hi
  exact ⟨D, by rintro _ ⟨i,_,rfl⟩; exact i.property, by rwa [eq], by rwa [eq]⟩

/-- Match six words on one common projection. One word on each of seven
independent labels would make the obstruction regular, so six suffice. -/
private def wallsFromGrids_aux_Thin (U : BinarySpace E) (V : BinarySpace I) : Prop :=
  ∀ z : Fin 6 → E → 𝔽₂, ∃ T : Set E,
    (∀ i, ∃ y ∈ U, Set.EqOn y (z i) T) ∧ HasMinor (project U T) V

omit [Fintype I] [Fintype J] in
private theorem wallsFromGrids_aux_shrink (V : BinarySpace I) (X : BinarySpace J)
    (thin : wallsFromGrids_aux_Thin V X) (U : BinarySpace E) (S : Set E)
    (minor : HasMinor (project U S) V) (z : Fin 6 → E → 𝔽₂) :
    ∃ T ⊆ S, HasMinor (project U T) X ∧ ∀ i, ∃ y ∈ U, Set.EqOn y (z i) T := by
  obtain ⟨P,f,inj,off,rfl⟩ := (Grid.readMinor _ _).mp minor
  obtain ⟨D,sub,identify,det⟩ := Pivots.coordinates (project U S) P
  choose x hx matchD using fun i ↦ identify (z i ∘ Subtype.val)
  obtain ⟨T,agree,keep⟩ := thin (fun i ↦ (z i ∘ Subtype.val - x i) ∘ f)
  let W := D ∪ f '' T
  let g : W → ↥(Subtype.val '' W) := fun i ↦ ⟨i.val.val,⟨i.val,i.property,rfl⟩⟩
  have gi : Injective g := by
    intro i j h
    exact Subtype.ext (Subtype.ext (congrArg (fun k : ↥(Subtype.val '' W) ↦ k.val) h))
  have same : Replication.copies (project U (Subtype.val '' W)) g =
      project (project U S) W := by
    rw [Replication.copies,project,project,project,← Submodule.map_comp,← Submodule.map_comp]
    rfl
  refine ⟨Subtype.val '' W,fun _ ⟨i,_,he⟩ ↦ he ▸ i.property,?_,?_⟩
  · refine (Minor.refl.has.read_inj gi).trans ?_
    rw [same]
    exact (Thin.retain (project U S) inj off sub det T).trans keep
  intro i
  obtain ⟨_,hw,matchT⟩ := agree i
  obtain ⟨w,hw',zero,rfl⟩ := Grid.mem_pinRead.mp hw
  obtain ⟨u,hu,eq⟩ := mem_project.mp ((project U S).add_mem hw' (hx i))
  refine ⟨u,hu,?_⟩
  rintro _ ⟨e,he,rfl⟩
  change (restrictCoords 𝔽₂ S u) e = _
  rw [eq,Pi.add_apply]
  rcases he with h|⟨j,hj,rfl⟩
  · rw [zero e (sub h),zero_add]
    exact matchD i h
  exact eq_sub_iff_add_eq.mp (show w (f j) = z i (f j).val - x i (f j) from matchT hj)

private def wallsFromGrids_aux_patch (m : ℕ) : ℕ := (2^12)^(2^12*m+1)*(m+1) - 1

private theorem wallsFromGrids_aux_sample (m : ℕ) (B : Type) [Fintype B] [Nonempty B]
    (card : Fintype.card B = 2^12)
    (z : Grid.Vertex (wallsFromGrids_aux_patch m) → B) :
    ∃ (r s : Fin (m+1) ↪o Fin (wallsFromGrids_aux_patch m+1)) (b : B), ∀ i j, z (r i,s j) = b := by
  let a := Fintype.card B
  let d := a*m+1
  have many : a^d * (m+1) = wallsFromGrids_aux_patch m+1 := by
    unfold wallsFromGrids_aux_patch d a
    rw [card,Nat.sub_add_cancel (Nat.mul_pos (pow_pos (by decide) _) (Nat.succ_pos _))]
  have enough : d ≤ wallsFromGrids_aux_patch m+1 := by
    rw [← many]
    apply le_trans _ (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
    exact (Nat.lt_two_pow_self (n := d)).le.trans
      (Nat.pow_le_pow_left (show 2 ≤ a by unfold a; rw [card]; decide) _)
  let first : Fin d ↪o Fin (wallsFromGrids_aux_patch m+1) :=
    OrderEmbedding.ofStrictMono (Fin.castLE enough) (fun _ _ h ↦ h)
  let colour (i : Fin (wallsFromGrids_aux_patch m+1)) (j : Fin d) := z (i,first j)
  obtain ⟨r,b,hit⟩ := wallsFromGrids_aux_select (m := m+1) colour (by
    rw [Fintype.card_fun,Fintype.card_fin]; exact many.le)
  have count : (Finset.univ : Finset B).card * m < (Finset.univ : Finset (Fin d)).card := by
    simp [d,a]
  obtain ⟨c,_,high⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (f := b) (fun _ _ ↦ Finset.mem_univ _) count
  obtain ⟨S,sub,size⟩ := Finset.exists_subset_card_eq (show m+1 ≤ _ from high)
  refine ⟨r,(S.orderEmbOfFin size).trans first,c,fun i j ↦ ?_⟩
  exact (congrFun (hit i) _).trans (Finset.mem_filter.mp (sub (S.orderEmbOfFin_mem size j))).2

private theorem wallsFromGrids_aux_integrate {n : ℕ} (z : Fin n → 𝔽₂) :
    ∃ u : Fin (n+1) → 𝔽₂, ∀ i : Fin n, u i.castSucc - u i.succ = z i := by
  let u := Fin.induction (motive := fun _ : Fin (n+1) ↦ 𝔽₂) 0 (fun i a ↦ a - z i)
  exact ⟨u,fun i ↦ by unfold u; rw [Fin.induction_succ,sub_sub_cancel]⟩

/-- Subtract the spoke value from both integrated potentials before
coloring. This uses only two coordinates per word, also for a cone. -/
private theorem wallsFromGrids_aux_colour (m : ℕ) (z : Fin 6 → Cone (wallsFromGrids_aux_patch m) → 𝔽₂) :
    ∃ (r s : Fin (m+1) ↪o Fin (wallsFromGrids_aux_patch m+1)), ∀ k,
      ∃ u, Set.EqOn (rays _ u) (z k) (panel r s) := by
  let n := wallsFromGrids_aux_patch m
  choose x dx using fun k (j : Fin (n+1)) ↦ wallsFromGrids_aux_integrate (fun i : Fin n ↦ z k (.inl (.inl (i,j))))
  choose y dy using fun k (i : Fin (n+1)) ↦ wallsFromGrids_aux_integrate (fun j : Fin n ↦ z k (.inl (.inr (i,j))))
  let col (v : Grid.Vertex n) (k : Fin 6) :=
    (x k v.2 v.1 - z k (.inr v),y k v.1 v.2 - z k (.inr v))
  obtain ⟨r,s,b,flat⟩ := wallsFromGrids_aux_sample m (Fin 6 → 𝔽₂ × 𝔽₂) (by simp) col
  refine ⟨r,s,?_⟩
  intro k
  have eq (i j) : x k (s j) (r i) - (b k).1 = z k (.inr (r i,s j)) ∧
      y k (r i) (s j) - (b k).2 = z k (.inr (r i,s j)) := by
    rw [← congrFun (flat i j) k]
    simp [col]
  let u (v : Grid.Vertex n) := if v.2 ∈ Set.range s then x k v.2 v.1 - (b k).1
    else y k v.1 v.2 - (b k).2
  have horiz (i j) (hj : j ∈ Set.range s) : u (i,j) = x k j i - (b k).1 := ite_eq_left hj
  have vert (i j) (hi : i ∈ Set.range r) : u (i,j) = y k i j - (b k).2 := by
    by_cases hj : j ∈ Set.range s
    · rw [horiz _ _ hj]
      obtain ⟨p,rfl⟩ := hi
      obtain ⟨q,rfl⟩ := hj
      exact (eq p q).1.trans (eq p q).2.symm
    exact ite_eq_right hj
  refine ⟨u,?_⟩
  rintro ((⟨i,j⟩|⟨i,j⟩)|⟨i,j⟩) hit
  · change u (i.castSucc,j) - u (i.succ,j) = _
    rw [horiz _ _ hit,horiz _ _ hit,sub_sub_sub_cancel_right]
    exact dx k j i
  · change u (i,j.castSucc) - u (i,j.succ) = _
    rw [vert _ _ hit,vert _ _ hit,sub_sub_sub_cancel_right]
    exact dy k i j
  change i ∈ Set.range r ∧ j ∈ Set.range s at hit
  obtain ⟨⟨p,rfl⟩,⟨q,rfl⟩⟩ := hit
  change u (r p,s q) = z k (.inr (r p,s q))
  rw [horiz _ _ (Set.mem_range_self q),(eq p q).1]

private theorem wallsFromGrids_aux_gridThin (m : ℕ) : wallsFromGrids_aux_Thin (Grid.gradient (wallsFromGrids_aux_patch m)) (Grid.gradient m) := by
  intro z
  obtain ⟨r,s,agree⟩ := wallsFromGrids_aux_colour m (fun i ↦ Sum.elim (z i) 0)
  refine ⟨lines r s,?_,(readLines r s).1⟩
  intro i
  obtain ⟨u,ok⟩ := agree i
  exact ⟨_,⟨u,rfl⟩,fun e h ↦ ok (show Sum.inl e ∈ panel r s from h)⟩

private theorem wallsFromGrids_aux_coneThin (m : ℕ) : wallsFromGrids_aux_Thin (cone (wallsFromGrids_aux_patch m)) (cone m) := by
  intro z
  obtain ⟨r,s,agree⟩ := wallsFromGrids_aux_colour m z
  refine ⟨panel r s,?_,(readLines r s).2⟩
  intro i
  obtain ⟨u,ok⟩ := agree i
  exact ⟨_,⟨u,rfl⟩,ok⟩

private theorem wallsFromGrids_aux_match (U : BinarySpace E) {D W : Set E} (sub : D ⊆ W)
    (dim : finrank 𝔽₂ (project (center U D) W) ≤ 6) :
    ∃ z : Fin 6 → E → 𝔽₂, ∀ T : Set E, (∀ i, ∃ v ∈ center U W, Set.EqOn v (z i) T) →
      project (center U D) T = project (center U W) T ∧
        project (center U (D ∪ T)) W = project (center U D) W := by
  let A := center U D
  let B := center U W
  have ba : B ≤ A := by
    intro y hy
    exact Wing.mem_center_iff.mpr ⟨hy.1, fun i hi ↦ (Wing.mem_center_iff.mp hy).2 i (sub hi)⟩
  let L := project A W
  let b := Module.finBasis 𝔽₂ L
  have lift (i) : ∃ z ∈ A, restrictCoords 𝔽₂ W z = (b i).val := (b i).property
  choose u hu eq using lift
  let z (i : Fin 6) := if h : i.val < finrank 𝔽₂ L then u ⟨i.val,h⟩ else 0
  refine ⟨z, ?_⟩
  intro T agree
  have each (x : E → 𝔽₂) (hx : x ∈ A) : ∃ v ∈ B, Set.EqOn v x T := by
    let y : L := ⟨_, ⟨x,hx,rfl⟩⟩
    have take (i : Fin (finrank 𝔽₂ L)) : ∃ v ∈ B, Set.EqOn v (u i) T := by
      have hi : z (Fin.castLE dim i) = u i := by
        change (if h : i.val < finrank 𝔽₂ L then u ⟨i.val,h⟩ else 0) = _
        rw [dite_eq_left i.isLt]
      rw [← hi]
      exact agree _
    choose v hv same using take
    let a := b.repr y
    let d := ∑ i, a i • (u i - v i)
    have hd : d ∈ A := A.sum_mem fun i _ ↦ A.smul_mem _ (A.sub_mem (hu i) (ba (hv i)))
    have read : restrictCoords 𝔽₂ W d = restrictCoords 𝔽₂ W x := by
      have zero (i) : restrictCoords 𝔽₂ W (v i) = 0 := LinearMap.mem_ker.mp (hv i).2
      simp only [d, map_sum, map_smul, map_sub, eq, zero, sub_zero]
      simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower] using
        congrArg Subtype.val (b.sum_repr y)
    refine ⟨x-d, ⟨U.sub_mem hx.1 hd.1, LinearMap.mem_ker.mpr (by rw [map_sub, read, sub_self])⟩, ?_⟩
    intro e he
    have hz : d e = 0 := by
      simp only [d, Finset.sum_apply, Pi.smul_apply, Pi.sub_apply]
      exact Finset.sum_eq_zero fun i _ ↦ by rw [same i he, sub_self, smul_zero]
    rw [Pi.sub_apply, hz, sub_zero]
  constructor
  · refine le_antisymm ?_ (Submodule.map_mono ba)
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨v,hv,h⟩ := each x hx
    exact ⟨v,hv,funext fun i ↦ h i.property⟩
  apply le_antisymm
  · apply Submodule.map_mono
    intro x hx
    exact Wing.mem_center_iff.mpr ⟨hx.1,fun i hi ↦ (Wing.mem_center_iff.mp hx).2 i (.inl hi)⟩
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨v,hv,h⟩ := each x hx
  refine ⟨x-v, Wing.mem_center_iff.mpr ⟨U.sub_mem hx.1 hv.1,?_⟩, ?_⟩
  · rintro i (hi|hi)
    · rw [Pi.sub_apply, (Wing.mem_center_iff.mp hx).2 i hi, (Wing.mem_center_iff.mp hv).2 i (sub hi), sub_self]
    rw [Pi.sub_apply, h hi, sub_self]
  rw [map_sub,LinearMap.mem_ker.mp hv.2,sub_zero]

private theorem wallsFromGrids_aux_expansionLe (i x : ℕ) : x ≤ gridExpansion i x := by
  induction i with
  | zero => exact le_rfl
  | succ i ih =>
    rw [gridExpansion]
    exact ih.trans ((Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans
      (Nat.le_mul_of_pos_right _ (by positivity)))

private theorem wallsFromGrids_aux_fits (k m : ℕ) :
    3*(wallsFromGrids_aux_patch (gridExpansion k (m+1)-1)+1)-1 ≤ gridExpansion (k+1) (m+1)-1 := by
  let a : ℕ := 2^12
  let j := gridExpansion k (m+1)-1
  have eq : gridExpansion k (m+1) = j+1 := (Nat.sub_add_cancel
    ((Nat.succ_pos m).trans_le (wallsFromGrids_aux_expansionLe k (m+1)))).symm
  have step (c : ℕ) (hc : 3 ≤ c) :
      3*(c^(c*j+1)*(j+1)) ≤ 2*(j+1)*c^(c*(j+1)) := by
    have more : c^(c*j+1)*c ≤ c^(c*(j+1)) := by
      rw [← pow_succ, Nat.mul_add, Nat.mul_one]
      exact Nat.pow_le_pow_right (by omega) (by omega)
    calc
      _ = (j+1)*(c^(c*j+1)*3) := by ring
      _ ≤ 2*(j+1)*(c^(c*j+1)*c) := Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left _ hc)
      _ ≤ _ := Nat.mul_le_mul_left _ more
  rw [gridExpansion]
  change 3*(wallsFromGrids_aux_patch j+1)-1 ≤ 2*gridExpansion k (m+1)*a^(a*gridExpansion k (m+1))-1
  have card : wallsFromGrids_aux_patch j+1 = a^(a*j+1)*(j+1) := Nat.sub_add_cancel (Nat.mul_pos (pow_pos (by decide) _) (Nat.succ_pos _))
  rw [card,eq]
  exact Nat.sub_le_sub_right (step a (by decide)) _

private theorem wallsFromGrids_aux_retention (small : wallsFromGrids_aux_witness) (F : ℕ → Type)
    [∀ n, Fintype (F n)] (R : ∀ n, BinarySpace (F n))
    (shrink : ∀ {j n : ℕ}, j ≤ n → HasMinor (R n) (R j))
    (replicate : ∀ m, HasMinor (R (3*(m+1)-1)) (triples (R m)))
    (thin : ∀ m, wallsFromGrids_aux_Thin (R (wallsFromGrids_aux_patch m)) (R m)) (k m : ℕ) :
    ∀ {E : Type} [Fintype E] (U : BinarySpace E),
      layers U ≤ k → HasMinor U (R (gridExpansion k (m+1)-1)) →
      ∃ S : Set E, Binary.Regular (project U S) ∧ HasMinor (project U S) (R m) := by
  induction k with
  | zero =>
    intro E _ U bound hit
    have reg := (Flag.vanishing U).mp (Nat.eq_zero_of_le_zero bound)
    let e := Equiv.Set.univ E
    have eq : Replication.copies (project U Set.univ) e.symm = U := by
      rw [Replication.copies, project, ← Submodule.map_comp]
      change U.map LinearMap.id = U
      simp
    exact ⟨_, reg.project Set.univ, (Minor.refl.has.relabel e.symm).trans (by rw [eq]; exact hit)⟩
  | succ k ih =>
    let j := gridExpansion k (m+1)-1
    let l := wallsFromGrids_aux_patch j
    intro E _ U bound hit
    have many := (shrink (wallsFromGrids_aux_fits k m)).trans (replicate l)
    obtain ⟨W,S,_,dis,_,minor,keep,_,_⟩ := branches U (R l) (hit.trans many)
    have iterate (X : Set E) (low : layers (project U X) ≤ k)
        (minor : HasMinor (project U X) (R j)) :
        ∃ S : Set E, Binary.Regular (project U S) ∧ HasMinor (project U S) (R m) := by
      obtain ⟨T, reg, found⟩ := ih _ low minor
      let f : T → E := fun x ↦ x.val.val
      have inj : Injective f := Subtype.val_injective.comp Subtype.val_injective
      let e := Equiv.ofInjective f inj
      have eq : Replication.copies (project U (Set.range f)) e = project (project U X) T := by
        rw [Replication.copies, project, project, project, ← Submodule.map_comp, ← Submodule.map_comp]
        rfl
      rw [← eq] at reg found
      refine ⟨_, ?_, (Minor.refl.has.relabel e).trans found⟩
      have back := Replication.regular e.symm reg
      rwa [Replication.copies_leftInverse _ e.apply_symm_apply] at back
    by_cases reg : Binary.Regular (project U W)
    · obtain ⟨T, incl, smallMinor, _⟩ := wallsFromGrids_aux_shrink _ _ (thin j) U W minor 0
      have regT : Binary.Regular (project U T) := by
        have eq : Replication.copies (project U W) (Set.inclusion incl) = project U T := by
          rw [Replication.copies, project, ← Submodule.map_comp]; rfl
        rw [← eq]
        exact Replication.regular _ reg
      exact iterate T (((Flag.vanishing _).mpr regT).trans_le (Nat.zero_le _)) smallMinor
    obtain ⟨D, sub, bad, dim⟩ := wallsFromGrids_aux_pins small U W reg
    obtain ⟨z, correct⟩ := wallsFromGrids_aux_match U sub dim
    obtain ⟨T, inside, retained, same⟩ := wallsFromGrids_aux_shrink _ _ (thin j) (center U W) S keep z
    obtain ⟨a, b⟩ := correct T same
    have last : ¬ Binary.Regular (sectionSpace U (D ∪ T)ᶜ) := by
      intro h
      have c := Wing.Cost.center_regular h
      rw [compl_compl] at c
      exact bad (b ▸ c.project W)
    have positive := Nat.pos_of_ne_zero ((Flag.vanishing _).not.mpr last)
    have less := (basicProperties U U U (D ∪ T)).2.2.2.2.2.2
    rw [layers_eq,layers_eq,layers_eq,proj_eq,sect_eq] at less
    replace less := less.trans bound
    apply iterate (D ∪ T) (by rw [layers_eq]; omega)
    apply returnPins U _ D T (dis.mono sub inside)
    rwa [a]

open Shared.Interior Shared.BoxGrid

private theorem wallsFromGrids_aux_threeGrid (m : ℕ) :
    HasMinor (Grid.gradient (3*(m+1)-1)) (triples (Grid.gradient m)) := by
  obtain ⟨f,inj,eq⟩ := Grid.packing m 3 (by decide)
  have same : triples (Grid.gradient m) = Grid.repeated (Grid.gradient m) 3 := by
    ext x
    rw [Grid.repeated,Submodule.mem_iInf]
    rfl
  rw [same,← eq]
  exact Minor.refl.has.read_inj inj

private theorem wallsFromGrids_aux_threeCone (m : ℕ) :
    HasMinor (cone (3*(m+1)-1)) (triples (cone m)) := by
  rw [← Triple.cone_eq]
  exact Minor.refl.has.read_inj Triple.injective

private theorem wallsFromGrids_aux_flexible (r : ℕ) :
    Flexible (Subdivision.tension 𝔽₂ (fun e : WallEdge r ↦ e.val.1)
      (fun e ↦ e.val.2)) (2*r) := by
  let p (u : ↥(sites r)) : Grid.Vertex (2*r) :=
    (u.val.1.castSucc, ⟨u.val.2.val, by omega⟩)
  have inj : Injective p := by
    intro u v eq
    exact Subtype.ext (Prod.ext (Fin.ext (congrArg (fun z ↦ z.1.val) eq))
      (Fin.ext (congrArg (fun z ↦ z.2.val) eq)))
  have edge (e : WallEdge r) : ∃ a : Grid.Edge (2*r), left a = p e.val.1 ∧ right a = p e.val.2 := by
    rcases e.property with ⟨nx,sy⟩ | ⟨sx,ny,_⟩
    · refine ⟨.inl (e.val.1.val.1,(p e.val.1).2), rfl, Prod.ext (Fin.ext nx) ?_⟩
      exact Fin.ext (congrArg (fun x : Fin r ↦ x.val) sy)
    · refine ⟨.inr ((p e.val.1).1,⟨e.val.1.val.2.val,by omega⟩), rfl, Prod.ext ?_ (Fin.ext ny)⟩
      exact congrArg Fin.castSucc sx
  choose f l h using edge
  have one : Injective f := by
    intro e g eq
    exact Subtype.ext (Prod.ext (inj (by rw [← l, ← l, eq])) (inj (by rw [← h, ← h, eq])))
  refine ⟨f, one, ⟨fun e ↦ ends_ne _, ?_⟩, ?_⟩
  · intro v
    let S := {e : WallEdge r | (left ∘ f) e = v ∨ (right ∘ f) e = v}
    let color (e : WallEdge r) : Fin 3 :=
      if e.val.1.val.1 = e.val.2.val.1 then 2 else ⟨e.val.1.val.1.val%2,by omega⟩
    have touch (e : S) : p e.val.val.1 = v ∨ p e.val.val.2 = v := by
      simpa only [S,Set.mem_ofPred_eq,comp_apply,l,h] using e.property
    have uniq : Injective (fun e : S ↦ color e.val) := by
      intro e g eq
      have a := e.val.property
      have b := g.val.property
      have c := congrArg Fin.val eq
      apply Subtype.ext
      apply Subtype.ext
      apply Prod.ext <;> apply Subtype.ext <;>
        rcases touch e with u|u <;> rcases touch g with w|w <;>
        have same := congrArg Subtype.val (inj (u.trans w.symm)) <;>
        simp only [WallStep, color, Fin.ext_iff, Prod.ext_iff] at a b c same ⊢ <;>
        split_ifs at c <;> norm_num at c <;> omega
    change S.ncard ≤ 3
    rw [← Nat.card_coe_set_eq]
    exact (Nat.card_le_card_of_injective _ uniq).trans_eq (Nat.card_fin 3)
  have value (u : Grid.Vertex (2*r) → 𝔽₂) :
      Replication.read 𝔽₂ f (Grid.difference (2*r) u) =
        Subdivision.diff 𝔽₂ (fun e : WallEdge r ↦ e.val.1) (fun e ↦ e.val.2) (u ∘ p) := by
    funext e
    change Grid.difference (2*r) u (f e) = u (p e.val.2) - u (p e.val.1)
    rw [Interior.value, l, h, CharTwo.sub_eq_add, add_comm]
  ext x
  constructor
  · rintro ⟨a,rfl⟩
    let u := Function.extend p a 0
    have same : u ∘ p = a := funext (inj.extend_apply a 0)
    exact ⟨_,⟨u,rfl⟩,by rw [value, same]⟩
  rintro ⟨_,⟨u,rfl⟩,rfl⟩
  exact ⟨_,(value u).symm⟩

private theorem wallsFromGrids_aux_wall (r : ℕ) (hr : 2 ≤ r) (V : BinarySpace E)
    (draw : Patterns V (2*r)) : ∃ H : Wall E r, proj V H.edges = H.cut := by
  let a (e : WallEdge r) := e.val.1
  let z (e : WallEdge r) := e.val.2
  obtain ⟨d,f,inj,eq⟩ := Subdivision.realize V a z (draw _ (wallsFromGrids_aux_flexible r))
  let b := Equiv.ofInjective f inj
  let H : Wall E r := ⟨hr,d,Set.range f,b.symm⟩
  have test (u : H.Vertex → 𝔽₂) (s : Subdivision.Steps d) :
      Subdivision.diff 𝔽₂ (Subdivision.source a d) (Subdivision.target z d) u s =
        u (H.left (b s)) + u (H.right (b s)) := by
    change u (Subdivision.target z d s) - u (Subdivision.source a d s) =
      u (Subdivision.source a d (b.symm (b s))) + u (Subdivision.target z d (b.symm (b s)))
    rw [b.symm_apply_apply, CharTwo.sub_eq_add, add_comm]
  refine ⟨H, ?_⟩
  ext y
  constructor
  · rintro ⟨v,hv,rfl⟩
    have hy : v ∘ f ∈ Subdivision.paths 𝔽₂ a z d := eq.le ⟨_,hv,rfl⟩
    obtain ⟨u,hu⟩ := hy
    refine ⟨u, funext fun i ↦ ?_⟩
    obtain ⟨s,rfl⟩ := b.surjective i
    exact (test u s).symm.trans (congrFun hu s)
  rintro ⟨u,rfl⟩
  obtain ⟨v,hv,he⟩ := eq.ge (show Subdivision.diff 𝔽₂ (Subdivision.source a d)
      (Subdivision.target z d) u ∈ Subdivision.paths 𝔽₂ a z d from ⟨_,rfl⟩)
  refine ⟨v,hv,funext fun i ↦ ?_⟩
  obtain ⟨s,rfl⟩ := b.surjective i
  exact (congrFun he s).trans (test u s)

private def wallsFromGrids_aux_small (V : BinarySpace E) : Prop :=
  ∀ {Y : Type} [Fintype Y], Fintype.card Y ≤ 7 →
    ∀ (P : Set E) (f : Y → E), Binary.Regular (Grid.pinRead V P f)

omit [Fintype E] in
private theorem wallsFromGrids_aux_padded (V : BinarySpace E)
    (h : ∀ (P : Set E) (f : Fin 7 → E), Binary.Regular (Grid.pinRead V P f)) :
    wallsFromGrids_aux_small V := by
  intro Y _ bound P f
  cases isEmpty_or_nonempty Y with
  | inl he =>
    rw [show Grid.pinRead V P f = ⊥ by
      ext x
      rw [show x = 0 from funext fun i ↦ isEmptyElim i]
      simp]
    exact Binary.regular_bot
  | inr hn =>
    obtain ⟨b⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card Y ≤ Fintype.card (Fin 7) by simpa using bound)
    obtain ⟨a, ha⟩ := b.injective.hasLeftInverse
    have good := Replication.regular b (h P (f ∘ a))
    change Binary.Regular (Replication.copies
      (Replication.copies (center V P) (f ∘ a)) b) at good
    rw [Replication.copies_comp, Function.comp_assoc, show a ∘ b = id from funext ha,
      Function.comp_id] at good
    exact good

omit [Fintype I] [Fintype J] in
private theorem wallsFromGrids_aux_sum (U : BinarySpace I) (V : BinarySpace J)
    (hu : wallsFromGrids_aux_small U) (hv : wallsFromGrids_aux_small V) :
    wallsFromGrids_aux_small (Binary.directSum U V) := by
  intro Y _ size P f
  let S := f ⁻¹' Set.range Sum.inl
  have l (i : S) : ∃ a, Sum.inl a = f i.val := i.property
  have r (i : ↥(Sᶜ)) : ∃ b, Sum.inr b = f i.val := by
    cases eq : f i.val with
    | inl a => exact False.elim (i.property ⟨a,eq.symm⟩)
    | inr b => exact ⟨b,rfl⟩
  choose g hg using l
  choose t ht using r
  have L := hu ((Fintype.card_le_of_injective _ (Subtype.val_injective (p := (· ∈ S)))).trans size)
    (Sum.inl ⁻¹' P) g
  have R := hv ((Fintype.card_le_of_injective _ (Subtype.val_injective (p := (· ∈ Sᶜ)))).trans size)
    (Sum.inr ⁻¹' P) t
  have eq : Grid.pinRead (Binary.directSum U V) P f =
      Binary.cutSum S (Grid.pinRead U (Sum.inl ⁻¹' P) g) (Grid.pinRead V (Sum.inr ⁻¹' P) t) := by
    ext y
    rw [Grid.mem_pinRead, Binary.mem_cutSum, Grid.mem_pinRead, Grid.mem_pinRead]
    constructor
    · rintro ⟨x,⟨u,v⟩,zero,rfl⟩
      exact ⟨⟨_,u,fun i hi ↦ zero _ hi, funext fun i ↦ congrArg x (hg i)⟩,
        ⟨_,v,fun i hi ↦ zero _ hi, funext fun i ↦ congrArg x (ht i)⟩⟩
    rintro ⟨⟨u,hu',zu,eu⟩,⟨v,hv',zv,ev⟩⟩
    refine ⟨Sum.elim u v, Binary.mem_directSum.mpr ⟨hu',hv'⟩, ?_, ?_⟩
    · rintro (i|j) h
      · exact zu i h
      · exact zv j h
    funext i
    by_cases mem : i ∈ S
    · rw [comp_apply, ← hg ⟨i,mem⟩]
      exact congrFun eu ⟨i,mem⟩
    rw [comp_apply, ← ht ⟨i,mem⟩]
    exact congrFun ev ⟨i,mem⟩
  rw [eq]
  exact L.cutSum R

private theorem wallsFromGrids_aux_repeat (V : BinarySpace E) (bad : ¬ Binary.Regular V)
    (test : wallsFromGrids_aux_small V) (n : ℕ) :
    ∃ (X : Type) (_ : Fintype X) (W : BinarySpace X),
      wallsFromGrids_aux_small W ∧ n ≤ layers W := by
  induction n with
  | zero => exact ⟨E, inferInstance, V, test, Nat.zero_le _⟩
  | succ n ih =>
    obtain ⟨X, inst, W, good, hn⟩ := ih
    have pos : 1 ≤ layers V := Nat.pos_of_ne_zero ((Flag.vanishing _).not.mpr bad)
    exact ⟨X ⊕ E, inferInstance, Binary.directSum W V, wallsFromGrids_aux_sum W V good test,
      (Nat.add_le_add hn pos).trans (sharpLayerBound_aux_plus W V)⟩

omit [Fintype E] [Fintype I] in
private theorem wallsFromGrids_aux_first (W : BinarySpace E) (U : BinarySpace (Fin 7))
    (Z : BinarySpace I) (test : wallsFromGrids_aux_small W)
    (minor : CoordinateMinor W (Binary.directSum U Z)) :
    Binary.Regular U := by
  obtain ⟨P,g,eq⟩ := minor
  rw [sect,compl_compl,proj,← Submodule.map_comp] at eq
  let a := Subtype.val ∘ g
  change Grid.pinRead W P a = Binary.directSum U Z at eq
  have first : Replication.copies (Binary.directSum U Z) Sum.inl = U := by
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact hx.1
    · intro hz
      exact ⟨Sum.elim z 0, Binary.mem_directSum.mpr ⟨hz,Z.zero_mem⟩,rfl⟩
  rw [← first, ← eq]
  change Binary.Regular (Replication.copies (Replication.copies (center W P) a) Sum.inl)
  rw [Replication.copies_comp]
  exact test (by simp) P (a ∘ Sum.inl)

/-- Recover the seven-element obstruction from the one-block packing conclusion.
If all small readings were regular, this would persist under disjoint sums,
whereas the number of nonregular layers would grow without bound. -/
private theorem wallsFromGrids_aux_seven : wallsFromGrids_aux_witness := by
  intro X inst V bad
  by_contra! good
  obtain ⟨Y, instY, W, test, high⟩ := wallsFromGrids_aux_repeat V bad (wallsFromGrids_aux_padded V good)
    (2 * (2 ^ 12 + 1) ^ (2 ^ 12 * (3 * 1 - 3) + 1))
  obtain ⟨_, U, kind, T, instT, A, minor, blocks⟩ :=
    (layersAndPacking W).2 1 le_rfl high
  have obstruction : ¬ Binary.Regular fano := by
    apply Clique.fano fano 0 1 2 3 4 5 6
    · exact fun u v w ↦ ⟨_, ⟨![u, v, w], rfl⟩, rfl, rfl, rfl⟩
    · rintro _ ⟨t, rfl⟩
      exact ⟨rfl, rfl, rfl, rfl⟩
  cases blocks with
  | cons block rest =>
    obtain rfl := block
    have reg := wallsFromGrids_aux_first W _ _ test minor
    rcases kind with rfl|rfl
    · exact obstruction reg
    exact obstruction (Binary.regular_dual_iff.mp reg)

end

section

open Shared.Binary Shared.Prune Shared.Interior Shared.BoxGrid
open Shared.Grid

variable {n m : ℕ} {E I C : Type}

private def wallsFromGrids_aux_inside (u : Vertex n) : Prop :=
  0 < u.1.val ∧ u.1.val < n ∧ 0 < u.2.val ∧ u.2.val < n

private def wallsFromGrids_aux_four (u v : Vertex n) : Prop :=
  ∃ R : Fin 4 → Set (Vertex n),
    (∀ i j, i ≠ j → ∀ w ∈ R i, w ∈ R j → w = u ∨ w = v) ∧
    ∀ i x, Consecutive (R i) x → x u = x v

/-- Two sides of the rectangle in each direction and two exterior detours. -/
private theorem wallsFromGrids_aux_rectangle {a b c d : Fin (n+1)}
    (ha : 0 < a.val) (hb : 0 < b.val) (hc : c.val < n) (hd : d.val < n)
    (ac : a < c) (bd : b < d) : wallsFromGrids_aux_four (a,b) (c,d) := by
  let a' : Fin (n+1) := ⟨a.val-1,by omega⟩
  let b' : Fin (n+1) := ⟨b.val-1,by omega⟩
  let c' : Fin (n+1) := ⟨c.val+1,by omega⟩
  let d' : Fin (n+1) := ⟨d.val+1,by omega⟩
  have h₁ : a' < a := by simp only [a',Fin.lt_def]; omega
  have h₂ : b' < b := by simp only [b',Fin.lt_def]; omega
  have h₃ : c < c' := by simp only [c',Fin.lt_def]; omega
  have h₄ : d < d' := by simp only [d',Fin.lt_def]; omega
  let P0 : Set (Vertex n) := {w | let x := w.1; let y := w.2; ((a ≤ x ∧ x ≤ c ∧ y = b) ∨ (x = c ∧ b ≤ y ∧ y ≤ d))}
  let P1 : Set (Vertex n) := {w | let x := w.1; let y := w.2; ((x = a ∧ b ≤ y ∧ y ≤ d) ∨ (a ≤ x ∧ x ≤ c ∧ y = d))}
  let P2 : Set (Vertex n) := {w | let x := w.1; let y := w.2;
      ((x = a ∧ b' ≤ y ∧ y ≤ b) ∨ (a ≤ x ∧ x ≤ c' ∧ y = b') ∨
       (x = c' ∧ b' ≤ y ∧ y ≤ d) ∨ (c ≤ x ∧ x ≤ c' ∧ y = d))}
  let P3 : Set (Vertex n) := {w | let x := w.1; let y := w.2;
      ((a' ≤ x ∧ x ≤ a ∧ y = b) ∨ (x = a' ∧ b ≤ y ∧ y ≤ d') ∨
       (a' ≤ x ∧ x ≤ c ∧ y = d') ∨ (x = c ∧ d ≤ y ∧ y ≤ d'))}
  have apart01 (w : Vertex n) (hp : w ∈ P0) (hq : w ∈ P1) :
      w = (a,b) ∨ w = (c,d) := by
    simp only [P0,P1,Set.mem_ofPred_eq] at hp hq
    simp only [Prod.ext_iff]
    omega
  have apart02 (w : Vertex n) (hp : w ∈ P0) (hq : w ∈ P2) :
      w = (a,b) ∨ w = (c,d) := by
    simp only [P0,P2,Set.mem_ofPred_eq] at hp hq
    simp only [Prod.ext_iff]
    omega
  have apart03 (w : Vertex n) (hp : w ∈ P0) (hq : w ∈ P3) :
      w = (a,b) ∨ w = (c,d) := by
    simp only [P0,P3,Set.mem_ofPred_eq] at hp hq
    simp only [Prod.ext_iff]
    omega
  have apart12 (w : Vertex n) (hp : w ∈ P1) (hq : w ∈ P2) :
      w = (a,b) ∨ w = (c,d) := by
    simp only [P1,P2,Set.mem_ofPred_eq] at hp hq
    simp only [Prod.ext_iff]
    omega
  have apart13 (w : Vertex n) (hp : w ∈ P1) (hq : w ∈ P3) :
      w = (a,b) ∨ w = (c,d) := by
    simp only [P1,P3,Set.mem_ofPred_eq] at hp hq
    simp only [Prod.ext_iff]
    omega
  have apart23 (w : Vertex n) (hp : w ∈ P2) (hq : w ∈ P3) :
      w = (a,b) ∨ w = (c,d) := by
    simp only [P2,P3,Set.mem_ofPred_eq] at hp hq
    simp only [Prod.ext_iff]
    omega
  refine ⟨![P0,P1,P2,P3],?_,?_⟩
  · intro i j ne w hp hq
    fin_cases i <;> fin_cases j <;> try exact (ne rfl).elim
    · exact apart01 _ hp hq
    · exact apart02 _ hp hq
    · exact apart03 _ hp hq
    · exact apart01 _ hq hp
    · exact apart12 _ hp hq
    · exact apart13 _ hp hq
    · exact apart02 _ hq hp
    · exact apart12 _ hq hp
    · exact apart23 _ hp hq
    · exact apart03 _ hq hp
    · exact apart13 _ hq hp
    · exact apart23 _ hq hp
  intro i x h
  fin_cases i
  · change Consecutive P0 x at h
    calc
      x (a,b) = x (c,b) := propagate _ _ h _ _ (by simp) (by
        intro w; simp only [min_le_iff,le_max_iff,P0,Set.mem_ofPred_eq]; omega)
      _ = x (c,d) := propagate _ _ h _ _ (by simp) (by
        intro w; simp only [min_le_iff,le_max_iff,P0,Set.mem_ofPred_eq]; omega)
  · change Consecutive P1 x at h
    calc
      x (a,b) = x (a,d) := propagate _ _ h _ _ (by simp) (by
        intro w; simp only [min_le_iff,le_max_iff,P1,Set.mem_ofPred_eq]; omega)
      _ = x (c,d) := propagate _ _ h _ _ (by simp) (by
        intro w; simp only [min_le_iff,le_max_iff,P1,Set.mem_ofPred_eq]; omega)
  · change Consecutive P2 x at h
    calc
      x (a,b) = x (a,b') := propagate _ _ h _ _ (by simp) (by
        intro w; simp only [min_le_iff,le_max_iff,P2,Set.mem_ofPred_eq]; omega)
      _ = x (c',b') := propagate _ _ h _ _ (by simp) (by
        intro w; simp only [min_le_iff,le_max_iff,P2,Set.mem_ofPred_eq]; omega)
      _ = x (c',d) := propagate _ _ h _ _ (by simp) (by
        intro w; simp only [min_le_iff,le_max_iff,P2,Set.mem_ofPred_eq]; omega)
      _ = x (c,d) := propagate _ _ h _ _ (by simp) (by
        intro w; simp only [min_le_iff,le_max_iff,P2,Set.mem_ofPred_eq]; omega)
  · change Consecutive P3 x at h
    calc
      x (a,b) = x (a',b) := propagate _ _ h _ _ (by simp) (by
        intro w; simp only [min_le_iff,le_max_iff,P3,Set.mem_ofPred_eq]; omega)
      _ = x (a',d') := propagate _ _ h _ _ (by simp) (by
        intro w; simp only [min_le_iff,le_max_iff,P3,Set.mem_ofPred_eq]; omega)
      _ = x (c,d') := propagate _ _ h _ _ (by simp) (by
        intro w; simp only [min_le_iff,le_max_iff,P3,Set.mem_ofPred_eq]; omega)
      _ = x (c,d) := propagate _ _ h _ _ (by simp) (by
        intro w; simp only [min_le_iff,le_max_iff,P3,Set.mem_ofPred_eq]; omega)

private theorem wallsFromGrids_aux_axis {a b : Fin (n+1)} (ne : a ≠ b) :
    ∃ f : Fin (n+1) → Fin (n+1), Involutive f ∧ f a < f b ∧
      (∀ i, 0 < i.val → i.val < n → 0 < (f i).val ∧ (f i).val < n) ∧
      ∀ i j, i.val+1 = j.val → (f i).val+1 = (f j).val ∨ (f j).val+1 = (f i).val := by
  rcases lt_or_gt_of_ne ne with h|h
  · exact ⟨id,fun _ ↦ rfl,h,fun _ a b ↦ ⟨a,b⟩,fun _ _ e ↦ .inl e⟩
  refine ⟨Fin.rev,fun i ↦ Fin.rev_rev i,?_,?_,?_⟩
  · simp only [Fin.lt_def,Fin.val_rev]
    omega
  · intro i hi lo
    simp only [Fin.val_rev]
    omega
  intro i j eq
  right
  simp only [Fin.val_rev]
  omega

private theorem wallsFromGrids_aux_paths (u v : Vertex n) (hu : wallsFromGrids_aux_inside u) (hv : wallsFromGrids_aux_inside v)
    (x : u.1 ≠ v.1) (y : u.2 ≠ v.2) : wallsFromGrids_aux_four u v := by
  obtain ⟨f,hf,fx,fi,fs⟩ := wallsFromGrids_aux_axis x
  obtain ⟨g,hg,gy,gi,gs⟩ := wallsFromGrids_aux_axis y
  let p := Prod.map f g
  have inv : Involutive p := fun w ↦ Prod.ext (hf _) (hg _)
  have adj (a b : Vertex n) (h : Adjacent a b) : Adjacent (p a) (p b) := by
    rcases h with ⟨eq,h⟩|⟨eq,h⟩
    · exact .inl ⟨congrArg f eq,h.elim (gs _ _) (fun e ↦ (gs _ _ e).symm)⟩
    exact .inr ⟨congrArg g eq,h.elim (fs _ _) (fun e ↦ (fs _ _ e).symm)⟩
  obtain ⟨R,apart,path⟩ := wallsFromGrids_aux_rectangle (fi _ hu.1 hu.2.1).1 (gi _ hu.2.2.1 hu.2.2.2).1
    (fi _ hv.1 hv.2.1).2 (gi _ hv.2.2.1 hv.2.2.2).2 fx gy
  refine ⟨fun i ↦ p ⁻¹' R i,?_,?_⟩
  · intro i j ne w hi hj
    exact (apart i j ne (p w) hi hj).imp (fun e ↦ inv.injective (show p w = p u from e))
      (fun e ↦ inv.injective (show p w = p v from e))
  intro i z h
  have hit : z (p (p u)) = z (p (p v)) := path i (z ∘ p) (by
    intro a ha b hb e
    exact h _ (show p (p a) ∈ R i by rwa [inv a]) _
      (show p (p b) ∈ R i by rwa [inv b]) (adj a b e))
  rwa [inv u,inv v] at hit

private theorem wallsFromGrids_aux_cutRank [Fintype E] (U : BinarySpace E) (S : Set E) :
    finrank 𝔽₂ ((project U S).map (sectionSpace U S).mkQ) = cutOrder U S := by
  have d := finrank_map_add_finrank_inf_ker (project U S) (sectionSpace U S).mkQ
  rw [Submodule.ker_mkQ,inf_eq_right.mpr (sectionSpace_le_project U S)] at d
  exact Nat.add_right_cancel (d.trans (cutOrder_add_finrank_sectionSpace U S).symm)

private theorem wallsFromGrids_aux_ordinary (n : ℕ) : Ordinary (left (n := n)) right :=
  ⟨id,injective_id,fun _ ↦ .inl ⟨rfl,rfl⟩⟩

/-- If the potential changes, the minority sums on three routes are
independent modulo sections. The fourth route fixes the common value. -/
private theorem wallsFromGrids_aux_routeRank (S : Set (Edge n)) (u v : Vertex n)
    (paths : wallsFromGrids_aux_four u v) (fresh : ∀ e ∈ S, ¬ hits v e)
    (x : Vertex n → 𝔽₂) (zero : ∀ e ∉ S, difference n x e = 0)
    (ne : x u ≠ x v) : 3 ≤ cutOrder (gradient n) S := by
  obtain ⟨R,apart,tie⟩ := paths
  let y (i : Fin 3) (w : Vertex n) := if w ∈ R i.castSucc then x w - x u else 0
  let q := (sectionSpace (gradient n) S).mkQ
  let z (i : Fin 3) := restrictCoords 𝔽₂ S (difference n (y i))
  have off (j : Fin 3) (i : Fin 4) (h : j.castSucc ≠ i)
      (e : Edge n) (he : e ∈ S) (l : left e ∈ R i) (r : right e ∈ R i) : z j ⟨e,he⟩ = 0 := by
    have van (w : Vertex n) (hw : w ∈ R i) (nv : w ≠ v) : y j w = 0 := by
      unfold y
      split
      · rename_i mem
        rw [(apart _ _ h w mem hw).resolve_right nv,sub_self]
      rfl
    change difference n (y j) e = 0
    rw [value,van _ l (fun a ↦ fresh _ he (.inl a)),van _ r (fun a ↦ fresh _ he (.inr a)),add_zero]
  have ind : LinearIndependent 𝔽₂ (fun i ↦ q (z i)) := by
    apply Fintype.linearIndependent_iff.mpr
    intro a sum i
    have mem : (∑ j, a j • z j) ∈ sectionSpace (gradient n) S := by
      rw [← Submodule.ker_mkQ (sectionSpace (gradient n) S),LinearMap.mem_ker,map_sum]
      simpa only [map_smul] using sum
    obtain ⟨_,⟨w,rfl⟩,zw,eq⟩ := mem_sectionSpace.mp mem
    have van (e : Edge n) (he : e ∉ S) : difference n w e = 0 := congrFun zw ⟨e,he⟩
    have flat (k : Fin 4) (p : Vertex n → 𝔽₂)
        (all : ∀ e, left e ∈ R k → right e ∈ R k → difference n p e = 0) : p u = p v := by
      apply tie k
      apply consecutive_of_edges _ _ _ _ (wallsFromGrids_aux_ordinary n)
      intro e l r
      exact sub_eq_zero.mp (by rw [CharTwo.sub_eq_add,← value]; exact all e l r)
    have equal : w u = w v := by
      apply flat (Fin.last 3)
      intro e l r
      by_cases he : e ∈ S
      · have val := congrFun eq ⟨e,he⟩
        rw [Finset.sum_apply] at val
        refine val.trans (Finset.sum_eq_zero fun j _ ↦ ?_)
        rw [Pi.smul_apply,off j _ (Fin.castSucc_lt_last j).ne e he l r,smul_zero]
      exact van e he
    by_contra nz
    have one : a i = 1 := (by decide : ∀ b : 𝔽₂, b ≠ 0 → b = 1) _ nz
    have diff : (w - x) u = (w - x) v := by
      apply flat i.castSucc
      intro e l r
      rw [map_sub,Pi.sub_apply,sub_eq_zero]
      by_cases he : e ∈ S
      · have val := congrFun eq ⟨e,he⟩
        rw [Finset.sum_apply,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)] at val
        · rw [Pi.smul_apply,one,one_smul] at val
          refine val.trans ?_
          change difference n (y i) e = _
          rw [value,value]
          simp only [y,ite_eq_left l,ite_eq_left r]
          rw [← CharTwo.sub_eq_add,sub_sub_sub_cancel_right,CharTwo.sub_eq_add]
        intro j _ hj
        rw [Pi.smul_apply,off j _ (Fin.castSucc_injective _ |>.ne hj) e he l r,smul_zero]
      rw [van e he,zero e he]
    rw [Pi.sub_apply,Pi.sub_apply,equal] at diff
    exact ne (sub_right_inj.mp diff)
  have bound : Submodule.span 𝔽₂ (Set.range fun i ↦ q (z i)) ≤ (project (gradient n) S).map q := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact ⟨_,⟨_,⟨y i,rfl⟩,rfl⟩,rfl⟩
  have h := Submodule.finrank_mono bound
  unfold q at h
  rwa [finrank_span_eq_card ind,Fintype.card_fin,wallsFromGrids_aux_cutRank] at h

private theorem wallsFromGrids_aux_avoid (S : Set (Vertex n)) (few : S.ncard ≤ 6500) (hn : 100 ≤ n)
    (u w : Vertex n) : ∃ v ∉ S, wallsFromGrids_aux_inside v ∧ u.1 ≠ v.1 ∧ u.2 ≠ v.2 ∧ w.1 ≠ v.1 ∧ w.2 ≠ v.2 := by
  let f (t : Fin 8 × Fin (n+1)) : Vertex n :=
    ![(0,t.2),(Fin.last n,t.2),(t.2,0),(t.2,Fin.last n),
      (u.1,t.2),(t.2,u.2),(w.1,t.2),(t.2,w.2)] t.1
  have small : (Set.range f).ncard ≤ 8*(n+1) := by
    simpa using Set.ncard_image_le (s := Set.univ) (f := f)
  have miss : S ∪ Set.range f ≠ Set.univ := by
    intro eq
    have h := (Set.ncard_union_le S (Set.range f)).trans (Nat.add_le_add few small)
    rw [eq,Set.ncard_univ,Nat.card_prod,Nat.card_fin] at h
    nlinarith
  obtain ⟨v,off⟩ : ∃ v, v ∉ S ∪ Set.range f := by
    by_contra! all
    exact miss (Set.eq_univ_of_forall all)
  obtain ⟨vs,out⟩ := not_or.mp off
  have ne (i j) : f (i,j) ≠ v := fun eq ↦ out ⟨_,eq⟩
  have l : 0 ≠ v.1 := fun eq ↦ ne 0 v.2 (Prod.ext eq rfl)
  have r : Fin.last n ≠ v.1 := fun eq ↦ ne 1 v.2 (Prod.ext eq rfl)
  have b : 0 ≠ v.2 := fun eq ↦ ne 2 v.1 (Prod.ext rfl eq)
  have t : Fin.last n ≠ v.2 := fun eq ↦ ne 3 v.1 (Prod.ext rfl eq)
  have l' : 0 ≠ v.1.val := fun h ↦ l (Fin.ext h)
  have r' : n ≠ v.1.val := fun h ↦ r (Fin.ext h)
  have b' : 0 ≠ v.2.val := fun h ↦ b (Fin.ext h)
  have t' : n ≠ v.2.val := fun h ↦ t (Fin.ext h)
  exact ⟨v,vs,by unfold wallsFromGrids_aux_inside; omega,
    fun h ↦ ne 4 v.2 (Prod.ext h rfl),fun h ↦ ne 5 v.1 (Prod.ext rfl h),
    fun h ↦ ne 6 v.2 (Prod.ext h rfl),fun h ↦ ne 7 v.1 (Prod.ext rfl h)⟩

private theorem wallsFromGrids_aux_majority (S : Set (Edge n)) (many : 100 ≤ n) (few : S.ncard ≤ 1600)
    (low : cutOrder (gradient n) S ≤ 2) (x : Vertex n → 𝔽₂)
    (zero : ∀ e ∉ S, difference n x e = 0)
    (u w : Vertex n) (hu : wallsFromGrids_aux_inside u) (hw : wallsFromGrids_aux_inside w) : x u = x w := by
  have card : (left '' S ∪ right '' S).ncard ≤ 6500 :=
    (Set.ncard_union_le _ _).trans ((Nat.add_le_add ((Set.ncard_image_le S.toFinite).trans few)
      ((Set.ncard_image_le S.toFinite).trans few)).trans (by decide))
  obtain ⟨v,free,hv,ux,uy,wx,wy⟩ := wallsFromGrids_aux_avoid _ card many u w
  have clean (e) (he : e ∈ S) : ¬ hits v e :=
    fun h ↦ free (h.imp (fun a ↦ ⟨e,he,a⟩) (fun a ↦ ⟨e,he,a⟩))
  have both (a : Vertex n) (paths : wallsFromGrids_aux_four a v) : x a = x v := by
    by_contra ne
    exact (by decide : ¬ 3 ≤ 2) ((wallsFromGrids_aux_routeRank S _ _ paths clean x zero ne).trans low)
  exact (both _ (wallsFromGrids_aux_paths u v hu hv ux uy)).trans (both _ (wallsFromGrids_aux_paths w v hw hv wx wy)).symm

/-- Simple binary columns on an affine line are independent. -/
private theorem wallsFromGrids_aux_affine [Fintype E] (W : BinarySpace E)
    (low : finrank 𝔽₂ W ≤ 2) (ones : (1 : E → 𝔽₂) ∈ W)
    (distinct : ∀ i j, (∀ w ∈ W, w i = w j) → i = j) : W = ⊤ := by
  apply eq_top_iff.mpr
  intro x _
  cases isEmpty_or_nonempty E with
  | inl empty =>
    rw [show x = 0 from funext fun i ↦ isEmptyElim i]
    exact W.zero_mem
  | inr nonempty =>
    obtain ⟨i⟩ := nonempty
    by_cases all : ∀ j, j = i
    · rw [show x = x i • (1 : E → 𝔽₂) from funext fun j ↦ by simp [all j]]
      exact W.smul_mem _ ones
    push Not at all
    obtain ⟨j,ne⟩ := all
    obtain ⟨z,hz,diff⟩ : ∃ z ∈ W, z i ≠ z j := by
      by_contra! h
      exact ne (distinct _ _ h).symm
    let y := z - z j • (1 : E → 𝔽₂)
    have hy := W.sub_mem hz (W.smul_mem (z j) ones)
    have yi : y i = 1 := by
      simpa [y] using (show z i - z j = 1 from Relations.nz_one (sub_ne_zero.mpr diff))
    have yj : y j = 0 := by simp [y]
    let p : (E → 𝔽₂) →ₗ[𝔽₂] (Bool → 𝔽₂) := read 𝔽₂ (fun b ↦ if b then i else j)
    let r (a b : 𝔽₂) := (a-b) • y + b • (1 : E → 𝔽₂)
    have hr (a b) : r a b ∈ W := W.add_mem (W.smul_mem _ hy) (W.smul_mem _ ones)
    have ri (a b) : r a b i = a := by simp [r,yi]
    have rj (a b) : r a b j = b := by simp [r,yj]
    have full : W.map p = ⊤ := by
      apply eq_top_iff.mpr
      intro v _
      refine ⟨_,hr (v true) (v false),funext fun b ↦ ?_⟩
      cases b
      · exact rj _ _
      exact ri _ _
    have dim := finrank_map_add_finrank_inf_ker W p
    rw [full,finrank_top,Module.finrank_pi,Fintype.card_bool] at dim
    have bot := Submodule.finrank_eq_zero.mp
      (show finrank 𝔽₂ ↥(W ⊓ LinearMap.ker p) = 0 by omega)
    have formula (w) (hw : w ∈ W) : w = r (w i) (w j) := by
      apply sub_eq_zero.mp
      suffices w - r (w i) (w j) ∈ W ⊓ LinearMap.ker p by
        rw [bot] at this
        exact this
      refine ⟨W.sub_mem hw (hr _ _),LinearMap.mem_ker.mpr ?_⟩
      rw [map_sub,sub_eq_zero]
      funext b
      cases b
      · exact (rj _ _).symm
      exact (ri _ _).symm
    have pick (k) : k = i ∨ k = j := by
      rcases (by decide : ∀ a : 𝔽₂, a = 0 ∨ a = 1) (y k) with h|h
      · right
        apply distinct
        intro w hw
        conv_lhs => rw [formula w hw]
        simp [r,h]
      left
      apply distinct
      intro w hw
      conv_lhs => rw [formula w hw]
      simp [r,h]
    have eq : r (x i) (x j) = x := funext fun k ↦ by
      rcases pick k with rfl|rfl
      · exact ri _ _
      exact rj _ _
    rw [← eq]
    exact hr _ _

private def wallsFromGrids_aux_retain : Set (Cone n) :=
  {e | Sum.elim (fun i ↦ wallsFromGrids_aux_inside (left i) ∧ wallsFromGrids_aux_inside (right i))
    (fun v ↦ wallsFromGrids_aux_inside v ∧ (v.1.val+v.2.val)%2 = 0) e}

private theorem wallsFromGrids_aux_separate (i j : Cone n)
    (same : ∀ p, rays n p i = rays n p j) : i = j := by
  rcases i with e|u <;> rcases j with f|v
  · have inc (w) : hits w e ↔ hits w f := by
      rw [← single_value,← single_value]
      exact not_congr (show difference n (Pi.single w 1) e = 0 ↔
        difference n (Pi.single w 1) f = 0 from (congrArg (· = 0) (same _)).to_iff)
    have lo := (inc (left e)).mp (.inl rfl)
    have hi := (inc (right e)).mp (.inr rfl)
    cases e <;> cases f <;>
      simp only [hits,left,right,Sum.elim_inl,Sum.elim_inr,Fin.ext_iff,
        Fin.val_castSucc,Fin.val_succ,Sum.inl.injEq,Sum.inr.injEq,reduceCtorEq,Prod.ext_iff] at lo hi ⊢ <;>
      omega
  · have h : difference n 1 e = 1 := same 1
    cases e <;> simp [difference] at h
  · have h : 1 = difference n 1 f := same 1
    cases f <;> simp [difference] at h
  have h : (Pi.single u 1 : Vertex n → 𝔽₂) u = (Pi.single u 1 : Vertex n → 𝔽₂) v := same (Pi.single u 1)
  by_contra ne
  have vu : v ≠ u := fun eq ↦ ne (congrArg Sum.inr eq.symm)
  simp [vu] at h

private theorem wallsFromGrids_aux_ones (n : ℕ) : ∃ p, ∀ e ∈ (wallsFromGrids_aux_retain : Set (Cone n)), rays n p e = 1 := by
  let p (v : Vertex n) : 𝔽₂ := if (v.1.val+v.2.val)%2 = 0 then 1 else 0
  refine ⟨p,?_⟩
  rintro (e|v) he
  · change difference n p e = 1
    rw [value]
    have alt : (left e).1.val + (left e).2.val + 1 = (right e).1.val + (right e).2.val := by
      cases e <;> simp [left,right] <;> omega
    unfold p
    split_ifs <;> first | omega | simp
  exact ite_eq_left he.2

private theorem wallsFromGrids_aux_free [Fintype I] (a : I → Cone n) (inj : Injective a)
    (U : BinarySpace I) (eq : Replication.copies (cone n) a = U) (S : Set I)
    (low : cutOrder U S ≤ 2) (van : ∀ w ∈ U, (∀ i ∉ S, w i = 0) →
      ∀ i ∈ a ⁻¹' wallsFromGrids_aux_retain, w i = 0) :
    project U ((a ⁻¹' wallsFromGrids_aux_retain) ∩ S) = ⊤ := by
  let T := a ⁻¹' wallsFromGrids_aux_retain ∩ S
  let projT := read 𝔽₂ (Set.inclusion (show T ⊆ S from Set.inter_subset_right))
  have ker : sectionSpace U S ≤ project U S ⊓ LinearMap.ker projT := by
    refine le_inf (sectionSpace_le_project _ _) ?_
    intro y hy
    obtain ⟨x,hx,hz,rfl⟩ := mem_sectionSpace.mp hy
    exact LinearMap.mem_ker.mpr (funext fun j ↦ van x hx
      (fun i hi ↦ congrFun hz ⟨i,hi⟩) j.val j.property.1)
  have rank := finrank_map_add_finrank_inf_ker (project U S) projT
  have small := Submodule.finrank_mono ker
  have same : (project U S).map projT = project U T := by
    rw [project,← Submodule.map_comp]; rfl
  rw [same] at rank
  have d := cutOrder_add_finrank_sectionSpace U S
  change project U T = ⊤
  apply wallsFromGrids_aux_affine _ (by omega)
  · obtain ⟨p,ok⟩ := wallsFromGrids_aux_ones n
    rw [← eq]
    exact ⟨_,⟨_,⟨p,rfl⟩,rfl⟩,funext fun e ↦ ok _ e.property.1⟩
  intro i j agree
  apply Subtype.ext
  apply inj
  apply wallsFromGrids_aux_separate
  intro p
  rw [← eq] at agree
  exact agree _ ⟨_,⟨_,⟨p,rfl⟩,rfl⟩,rfl⟩

private theorem wallsFromGrids_aux_projection [Fintype E] [Fintype I] [Fintype C]
    (U : BinarySpace E) (Z : BinarySpace I) (p : E → C)
    (P : Set E) (f : I → E) (inj : Injective f) (off : ∀ i, f i ∉ P)
    (eq : pinRead U P f = Z) (R : Set I)
    (cells : Focus.Model U p ∨ Focus.Model (Binary.dual U) p)
    (free : ∀ c, project Z (R ∩ Block.fiber (p ∘ f) c) = ⊤) :
    Mosaic.GraphicProjection U (project Z R) := by
  obtain ⟨D,sub,basis,det⟩ := Pivots.coordinates U P
  let S := D ∪ f '' R
  have minor : HasMinor (project U S) (project Z R) := by
    rw [← eq]
    exact Thin.retain U inj off sub det R
  have clear : Mosaic.Free (project U S) (p ∘ Subtype.val) := by
    intro c
    let T := Block.fiber (p ∘ (Subtype.val : S → E)) c
    let A := R ∩ Block.fiber (p ∘ f) c
    let a : T → E := fun i ↦ i.val.val
    have one : Injective a := Subtype.val_injective.comp Subtype.val_injective
    apply eq_top_iff.mpr
    intro x _
    let z := Function.extend a x 0
    obtain ⟨y,hy,agree⟩ := basis z
    have mem : restrictCoords 𝔽₂ A ((z-y) ∘ f) ∈ project Z A := by
      rw [show project Z A = ⊤ from free c]
      exact Submodule.mem_top
    obtain ⟨v,hv,matchA⟩ := mem_project.mp mem
    rw [← eq] at hv
    obtain ⟨w,hw,zero,rfl⟩ := mem_pinRead.mp hv
    have val (e : E) (he : e ∈ S) (hc : p e = c) : (w+y) e = z e := by
      rw [Pi.add_apply]
      rcases he with h|⟨i,hi,rfl⟩
      · rw [zero e (sub h),zero_add,agree h]
      exact eq_sub_iff_add_eq.mp (congrFun matchA ⟨i,hi,hc⟩)
    refine ⟨_,⟨_,U.add_mem hw hy,rfl⟩,funext fun i ↦ ?_⟩
    exact (val (a i) i.val.property i.property).trans (one.extend_apply x 0 i)
  generalize S = T at minor clear
  refine ⟨T,minor,?_⟩
  rcases cells with pos|neg
  · exact .inr (Mosaic.graphOfIncidence _ (Mosaic.fullCells _ _ (Mosaic.keep pos T) clear))
  have model := (Mosaic.projectCells _ _ neg T).2
  rw [← dual_project] at model
  have graph := Mosaic.graphOfIncidence _ (Mosaic.independentCells _ _ model (by rwa [dual_dual]))
  rw [dual_dual] at graph
  exact .inl graph

private theorem wallsFromGrids_aux_gridGraphic [Fintype E] (U : BinarySpace E) (reg : Binary.Regular U)
    (many : 100 ≤ m+4) (minor : HasMinor U (Grid.gradient (m+4))) :
    Mosaic.GraphicProjection U (Grid.gradient m) := by
  obtain ⟨P,f,inj,off,eq⟩ := (readMinor _ _).mp minor
  obtain ⟨C,inst,p,cells,part⟩ := Mosaic.toCells reg many inj off eq
  let a : Edge (m+4) → Cone (m+4) := Sum.inl
  let R := a ⁻¹' wallsFromGrids_aux_retain
  have read : Replication.copies (cone (m+4)) a = Grid.gradient (m+4) := by
    rw [cone,Replication.copies,← LinearMap.range_comp]
    rfl
  have keep (c) : project (Grid.gradient (m+4)) (R ∩ Block.fiber (p ∘ f) c) = ⊤ := by
    have low := (Mosaic.readOrder U P f inj off (Block.fiber p c)).trans (part c).1
    rw [eq] at low
    apply wallsFromGrids_aux_free a Sum.inl_injective _ read _ low
    rintro _ ⟨x,rfl⟩ zero e he
    change wallsFromGrids_aux_inside (left e) ∧ wallsFromGrids_aux_inside (right e) at he
    rw [value,wallsFromGrids_aux_majority _ many (part c).2 low x zero _ _ he.1 he.2,CharTwo.add_self_eq_zero]
  obtain ⟨S,hit,graph⟩ := wallsFromGrids_aux_projection U _ p P f inj off eq R cells keep
  let g : Edge m → R := fun e ↦ ⟨mark e,by
    change wallsFromGrids_aux_inside (left (mark e)) ∧ wallsFromGrids_aux_inside (right (mark e))
    rw [inner_left,inner_right]
    constructor <;> simp only [wallsFromGrids_aux_inside,Interior.inner,shift] <;> omega⟩
  have same : Replication.copies (project (Grid.gradient (m+4)) R) g = Grid.gradient m := by
    ext y
    constructor
    · rintro ⟨_,⟨_,⟨x,rfl⟩,rfl⟩,rfl⟩
      refine ⟨x ∘ Interior.inner,funext fun e ↦ ?_⟩
      change difference m (x ∘ Interior.inner) e = difference (m+4) x (mark e)
      rw [value,value,inner_left,inner_right]; rfl
    rintro ⟨x,rfl⟩
    let w := Function.extend Interior.inner x 0
    refine ⟨_,⟨_,⟨w,rfl⟩,rfl⟩,funext fun e ↦ ?_⟩
    change difference (m+4) w (mark e) = difference m x e
    rw [value,value,inner_left,inner_right]
    simp only [w,inner_injective.extend_apply]
  refine ⟨S,?_,graph⟩
  rw [← same]
  exact hit.read_inj (fun _ _ h ↦ mark_injective (congrArg Subtype.val h))

private theorem wallsFromGrids_aux_coneFree (S : Set (Cone n)) (many : 100 ≤ n)
    (few : (Sum.inl ⁻¹' S).ncard ≤ 1600) (low : cutOrder (cone n) S ≤ 2)
    (ord : cutOrder (Grid.gradient n) (Sum.inl ⁻¹' S) ≤ 2) :
    project (cone n) (wallsFromGrids_aux_retain ∩ S) = ⊤ := by
  apply wallsFromGrids_aux_free id injective_id _ (Replication.copies_id _) _ low
  rintro _ ⟨x,rfl⟩ zero
  have same := wallsFromGrids_aux_majority (Sum.inl ⁻¹' S) many few ord x (fun i h ↦ zero (.inl i) h)
  rintro (e|v) he
  · change wallsFromGrids_aux_inside (left e) ∧ wallsFromGrids_aux_inside (right e) at he
    change difference n x e = 0
    rw [value,same _ _ he.1 he.2,CharTwo.add_self_eq_zero]
  change wallsFromGrids_aux_inside v ∧ _ at he
  have bound := Mosaic.spokeBound n S low
  have hcard : (Sum.inr ⁻¹' S).ncard ≤ 6500 := by
    apply le_trans _ (show S.ncard ≤ 6500 by omega)
    rw [← Set.ncard_image_of_injective _ Sum.inr_injective]
    exact Set.ncard_le_ncard (Set.image_preimage_subset _ _)
  obtain ⟨w,hw,inside,_⟩ := wallsFromGrids_aux_avoid _ hcard many v v
  exact (same v w he.1 inside).trans (zero (.inr w) hw)

private def wallsFromGrids_aux_inner : Cone m → Cone (m+4) := Sum.map mark inner

private theorem wallsFromGrids_aux_interior (v : Vertex m) : wallsFromGrids_aux_inside (Interior.inner v) := by
  simp only [wallsFromGrids_aux_inside,Interior.inner,shift]
  omega

private theorem wallsFromGrids_aux_core :
    Replication.copies (cone (m+4)) wallsFromGrids_aux_inner = cone m := by
  have eq (x : Vertex (m+4) → 𝔽₂) :
      rays (m+4) x ∘ wallsFromGrids_aux_inner = rays m (x ∘ Interior.inner) := by
    funext e
    cases e with
    | inl e =>
      change difference (m+4) x (mark e) = difference m (x ∘ Interior.inner) e
      rw [value,value,inner_left,inner_right]; rfl
    | inr => rfl
  ext y
  constructor
  · rintro ⟨_,⟨x,rfl⟩,rfl⟩
    exact ⟨_,(eq x).symm⟩
  rintro ⟨x,rfl⟩
  refine ⟨_,⟨Function.extend Interior.inner x 0,rfl⟩,?_⟩
  exact (eq _).trans (congrArg (rays m) (funext fun v ↦ inner_injective.extend_apply x 0 v))

private theorem wallsFromGrids_aux_spokes (S : Set (Cone m))
    (fits : ∀ v, Sum.inr v ∈ S → (v.1.val+v.2.val)%2 = 0) :
    HasMinor (project (cone (m+4)) wallsFromGrids_aux_retain) (project (cone m) S) := by
  have inR (i : S) : wallsFromGrids_aux_inner i.val ∈ wallsFromGrids_aux_retain := by
    rcases i with ⟨e|v,he⟩
    · change wallsFromGrids_aux_inside (left (mark e)) ∧ wallsFromGrids_aux_inside (right (mark e))
      rw [inner_left,inner_right]
      exact ⟨wallsFromGrids_aux_interior _,wallsFromGrids_aux_interior _⟩
    refine ⟨wallsFromGrids_aux_interior v,?_⟩
    have := fits v he
    change (v.1.val+2+(v.2.val+2))%2 = 0
    omega
  let g : S → ↥(wallsFromGrids_aux_retain : Set (Cone (m+4))) := fun i ↦ ⟨wallsFromGrids_aux_inner i.val,inR i⟩
  have inj : Injective g := fun _ _ h ↦ Subtype.ext
    ((mark_injective.sumMap inner_injective) (congrArg Subtype.val h))
  have eq : Replication.copies (project (cone (m+4)) wallsFromGrids_aux_retain) g = project (cone m) S := by
    rw [← wallsFromGrids_aux_core (m := m),Replication.copies,project,project,Replication.copies,
      ← Submodule.map_comp,← Submodule.map_comp]
    rfl
  exact eq ▸ Minor.refl.has.read_inj inj

private theorem wallsFromGrids_aux_coneGrid (big : 4 ≤ m) :
    HasMinor (project (cone (m+4)) wallsFromGrids_aux_retain) (Grid.gradient m) ∧
    HasMinor (project (cone (m+4)) wallsFromGrids_aux_retain) (cone 2) := by
  constructor
  · let R := Set.range (Sum.inl : Edge m → Cone m)
    have sub := wallsFromGrids_aux_spokes R (by simp [R])
    let g : Edge m → R := Set.rangeFactorization Sum.inl
    have inj : Injective g := fun _ _ h ↦ Sum.inl.inj (congrArg Subtype.val h)
    have eq : Replication.copies (project (cone m) R) g = Grid.gradient m := by
      rw [Replication.copies,project,cone,← Submodule.map_comp,← LinearMap.range_comp]
      rfl
    exact eq ▸ sub.read_inj inj
  let f : Fin (2+1) ↪o Fin (m+1) := OrderEmbedding.ofStrictMono
    (fun i ↦ ⟨2*i.val,by omega⟩) (by intro i j lt; simp only [Fin.lt_def]; omega)
  refine (wallsFromGrids_aux_spokes (panel f f) ?_).trans (readLines f f).2
  rintro ⟨a,b⟩ h
  change a ∈ Set.range f ∧ b ∈ Set.range f at h
  obtain ⟨⟨i,rfl⟩,⟨j,rfl⟩⟩ := h
  change (2*i.val+2*j.val)%2 = 0
  omega

private theorem wallsFromGrids_aux_coneRegular [Fintype E] (U : BinarySpace E) (reg : Binary.Regular U)
    (many : 100 ≤ m+4) (minor : HasMinor U (cone (m+4))) :
    ∃ S : Set E, HasMinor (project U S) (Grid.gradient m) ∧ Clique.Graphical (project U S) := by
  obtain ⟨P,f,inj,off,eq⟩ := (readMinor _ _).mp minor
  have base := Mosaic.ordinary eq
  obtain ⟨C,inst,p,cells,part⟩ := Mosaic.toCells reg many
    (inj.comp Sum.inl_injective) (fun i ↦ off _) base
  have keep (c) : project (cone (m+4)) (wallsFromGrids_aux_retain ∩ Block.fiber (p ∘ f) c) = ⊤ := by
    have low := (Mosaic.readOrder U P f inj off (Block.fiber p c)).trans (part c).1
    have ord := (Mosaic.readOrder U P (f ∘ Sum.inl) (inj.comp Sum.inl_injective)
      (fun i ↦ off _) (Block.fiber p c)).trans (part c).1
    rw [eq] at low
    rw [base] at ord
    exact wallsFromGrids_aux_coneFree _ many (part c).2 low ord
  obtain ⟨S,hit,graph⟩ := wallsFromGrids_aux_projection U _ p P f inj off eq wallsFromGrids_aux_retain cells keep
  obtain ⟨plain,deep⟩ := wallsFromGrids_aux_coneGrid (m := m) (by omega)
  exact ⟨S,hit.trans plain,graph.resolve_right (Mosaic.forceCone _ _ le_rfl (hit.trans deep))⟩

-- Appendix C.9, Step 5. Each crossing uses the two open sides as
-- extensions of its entrances, so that consecutive tiles match directly.
private def wallsFromGrids_aux_rail (r c L : ℕ) (u v : Vertex n) : Set (Vertex n) :=
  {p | r ≤ p.1.val ∧ p.1.val ≤ r+L ∧ c < p.2.val ∧ p.2.val < c+L ∧
    (p.1.val = r ∨ p.1.val = r+L ∨
      (p.2 = u.2 ∧ p.1.val ≤ u.1.val) ∨ (p.2 = v.2 ∧ v.1.val ≤ p.1.val))}

private def wallsFromGrids_aux_span (r c L : ℕ) (S : Set (Vertex n)) : Prop :=
  (∀ p ∈ S, r ≤ p.1.val ∧ p.1.val ≤ r+L ∧ c < p.2.val ∧ p.2.val < c+L) ∧
  ∀ p : Vertex n, (p.1.val = r ∨ p.1.val = r+L) → c < p.2.val → p.2.val < c+L → p ∈ S

private def wallsFromGrids_aux_link (u v : Vertex n) (S : Set (Vertex n)) : Prop :=
  ∀ w, Consecutive S w → (u ∈ S → v ∈ S → w u = w v) →
    ∀ i ∈ S, ∀ j ∈ S, w i = w j

private theorem wallsFromGrids_aux_railSpan (r c L : ℕ) (u v : Vertex n) :
    wallsFromGrids_aux_span r c L (wallsFromGrids_aux_rail r c L u v) := by
  refine ⟨fun _ h ↦ ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1⟩,?_⟩
  intro p h a b
  exact ⟨by omega,by omega,a,b,h.imp_right Or.inl⟩

private theorem wallsFromGrids_aux_railLink {r c L : ℕ} {u v : Vertex n}
    (hu : r < u.1.val ∧ u.1.val < r+L ∧ c < u.2.val ∧ u.2.val < c+L)
    (hv : r < v.1.val ∧ v.1.val < r+L ∧ c < v.2.val ∧ v.2.val < c+L) :
    wallsFromGrids_aux_link u v (wallsFromGrids_aux_rail r c L u v) := by
  intro w cons h
  have jump := h ⟨hu.1.le,hu.2.1.le,hu.2.2.1,hu.2.2.2,.inr (.inr (.inl ⟨rfl,le_rfl⟩))⟩
    ⟨hv.1.le,hv.2.1.le,hv.2.2.1,hv.2.2.2,.inr (.inr (.inr ⟨rfl,le_rfl⟩))⟩
  have north (p : Vertex n) (lo : r ≤ p.1.val) (hi : p.1.val ≤ u.1.val) (eq : p.2 = u.2) :
      w p = w u := by
    refine propagate _ _ cons p u (.inr eq) ?_
    intro i a b d e
    rw [eq,min_self] at d
    rw [eq,max_self] at e
    have same := le_antisymm e d
    rw [min_eq_left (show p.1 ≤ u.1 from hi)] at a
    rw [max_eq_right (show p.1 ≤ u.1 from hi)] at b
    exact ⟨lo.trans (Fin.le_def.mp a), (Fin.le_def.mp b).trans hu.2.1.le,
      same.symm ▸ hu.2.2.1,same.symm ▸ hu.2.2.2,.inr (.inr (.inl ⟨same,b⟩))⟩
  have south (p : Vertex n) (lo : v.1.val ≤ p.1.val) (hi : p.1.val ≤ r+L) (eq : p.2 = v.2) :
      w p = w v := by
    refine propagate _ _ cons p v (.inr eq) ?_
    intro i a b d e
    rw [eq,min_self] at d
    rw [eq,max_self] at e
    have same := le_antisymm e d
    rw [min_eq_right (show v.1 ≤ p.1 from lo)] at a
    rw [max_eq_left (show v.1 ≤ p.1 from lo)] at b
    exact ⟨hv.1.le.trans (Fin.le_def.mp a), (Fin.le_def.mp b).trans hi,
      same.symm ▸ hv.2.2.1,same.symm ▸ hv.2.2.2,.inr (.inr (.inr ⟨same,a⟩))⟩
  have along (p : Vertex n) (side : p.1.val = r ∨ p.1.val = r+L)
      (a : c < p.2.val) (b : p.2.val < c+L) (y : Fin (n+1)) (d : c < y.val) (e : y.val < c+L) :
      w p = w (p.1,y) := by
    refine propagate _ _ cons _ _ (.inl rfl) ?_
    intro i lo hi l h'
    simp only [min_self,max_self] at lo hi
    have eq := le_antisymm hi lo
    apply (wallsFromGrids_aux_railSpan r c L u v).2 i (by rw [eq]; exact side)
    · exact lt_of_lt_of_le (lt_min a d) (Fin.le_def.mp l)
    exact lt_of_le_of_lt (Fin.le_def.mp h') (max_lt b e)
  have all (p) (hp : p ∈ wallsFromGrids_aux_rail r c L u v) : w p = w u := by
    rcases hp with ⟨a,b,d,e,f|f|⟨g,h'⟩|⟨g,h'⟩⟩
    · exact (along p (.inl f) d e _ hu.2.2.1 hu.2.2.2).trans
        (north _ a (f.symm ▸ hu.1.le : p.1.val ≤ u.1.val) rfl)
    · exact (along p (.inr f) d e _ hv.2.2.1 hv.2.2.2).trans
        ((south (p.1,v.2) (f.symm ▸ hv.2.1.le : v.1.val ≤ p.1.val) b rfl).trans jump.symm)
    · exact north p a h' g
    exact (south p h' b g).trans jump.symm
  exact fun i hi j hj ↦ (all i hi).trans (all j hj).symm

private def wallsFromGrids_aux_cross (r c L : ℕ) (u v : Vertex n) : Prop :=
  ∃ V H : Set (Vertex n), wallsFromGrids_aux_span r c L V ∧ wallsFromGrids_aux_span c r L H ∧
    wallsFromGrids_aux_link u v V ∧ wallsFromGrids_aux_link u.swap v.swap H ∧
    (∀ p ∈ V, p.swap ∉ H) ∧ ∃ p ∈ V, ∃ q ∈ H, Adjacent p q.swap

private theorem wallsFromGrids_aux_swapAdj {p q : Vertex n} (h : Adjacent p q) :
    Adjacent p.swap q.swap := h.symm

private theorem wallsFromGrids_aux_swapLink {S : Set (Vertex n)} {u v : Vertex n} (h : wallsFromGrids_aux_link u.swap v.swap S) :
    wallsFromGrids_aux_link u v (Prod.swap ⁻¹' S) := by
  intro w cons edge i hi j hj
  exact h (w ∘ Prod.swap) (fun x hx y hy adj ↦ cons _ hx _ hy (wallsFromGrids_aux_swapAdj adj))
    (fun a b ↦ edge a b) i.swap hi j.swap hj

private theorem wallsFromGrids_aux_crossSwap {r c L : ℕ} {u v : Vertex n}
    (h : wallsFromGrids_aux_cross c r L u.swap v.swap) : wallsFromGrids_aux_cross r c L u v := by
  obtain ⟨V,H,b,d,hv,hh,dis,p,hp,q,hq,adj⟩ := h
  refine ⟨H,V,d,b,hh,hv,fun x hx h' ↦ dis x.swap h' hx,q,hq,p,hp,?_⟩
  have rev := wallsFromGrids_aux_swapAdj adj
  rcases rev with ⟨a,z⟩ | ⟨a,z⟩
  · exact .inl ⟨a.symm,z.symm⟩
  exact .inr ⟨a.symm,z.symm⟩

private theorem wallsFromGrids_aux_crossRev {r c L : ℕ} {u v : Vertex n}
    (h : wallsFromGrids_aux_cross r c L v u) : wallsFromGrids_aux_cross r c L u v := by
  obtain ⟨V,H,b,d,hv,hh,dis,adj⟩ := h
  exact ⟨V,H,b,d,fun w cons h ↦ hv w cons (fun x y ↦ (h y x).symm),
    fun w cons h ↦ hh w cons (fun x y ↦ (h y x).symm),dis,adj⟩

private theorem wallsFromGrids_aux_crossRow {r c L : ℕ} {u v : Vertex n}
    (hu : r < u.1.val ∧ u.1.val < r+L ∧ c < u.2.val ∧ u.2.val < c+L)
    (hv : r < v.1.val ∧ v.1.val < r+L ∧ c < v.2.val ∧ v.2.val < c+L)
    (gap : u.1.val+1 < v.1.val) : wallsFromGrids_aux_cross r c L u v := by
  let t : Fin (n+1) := ⟨u.1.val+1,by omega⟩
  let p : Vertex n := (u.2,t)
  have hp : c < p.1.val ∧ p.1.val < c+L ∧ r < p.2.val ∧ p.2.val < r+L :=
    ⟨hu.2.2.1,hu.2.2.2,hu.1.trans (Nat.lt_succ_self _),gap.trans hv.2.1⟩
  refine ⟨wallsFromGrids_aux_rail r c L u v,wallsFromGrids_aux_rail c r L p p,wallsFromGrids_aux_railSpan _ _ _ _ _,wallsFromGrids_aux_railSpan _ _ _ _ _,
    wallsFromGrids_aux_railLink hu hv,fun w cons _ ↦ wallsFromGrids_aux_railLink hp hp w cons (fun _ _ ↦ rfl),?_,
    u,⟨hu.1.le,hu.2.1.le,hu.2.2.1,hu.2.2.2,.inr (.inr (.inl ⟨rfl,le_rfl⟩))⟩,
    p,⟨hp.1.le,hp.2.1.le,hp.2.2.1,hp.2.2.2,.inr (.inr (.inl ⟨rfl,le_rfl⟩))⟩,
    .inr ⟨rfl,.inl rfl⟩⟩
  intro x h k
  simp only [wallsFromGrids_aux_rail,Set.mem_ofPred_eq,Prod.fst_swap,Prod.snd_swap,p,t,Fin.ext_iff] at h k
  omega

private theorem wallsFromGrids_aux_crossing {r c L : ℕ} {u v : Vertex n}
    (hu : r < u.1.val ∧ u.1.val < r+L ∧ c < u.2.val ∧ u.2.val < c+L)
    (hv : r < v.1.val ∧ v.1.val < r+L ∧ c < v.2.val ∧ v.2.val < c+L)
    (long : ¬ near u v) : wallsFromGrids_aux_cross r c L u v := by
  unfold BoxGrid.near at long
  rcases not_and_or.mp long with h|h
  · exact wallsFromGrids_aux_crossRev (wallsFromGrids_aux_crossRow hv hu (by omega))
  rcases not_and_or.mp h with h|h
  · exact wallsFromGrids_aux_crossRow hu hv (by omega)
  apply wallsFromGrids_aux_crossSwap
  have a : c < u.swap.1.val ∧ u.swap.1.val < c+L ∧ r < u.swap.2.val ∧ u.swap.2.val < r+L :=
    ⟨hu.2.2.1,hu.2.2.2,hu.1,hu.2.1⟩
  have b : c < v.swap.1.val ∧ v.swap.1.val < c+L ∧ r < v.swap.2.val ∧ v.swap.2.val < r+L :=
    ⟨hv.2.2.1,hv.2.2.2,hv.1,hv.2.1⟩
  rcases not_and_or.mp h with h|h
  · exact wallsFromGrids_aux_crossRev (wallsFromGrids_aux_crossRow b a (lt_of_not_ge h))
  exact wallsFromGrids_aux_crossRow a b (lt_of_not_ge h)

private theorem wallsFromGrids_aux_bridge (a z : E → Vertex n) (ord : Ordinary a z)
    {S T : Set (Vertex n)} {p q : Vertex n} (hp : p ∈ S) (hq : q ∈ T)
    (adj : Adjacent p q) : Bridge a z S T := by
  obtain ⟨e,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := adjacentBridge a z ord p q adj
  · exact ⟨e,.inl ⟨hp,hq⟩⟩
  exact ⟨e,.inr ⟨hq,hp⟩⟩

private structure wallsFromGrids_aux_tileInfo (a z : E → Vertex n) (r c L : ℕ)
    (A V : Set (Vertex n)) : Prop where
  bounds : ∀ p ∈ A, r ≤ p.1.val ∧ p.1.val ≤ r+L ∧ c ≤ p.2.val ∧ p.2.val ≤ c+L
  west : ∀ p : Vertex n, r ≤ p.1.val → p.1.val ≤ r+L → p.2.val = c → p ∈ A
  east : ∀ p : Vertex n, p.1.val = r+1 → p.2.val = c+L → p ∈ A
  sides : wallsFromGrids_aux_span r c L V
  tied : Tied a z A
  vertical : Tied a z V
  dis : Disjoint A V
  spoke : Bridge a z A V

private theorem wallsFromGrids_aux_tileInfoOfJump (a z : E → Vertex n) (ord : Ordinary a z)
    (r c L : ℕ) (fit : r+L ≤ n) (fit' : c+L ≤ n) (wide : 2 ≤ L)
    (e : E) (cross : wallsFromGrids_aux_cross r c L (a e) (z e)) :
    ∃ A V, wallsFromGrids_aux_tileInfo a z r c L A V := by
  obtain ⟨V,H,hv,hh,lv,lh,dis,p,hp,q,hq,adj⟩ := cross
  let W := {t : Vertex n | r ≤ t.1.val ∧ t.1.val ≤ r+L ∧ t.2.val = c}
  let A := W ∪ Prod.swap ⁻¹' H
  let x : Vertex n := (⟨r+1,by omega⟩,⟨c,by omega⟩)
  have xH : x.swap ∈ H := hh.2 _ (.inl rfl) (Nat.lt_succ_self _) (by change r+1 < r+L; omega)
  have edge : Bridge a z V A :=
    wallsFromGrids_aux_bridge a z ord hp (show q.swap ∈ A from .inr hq) adj
  refine ⟨A,V,?_,fun t h k l ↦ .inl ⟨h,k,l⟩,?_,hv,?_,?_,?_,?_⟩
  · rintro t (⟨h,k,l⟩|h)
    · exact ⟨h,k,l.ge,l.le.trans (Nat.le_add_right _ _)⟩
    obtain ⟨a',b',d,f⟩ := hh.1 t.swap h
    exact ⟨d.le,f.le,a',b'⟩
  · intro t h k
    exact .inr (hh.2 t.swap (.inr k) (by change r < t.1.val; omega)
      (by change t.1.val < r+L; omega))
  · intro w eq
    have cons := consecutive_of_edges a z A w ord eq
    have all (t : Vertex n) (ht : t ∈ A) : w t = w x := by
      rcases ht with ⟨lo,hi,col⟩|ht
      · have co : t.2 = x.2 := Fin.ext col
        refine propagate A w cons t x (.inr co) ?_
        intro i h k l f
        rw [co,min_self] at l
        rw [co,max_self] at f
        have r1 : r ≤ x.1.val := Nat.le_succ _
        have r2 : x.1.val ≤ r+L := by change r+1 ≤ r+L; omega
        exact .inl ⟨(le_min lo r1).trans (Fin.le_def.mp h),
          (Fin.le_def.mp k).trans (max_le hi r2),congrArg Fin.val (le_antisymm f l)⟩
      exact wallsFromGrids_aux_swapLink lh w (fun i h j k ↦ cons i (.inr h) j (.inr k))
        (fun h k ↦ eq e (.inr h) (.inr k)) t ht x xH
    exact fun i h j k ↦ (all i h).trans (all j k).symm
  · exact fun w eq ↦ lv w (consecutive_of_edges a z V w ord eq) (eq e)
  · rw [Set.disjoint_left]
    rintro t (⟨_,_,h⟩|h) k
    · exact (hv.1 t k).2.2.1.ne h.symm
    exact dis t k h
  obtain ⟨f,h⟩ := edge
  exact ⟨f,h.symm⟩

private theorem wallsFromGrids_aux_apex (k r : ℕ) [Fintype E] (U : BinarySpace E)
    (low : layers U ≤ k) (hit : HasMinor U (cone (gridExpansion k (200+(2*r+6))-1))) :
    Patterns U (2*r) := by
  let b := 2*r+6
  have eq : 200+(2*r+6) = 195+b+4+1 := by unfold b; omega
  rw [eq] at hit
  obtain ⟨S,reg,minor⟩ := wallsFromGrids_aux_retention wallsFromGrids_aux_seven Cone cone
    (fun le ↦ Mosaic.cone_minor le) wallsFromGrids_aux_threeCone wallsFromGrids_aux_coneThin k (195+b+4) U low hit
  obtain ⟨T,plain,graph⟩ := wallsFromGrids_aux_coneRegular _ reg (by omega) minor
  apply Patterns.inside (S:=S)
  apply Patterns.inside (S:=T)
  intro I _ X thin
  exact graphicPatterns _ (2*r) graph (plain.trans (gradient_minor (by unfold b; omega))) X thin

private theorem wallsFromGrids_aux_assemble (a z : E → Vertex n) (ord : Ordinary a z)
    (L : ℕ) (wide : 2 ≤ L) (o : Fin (m+1) → ℕ) (first : o 0 = 1)
    (fit : ∀ i, o i+L ≤ n) (pos : ∀ i, 0 < o i)
    (next : ∀ i : Fin m, o i.castSucc + L + 1 = o i.succ)
    (apart : ∀ i j, i < j → o i+L < o j)
    (A V : Vertex m → Set (Vertex n))
    (ok : ∀ i, wallsFromGrids_aux_tileInfo a z (o i.1) (o i.2) L (A i) (V i)) :
    HasMinor (LinearMap.range (Clique.cuts a z)) (cone m) := by
  let D := {p : Vertex n | p.1 = 0 ∨ ∃ i, p ∈ V i}
  let start (i) : Fin (n+1) := ⟨o i,by have := fit i; omega⟩
  let tip (i) : Fin (n+1) := ⟨o i+1,by have := fit i; omega⟩
  let last (i) : Fin (n+1) := ⟨o i+L,by have := fit i; omega⟩
  have uniq (i j t) (a1 : o i ≤ t) (a2 : t ≤ o i+L) (b1 : o j ≤ t) (b2 : t ≤ o j+L) :
      i = j := by
    rcases lt_trichotomy i j with h|h|h
    · exact absurd (b1.trans a2) (not_le.mpr (apart i j h))
    · exact h
    exact absurd (a1.trans b2) (not_le.mpr (apart j i h))
  have locate (i j : Vertex m) (p : Vertex n) (h : p ∈ A i)
      (k : o j.1 ≤ p.1.val ∧ p.1.val ≤ o j.1+L ∧ o j.2 ≤ p.2.val ∧ p.2.val ≤ o j.2+L) : i = j := by
    obtain ⟨a1,a2,b1,b2⟩ := (ok i).bounds p h
    exact Prod.ext (uniq _ _ _ a1 a2 k.1 k.2.1) (uniq _ _ _ b1 b2 k.2.2.1 k.2.2.2)
  have top (i j) : (start i,tip j) ∈ V (i,j) :=
    (ok _).sides.2 _ (.inl rfl) (Nat.lt_succ_self _)
      (by change o j+1 < o j+L; omega)
  have bot (i j) : (last i,tip j) ∈ V (i,j) :=
    (ok _).sides.2 _ (.inr rfl) (Nat.lt_succ_self _)
      (by change o j+1 < o j+L; omega)
  have west (i j) : (start i,start j) ∈ A (i,j) :=
    (ok _).west _ le_rfl (Nat.le_add_right _ _) rfl
  refine coneMinor a z A D (fun i j p h k ↦ locate i j p h ((ok j).bounds p k))
    (fun i ↦ ⟨_,west i.1 i.2⟩) (fun i ↦ (ok i).tied)
    ⟨(0,0),.inl rfl⟩ ?_ ?_ ?_ ?_
  · intro w edge
    have cons := consecutive_of_edges a z D w ord edge
    have free (p : Vertex n) (e : p.1 = 0) : w p = w (0,0) := by
      refine propagate _ _ cons p _ (.inl e) ?_
      intro i h k _ _
      simp only [e,min_self,max_self] at h k
      exact .inl (le_antisymm k h)
    have same (i) : ∀ p ∈ V i, ∀ q ∈ V i, w p = w q :=
      (ok i).vertical w (fun e h k ↦ edge e (.inr ⟨i,h⟩) (.inr ⟨i,k⟩))
    have all (i j) : w (start i,tip j) = w (0,0) := by
      induction i using Fin.induction with
      | zero =>
        exact (cons _ (.inr ⟨_,top 0 j⟩) (0,tip j) (.inl rfl)
          (.inr ⟨rfl,.inr first.symm⟩)).trans (free _ rfl)
      | succ i ih =>
        have step := cons _ (.inr ⟨_,top i.succ j⟩) _ (.inr ⟨_,bot i.castSucc j⟩)
          (.inr ⟨rfl,.inr (next i)⟩)
        exact step.trans ((same _ _ (bot i.castSucc j) _ (top i.castSucc j)).trans ih)
    have const (p : Vertex n) (h : p ∈ D) : w p = w (0,0) := by
      rcases h with h|⟨⟨i,j⟩,h⟩
      · exact free _ h
      exact (same _ _ h _ (top i j)).trans (all i j)
    exact fun p h q k ↦ (const p h).trans (const q k).symm
  · intro i
    rw [Set.disjoint_left]
    rintro p h (hp|⟨j,k⟩)
    · have := (pos i.1).trans_le ((ok i).bounds p h).1
      simp [hp] at this
    obtain ⟨x,y,u,v⟩ := (ok j).sides.1 p k
    obtain rfl := locate i j p h ⟨x,y,u.le,v.le⟩
    exact Set.disjoint_left.mp (ok _).dis h k
  · rintro (⟨i,j⟩|⟨i,j⟩)
    · have h : (last i.castSucc,start j) ∈ A (i.castSucc,j) :=
        (ok _).west _ (Nat.le_add_right _ _) le_rfl rfl
      exact wallsFromGrids_aux_bridge a z ord h (west i.succ j) (.inr ⟨rfl,.inl (next i)⟩)
    have h : (tip i,last j.castSucc) ∈ A (i,j.castSucc) := (ok _).east _ rfl rfl
    have k : (tip i,start j.succ) ∈ A (i,j.succ) :=
      (ok _).west _ (Nat.le_succ _) (by change o i+1 ≤ o i+L; omega) rfl
    exact wallsFromGrids_aux_bridge a z ord h k (.inl ⟨rfl,.inl (next j)⟩)
  intro i
  obtain ⟨e,⟨h,k⟩|⟨h,k⟩⟩ := (ok i).spoke
  · exact ⟨e,.inl ⟨h,.inr ⟨i,k⟩⟩⟩
  exact ⟨e,.inr ⟨.inr ⟨i,h⟩,k⟩⟩

private theorem wallsFromGrids_aux_localOrCone (m d : ℕ) (a z : E → Vertex n)
    (ord : Ordinary a z) (space : (m+1)*(BoxGrid.size d m+3) ≤ n) :
    (∃ B : BoxGrid.Box n d, BoxGrid.Local a z B) ∨ HasMinor (LinearMap.range (Clique.cuts a z)) (cone m) := by
  by_cases safe : ∃ B : BoxGrid.Box n (BoxGrid.size d m), Safe a z B
  · obtain ⟨B,h⟩ := safe
    rcases tiles a z B ord h with ⟨i,k⟩|hit
    · exact .inl ⟨tile B i,k⟩
    exact .inr hit
  right
  let D := BoxGrid.size d m
  let L := D+2
  let o (i : Fin (m+1)) := i.val*(L+1)+1
  have fit (i) : o i+L ≤ n := by
    have h : (i.val+1)*(L+1) ≤ n := (Nat.mul_le_mul_right _ i.isLt).trans space
    rw [Nat.add_mul,one_mul] at h
    unfold o
    omega
  have next (i : Fin m) : o i.castSucc + L + 1 = o i.succ := by
    simp only [o,Fin.val_castSucc,Fin.val_succ,Nat.add_mul,one_mul]
    omega
  have apart (i j) (lt : i < j) : o i+L < o j := by
    have h : (i.val+1)*(L+1) ≤ j.val*(L+1) := Nat.mul_le_mul_right _ lt
    rw [Nat.add_mul,one_mul] at h
    unfold o
    omega
  have get (i : Vertex m) : ∃ A V, wallsFromGrids_aux_tileInfo a z (o i.1) (o i.2) L A V := by
    let B : BoxGrid.Box n D := ⟨o i.1+1,o i.2+1,by have := fit i.1; unfold L at this; omega,
      by have := fit i.2; unfold L at this; omega⟩
    have bad : ¬ Safe a z B := fun h ↦ safe ⟨B,h⟩
    unfold Safe at bad
    push Not at bad
    obtain ⟨e,he,ke,long⟩ := bad
    apply wallsFromGrids_aux_tileInfoOfJump a z ord _ _ _ (fit _) (fit _) (by unfold L; omega) e
    simp only [BoxGrid.Box.closed,B] at he ke
    apply wallsFromGrids_aux_crossing _ _ long <;> unfold L <;> omega
  choose A V ok using get
  exact wallsFromGrids_aux_assemble a z ord L (by unfold L; omega) o (by simp [o]) fit
    (fun _ ↦ Nat.succ_pos _) next apart A V ok

private theorem wallsFromGrids_aux_patterns (k r q m : ℕ) [Fintype E] (U : BinarySpace E)
    (low : layers U ≤ k) (many : 100 ≤ q) (room : 2*r ≤ q)
    (s : m = gridExpansion k (200+(2*r+6))-1)
    (space : (m+1)*(BoxGrid.size (2*r+1) m+3) ≤ q)
    (hit : HasMinor U (Grid.gradient (gridExpansion k (q+10)-1))) :
    Patterns U (2*r) ∨ Patterns (Binary.dual U) (2*r) := by
  obtain ⟨T,reg,minor⟩ := wallsFromGrids_aux_retention wallsFromGrids_aux_seven Edge Grid.gradient
    (fun le ↦ gradient_minor le) wallsFromGrids_aux_threeGrid wallsFromGrids_aux_gridThin k (q+5+4) U low hit
  obtain ⟨S,grid,graph|co⟩ := Mosaic.inside U _ T (wallsFromGrids_aux_gridGraphic _ reg (by omega) minor)
  · left
    apply Patterns.inside (S:=S)
    intro I _ X thin
    exact graphicPatterns _ (2*r) graph (grid.trans (gradient_minor (by omega))) X thin
  obtain ⟨P,a,z,eq,ord⟩ := chordsInside U S q (opposite _ q co grid)
  rcases wallsFromGrids_aux_localOrCone m (2*r+1) a z ord space with ⟨B,good⟩|apex
  · left
    apply Patterns.inside (S:=P)
    intro I _ X thin
    have out := drawLocal a z B X ord good thin
    rwa [← eq,dual_dual] at out
  right
  have sub : HasMinor (Binary.dual U) (LinearMap.range (Clique.cuts a z)) := by
    rw [← eq]
    exact (Minor.refl.has.project P).dual
  rw [s] at apex
  have eq' := (basicProperties U U U ∅).2.2.2.2.1
  intro I _ X thin
  exact wallsFromGrids_aux_apex k r (Binary.dual U) (eq'.trans_le low) (sub.trans apex) X thin

private theorem wallsFromGrids_aux_fit (r s : ℕ) (large : 200+(2*r+6) ≤ s) :
    let cR := 2*s*(2*r+6)
    let q := 2*s*(3*cR+6)+6
    100 ≤ q ∧ 2*r ≤ q ∧ (s-1+1)*(BoxGrid.size (2*r+1) (s-1)+3) ≤ q := by
  intro cR q
  have a : s ≤ 2*s*(3*cR+6) :=
    (show s ≤ 2*s by omega).trans (Nat.le_mul_of_pos_right _ (by omega))
  have b : BoxGrid.size (2*r+1) (s-1) + 3 ≤ 3*cR+6 := by
    have h : s*(2*r+1+1) ≤ cR := Nat.mul_le_mul (by omega) (by omega)
    rw [BoxGrid.size,Nat.sub_add_cancel (by omega : 1 ≤ s)]
    omega
  unfold q
  exact ⟨by omega,by omega,(Nat.mul_le_mul (by omega : s-1+1 ≤ 2*s) b).trans (by omega)⟩

end

/-- Theorem 7.15 (Walls from grids). A sufficiently large grid minor at
bounded layer number yields a subdivided wall of order r whose cut space
is exactly a projection of the space or its orthogonal complement. -/
theorem wallsFromGrids (k r : ℕ) (hr : 4 ≤ r) :
    let m₀ := gridWallThreshold k r
    ∀ (E : Type) [Fintype E] (V : BinarySpace E) (m : ℕ),
      layers V ≤ k → 1 ≤ m → m₀ ≤ m → CoordinateMinor V (gridCut m) →
      ∃ H : Wall E r, proj V H.edges = H.cut ∨ proj (dual V) H.edges = H.cut := by
  intro m₀ E _ V m low _ large minor
  have grid : HasMinor V (Grid.gradient (m-1)) :=
    (coordinateMinor_iff_hasMinor _ _).mp minor
  have patterns : BoxGrid.Patterns V (2 * r) ∨ BoxGrid.Patterns (Binary.dual V) (2 * r) := by
    let b := 2*r+6
    let s := gridExpansion k (200+b)
    let q := 2*s*(3*(2*s*b)+6)+6
    obtain ⟨many,room,space⟩ := wallsFromGrids_aux_fit r s (wallsFromGrids_aux_expansionLe _ _)
    exact wallsFromGrids_aux_patterns k r q (s-1) V low many room rfl space
      (grid.trans (Grid.gradient_minor (Nat.sub_le_sub_right large 1)))
  rcases patterns with a|a
  · obtain ⟨H,h⟩ := wallsFromGrids_aux_wall r (by omega) _ a
    exact ⟨H,.inl h⟩
  obtain ⟨H,h⟩ := wallsFromGrids_aux_wall r (by omega) _ a
  exact ⟨H,.inr h⟩

end GroupOptimization.DeltaModularIP
end
