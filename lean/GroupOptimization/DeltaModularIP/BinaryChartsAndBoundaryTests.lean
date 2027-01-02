import Challenges.DeltaModularIP.Shared.BinaryCharts
import Challenges.DeltaModularIP.Shared.CylinderNetwork
import GroupOptimization.DeltaModularIP.PlaneTopologyAndFlatWalls.JordanCurvesAndCrosscutsHelpers
import GroupOptimization.DeltaModularIP.Shared.PairRepair.RepairProduct
import GroupOptimization.DeltaModularIP.Shared.RailOrder.RailOrientFirst
import GroupOptimization.DeltaModularIP.Defs

/-!
# Binary charts and boundary tests (Appendices D.17–D.23)

All charts, edge vectors and their face sums are over the binary field. The coordinates
of a pair of vectors on disjoint sets are indexed by the sum of the two sets.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Function Matrix Module
open scoped Classical

namespace BinaryCharts

export PlaneWall (Graph Sphere liftPlane Side Segment linePart PolygonalSet locus PolygonalPath
  Incidences Drawing drawingParts Face)

end BinaryCharts
open BinaryCharts Shared

private theorem thinning_aux_first {n b : ℕ} (hb : 1 ≤ b) (color : Fin n → Fin n → Fin b)
    (m : ℕ) (A : Finset (Fin n)) (hA : (b + 1)^m ≤ A.card) :
    ∃ S ⊆ A, S.card = m ∧ ∃ label : Fin n → Fin b,
      ∀ i ∈ S, ∀ j ∈ S, i < j → color i j = label i := by
  induction m generalizing A with
  | zero => exact ⟨∅, by simp, rfl, fun _ ↦ ⟨0,hb⟩, by simp⟩
  | succ m ih =>
    rw [pow_succ', add_mul, one_mul] at hA
    have pos : 0 < (b + 1)^m := by positivity
    have hne : A.Nonempty := Finset.card_pos.mp (by omega)
    let a := A.min' hne
    have ha : a ∈ A := Finset.min'_mem A hne
    have hsize : (Finset.univ : Finset (Fin b)).card * (b + 1)^m ≤ (A.erase a).card := by
      simp only [Finset.card_univ, Fintype.card_fin, Finset.card_erase_of_mem ha]
      omega
    obtain ⟨k, _, hk⟩ := Finset.exists_le_card_fiber_of_mul_le_card_of_maps_to
      (fun j (_ : j ∈ A.erase a) ↦ Finset.mem_univ (color a j))
      ⟨⟨0,hb⟩, Finset.mem_univ _⟩ hsize
    obtain ⟨T, hT, hcard, label, hl⟩ := ih _ hk
    have mem {i} (hi : i ∈ T) : i ∈ A.erase a ∧ color a i = k := Finset.mem_filter.mp (hT hi)
    have haT : a ∉ T := fun h ↦ (Finset.mem_erase.mp (mem h).1).1 rfl
    refine ⟨insert a T, Finset.insert_subset ha (fun i hi ↦ (Finset.mem_erase.mp (mem hi).1).2),
      by rw [Finset.card_insert_of_notMem haT, hcard], fun i ↦ if i = a then k else label i, ?_⟩
    intro i hi j hj hij
    rcases Finset.mem_insert.mp hi with rfl | hi
    · rcases Finset.mem_insert.mp hj with rfl | hj
      · exact (lt_irrefl _ hij).elim
      · simpa using (mem hj).2
    · have hia := (Finset.mem_erase.mp (mem hi).1).1
      rcases Finset.mem_insert.mp hj with rfl | hj
      · have hai : a ≤ i := Finset.min'_le A _ (Finset.mem_erase.mp (mem hi).1).2
        exact (not_lt_of_ge hai hij).elim
      · simpa [hia] using hl i hi j hj hij

/-- Lemma D.43 (Thinning). In a sequence of at least a(b+1)^(b(m-1)+1) terms, some
m terms have one color and all their increasing pairs have one color. The terms
are indexed by position, so even repeated terms keep their places. -/
theorem thinning (a b m N : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hm : 1 ≤ m)
    (hN : a * (b + 1) ^ (b * (m - 1) + 1) ≤ N)
    (termColor : Fin N → Fin a) (pairColor : Fin N → Fin N → Fin b) :
    ∃ (i : Fin m ↪o Fin N) (c : Fin a) (d : Fin b),
      (∀ l, termColor (i l) = c) ∧ ∀ l l', l < l' → pairColor (i l) (i l') = d := by
  let L := b * (m - 1) + 1
  obtain ⟨c, _, hc⟩ := Finset.exists_le_card_fiber_of_mul_le_card_of_maps_to
    (fun j (_ : j ∈ Finset.univ) ↦ Finset.mem_univ (termColor j))
    ⟨⟨0, ha⟩, Finset.mem_univ _⟩ (show (Finset.univ : Finset (Fin a)).card * (b + 1) ^ L ≤
      (Finset.univ : Finset (Fin N)).card by simpa [L] using hN)
  obtain ⟨T, hT, size, label, same⟩ := thinning_aux_first hb pairColor L _ hc
  obtain ⟨d, _, hd⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (fun i (_ : i ∈ T) ↦ Finset.mem_univ (label i))
    (show (Finset.univ : Finset (Fin b)).card * (m - 1) < T.card by simp [size, L])
  obtain ⟨S, sub, card⟩ := Finset.exists_subset_card_eq (show m ≤ _ from
    (Nat.sub_add_cancel hm).symm.le.trans hd)
  let i := S.orderEmbOfFin card
  have mem (l) := Finset.mem_filter.mp (sub (S.orderEmbOfFin_mem card l))
  exact ⟨i, c, d, fun l ↦ (Finset.mem_filter.mp (hT (mem l).1)).2,
    fun l l' h ↦ (same _ (mem l).1 _ (mem l').1 (i.strictMono h)).trans (mem l).2⟩

/-- Lemma D.44 (Three copies). The row supports of a six by nine binary matrix
forming a forbidden sequence of length three are not laminar. -/
theorem threeCopies (A : Matrix (Fin 6) (Fin 9) (ZMod 2)) (hA : ForbiddenSequence A 3) :
    ¬ LaminarRowSupports A := by
  obtain ⟨r, c, D, U, B, blocks, cols⟩ := hA
  intro lam
  have miss (i j : Fin 6) : ∃ u v : ZMod 2, (u ≠ 0 ∨ v ≠ 0) ∧
      ∀ k, (A i k, A j k) ≠ (u, v) := by
    rcases lam i j with dis | sub | sub
    · refine ⟨1, 1, .inl one_ne_zero, fun k h ↦ Set.disjoint_left.mp dis
        (show A i k ≠ 0 from (congrArg Prod.fst h).trans_ne one_ne_zero)
        (show A j k ≠ 0 from (congrArg Prod.snd h).trans_ne one_ne_zero)⟩
    · exact ⟨1, 0, .inl one_ne_zero, fun k h ↦
        sub (show A i k ≠ 0 from (congrArg Prod.fst h).trans_ne one_ne_zero) (congrArg Prod.snd h)⟩
    · exact ⟨0, 1, .inr one_ne_zero, fun k h ↦
        sub (show A j k ≠ 0 from (congrArg Prod.snd h).trans_ne one_ne_zero) (congrArg Prod.fst h)⟩
  let flip : Fin 3 → Fin 2 → ZMod 2 := ![![1,0], ![1,1], ![0,1]]
  have hit (k) : flip k ∈ Set.range (D - U).col := by
    rw [cols]
    fin_cases k <;> simp [flip]
  choose slot hslot using hit
  let a := fun k ↦ U 0 (slot k)
  let b := fun k ↦ U 1 (slot k)
  have diag (i l k) : A (r (i,l)) (c (i,slot k)) = U l (slot k) + flip k l := by
    have h : D l (slot k) - U l (slot k) = flip k l := congrFun (hslot k) l
    have eq : A (r (i,l)) (c (i,slot k)) = D l (slot k) := by
      simpa using congrFun (congrFun (blocks i i) l) (slot k)
    rw [eq, ← h, add_comm, sub_add_cancel]
  have above (i j) (lt : i < j) (l k) : A (r (i,l)) (c (j,slot k)) = U l (slot k) := by
    simpa [lt.ne, lt] using congrFun (congrFun (blocks i j) l) (slot k)
  let misses (x y z w : Fin 3 → ZMod 2) := ∃ u v : ZMod 2, (u ≠ 0 ∨ v ≠ 0) ∧
    ∀ k, (x k, y k) ≠ (u, v) ∧ (z k, w k) ≠ (u, v)
  -- Test the three pairs of roles on the diagonal and on the next copy.
  have cross : ∀ a₀ a₁ a₂ b₀ b₁ b₂ : ZMod 2,
      let x := ![a₀,a₁,a₂]
      let y := ![b₀,b₁,b₂]
      let z := fun k ↦ x k + flip k 0
      let w := fun k ↦ y k + flip k 1
      ¬ (misses x y z w ∧ misses x y x w ∧ misses y x y z) := by
    dsimp only [misses, flip]
    decide
  have ea : ![a 0, a 1, a 2] = a := by funext k; fin_cases k <;> rfl
  have eb : ![b 0, b 1, b 2] = b := by funext k; fin_cases k <;> rfl
  specialize cross (a 0) (a 1) (a 2) (b 0) (b 1) (b 2)
  rw [ea, eb] at cross
  refine cross ⟨?_, ?_, ?_⟩
  · obtain ⟨u,v,ne,h⟩ := miss (r (0,0)) (r (0,1))
    exact ⟨u,v,ne,fun k ↦ ⟨by simpa only [above 0 1 (by decide)] using h (c (1,slot k)),
      by simpa only [diag] using h (c (0,slot k))⟩⟩
  · obtain ⟨u,v,ne,h⟩ := miss (r (0,0)) (r (1,1))
    refine ⟨u,v,ne,fun k ↦ ⟨?_,
      by simpa only [diag, above 0 1 (by decide)] using h (c (1,slot k))⟩⟩
    simpa only [above 0 2 (by decide), above 1 2 (by decide)] using h (c (2,slot k))
  · obtain ⟨u,v,ne,h⟩ := miss (r (0,1)) (r (1,0))
    refine ⟨u,v,ne,fun k ↦ ⟨?_,
      by simpa only [diag, above 0 1 (by decide)] using h (c (1,slot k))⟩⟩
    simpa only [above 0 2 (by decide), above 1 2 (by decide)] using h (c (2,slot k))

/-! ### Appendix D.18. Merging two compatible cells in the proof of Lemma 9.3 -/

section
variable {R C : Type} {s : CellMerge R C} {P Q : Set C} {f : R}

private theorem partActivity_aux_info (h : P ∈ s.parts) :
    P.Nonempty ∧ (∃ b, P ⊆ s.cell b) ∧ P ⊆ s.X ∧ Disjoint P s.cols ∧
      ∀ i ∈ s.rows, Laminar.constant (s.M i) P := by
  obtain ⟨b,x,hx,rfl⟩ := h
  refine ⟨⟨x,hx,fun _ _ ↦ rfl⟩,⟨b,fun _ hy ↦ hy.1.1⟩,?_,
    Set.disjoint_left.mpr fun _ hy ↦ hy.1.2,?_⟩
  · intro y hy
    cases b
    · exact .inl hy.1.1
    · exact .inr hy.1.1
  · exact fun i hi _ hy _ hz ↦ (hy.2 i hi).trans (hz.2 i hi).symm

private theorem partActivity_aux_class (h : P ∈ s.parts) {b : Bool} {x : C}
    (hx : x ∈ P) (hc : x ∈ s.cell b) :
    P = {y ∈ s.cell b \ s.cols | ∀ i ∈ s.rows, s.M i y = s.M i x} := by
  obtain ⟨c,z,_,rfl⟩ := h
  have eq : c = b := by
    have h' := hx.1.1
    cases c <;> cases b <;> first | rfl | exact (Set.disjoint_left.mp s.disjoint h' hc).elim |
      exact (Set.disjoint_left.mp s.disjoint hc h').elim
  subst c
  ext y
  exact and_congr_right fun _ ↦ ⟨fun hy i hi ↦ (hy i hi).trans (hx.2 i hi).symm,
    fun hy i hi ↦ (hy i hi).trans (hx.2 i hi)⟩

private theorem partActivity_aux_parts (s : CellMerge R C) : Laminar.parts s.parts := by
  intro P hP Q hQ ne
  apply Set.disjoint_left.mpr
  intro x hp hq
  obtain ⟨b,sub⟩ := (partActivity_aux_info hP).2.1
  exact ne ((partActivity_aux_class hP hp (sub hp)).trans (partActivity_aux_class hQ hq (sub hp)).symm)

private theorem partActivity_aux_one (s : CellMerge R C) (f : R) (b : Bool) :
    {P ∈ s.parts | P ⊆ s.cell b ∧ Active s.M f P}.Subsingleton := by
  rintro P ⟨hp,sp,ap⟩ Q ⟨hq,sq,aq⟩
  obtain ⟨x,hx,y,hy,xy⟩ := Laminar.active.pair (f := s.M.row) ap
  obtain ⟨z,hz,w,hw,zw⟩ := Laminar.active.pair (f := s.M.row) aq
  have eq (i) (hi : i ∈ s.rows) : s.M i z = s.M i x := by
    by_contra ne
    apply s.compatible b i (Set.mem_univ _) f (Set.mem_univ _)
    exact Laminar.four_of_variation (f := s.M.row) (i := i) (j := f) ne
      ⟨z,sq hz,w,sq hw,rfl,(partActivity_aux_info hq).2.2.2.2 i hi _ hw _ hz,zw⟩
      ⟨x,sp hx,y,sp hy,rfl,(partActivity_aux_info hp).2.2.2.2 i hi _ hy _ hx,xy⟩
  rw [partActivity_aux_class hp hx (sp hx),partActivity_aux_class hq hz (sq hz)]
  ext u
  exact and_congr_right fun _ ↦ ⟨fun h i hi ↦ (h i hi).trans (eq i hi).symm,
    fun h i hi ↦ (h i hi).trans (eq i hi)⟩

private theorem partActivity_aux_twice (s : CellMerge R C) (A : Set R) :
    Laminar.twice s.M.row A s.parts := by
  intro i _ X hx Y hy Z hz x y z
  obtain ⟨a,sa⟩ := (partActivity_aux_info hx).2.1
  obtain ⟨b,sb⟩ := (partActivity_aux_info hy).2.1
  obtain ⟨c,sc⟩ := (partActivity_aux_info hz).2.1
  have one := partActivity_aux_one s i
  cases a <;> cases b <;> cases c <;>
    first | exact .inl (one _ ⟨hx,sa,x⟩ ⟨hy,sb,y⟩) |
      exact .inr (.inl (one _ ⟨hx,sa,x⟩ ⟨hz,sc,z⟩)) |
      exact .inr (.inr (one _ ⟨hy,sb,y⟩ ⟨hz,sc,z⟩))
end

/-- Lemma 9.3, Step 2(a). Each row is active on at most one part per cell.
On a pair of parts, compatibility of two rows depends only on their relative flips. -/
theorem partActivity {R C : Type} [Fintype R] [Fintype C] (s : CellMerge R C)
    (hs : s.Reachable) :
    (∀ f b, {P ∈ s.parts | P ⊆ s.cell b ∧ Active s.M f P}.Subsingleton) ∧
    ∀ P ∈ s.parts, ∀ Q ∈ s.parts, ∀ f g N N' u v,
      Flips s.M N {f, g} {P, Q} u → Flips s.M N' {f, g} {P, Q} v →
      (∀ i ∈ ({f, g} : Set R), u i P + u i Q = v i P + v i Q) →
      (Compatible N {f, g} (P ∪ Q) ↔ Compatible N' {f, g} (P ∪ Q)) := by
  refine ⟨partActivity_aux_one s, ?_⟩
  intro P _ Q _ f g N N' u v hu hv rel
  apply Laminar.flips.compatible_iff (f := N.row) (g := N'.row)
  rintro i hi A (rfl : A = P ∪ Q)
  have same (x) (hx : x ∈ P ∪ Q) : N i x - N' i x = u i P - v i P := by
    rcases hx with h | h
    · rw [hu i hi P (.inl rfl) x h,hv i hi P (.inl rfl) x h,add_sub_add_left_eq_sub]
    · rw [hu i hi Q (.inr rfl) x h,hv i hi Q (.inr rfl) x h,add_sub_add_left_eq_sub]
      exact (by decide : ∀ a b c d : ZMod 2, a+b=c+d → b-d=a-c) _ _ _ _ (rel i hi)
  exact fun x hx y hy ↦ (same x hx).trans (same y hy).symm

section
variable {R C : Type} {s : CellMerge R C}

private theorem refinementSample_aux_apply (s : CellMerge R C) (Q : Set R)
    (u : R → Set C → ZMod 2) : ∃ N, Flips s.M N Q s.parts u := by
  let part (x : C) := if h : ∃ P ∈ s.parts, x ∈ P then h.choose else ∅
  refine ⟨Matrix.of fun i x ↦ s.M i x + u i (part x), ?_⟩
  intro i _ P hp x hx
  have eq : part x = P := by
    have h : ∃ A ∈ s.parts, x ∈ A := ⟨P,hp,hx⟩
    unfold part
    rw [dite_eq_left h]
    exact by_contra fun ne ↦ Set.disjoint_left.mp
      (partActivity_aux_parts s h.choose_spec.1 hp ne) h.choose_spec.2 hx
  rw [Matrix.of_apply,eq]

private theorem refinementSample_aux_active (s : CellMerge R C) (Q : Set R)
    (hQ : s.Obstruction Q) : ∃ P ∈ s.parts, ∃ i ∈ Q, Active s.M i P := by
  by_contra! no
  have : Nonempty C := (s.nonempty false).to_subtype.map Subtype.val
  choose! x hx using fun P hp ↦ (partActivity_aux_info (s := s) (P := P) hp).1
  apply hQ.2.2
  refine ⟨0,fun i P ↦ -s.M i (x P),?_,?_⟩
  · intro i hi P hp y hy
    have fixed := of_not_not (no P hp i hi)
    simp [fixed y hy (x P) (hx P hp), CharTwo.add_self_eq_zero]
  · intro i _ j _ full
    obtain ⟨x,_,h,_⟩ := full 1 0
    exact zero_ne_one h

private theorem refinementSample_aux_pick (s : CellMerge R C) (Q : Set R) :
    ∃ S, s.Sample Q S := by
  choose T sub bij using fun P : Set C ↦ Set.exists_subset_bijOn P (s.pattern Q)
  let A := {P ∈ s.parts | ∃ i ∈ Q, Active s.M i P}
  let S := ⋃ P ∈ A, T P
  have mem {x P} (hs : x ∈ S) (hp : P ∈ s.parts) (hx : x ∈ P) : P ∈ A ∧ x ∈ T P := by
    obtain ⟨B,hb,ht⟩ := Set.mem_iUnion₂.mp hs
    have : B = P := by_contra fun ne ↦ Set.disjoint_left.mp
      (partActivity_aux_parts s hb.1 hp ne) (sub B ht) hx
    subst B
    exact ⟨hb,ht⟩
  refine ⟨S,?_,?_⟩
  · intro x hx
    obtain ⟨P,hp,hx⟩ := Set.mem_iUnion₂.mp hx
    exact ⟨P,hp.1,sub P hx⟩
  intro P hp
  split
  · rename_i act
    have eq : S ∩ P = T P := Set.Subset.antisymm (fun _ hx ↦ (mem hx.1 hp hx.2).2)
      (fun _ hx ↦ ⟨Set.mem_iUnion₂.mpr ⟨P,⟨hp,act⟩,hx⟩,sub P hx⟩)
    rw [eq]
    exact bij P
  · rename_i idle
    exact Set.disjoint_left.mpr fun _ hx hy ↦ idle (mem hx hp hy).1.2

private theorem refinementSample_aux_size [Fintype R] [Fintype C] (s : CellMerge R C)
    {Q : Set R} (hQ : s.Obstruction Q) {S : Set C} (sample : s.Sample Q S) :
    S.ncard ≤ 8 * 2 ^ 4 := by
  let A := {P ∈ s.parts | ∃ i ∈ Q, Active s.M i P}
  have few : A.ncard ≤ 8 := Laminar.activeSet s.M.row s.rowsᶜ Q s.parts
    (partActivity_aux_twice s _) hQ.1 hQ.2.1
  have cover : S ⊆ ⋃ P ∈ A, S ∩ P := by
    intro x hx
    obtain ⟨P,hp,hy⟩ := sample.1 hx
    have act : ∃ i ∈ Q, Active s.M i P := by
      by_contra no
      exact Set.disjoint_left.mp (by simpa [no] using sample.2 P hp : Disjoint S P) hx hy
    exact Set.mem_iUnion₂.mpr ⟨P,⟨hp,act⟩,hx,hy⟩
  have small (P) (hp : P ∈ A) : (S ∩ P).ncard ≤ 2^4 := by
    have bij := sample.2 P hp.1
    rw [ite_eq_left hp.2] at bij
    rw [bij.ncard_eq]
    apply le_trans (Set.ncard_le_ncard (Set.subset_univ _))
    rw [Set.ncard_univ,Nat.card_eq_fintype_card,Fintype.card_fun,ZMod.card,
      ← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
    exact Nat.pow_le_pow_right (by decide) hQ.2.1
  exact (Set.ncard_le_ncard cover).trans ((Interpolation.unionBound A (fun P ↦ S ∩ P) _ small).trans
    (Nat.mul_le_mul_right _ few))
end

/-- Lemma 9.3, Step 2(b). Every eligible family has a sample. Any such sample
is nonempty, has at most 8 · 2⁴ columns and still rules out compatible flips. -/
theorem refinementSample {R C : Type} [Fintype R] [Fintype C] (s : CellMerge R C)
    (hs : s.Reachable) (Q : Set R) (hQ : s.Obstruction Q) :
    (∃ S, s.Sample Q S) ∧ ∀ S, s.Sample Q S →
      S.Nonempty ∧ S.ncard ≤ 8 * 2 ^ 4 ∧ ¬ AdmitsFlips s.M Q s.parts S := by
  refine ⟨refinementSample_aux_pick s Q,fun S sample ↦ ?_⟩
  obtain ⟨P,hp,act⟩ := refinementSample_aux_active s Q hQ
  obtain ⟨x,hx⟩ := (partActivity_aux_info hp).1
  have bij := sample.2 P hp
  rw [ite_eq_left act] at bij
  obtain ⟨z,⟨hz,_⟩,_⟩ := bij.surjOn (Set.mem_image_of_mem _ hx)
  refine ⟨⟨z,hz⟩,refinementSample_aux_size s hQ sample,?_⟩
  rintro ⟨N,u,flip,ok⟩
  -- Send the common reading of every inactive part to the reading at z.
  have : Nonempty C := ⟨z⟩
  choose! rep mem using fun B hb ↦ (partActivity_aux_info (s := s) (P := B) hb).1
  let v (i : R) (B : Set C) := if ∃ j ∈ Q, Active s.M j B then u i B
    else N i z - s.M i (rep B)
  obtain ⟨M,hm⟩ := refinementSample_aux_apply s Q v
  have agree (y) (hy : y ∈ ⋃₀ s.parts) : ∃ w ∈ S, ∀ i ∈ Q, M i y = N i w := by
    obtain ⟨B,hb,hy⟩ := hy
    by_cases h : ∃ j ∈ Q, Active s.M j B
    · have pick := sample.2 B hb
      rw [ite_eq_left h] at pick
      obtain ⟨w,⟨hw,wb⟩,eq⟩ := pick.surjOn (Set.mem_image_of_mem _ hy)
      refine ⟨w,hw,fun i hi ↦ ?_⟩
      have same : s.M i w = s.M i y := congrFun eq ⟨i,hi⟩
      rw [hm i hi B hb y hy,flip i hi B hb w wb,same]
      simp only [v,ite_eq_left h]
    · refine ⟨z,hz,fun i hi ↦ ?_⟩
      have idle : Laminar.constant (s.M i) B := by_contra fun ha ↦ h ⟨i,hi,ha⟩
      rw [hm i hi B hb y hy,idle y hy _ (mem B hb)]
      simp only [v,ite_eq_right h]
      abel
  apply hQ.2.2
  refine ⟨M,v,hm,fun i hi j hj full ↦ ok i hi j hj ?_⟩
  intro a b
  obtain ⟨y,hy,yi,yj⟩ := full a b
  obtain ⟨w,hw,eq⟩ := agree y hy
  exact ⟨w,hw,(eq i hi).symm.trans yi,(eq j hj).symm.trans yj⟩

section
variable {R C : Type} [Fintype R] [Fintype C]

private theorem boundedRefinement_aux_sample (s : CellMerge R C) (hs : s.Reachable)
    {Q : Set R} {S : Set C} (hq : s.Obstruction Q) (sample : s.Sample Q S) :
    ∃ p : Laminar.Sample s.M.row 4 128, (∀ i, p.row i ∈ Q) ∧ (∀ j, p.col j ∈ S) ∧
      ∀ j k, p.part j k → ∃ A ∈ s.parts, p.col j ∈ A ∧ p.col k ∈ A := by
  obtain ⟨live,size,bad⟩ := (refinementSample s hs Q hq).2 S sample
  obtain ⟨_,_,i,hi,_⟩ := refinementSample_aux_active s Q hq
  obtain ⟨row,idx,inside,back⟩ := Laminar.Sampling.enumerate (S := Q) ⟨i,hi⟩ hq.2.1
  have : Nonempty S := live.to_subtype
  obtain ⟨a⟩ : Nonempty (S ↪ Fin 128) := Embedding.nonempty_of_card_le (by
    rw [Fintype.card_fin,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
    exact size)
  let col (j) := (invFun a j).val
  have mem (j) : col j ∈ S := (invFun a j).property
  have get (x) (hx : x ∈ S) : col (a ⟨x,hx⟩) = x :=
    congrArg Subtype.val (leftInverse_invFun a.injective ⟨x,hx⟩)
  let part (j k) := ∃ A ∈ s.parts, col j ∈ A ∧ col k ∈ A
  refine ⟨⟨row,col,part,?_⟩,inside,mem,fun _ _ h ↦ h⟩
  intro u fixed
  have pick (P : Set C) (h : (P ∩ S).Nonempty) : ∃ j, col j ∈ P := by
    obtain ⟨x,hx,h⟩ := h
    exact ⟨a ⟨x,h⟩,by rw [get]; exact hx⟩
  choose! pick good using pick
  obtain ⟨N,flip⟩ := refinementSample_aux_apply s Q (fun i P ↦ -u (idx i) (pick P))
  have read (i) (hi : i ∈ Q) (x) (hx : x ∈ S) :
      s.M (row (idx i)) (col (a ⟨x,hx⟩)) - u (idx i) (a ⟨x,hx⟩) = N i x := by
    obtain ⟨P,hp,xp⟩ := sample.1 hx
    rw [flip i hi P hp x xp,back i hi,get,fixed (idx i) _ (pick P)
      ⟨P,hp,by rw [get]; exact xp,good P ⟨x,xp,hx⟩⟩,sub_eq_add_neg]
  by_contra no
  apply bad
  refine ⟨N,_,flip,fun i hi j hj full ↦ no ⟨idx i,idx j,?_⟩⟩
  intro b c
  obtain ⟨x,hx,bi,cj⟩ := full b c
  exact ⟨a ⟨x,hx⟩,(read i hi x hx).trans bi,(read j hj x hx).trans cj⟩

private theorem boundedRefinement_aux_run {a s : CellMerge R C}
    (path : Relation.ReflTransGen CellMerge.Step a s)
    (init : a = {s with rows := ∅, cols := ∅, steps := 0}) :
    s.rows.ncard ≤ 4 * s.steps ∧ s.cols.ncard ≤ 128 * s.steps ∧
    ∃ p : Fin s.steps → Laminar.Sample s.M.row 4 128,
      (∀ i, (∀ r, (p i).row r ∈ s.rows) ∧ (∀ c, (p i).col c ∈ s.cols)) ∧
      ∀ i j, i < j → Laminar.later (p i) (p j) := by
  induction path with
  | refl =>
    have r : a.rows = ∅ := congrArg CellMerge.rows init
    have c : a.cols = ∅ := congrArg CellMerge.cols init
    have n : a.steps = 0 := congrArg CellMerge.steps init
    rw [r,c,n]
    exact ⟨by simp,by simp,Fin.elim0,fun i ↦ Fin.elim0 i,fun i ↦ Fin.elim0 i⟩
  | @tail s t path step ih =>
    obtain ⟨Q,S,hq,sample,rfl⟩ := step
    have hs : s.Reachable := by unfold CellMerge.Reachable; rw [← init]; exact path
    obtain ⟨r,c,p,used,order⟩ := ih init
    obtain ⟨q,rows,cols,groups⟩ := boundedRefinement_aux_sample s hs hq sample
    have later (i) : Laminar.later (p i) q := by
      refine ⟨fun j k eq ↦ hq.1 (rows k) (eq ▸ (used i).1 j),?_,?_⟩
      · intro j k eq
        obtain ⟨P,hp,hx⟩ := sample.1 (cols k)
        exact Set.disjoint_left.mp (partActivity_aux_info hp).2.2.2.1 hx
          (eq ▸ (used i).2 j)
      · intro r j k h
        obtain ⟨P,hp,x,y⟩ := groups j k h
        exact (partActivity_aux_info hp).2.2.2.2 _ ((used i).1 r) _ x _ y
    refine ⟨(Set.ncard_union_le _ _).trans ?_, (Set.ncard_union_le _ _).trans ?_,
      Fin.snoc p q,?_,?_⟩
    · have := hq.2.1
      change _ ≤ 4 * (s.steps+1)
      omega
    · have := refinementSample_aux_size s hq sample
      change _ ≤ 128 * (s.steps+1)
      omega
    · intro i
      cases i using Fin.lastCases with
      | last => simp only [Fin.snoc_last]; exact ⟨fun r ↦ .inr (rows r),fun c ↦ .inr (cols c)⟩
      | cast i =>
        simp only [Fin.snoc_castSucc]
        exact ⟨fun r ↦ .inl ((used i).1 r),fun c ↦ .inl ((used i).2 c)⟩
    · intro i j h
      cases i using Fin.lastCases with
      | last => exact (not_lt_of_ge (Fin.le_last _) h).elim
      | cast i =>
        cases j using Fin.lastCases with
        | last => simpa only [Fin.snoc_castSucc,Fin.snoc_last] using later i
        | cast j => simpa only [Fin.snoc_castSucc] using order i j (Fin.castSucc_lt_castSucc_iff.mp h)

omit [Fintype C] in
private theorem boundedRefinement_aux_parts (s : CellMerge R C) :
    s.parts.ncard ≤ 2 * 2 ^ s.rows.ncard := by
  let part (z : Bool × (s.rows → ZMod 2)) :=
    {x ∈ s.cell z.1 \ s.cols | s.pattern s.rows x = z.2}
  have sub : s.parts ⊆ Set.range part := by
    rintro _ ⟨b,x,hx,rfl⟩
    refine ⟨(b,s.pattern s.rows x),?_⟩
    ext y
    exact and_congr_right fun _ ↦ ⟨fun h f hf ↦ congrFun h ⟨f,hf⟩,fun h ↦
      funext fun i ↦ h i.val i.property⟩
  refine (Set.ncard_le_ncard sub).trans ?_
  rw [← Set.image_univ]
  apply le_trans Set.ncard_image_le
  rw [Set.ncard_univ,Nat.card_eq_fintype_card,Fintype.card_prod,Fintype.card_bool,
    Fintype.card_fun,ZMod.card,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
end

-- Use term colors for the diagonal blocks and pair colors for the two
-- off-diagonal blocks. Keep a sample on each end to detect repeated slots.
private theorem boundedRefinement_aux_thin (m n k : ℕ) (hk : 2 ≤ k) :
    ∃ B : ℕ, ∀ {R C : Type} (M : Matrix R C (ZMod 2)) {t : ℕ}
      (p : Fin t → Laminar.Sample M.row m n), (∀ i j, i < j → Laminar.later (p i) (p j)) →
      ¬ForbiddenSequence M k → t < B := by
  let A := Fin m → Fin n → ZMod 2
  let a := Fintype.card A
  let b := Fintype.card (A × A)
  refine ⟨a * (b+1) ^ (b * (k+2-1)+1),?_⟩
  intro R C M t p order no
  by_contra! size
  let block (i j) : A := fun r c ↦ M ((p i).row r) ((p j).col c)
  let ca := Fintype.equivFin A
  let cb := Fintype.equivFin (A × A)
  obtain ⟨e,x,y,diag,pair⟩ := thinning a b (k+2) t Fintype.card_pos Fintype.card_pos
    (by omega) size (fun i ↦ ca (block i i)) (fun i j ↦ cb (block i j,block j i))
  let D := ca.symm x
  let U := (cb.symm y).1
  let B := (cb.symm y).2
  let q (i) := p (e i)
  have hd (i) : block (e i) (e i) = D := ca.eq_symm_apply.mpr (diag i)
  have both (i j) (lt : i < j) : (block (e i) (e j),block (e j) (e i)) = cb.symm y :=
    cb.eq_symm_apply.mpr (pair i j lt)
  have hu (i j) (lt : i < j) : block (e i) (e j) = U := congrArg Prod.fst (both i j lt)
  have hb (i j) (lt : i < j) : block (e j) (e i) = B := congrArg Prod.snd (both i j lt)
  have later (i j) (lt : i < j) : Laminar.later (q i) (q j) := order _ _ (e.strictMono lt)
  let mid (i : Fin k) : Fin (k+2) := i.succ.castSucc
  have lo (i) : 0 < mid i := Fin.succ_pos i
  have hi (i) : mid i < Fin.last (k+1) := Fin.castSucc_lt_last _
  have inc {i j} (lt : i < j) : mid i < mid j :=
    Fin.castSucc_lt_castSucc_iff.mpr (Fin.succ_lt_succ_iff.mpr lt)
  let i₀ : Fin k := ⟨0, by omega⟩
  have fixed (a b c) (h : (q (mid i₀)).part b c) : U a b = U a c := by
    rw [← hu _ _ (lo i₀)]
    exact (later _ _ (lo i₀)).2.2 a b c h
  obtain ⟨r,c,hit⟩ := Laminar.Thinning.slots (q (mid i₀)) U fixed
  let role : Fin 2 → Bool := ![false,true]
  let u (i : Fin k) (a : Fin 2) := (q (mid i)).row (r (role a))
  let v (i : Fin k) (b : Fin 3) := (q (mid i)).col (c b)
  let sub (H : A) := Matrix.of fun a b ↦ H (r (role a)) (c b)
  have read (i a b) : M (u i a) (v i b) - sub U a b = Laminar.triple (role a) b := by
    change block (e (mid i)) (e (mid i)) (r (role a)) (c b) - _ = _
    rw [hd, ← hd (mid i₀)]
    exact hit (role a) b
  have iu : Injective (uncurry u) := by
    refine Laminar.Thinning.separate u ?_
      (fun _ _ lt a b ↦ (later _ _ (inc lt)).1 (r (role a)) (r (role b)))
    intro i a a' eq
    have same : sub U a 0 = sub U a' 0 := by
      rw [← hu _ _ (hi i)]
      exact congrArg (fun j ↦ M j ((q (Fin.last (k+1))).col (c 0))) eq
    apply (by decide : ∀ a a', Laminar.triple (role a) 0 = Laminar.triple (role a') 0 → a = a') a a'
    rw [← read i a 0,← read i a' 0,eq,same]
  have iv : Injective (uncurry v) := by
    refine Laminar.Thinning.separate v ?_ (fun _ _ lt a b ↦ (later _ _ (inc lt)).2.1 (c a) (c b))
    intro i b b' eq
    have same (a) : Laminar.triple (role a) b = Laminar.triple (role a) b' := by
      have h : sub U a b = sub U a b' := by
        rw [← hu _ _ (lo i)]
        exact congrArg (M ((q 0).row (r (role a)))) eq
      rw [← read i a b,← read i a b',eq,h]
    exact (by decide : ∀ b b', Laminar.triple false b = Laminar.triple false b' →
      Laminar.triple true b = Laminar.triple true b' → b = b') b b' (same 0) (same 1)
  apply no
  refine ⟨⟨uncurry u,iu⟩,⟨uncurry v,iv⟩,sub D,sub U,sub B,?_,?_⟩
  · intro i j
    change sub (block (e (mid i)) (e (mid j))) = _
    rcases lt_trichotomy i j with lt | rfl | gt
    · rw [ite_eq_right lt.ne,ite_eq_left lt,hu _ _ (inc lt)]
    · rw [ite_eq_left rfl,hd]
    · rw [ite_eq_right gt.ne',ite_eq_right gt.not_gt,hb _ _ (inc gt)]
  · have eq : (sub D - sub U).col = ![![1,0],![0,1],![1,1]] := by
      rw [← hd (mid i₀)]
      funext b a
      change M (u i₀ a) (v i₀ b) - sub U a b = _
      rw [read]
      fin_cases b <;> fin_cases a <;> rfl
    rw [eq]
    ext x
    simp [or_comm,or_left_comm]

/-- Lemma 9.3, Step 2(b). With k = h(ρₗ), exclusion in M bounds every refinement
run, the number of parts and both removal counts. Every run can reach termination. -/
theorem boundedRefinement (k : ℕ) (hk : 2 ≤ k) :
    ∃ B : ℕ, ∀ {R C : Type} [Fintype R] [Fintype C] (s : CellMerge R C),
      ¬ ForbiddenSequence s.M k → s.Reachable →
      s.steps < B ∧ s.parts.ncard ≤ B ∧ s.rows.ncard ≤ B ∧ s.cols.ncard ≤ B ∧
      ∃ t, Relation.ReflTransGen CellMerge.Step s t ∧ t.Finished := by
  obtain ⟨n,bound⟩ := boundedRefinement_aux_thin 4 128 k hk
  refine ⟨n + 2 * 2^(4*n) + 4*n + 128*n,?_⟩
  intro R C _ _ s no hs
  have length (t : CellMerge R C) (ht : t.Reachable) (bad : ¬ ForbiddenSequence t.M k) :
      t.steps < n := by
    obtain ⟨_,_,p,_,order⟩ := boundedRefinement_aux_run ht rfl
    exact bound _ p order bad
  have lt := length s hs no
  obtain ⟨r,c,_⟩ := boundedRefinement_aux_run hs rfl
  have parts := (boundedRefinement_aux_parts s).trans
    (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide) (show s.rows.ncard ≤ 4*n by omega)))
  refine ⟨by omega,by omega,by omega,by omega,?_⟩
  -- A longest continuation must have exhausted the obstructions.
  let F := {j : ℕ | j < n ∧ ∃ t, Relation.ReflTransGen CellMerge.Step s t ∧
    t.Reachable ∧ t.M = s.M ∧ t.steps = j}
  have fin : F.Finite := (Set.finite_Iio n).subset fun _ h ↦ h.1
  obtain ⟨_,⟨_,t,path,ht,eq,rfl⟩,maximal⟩ := Set.exists_max_image F id fin
    ⟨s.steps,lt,s,.refl,hs,rfl,rfl⟩
  refine ⟨t,path,ht,fun Q hq num ↦ ?_⟩
  by_contra h
  have obs : t.Obstruction Q := ⟨hq,num,h⟩
  obtain ⟨S,sample⟩ := (refinementSample t ht Q obs).1
  let u := {t with rows := t.rows ∪ Q,cols := t.cols ∪ S,steps := t.steps+1}
  have step : t.Step u := ⟨Q,S,obs,sample,rfl⟩
  have hu : u.Reachable := Relation.ReflTransGen.tail ht step
  have avoid : ¬ForbiddenSequence u.M k := by change ¬ForbiddenSequence t.M k; rwa [eq]
  exact (Nat.not_succ_le_self t.steps)
    (maximal u.steps ⟨length u hu avoid,u,path.tail step,hu,eq,rfl⟩)

section
variable {R C : Type} {s : CellMerge R C} {L K : Set (Set C)} {P : Set C}

private theorem partLinks_aux_small {I : Type} [Fintype I] {A T : Set I} {d : I → I → Prop}
    (no : ¬ ∃ x : Fin 3 → I, (∀ i, x i ∈ A) ∧ Pairwise fun i j ↦ d (x i) (x j))
    (sub : T ⊆ A) (pair : T.Pairwise d) : T.ncard ≤ 2 := by
  by_contra! lt
  obtain ⟨u⟩ : Nonempty (Fin 3 ↪ T) := Embedding.nonempty_of_card_le (by
    rw [Fintype.card_fin,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
    exact lt)
  exact no ⟨fun i ↦ u i,fun i ↦ sub (u i).property,fun i j ne ↦
    pair (u i).property (u j).property (fun eq ↦ ne (u.injective (Subtype.ext eq)))⟩

private theorem partLinks_aux_list {I : Type} [Fintype I] (A : Set I) (d : I → I → Prop)
    (sym : ∀ x y, d x y → d y x) (irr : ∀ x, ¬ d x x) :
    ∃ T ⊆ A, T.Pairwise d ∧ ∀ x ∈ A, ∃ y ∈ T, ¬d x y := by
  let family := {T : Set I | T ⊆ A ∧ T.Pairwise d}
  obtain ⟨T,⟨sub,pair⟩,big⟩ := Set.exists_max_image family Set.ncard (Set.toFinite _)
    ⟨∅, Set.empty_subset _,by simp⟩
  refine ⟨T,sub,pair,fun x hx ↦ ?_⟩
  by_contra! all
  have out : x ∉ T := fun h ↦ irr x (all x h)
  have bound := big (insert x T) ⟨Set.insert_subset hx sub,
    pair.insert (fun y hy _ ↦ ⟨all y hy,sym _ _ (all y hy)⟩)⟩
  rw [Set.ncard_insert_of_notMem out] at bound
  omega

private theorem partLinks_aux_inc (h : L ∈ s.pairs) (p : P ∈ L) :
    P ∈ s.parts ∧ ∃ Q ∈ s.parts, P ≠ Q ∧ L = {P,Q} := by
  obtain ⟨A,ha,B,hb,sa,sb,rfl⟩ := h
  have ne : A ≠ B := by
    obtain ⟨x,hx⟩ := (partActivity_aux_info ha).1
    rintro rfl
    exact Set.disjoint_left.mp s.disjoint (sa hx) (sb hx)
  rcases p with rfl | eq
  · exact ⟨ha,B,hb,ne,rfl⟩
  · change P = B at eq
    subst P
    exact ⟨hb,A,ha,ne.symm,Set.pair_comm ..⟩

private theorem partLinks_aux_unique {i : R} (hl : L ∈ s.pairs) (hk : K ∈ s.pairs)
    (il : i ∈ s.group L) (ik : i ∈ s.group K) : L = K := by
  obtain ⟨A,ha,B,hb,sa,sb,rfl⟩ := hl
  obtain ⟨X,hx,Y,hy,sx,sy,rfl⟩ := hk
  rw [partActivity_aux_one s i false ⟨ha,sa,il.2 _ (.inl rfl)⟩ ⟨hx,sx,ik.2 _ (.inl rfl)⟩,
    partActivity_aux_one s i true ⟨hb,sb,il.2 _ (.inr rfl)⟩ ⟨hy,sy,ik.2 _ (.inr rfl)⟩]
end

/-- Lemma 9.3, Step 2(c). Groups of different links are disjoint. On each
unlinked pair at most two listed rows suffice for the erasures. -/
theorem partLinks {R C : Type} [Fintype R] [Fintype C] (s : CellMerge R C)
    (hs : s.Finished) :
    s.links.Pairwise (fun L K ↦ Disjoint (s.group L) (s.group K)) ∧
      ∃ U erase, s.Erasures U erase := by
  refine ⟨fun L hl K hk ne ↦ Set.disjoint_left.mpr fun _ il ik ↦
    ne (partLinks_aux_unique hl.1 hk.1 il ik),?_⟩
  have sym (L) (i j : R) (sep : s.Separated L i j) : s.Separated L j i := by
    intro P hp same
    apply sep P hp
    intro x hx y hy
    simpa only [neg_sub] using congrArg Neg.neg (same x hx y hy)
  have pick (L) (hl : L ∈ s.pairs \ s.links) :
      ∃ T ⊆ s.group L, T.Pairwise (s.Separated L) ∧
        ∀ i ∈ s.group L, ∃ j ∈ T, ¬s.Separated L i j := by
    apply partLinks_aux_list _ _ (sym L)
    intro i sep
    obtain ⟨P,_,Q,_,_,_,rfl⟩ := hl.1
    exact sep P (.inl rfl) (by intro x _ y _; simp)
  choose! U sub pair cover using pick
  have can (i : R) : ∃ P, ∀ L ∈ s.pairs \ s.links, i ∈ s.group L →
      P ∈ L ∧ ∃ j ∈ U L, s.SameSplit P i j := by
    by_cases hit : ∃ L ∈ s.pairs \ s.links, i ∈ s.group L
    · obtain ⟨L,hl,hi⟩ := hit
      obtain ⟨j,hj,no⟩ := cover L hl i hi
      unfold CellMerge.Separated at no
      push Not at no
      obtain ⟨P,hp,eq⟩ := no
      refine ⟨P,fun K hk ik ↦ ?_⟩
      rw [← partLinks_aux_unique hl.1 hk.1 hi ik]
      exact ⟨hp,j,hj,eq⟩
    · exact ⟨∅,fun L hl hi ↦ (hit ⟨L,hl,hi⟩).elim⟩
  choose erase good using can
  refine ⟨U,erase,fun L hl ↦ ⟨sub L hl,?_,pair L hl,fun i hi ↦ good i L hl hi⟩⟩
  exact partLinks_aux_small (fun triple ↦ hl.2 ⟨hl.1,triple⟩) (sub L hl) (pair L hl)

section
variable {R C : Type} {s : CellMerge R C} {P Q : Set C} {L : Set (Set C)}

private theorem linkedFlips_aux_local (hs : s.Finished) :
    Laminar.localFit s.M.row s.rowsᶜ s.parts := by
  intro B sub card
  obtain ⟨N,u,flip,good⟩ := hs.2 B sub card
  refine ⟨N.row,?_,good⟩
  intro i hi A ha x hx y hy
  change s.M i x - N i x = s.M i y - N i y
  rw [flip i hi A ha x hx,flip i hi A ha y hy]
  abel

private theorem linkedFlips_aux_group (s : CellMerge R C) (P Q : Set C) :
    s.group {P,Q} = Laminar.group s.M.row s.rowsᶜ P Q := by
  ext i
  simp [CellMerge.group,Laminar.group,Active,Laminar.active,Laminar.constant]

end

/-- Lemma 9.3, Step 2(d). On two linked parts a single assignment works
simultaneously for all remaining rows. -/
theorem linkedFlips {R C : Type} [Fintype R] [Fintype C] (s : CellMerge R C)
    (hs : s.Finished) (L : Set (Set C)) (hL : L ∈ s.links) :
    AdmitsFlips s.M s.rowsᶜ L (⋃₀ L) := by
  have sub : L ⊆ s.parts := fun _ h ↦ (partLinks_aux_inc hL.1 h).1
  obtain ⟨⟨P,hp,Q,hq,sp,sq,rfl⟩,u,mem,sep⟩ := hL
  have link : Laminar.linked s.M.row s.rowsᶜ P Q := by
    rw [linkedFlips_aux_group] at mem
    exact ⟨u,mem,fun _ _ ne ↦ ⟨sep ne P (.inl rfl),sep ne Q (.inr rfl)⟩⟩
  obtain ⟨g,flip,good⟩ := Laminar.jointFlips s.M.row s.rowsᶜ P Q (s.disjoint.mono sp sq)
    link ((linkedFlips_aux_local hs).restrict Set.Subset.rfl sub)
  have : Nonempty C := (s.nonempty false).to_subtype.map Subtype.val
  choose! x hx using fun A ha ↦ (partActivity_aux_info (s := s) (P := A) ha).1
  refine ⟨Matrix.of g,fun i A ↦ g i (x A) - s.M i (x A),?_,good⟩
  intro i hi A ha y hy
  have eq : s.M i y - g i y = s.M i (x A) - g i (x A) :=
    flip i hi A ha y hy _ (hx A (sub ha))
  change g i y = s.M i y + (g i (x A) - s.M i (x A))
  rw [← neg_sub,← eq]
  abel

section
variable {R C : Type} {s : CellMerge R C} {P : Set C} {L K : Set (Set C)}

private theorem groupZones_aux_ne (hl : L ∈ s.incident P) : L ≠ {P} := by
  obtain ⟨_,Q,_,ne,eq⟩ := partLinks_aux_inc hl.1.1 hl.2
  intro h
  have : Q ∈ L := eq.symm ▸ (show Q ∈ ({P,Q} : Set (Set C)) from .inr rfl)
  rw [h] at this
  exact ne (Set.mem_singleton_iff.mp this).symm

private theorem groupZones_aux_cases (hl : L ∈ s.arrays) (hp : P ∈ L) :
    P ∈ s.parts ∧ (L = {P} ∨ L ∈ s.incident P) := by
  rcases hl with link | ⟨Q,hq,rfl⟩
  · exact ⟨(partLinks_aux_inc link.1 hp).1,.inr ⟨link,hp⟩⟩
  · change P = Q at hp
    subst Q
    exact ⟨hq,.inl rfl⟩

private theorem groupZones_aux_lists [Fintype C] (s : CellMerge R C) :
    ∃ T, s.MaximalLists T := by
  let rel (D : Set (Set (Set C))) (x y : C) :=
    ∀ L ∈ D, s.pattern (s.group L) x ≠ s.pattern (s.group L) y
  have pick (P : Set C) (D : Set (Set (Set C))) (h : D.Nonempty) :
      ∃ T ⊆ P, T.Pairwise (rel D) ∧ ∀ x ∈ P, ∃ y ∈ T, ¬ rel D x y := by
    apply partLinks_aux_list _ _ (fun _ _ h L hl ↦ (h L hl).symm)
    obtain ⟨L,hl⟩ := h
    exact fun _ bad ↦ bad L hl rfl
  choose! T sub pair cover using pick
  refine ⟨fun P L K ↦ T P {L,K},fun P _ L _ K _ _ ↦ ?_⟩
  have live : ({L,K} : Set (Set (Set C))).Nonempty := ⟨L,.inl rfl⟩
  have eq : s.DistinctPatterns L K = rel {L,K} := by
    funext x y
    simp [CellMerge.DistinctPatterns,rel]
  rw [eq]
  exact ⟨congrArg (T P) (Set.pair_comm ..),sub P _ live,pair P _ live,cover P _ live⟩

private theorem groupZones_aux_unique {T : CellMerge.Lists C} (ht : s.MaximalLists T)
    (hp : P ∈ s.parts) {x : C} (hx : x ∈ P) :
    ∃! L, L ∈ s.arrays ∧ P ∈ L ∧ x ∈ s.zone T P L := by
  have free : ({P} : Set (Set C)) ∈ s.arrays := .inr ⟨P,hp,rfl⟩
  by_cases all : ∀ L ∈ s.incident P, s.pattern (s.group L) x ∈ s.special T P L
  · refine ⟨{P},⟨free,rfl,by rw [CellMerge.zone,ite_eq_left rfl]; exact ⟨hx,all⟩⟩,?_⟩
    rintro L ⟨hl,pl,z⟩
    rcases (groupZones_aux_cases hl pl).2 with eq | h
    · exact eq
    rw [CellMerge.zone,ite_eq_right (groupZones_aux_ne h)] at z
    exact (z.2 (all L h)).elim
  push Not at all
  obtain ⟨L,hl,miss⟩ := all
  refine ⟨L,⟨.inl hl.1,hl.2,?_⟩,?_⟩
  · rw [CellMerge.zone,ite_eq_right (groupZones_aux_ne hl)]
    exact ⟨hx,miss⟩
  rintro K ⟨hk,pk,z⟩
  rcases (groupZones_aux_cases hk pk).2 with rfl | h
  · rw [CellMerge.zone,ite_eq_left rfl] at z
    exact (miss (z.2 _ hl)).elim
  rw [CellMerge.zone,ite_eq_right (groupZones_aux_ne h)] at z
  by_contra ne
  obtain ⟨sym,_,_,cover⟩ := ht P hp L hl K h (Ne.symm ne)
  obtain ⟨y,hy,fail⟩ := cover x hx
  exact fail ⟨fun eq ↦ miss (Set.mem_iUnion₂.mpr ⟨K,⟨h,ne⟩,y,hy,eq.symm⟩),
    fun eq ↦ z.2 (Set.mem_iUnion₂.mpr ⟨L,⟨hl,Ne.symm ne⟩,y,sym ▸ hy,eq.symm⟩)⟩
end

/-- Lemma 9.3, Step 2(e). No triple distinguishes both groups. Each maximal list
has at most two columns, giving boundedly many special patterns. Every column
belongs to exactly one zone, including the free zone. -/
theorem groupZones {R C : Type} [Fintype R] [Fintype C] (s : CellMerge R C)
    (hs : s.Finished) :
    (∀ P ∈ s.parts, ∀ L ∈ s.incident P, ∀ K ∈ s.incident P, L ≠ K →
      ¬ ∃ x : Fin 3 → C, (∀ i, x i ∈ P) ∧
        Pairwise fun i j ↦ s.DistinctPatterns L K (x i) (x j)) ∧
    (∃ T, s.MaximalLists T) ∧
    ∀ T, s.MaximalLists T → ∀ P ∈ s.parts,
      (∀ L ∈ s.incident P, (s.special T P L).ncard ≤ 2 * ((s.incident P).ncard - 1) ∧
        ∀ K ∈ s.incident P, L ≠ K → (T P L K).ncard ≤ 2) ∧
      ∀ x ∈ P, ∃! L, L ∈ s.arrays ∧ P ∈ L ∧ x ∈ s.zone T P L := by
  have no (P) (hp : P ∈ s.parts) (L) (hl : L ∈ s.incident P) (K) (hk : K ∈ s.incident P)
      (ne : L ≠ K) : ¬ ∃ x : Fin 3 → C, (∀ i, x i ∈ P) ∧
        Pairwise fun i j ↦ s.DistinctPatterns L K (x i) (x j) := by
    obtain ⟨_,B,hb,pb,rfl⟩ := partLinks_aux_inc hl.1.1 hl.2
    obtain ⟨_,D,hd,pd,rfl⟩ := partLinks_aux_inc hk.1.1 hk.2
    have bd : B ≠ D := by rintro rfl; contradiction
    have dist {F : Set R} {x y : C} (diff : s.pattern F x ≠ s.pattern F y) :
        Laminar.distinguish s.M.row F x y := by
      by_contra h
      apply diff
      exact funext fun i ↦ by_contra fun d ↦ h ⟨i.val,i.property,d⟩
    rintro ⟨u,mem,pair⟩
    exact Laminar.incident s.M.row s.rowsᶜ s.parts (partActivity_aux_twice s _)
      (linkedFlips_aux_local hs) P hp B hb D hd pb pd bd u mem
      (fun i j n ↦ by rw [← linkedFlips_aux_group]; exact dist (pair n).1)
      (fun i j n ↦ by rw [← linkedFlips_aux_group]; exact dist (pair n).2)
  refine ⟨no,groupZones_aux_lists s,fun T ht P hp ↦ ⟨?_,fun _ hx ↦ groupZones_aux_unique ht hp hx⟩⟩
  intro L hl
  have small (K) (hk : K ∈ s.incident P) (ne : L ≠ K) : (T P L K).ncard ≤ 2 := by
    obtain ⟨_,sub,pair,_⟩ := ht P hp L hl K hk ne
    exact partLinks_aux_small (no P hp L hl K hk ne) sub pair
  refine ⟨?_,small⟩
  unfold CellMerge.special
  refine le_trans (Interpolation.unionBound _ _ 2 (fun K hk ↦
    le_trans Set.ncard_image_le (small K hk.1 (Ne.symm hk.2)))) ?_
  rw [Set.ncard_sdiff_singleton_of_mem hl, mul_comm]

private theorem privateRowZone_aux_one {R C : Type} [Fintype R] [Fintype C]
    {s : CellMerge R C} (hs : s.Finished) {erase : R → Set C} {T : CellMerge.Lists C}
    (ht : s.MaximalLists T) {f : R} {P : Set C} (hf : s.PrivateAt erase f P)
    {L K : Set (Set C)} (hl : L ∈ s.incident P) (hk : K ∈ s.arrays) (pk : P ∈ K)
    (al : Active s.M f (s.zone T P L)) (ak : Active s.M f (s.zone T P K)) : L = K := by
  obtain ⟨hp,Q,hq,ne,rfl⟩ := partLinks_aux_inc hl.1.1 hl.2
  have idle : ¬Laminar.active s.M.row f Q :=
    fun act ↦ (hf.2.2.2 Q hq ne.symm act).1 hl.1
  obtain ⟨N,u,flip,ok⟩ := linkedFlips s hs _ hl.1
  have fg : Laminar.flips s.M.row N.row s.rowsᶜ {P,Q} := by
    intro i hi A ha x hx y hy
    change s.M i x - N i x = s.M i y - N i y
    rw [flip i hi A ha x hx,flip i hi A ha y hy]
    abel
  obtain ⟨b,hb⟩ := (partActivity_aux_info hq).1
  have opp (J) (act : Active s.M f (s.zone T P J)) :
      ∃ x ∈ s.zone T P J, x ∈ P ∧ N f x ≠ N f b := by
    have sub : s.zone T P J ⊆ P := by unfold CellMerge.zone; split <;> exact fun _ h ↦ h.1
    obtain ⟨x,hx,y,hy,xy⟩ := Laminar.active.pair (f := s.M.row) act
    by_cases eq : N f x = N f b
    · exact ⟨y,hy,sub hy,fun h ↦ xy ((fg.agree hf.1 (.inl rfl) (sub hx) (sub hy)).mpr
        (eq.trans h.symm))⟩
    exact ⟨x,hx,sub hx,eq⟩
  obtain ⟨x,xl,xp,dx⟩ := opp _ al
  obtain ⟨y,yk,yp,dy⟩ := opp _ ak
  have same := Laminar.samePattern fg ok hf.1 idle hb xp yp dx
    ((by decide : ∀ a b c : ZMod 2, a ≠ c → b ≠ c → b = a) _ _ _ dx dy)
  have eq : s.pattern (s.group {P,Q}) x = s.pattern (s.group {P,Q}) y := by
    rw [linkedFlips_aux_group]
    exact funext fun i ↦ by_contra fun h ↦ same ⟨i.val,i.property,h⟩
  have yl : y ∈ s.zone T P {P,Q} := by
    rw [CellMerge.zone,ite_eq_right (groupZones_aux_ne hl)] at xl ⊢
    exact ⟨yp,eq ▸ xl.2⟩
  exact (groupZones_aux_unique ht hp yp).unique ⟨.inl hl.1,hl.2,yl⟩ ⟨hk,pk,yk⟩

/-- Lemma 9.3, Step 2(f). A private row varies in at most one zone of its part. -/
theorem privateRowZone {R C : Type} [Fintype R] [Fintype C] (s : CellMerge R C)
    (hs : s.Finished) (U : Set (Set C) → Set R) (erase : R → Set C) (he : s.Erasures U erase)
    (T : CellMerge.Lists C) (hT : s.MaximalLists T) (f : R) (P : Set C)
    (hf : s.PrivateAt erase f P) :
    {L ∈ s.arrays | P ∈ L ∧ Active s.M f (s.zone T P L)}.Subsingleton := by
  rintro L ⟨hl,pl,al⟩ K ⟨hk,pk,ak⟩
  rcases (groupZones_aux_cases hl pl).2 with eq | inc
  · rcases (groupZones_aux_cases hk pk).2 with eq' | inc
    · exact eq.trans eq'.symm
    · exact (privateRowZone_aux_one hs hT hf inc hl pl ak al).symm
  · exact privateRowZone_aux_one hs hT hf inc hk pk al ak

section
variable {R C : Type} {s : CellMerge R C} {U : Set (Set C) → Set R} {erase : R → Set C}
    {T : CellMerge.Lists C} {L K : Set (Set C)} {P Q : Set C} {x y : C} {i : R}

private theorem mergedMatrix_aux_zone (hx : x ∈ s.zone T P L) : x ∈ P := by
  unfold CellMerge.zone at hx
  split at hx <;> exact hx.1

private theorem mergedMatrix_aux_X (hl : L ∈ s.arrays) (hx : x ∈ s.arrayCols T L) :
    x ∈ s.X := by
  obtain ⟨P,hp,hx⟩ := Set.mem_iUnion₂.mp hx
  exact (partActivity_aux_info (groupZones_aux_cases hl hp).1).2.2.1 (mergedMatrix_aux_zone hx)

private theorem mergedMatrix_aux_columns (ht : s.MaximalLists T)
    (hl : L ∈ s.arrays) (hk : K ∈ s.arrays)
    (xl : x ∈ s.arrayCols T L) (xk : x ∈ s.arrayCols T K) : L = K := by
  obtain ⟨P,pl,xp⟩ := Set.mem_iUnion₂.mp xl
  obtain ⟨Q,qk,xq⟩ := Set.mem_iUnion₂.mp xk
  have hp := (groupZones_aux_cases hl pl).1
  have hq := (groupZones_aux_cases hk qk).1
  have eq : P = Q := by_contra fun ne ↦ Set.disjoint_left.mp
    (partActivity_aux_parts s hp hq ne) (mergedMatrix_aux_zone xp) (mergedMatrix_aux_zone xq)
  subst Q
  exact (groupZones_aux_unique ht hp (mergedMatrix_aux_zone xp)).unique ⟨hl,pl,xp⟩ ⟨hk,qk,xq⟩

private theorem mergedMatrix_aux_pair (hp : P ∈ s.parts) (hq : Q ∈ s.parts)
    (ne : Q ≠ P) (ap : Active s.M i P) (aq : Active s.M i Q) : {P,Q} ∈ s.pairs := by
  obtain ⟨b,hb⟩ := (partActivity_aux_info hp).2.1
  obtain ⟨c,hc⟩ := (partActivity_aux_info hq).2.1
  have : b ≠ c := by
    rintro rfl
    exact ne (partActivity_aux_one s i _ ⟨hq,hc,aq⟩ ⟨hp,hb,ap⟩)
  cases b <;> cases c
  · contradiction
  · exact ⟨P,hp,Q,hq,hb,hc,rfl⟩
  · exact ⟨Q,hq,P,hp,hc,hb,Set.pair_comm ..⟩
  · contradiction

private theorem mergedMatrix_aux_notPrivate (hl : L ∈ s.links) (hi : i ∈ s.group L)
    (hf : s.PrivateAt erase i P) : False := by
  obtain ⟨⟨A,ha,B,hb,sa,sb,rfl⟩,link⟩ := hl
  have ab : A ≠ B := by
    obtain ⟨x,hx⟩ := (partActivity_aux_info ha).1
    rintro rfl
    exact Set.disjoint_left.mp s.disjoint (sa hx) (sb hx)
  have aa := hi.2 A (.inl rfl)
  have bb := hi.2 B (.inr rfl)
  have two := partActivity_aux_twice s s.rowsᶜ i hi.1 P hf.2.1 A ha B hb hf.2.2.1 aa bb
  rcases two with rfl | rfl | bad
  · exact (hf.2.2.2 B hb ab.symm bb).1 ⟨⟨_,ha,_,hb,sa,sb,rfl⟩,link⟩
  · apply (hf.2.2.2 A ha ab aa).1
    rw [Set.pair_comm]
    exact ⟨⟨_,ha,_,hb,sa,sb,rfl⟩,link⟩
  · exact ab bad

private theorem mergedMatrix_aux_retained (ht : s.MaximalLists T) (hl : L ∈ s.arrays)
    (xl : x ∈ s.arrayCols T L) :
    s.InArray erase T i x ↔ i ∈ s.arrayRows erase T L := by
  constructor
  · rintro ⟨K,hk,ik,xk⟩
    rwa [mergedMatrix_aux_columns ht hl hk xl xk]
  · exact fun h ↦ ⟨L,hl,h,xl⟩

variable [Fintype R] [Fintype C]

private theorem mergedMatrix_aux_rows (hs : s.Finished) (he : s.Erasures U erase)
    (ht : s.MaximalLists T) (hl : L ∈ s.arrays) (hk : K ∈ s.arrays)
    (il : i ∈ s.arrayRows erase T L) (ik : i ∈ s.arrayRows erase T K) : L = K := by
  rcases il with ⟨ll,gl⟩ | ⟨A,al,fa,va⟩ <;>
    rcases ik with ⟨lk,gk⟩ | ⟨B,bk,fb,vb⟩
  · exact partLinks_aux_unique ll.1 lk.1 gl gk
  · exact (mergedMatrix_aux_notPrivate ll gl fb).elim
  · exact (mergedMatrix_aux_notPrivate lk gk fa).elim
  have eq : A = B := by
    by_contra ne
    exact ne ((fb.2.2.2 A fa.2.1 ne fa.2.2.1).2.symm.trans
      (fa.2.2.2 B fb.2.1 (Ne.symm ne) fb.2.2.1).2)
  subst B
  exact privateRowZone s hs U erase he T ht i A fa ⟨hl,al,va⟩ ⟨hk,bk,vb⟩

-- The only variations lost within a zone come from an erased split or
-- from a group whose pattern there is special.
omit [Fintype R] [Fintype C] in
private theorem mergedMatrix_aux_read (he : s.Erasures U erase) (ht : s.MaximalLists T)
    (hl : L ∈ s.arrays) (pl : P ∈ L) (xl : x ∈ s.zone T P L) (yl : y ∈ s.zone T P L)
    (outside : i ∉ s.arrayRows erase T L)
    (tests : ∀ K ∈ s.pairs \ s.links, ∀ j ∈ U K, s.M j x = s.M j y)
    (special : ∀ K ∈ s.incident P, s.pattern (s.group K) x ∈ s.special T P K →
      s.pattern (s.group K) x = s.pattern (s.group K) y) : s.M i x = s.M i y := by
  have hp := (groupZones_aux_cases hl pl).1
  have xp := mergedMatrix_aux_zone xl
  have yp := mergedMatrix_aux_zone yl
  by_contra ne
  have rest : i ∈ s.rowsᶜ :=
    fun hi ↦ ne ((partActivity_aux_info hp).2.2.2.2 i hi x xp y yp)
  have act : Active s.M i P := fun h ↦ ne (h x xp y yp)
  apply outside
  right
  refine ⟨P,pl,⟨rest,hp,act,?_⟩,fun h ↦ ne (h x xl y yl)⟩
  intro Q hq diff aq
  have pair := mergedMatrix_aux_pair hp hq diff act aq
  have member : i ∈ s.group {P,Q} := by rw [linkedFlips_aux_group]; exact ⟨rest,act,aq⟩
  have unlinked : ({P,Q} : Set (Set C)) ∉ s.links := by
    intro link
    have inc : {P,Q} ∈ s.incident P := ⟨link,.inl rfl⟩
    apply ne
    apply congrFun (special _ inc _) ⟨i,member⟩
    by_contra miss
    have xk : x ∈ s.zone T P {P,Q} := by
      rw [CellMerge.zone,ite_eq_right (groupZones_aux_ne inc)]
      exact ⟨xp,miss⟩
    have eq := (groupZones_aux_unique ht hp xp).unique ⟨hl,pl,xl⟩ ⟨.inl link,inc.2,xk⟩
    exact outside (.inl (eq.symm ▸ And.intro link member))
  refine ⟨unlinked,?_⟩
  obtain ⟨where',j,hj,same⟩ := (he _ ⟨pair,unlinked⟩).2.2.2 i member
  rcases where' with eq | eq
  · rw [eq] at same
    have h := same x xp y yp
    rw [tests _ ⟨pair,unlinked⟩ j hj] at h
    exact (ne (sub_left_inj.mp h)).elim
  · exact eq
end

section
variable {R C : Type} [Fintype R] [Fintype C] {s : CellMerge R C}
    {U : Set (Set C) → Set R} {erase : R → Set C} {T : CellMerge.Lists C}

private theorem mergedMatrix_aux_rank (s : CellMerge R C) (T : CellMerge.Lists C)
    (A : Matrix R C (ZMod 2)) (Z : Set C) (b : ℕ)
    (cover : ∀ x, A.col x ≠ 0 → x ∈ Z ∨
      ∃ P ∈ s.parts, ∃ L ∈ s.arrays, P ∈ L ∧ x ∈ s.zone T P L)
    (zones : ∀ P ∈ s.parts, ∀ L ∈ s.arrays, P ∈ L → (A.col '' s.zone T P L).ncard ≤ b) :
    A.rank ≤ Z.ncard + s.parts.ncard * (s.arrays.ncard * b) + 1 := by
  let F (P : Set C) (L : Set (Set C)) := if P ∈ L then A.col '' s.zone T P L else ∅
  let D (P : Set C) := ⋃ L ∈ s.arrays, F P L
  have small (P) (hp : P ∈ s.parts) : (D P).ncard ≤ s.arrays.ncard * b := by
    apply Interpolation.unionBound
    intro L hl
    unfold F
    split
    · exact zones P hp L hl ‹_›
    · simp
  have sub : Set.range A.col ⊆ insert 0 (A.col '' Z ∪ ⋃ P ∈ s.parts, D P) := by
    rintro _ ⟨x,rfl⟩
    by_cases hx : A.col x = 0
    · exact .inl hx
    right
    rcases cover x hx with hz | ⟨P,hp,L,hl,pl,xl⟩
    · exact .inl ⟨x,hz,rfl⟩
    right
    refine Set.mem_iUnion₂.mpr ⟨P,hp,Set.mem_iUnion₂.mpr ⟨L,hl,?_⟩⟩
    simp only [F,ite_eq_left pl]
    exact ⟨x,xl,rfl⟩
  rw [Matrix.rank_eq_finrank_span_cols]
  refine (finrank_span_le_ncard _ (Set.toFinite _)).trans ((Set.ncard_le_ncard sub).trans
    ((Set.ncard_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)))
  exact (Set.ncard_union_le _ _).trans (Nat.add_le_add Set.ncard_image_le
    (Interpolation.unionBound _ _ _ small))

private def mergedMatrix_aux_patterns (p : ℕ) := 2 ^ (2 ^ p * 2) * (2 * 2 ^ p + 1) ^ (2 ^ p)

-- Within a zone it suffices to record the tests on unlinked pairs and
-- the index of each special pattern, using none for all nonspecial ones.
private theorem mergedMatrix_aux_patterns_bound (hs : s.Finished) (he : s.Erasures U erase)
    (ht : s.MaximalLists T) (P) (hp : P ∈ s.parts) (L) (hl : L ∈ s.arrays) (pl : P ∈ L) :
    ((s.trimmed erase T - s.M).col '' s.zone T P L).ncard ≤
      mergedMatrix_aux_patterns s.parts.ncard := by
  let A := s.trimmed erase T - s.M
  let W := ⋃ K ∈ s.pairs \ s.links, U K
  let D := s.incident P
  let m := 2 ^ s.parts.ncard
  have pairs : s.pairs.ncard ≤ m := by
    have sub : s.pairs ⊆ 𝒫 s.parts := fun _ hk _ h ↦ (partLinks_aux_inc hk h).1
    exact (Set.ncard_le_ncard sub).trans_eq (Set.ncard_powerset _)
  have few : D.ncard ≤ m :=
    (Set.ncard_le_ncard (show D ⊆ s.pairs from fun _ h ↦ h.1.1)).trans pairs
  have tests : W.ncard ≤ m * 2 := (Interpolation.unionBound _ U 2
    (fun K hk ↦ (he K hk).2.1)).trans (Nat.mul_le_mul_right 2
      ((Set.ncard_le_ncard Set.sdiff_subset).trans pairs))
  have card {α : Type} [Fintype α] (S : Set α) : Fintype.card ↥S = S.ncard := by
    rw [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
  have small (K : ↥D) : Fintype.card ↥(s.special T P K.val) ≤ 2 * m := by
    rw [card]
    exact (((groupZones s hs).2.2 T ht P hp).1 K.val K.property).1.trans
      (Nat.mul_le_mul_left _ ((Nat.sub_le _ _).trans few))
  let index (K : ↥D) (u : ↥(s.special T P K.val)) : Fin (2 * m) :=
    Fin.castLE (small K) (Fintype.equivFin _ u)
  let tag (x : C) (K : ↥D) : Option (Fin (2 * m)) :=
    if h : s.pattern (s.group K.val) x ∈ s.special T P K.val then some (index K ⟨_,h⟩) else none
  let code (x : C) := (s.pattern W x, tag x)
  have agree (x) (hx : x ∈ s.zone T P L) (y) (hy : y ∈ s.zone T P L)
      (eq : code x = code y) : A.col x = A.col y := by
    have test (K) (hk : K ∈ s.pairs \ s.links) (j) (hj : j ∈ U K) : s.M j x = s.M j y :=
      congrFun (congrArg Prod.fst eq) ⟨j,Set.mem_iUnion₂.mpr ⟨K,hk,hj⟩⟩
    have special (K) (hk : K ∈ s.incident P) (h : s.pattern (s.group K) x ∈ s.special T P K) :
        s.pattern (s.group K) x = s.pattern (s.group K) y := by
      have e : tag x ⟨K,hk⟩ = tag y ⟨K,hk⟩ := congrFun (congrArg Prod.snd eq) ⟨K,hk⟩
      simp only [tag,dite_eq_left h] at e
      split at e
      · have u := congrArg Fin.val (Option.some.inj e)
        exact congrArg Subtype.val ((Fintype.equivFin _).injective (Fin.ext u))
      · contradiction
    have xl : x ∈ s.arrayCols T L := Set.mem_iUnion₂.mpr ⟨P,pl,hx⟩
    have yl : y ∈ s.arrayCols T L := Set.mem_iUnion₂.mpr ⟨P,pl,hy⟩
    funext i
    change s.trimmed erase T i x - s.M i x = s.trimmed erase T i y - s.M i y
    by_cases hi : i ∈ s.arrayRows erase T L
    · simp [CellMerge.trimmed,mergedMatrix_aux_retained ht hl xl,
        mergedMatrix_aux_retained ht hl yl,hi]
    · simp [CellMerge.trimmed,mergedMatrix_aux_X hl xl,mergedMatrix_aux_X hl yl,
        mergedMatrix_aux_retained ht hl xl,mergedMatrix_aux_retained ht hl yl,hi,
        mergedMatrix_aux_read he ht hl pl hx hy hi test special]
  obtain ⟨B,sub,bij⟩ := Set.exists_subset_bijOn (s.zone T P L) A.col
  change (A.col '' _).ncard ≤ _
  rw [← bij.ncard_eq]
  refine (Set.ncard_le_ncard_of_injOn code (fun _ _ ↦ Set.mem_univ _)
    (show Set.InjOn code B from fun _ hx _ hy eq ↦ bij.injOn hx hy (agree _ (sub hx) _ (sub hy) eq))).trans ?_
  rw [Set.ncard_univ,Nat.card_eq_fintype_card,Fintype.card_prod,Fintype.card_fun,ZMod.card,
    Fintype.card_fun,Fintype.card_option,Fintype.card_fin,card,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) tests)
    (Nat.pow_le_pow_right (by omega) few)
end

section
variable {R C : Type} [Fintype R] [Fintype C] {s : CellMerge R C}
    {U : Set (Set C) → Set R} {erase : R → Set C} {T : CellMerge.Lists C}
    {M : Matrix R C (ZMod 2)}

private theorem mergedMatrix_aux_normalize (hs : s.Finished) (ht : s.MaximalLists T)
    (erase : R → Set C) : ∃ M, s.Normalized erase T M := by
  have fit (L) (hl : L ∈ s.arrays) :
      AdmitsFlips s.M (s.arrayRows erase T L) L (s.arrayCols T L) := by
    have sub : s.arrayCols T L ⊆ ⋃₀ L := by
      intro x hx
      obtain ⟨P,pl,xp⟩ := Set.mem_iUnion₂.mp hx
      exact ⟨P,pl,mergedMatrix_aux_zone xp⟩
    rcases hl with link | ⟨P,hp,rfl⟩
    · obtain ⟨N,u,flip,good⟩ := linkedFlips s hs L link
      have rest : s.arrayRows erase T L ⊆ s.rowsᶜ := by
        rintro i (⟨_,hi⟩ | ⟨Q,_,hi,_⟩) <;> exact hi.1
      exact ⟨N,u,fun i hi ↦ flip i (rest hi),
        Laminar.compatible.restrict (f := N.row) good rest sub⟩
    · obtain ⟨b,hb⟩ := (partActivity_aux_info hp).2.1
      rw [Set.sUnion_singleton] at sub
      refine ⟨s.M,fun _ _ ↦ 0,fun _ _ _ _ _ _ ↦ (add_zero _).symm,?_⟩
      exact Laminar.compatible.restrict (f := s.M.row) (s.compatible b)
        (Set.subset_univ _) (sub.trans hb)
  have : Nonempty C := (s.nonempty false).to_subtype.map Subtype.val
  choose! N u flip good using fit
  choose! root mem using fun L (h : (s.arrayCols T L).Nonempty) ↦ h
  let M := Matrix.of fun i x ↦ if h : s.InArray erase T i x then
    N h.choose i x + N h.choose i (root h.choose) else s.trimmed erase T i x
  refine ⟨M,fun i x h ↦ by simp [M,h],fun L hl ↦
    ⟨N L,u L,flip L hl,good L hl,fun ne ↦ ⟨root L,mem L ne,?_⟩⟩⟩
  intro i hi x hx
  have arr : s.InArray erase T i x := ⟨L,hl,hi,hx⟩
  have eq : arr.choose = L :=
    mergedMatrix_aux_columns ht arr.choose_spec.1 hl arr.choose_spec.2.2 hx
  simp [M,arr,eq]

omit [Fintype C] in
private theorem mergedMatrix_aux_second (ht : s.MaximalLists T) (norm : s.Normalized erase T M)
    (P) (_hp : P ∈ s.parts) (L) (hl : L ∈ s.arrays) (pl : P ∈ L) :
    ((M - s.trimmed erase T).col '' s.zone T P L).ncard ≤ 1 := by
  apply Set.ncard_le_one_iff_subsingleton.mpr
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
  have xl : x ∈ s.arrayCols T L := Set.mem_iUnion₂.mpr ⟨P,pl,hx⟩
  have yl : y ∈ s.arrayCols T L := Set.mem_iUnion₂.mpr ⟨P,pl,hy⟩
  obtain ⟨N,u,flip,_,root⟩ := norm.2 L hl
  obtain ⟨z,_,eq⟩ := root ⟨x,xl⟩
  funext i
  change M i x - s.trimmed erase T i x = M i y - s.trimmed erase T i y
  by_cases hi : i ∈ s.arrayRows erase T L
  · rw [eq i hi x xl,eq i hi y yl,flip i hi P pl x (mergedMatrix_aux_zone hx),
      flip i hi P pl y (mergedMatrix_aux_zone hy)]
    simp only [CellMerge.trimmed,Matrix.of_apply,mergedMatrix_aux_retained ht hl xl,
      mergedMatrix_aux_retained ht hl yl,hi,or_true,ite_true]
    abel
  · rw [norm.1 i x (mt (mergedMatrix_aux_retained ht hl xl).mp hi),
      norm.1 i y (mt (mergedMatrix_aux_retained ht hl yl).mp hi),sub_self,sub_self]
end

private theorem mergedMatrix_aux_laminar {R C : Type} [Fintype R] [Fintype C]
    {s : CellMerge R C} {U : Set (Set C) → Set R} {erase : R → Set C}
    {T : CellMerge.Lists C} {M : Matrix R C (ZMod 2)} (hs : s.Finished)
    (he : s.Erasures U erase) (ht : s.MaximalLists T) (norm : s.Normalized erase T M) :
    LaminarRowSupports (M.submatrix id (Subtype.val : s.X → C)) ∧ Compatible M Set.univ s.X := by
  have nz (i) (x : ↥s.X) (h : M i x.val ≠ 0) : s.InArray erase T i x.val := by
    by_contra miss
    apply h
    rw [norm.1 i x.val miss]
    simp [CellMerge.trimmed,x.property,miss]
  have lam : LaminarRowSupports (M.submatrix id (Subtype.val : s.X → C)) := by
    intro i j
    by_contra! bad
    obtain ⟨x,ix,jx⟩ := Set.not_disjoint_iff_nonempty_inter.mp bad.1
    obtain ⟨y,iy,jy⟩ := Set.not_subset.mp bad.2.1
    obtain ⟨z,jz,iz⟩ := Set.not_subset.mp bad.2.2
    obtain ⟨L,hl,il,xl⟩ := nz i x ix
    have jl := (mergedMatrix_aux_retained ht hl xl).mp (nz j x jx)
    have yl : y.val ∈ s.arrayCols T L := by
      obtain ⟨K,hk,ik,yk⟩ := nz i y iy
      rwa [mergedMatrix_aux_rows hs he ht hl hk il ik]
    have zl : z.val ∈ s.arrayCols T L := by
      obtain ⟨K,hk,jk,zk⟩ := nz j z jz
      rwa [mergedMatrix_aux_rows hs he ht hl hk jl jk]
    obtain ⟨N,_,_,good,root⟩ := norm.2 L hl
    obtain ⟨w,hw,eq⟩ := root ⟨x.val,xl⟩
    have comp : Compatible M (s.arrayRows erase T L) (s.arrayCols T L) := by
      apply (Laminar.flips.compatible_iff (f := N.row) (g := M.row)
        (R := s.arrayRows erase T L) (A := s.arrayCols T L) ?_).mp good
      rintro k hk A (rfl : A = s.arrayCols T L) a ha b hb
      change N k a - M k a = N k b - M k b
      rw [eq k hk a ha,eq k hk b hb]
      abel
    have bit : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
    have zero (k) (hk : k ∈ s.arrayRows erase T L) : M k w = 0 :=
      (eq k hk w hw).trans ((by decide : ∀ a : ZMod 2, a + a = 0) _)
    apply comp i il j jl
    intro a b
    rcases eq_or_ne a 0 with rfl | ha <;> rcases eq_or_ne b 0 with rfl | hb
    · exact ⟨w,hw,zero _ il,zero _ jl⟩
    · exact ⟨z.val,zl,not_ne_iff.mp iz,(bit _ jz).trans (bit _ hb).symm⟩
    · exact ⟨y.val,yl,(bit _ iy).trans (bit _ ha).symm,not_ne_iff.mp jy⟩
    · exact ⟨x.val,xl,(bit _ ix).trans (bit _ ha).symm,(bit _ jx).trans (bit _ hb).symm⟩
  refine ⟨lam,fun i _ j _ full ↦ ?_⟩
  rcases lam i j with dis | sub | sub
  · obtain ⟨x,hx,hi,hj⟩ := full 1 1
    exact Set.disjoint_left.mp dis
      (show (⟨x,hx⟩ : ↥s.X) ∈ support (M.submatrix id (Subtype.val : s.X → C) i) from
        hi.trans_ne one_ne_zero) (hj.trans_ne one_ne_zero)
  · obtain ⟨x,hx,hi,hj⟩ := full 1 0
    exact sub (a := ⟨x,hx⟩) (hi.trans_ne one_ne_zero) hj
  · obtain ⟨x,hx,hi,hj⟩ := full 0 1
    exact sub (a := ⟨x,hx⟩) (hj.trans_ne one_ne_zero) hi

/-- Lemma 9.3, Step 2(g). The disjoint arrays give laminar supports on X and preserve M off X.
The counts of parts, removed rows and removed columns bound the rank of M' − M.
The rows of M'' − M' lie in the span of at most two zone indicators per array. -/
theorem mergedMatrix :
    ∃ b : ℕ → ℕ → ℕ → ℕ,
    ∀ {R C : Type} [Fintype R] [Fintype C] (s : CellMerge R C), s.Finished →
    ∀ U erase, s.Erasures U erase → ∀ T, s.MaximalLists T →
      let M' := s.trimmed erase T
      s.arrays.Pairwise (fun L K ↦ Disjoint (s.arrayRows erase T L) (s.arrayRows erase T K) ∧
        Disjoint (s.arrayCols T L) (s.arrayCols T K)) ∧
      (M' - s.M).rank ≤ b s.parts.ncard s.rows.ncard s.cols.ncard ∧
      ∃ M'', s.Normalized erase T M'' ∧ (M'' - M').rank ≤ 2 * s.arrays.ncard ∧
        (∀ f, ∀ x ∉ s.X, M'' f x = s.M f x) ∧
        LaminarRowSupports (M''.submatrix id (Subtype.val : s.X → C)) ∧
        Compatible M'' Set.univ s.X := by
  refine ⟨fun p _ c ↦ c + p * (2 ^ p * mergedMatrix_aux_patterns p) + 1, ?_⟩
  intro R C _ _ s hs U erase he T ht M'
  obtain ⟨M,norm⟩ := mergedMatrix_aux_normalize hs ht erase
  refine ⟨fun L hl K hk ne ↦ ⟨Set.disjoint_left.mpr fun _ il ik ↦
    ne (mergedMatrix_aux_rows hs he ht hl hk il ik),Set.disjoint_left.mpr fun _ xl xk ↦
    ne (mergedMatrix_aux_columns ht hl hk xl xk)⟩,?_,M,norm,?_,?_,
    mergedMatrix_aux_laminar hs he ht norm⟩
  · have sub : s.arrays ⊆ 𝒫 s.parts := fun _ hl _ pl ↦ (groupZones_aux_cases hl pl).1
    have bound := (Set.ncard_le_ncard sub).trans_eq (Set.ncard_powerset _)
    refine (mergedMatrix_aux_rank s T (M' - s.M) s.cols _ ?_
      (mergedMatrix_aux_patterns_bound hs he ht)).trans ?_
    · intro x ne
      by_cases hx : x ∈ s.cols
      · exact .inl hx
      have mem : x ∈ s.X := by
        by_contra out
        apply ne
        funext i
        change s.trimmed erase T i x - s.M i x = 0
        simp [CellMerge.trimmed,out]
      obtain ⟨b,hb⟩ : ∃ b, x ∈ s.cell b := mem.elim (fun h ↦ ⟨false,h⟩) (fun h ↦ ⟨true,h⟩)
      let P := {y ∈ s.cell b \ s.cols | ∀ i ∈ s.rows, s.M i y = s.M i x}
      have hp : P ∈ s.parts := ⟨b,x,⟨hb,hx⟩,rfl⟩
      have xp : x ∈ P := ⟨⟨hb,hx⟩,fun _ _ ↦ rfl⟩
      exact .inr ⟨P,hp,(groupZones_aux_unique ht hp xp).exists⟩
    · exact Nat.add_le_add_right (Nat.add_le_add_left
        (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ bound)) _) _
  · have cover : ∀ x, (M - M').col x ≠ 0 →
        ∃ P ∈ s.parts, ∃ L ∈ s.arrays, P ∈ L ∧ x ∈ s.zone T P L := by
      intro x ne
      by_contra no
      apply ne
      funext i
      change M i x - s.trimmed erase T i x = 0
      apply sub_eq_zero.mpr
      apply norm.1
      rintro ⟨L,hl,_,xl⟩
      obtain ⟨P,pl,xp⟩ := Set.mem_iUnion₂.mp xl
      exact no ⟨P,(groupZones_aux_cases hl pl).1,L,hl,pl,xp⟩
    have zones := mergedMatrix_aux_second ht norm
    -- Equivalently to expanding in the zone indicators, count the
    -- distinct change columns. Each zone contributes at most one.
    let F (L : Set (Set C)) := ⋃ P ∈ L, (M - M').col '' s.zone T P L
    have small (L) (hl : L ∈ s.arrays) : (F L).ncard ≤ 2 := by
      have size : L.ncard ≤ 2 := by
        rcases hl with ⟨⟨P,_,Q,_,_,_,rfl⟩,_⟩ | ⟨P,_,rfl⟩
        · simpa using Set.ncard_insert_le P {Q}
        · simp
      refine (Interpolation.unionBound L (fun P ↦ (M - M').col '' s.zone T P L) 1
        (fun P pl ↦ zones P (groupZones_aux_cases hl pl).1 L hl pl)).trans ?_
      rwa [mul_one]
    let D := ⋃ L ∈ s.arrays, F L
    have span : Submodule.span (ZMod 2) (Set.range (M - M').col) ≤
        Submodule.span (ZMod 2) D := by
      apply Submodule.span_le.mpr
      rintro _ ⟨x,rfl⟩
      by_cases zero : (M - M').col x = 0
      · rw [zero]
        exact Submodule.zero_mem _
      obtain ⟨P,_,L,hl,pl,hx⟩ := cover x zero
      exact Submodule.subset_span (Set.mem_iUnion₂.mpr
        ⟨L,hl,Set.mem_iUnion₂.mpr ⟨P,pl,x,hx,rfl⟩⟩)
    rw [Matrix.rank_eq_finrank_span_cols,mul_comm]
    exact (Submodule.finrank_mono span).trans ((finrank_span_le_ncard D (Set.toFinite _)).trans
      (Interpolation.unionBound _ _ 2 small))
  · intro i x hx
    have miss : ¬ s.InArray erase T i x := by
      rintro ⟨L,hl,_,xl⟩
      exact hx (mergedMatrix_aux_X hl xl)
    rw [norm.1 i x miss]
    simp [CellMerge.trimmed,hx]

private theorem spd_le_iff {R C : Type} [Fintype R] [Fintype C] (A : Matrix R C (ZMod 2))
    (k : ℕ) : spd A ≤ k ↔ PairRepair.editRows A.row Set.univ k := by
  rw [PairRepair.matrixEdit A.row Set.univ k]
  -- The row set of the edit is the subtype of all rows.
  let U := (Set.univ : Set R)
  let rows : U → R := Subtype.val
  let allRows : R → U := fun i ↦ ⟨i, Set.mem_univ _⟩
  let ranks := {r | ∃ B, (A - B).rank = r ∧ ∀ i, (support (B i)).ncard ≤ 2}
  change sInf ranks ≤ k ↔ PairRepair.matrixCost (A.submatrix rows id) k
  constructor
  · intro h
    have ne : ranks.Nonempty := by
      refine ⟨_, 0, rfl, fun i ↦ ?_⟩
      change (support (0 : C → ZMod 2)).ncard ≤ 2
      simp
    obtain ⟨B, eq, small⟩ := Nat.sInf_mem ne
    exact ⟨B.submatrix rows id, ((A - B).rank_submatrix_le rows id).trans (eq.le.trans h),
      fun i ↦ small i.val⟩
  · rintro ⟨B, h, small⟩
    have mem : (A - B.submatrix allRows id).rank ∈ ranks :=
      ⟨_, rfl, fun i ↦ small (allRows i)⟩
    exact (Nat.sInf_le mem).trans
      (((A.submatrix rows id - B).rank_submatrix_le allRows id).trans h)

/-- Lemma D.45 (Bounded witnesses). If sp(A) exceeds k, it already exceeds k on
a submatrix whose numbers of rows and columns are both bounded by q₀(k). -/
theorem boundedWitnesses (k : ℕ) :
    ∃ q₀ : ℕ, ∀ {R C : Type} [Fintype R] [Fintype C] (A : Matrix R C (ZMod 2)),
      k < spd A → ∃ (S : Set R) (T : Set C), S.ncard ≤ q₀ ∧ T.ncard ≤ q₀ ∧
        k < spd (A.submatrix (Subtype.val : S → R) (Subtype.val : T → C)) := by
  refine ⟨max (Interpolation.rowBound k) (Interpolation.columnBound (Interpolation.rowBound k)),
    ?_⟩
  intro R C _ _ A h
  obtain ⟨S, _, hs, T, ht, bad⟩ := Interpolation.smallWitness A.row Set.univ k
    (mt (spd_le_iff A k).mpr h.not_ge)
  refine ⟨S, T, hs.trans (le_max_left ..), ht.trans (le_max_right ..), ?_⟩
  rw [← not_le, spd_le_iff]
  intro fit
  obtain ⟨Y, hY, good⟩ := CyclicTest.pullCost (fun i : S ↦ A i.val) T
    (fun i : S ↦ fun j : T ↦ A i.val j.val) Subtype.val k Subtype.val_injective
    (fun j hj ↦ ⟨⟨j, hj⟩, rfl⟩) (fun _ _ _ ↦ rfl) fit
  exact bad ⟨Y, hY, fun i hi ↦ good ⟨i, hi⟩ (Set.mem_univ _)⟩

/-- Equation (D.3) (Change of basis). In the normalized chart RI the columns at I
are the identity. K lists the retained elements and D numbers the removed elements F'
and the added elements J' in their respective orders. The new submatrix M is block
triangular with identity first block, so it is nonsingular exactly when C is.
Only then do the new columns form a basis and the block inverse formula apply. -/
private theorem basisPivot_aux_normalized {K D E : Type} [Fintype K] [Fintype D] [Fintype E]
    [DecidableEq K] [DecidableEq D] (RI : Matrix (K ⊕ D) E (ZMod 2))
    (I : K ⊕ D ↪ E) (J' : D ↪ E) (hI : RI.submatrix id I = 1)
    (_hnew : Disjoint (Set.range I) (Set.range J')) :
    let I' := Sum.elim (I ∘ Sum.inl) J'
    let B := RI.submatrix Sum.inl J'
    let C := RI.submatrix Sum.inr J'
    let M := RI.submatrix id I'
    M = fromBlocks 1 B 0 C ∧
      (IsUnit M ↔ IsUnit C) ∧
      (IsUnit M → M⁻¹ = fromBlocks 1 (B * C⁻¹) 0 C⁻¹) := by
  intro I' B C
  have block : RI.submatrix id I' = fromBlocks 1 B 0 C := by
    ext (i|i) (j|j)
    · simpa [Matrix.one_apply, I'] using congrFun (congrFun hI (.inl i)) (.inl j)
    · rfl
    · simpa [one_apply, I'] using congrFun (congrFun hI (.inr i)) (.inl j)
    · rfl
  refine ⟨block, ?_⟩
  refine ⟨by simp [block], fun hI' ↦ ?_⟩
  change IsUnit (RI.submatrix id I') at hI'
  rw [block, isUnit_fromBlocks_zero₂₁] at hI'
  rw [block, inv_fromBlocks_zero₂₁_of_isUnit_iff _ _ _ (iff_of_true hI'.1 hI'.2),
    inv_one, Matrix.one_mul]
  congr 1
  ext i j
  exact CharTwo.neg_eq _

/-- Equation (D.3) (Change of basis). In the normalized chart RI the columns at I
are the identity. K lists the retained elements and D numbers the removed elements F'
and the added elements J' in their respective orders. The new submatrix M is block
triangular with identity first block, so it is nonsingular exactly when C is.
Only then do the new columns form a basis and the block inverse formula apply. -/
theorem basisPivot {K D E : Type} [Fintype K] [Fintype D] [Fintype E]
    [DecidableEq K] [DecidableEq D] (R : Matrix (K ⊕ D) E (ZMod 2))
    (I : K ⊕ D ↪ E) (J' : D ↪ E) (hI : IsUnit (R.submatrix id I).det)
    (_hnew : Disjoint (Set.range I) (Set.range J')) :
    let RI := (R.submatrix id I)⁻¹ * R
    let I' := Sum.elim (I ∘ Sum.inl) J'
    let B := RI.submatrix Sum.inl J'
    let C := RI.submatrix Sum.inr J'
    let M := RI.submatrix id I'
    RI.submatrix id I = 1 ∧ M = fromBlocks 1 B 0 C ∧
      (IsUnit M ↔ IsUnit C) ∧
      (IsUnit M → M⁻¹ = fromBlocks 1 (B * C⁻¹) 0 C⁻¹) := by
  intro RI I' B C M
  have hi : RI.submatrix id I = 1 := Matrix.nonsing_inv_mul _ hI
  exact ⟨hi, basisPivot_aux_normalized RI I J' hi _hnew⟩

private theorem fanoMinorOfReadings {X E : Type} (f : X → E → ZMod 2)
    (V : BinarySpace E) (hV : (V : Set _) = Set.range f)
    (h : Readout.extracts f Readout.seven) : CoordinateMinor V fano := by
  obtain ⟨Y, i, forward, back⟩ := h
  -- The seven forms are nonzero and distinct, so no retained coordinate is pinned
  -- and the list of retained labels is injective.
  have nonzero : ∀ j, ∃ k : Fin 3, Readout.seven (Pi.single k 1) j ≠ 0 := by decide
  have distinct : ∀ j l, (∀ k : Fin 3,
      Readout.seven (Pi.single k 1) j = Readout.seven (Pi.single k 1) l) → j = l := by decide
  have live (j) : i j ∉ Y := by
    intro hj
    obtain ⟨k, hk⟩ := nonzero j
    obtain ⟨x, hx, eq⟩ := back (Pi.single k 1)
    exact hk ((congrFun eq j).symm.trans (hx _ hj))
  have inj : Injective i := by
    intro j l eq
    apply distinct
    intro k
    obtain ⟨x, _, h⟩ := back (Pi.single k 1)
    exact (congrFun h j).symm.trans ((congrArg (f x) eq).trans (congrFun h l))
  let pick : Fin 7 ↪ ↥(Yᶜ) :=
    ⟨fun j ↦ ⟨i j, live j⟩, fun _ _ eq ↦ inj (congrArg Subtype.val eq)⟩
  have form (z) : z ∈ fano ↔ ∃ y, Readout.seven y = z := by
    unfold fano
    rw [LinearMap.mem_range]
    exact exists_congr fun y ↦ by
      apply iff_of_eq
      congr 1
      funext j
      fin_cases j <;> rfl
  refine (coordinateMinor_iff ..).mpr ⟨Y, pick, ?_⟩
  ext z
  rw [form, Replication.mem_copies]
  constructor
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨v, hv, zero, rfl⟩ := Binary.mem_sectionSpace.mp hu
    rw [← SetLike.mem_coe, hV] at hv
    obtain ⟨x, rfl⟩ := hv
    obtain ⟨y, eq⟩ := forward x (fun e he ↦ congrFun zero ⟨e, by simpa using he⟩)
    exact ⟨y, eq.symm⟩
  · rintro ⟨y, rfl⟩
    obtain ⟨x, hx, eq⟩ := back y
    refine ⟨_, Binary.mem_sectionSpace.mpr ⟨f x, ?_, ?_, rfl⟩, eq⟩
    · rw [← SetLike.mem_coe, hV]
      exact Set.mem_range_self _
    · exact funext fun e ↦ hx e.val (by simpa using e.property)

/-- Lemma D.46 (Two Fano gadgets). Both the marked four-cycle and the three-rung
ladder, in any order of the top readings, have a coordinate minor equal to F₇.
The independent vertex and mark units allow all choices of the linear form's values. -/
theorem twoFanoGadgets :
    (∀ V : BinarySpace CycleLabels, (V : Set _) = Set.range cycleReadings →
      CoordinateMinor V fano) ∧
    (∀ (p : Equiv.Perm (Fin 3)) (V : BinarySpace LadderLabels),
      (V : Set _) = Set.range (ladderReadings p) → CoordinateMinor V fano) := by
  constructor
  · exact fun V hV ↦ fanoMinorOfReadings cycleReadings V hV Readout.cycleExtract
  · intro p V hV
    apply fanoMinorOfReadings (ladderReadings p) V hV
    by_cases h : p 1 = 2
    · exact Readout.middle p h
    · exact Readout.outer p h

/-- Lemma D.47 (Triangular layers). Columns on disjoint E_g lie in A_g and the
later Z spaces. Each Z_g, embedded in the direct sum, lies in the span of all
columns of E_g. The nonregular diagonal spaces count towards the layer number.
The finite direct sum is written as a dependent product. -/
theorem triangularLayers {q : ℕ} {E : Type} [Fintype E] (A : Fin q → Type)
    [∀ g, AddCommGroup (A g)] [∀ g, Module (ZMod 2) (A g)]
    (x : E → ∀ g, A g) (E' : Fin q → Set E) (Z : ∀ g, Submodule (ZMod 2) (A g))
    (hdisjoint : Pairwise fun i j ↦ Disjoint (E' i) (E' j))
    (hspan : ∀ g,
      (Z g).map (LinearMap.single (ZMod 2) A g) ≤ Submodule.span (ZMod 2) (x '' E' g))
    (htri : ∀ g, ∀ e ∈ E' g, (∀ j < g, x e j = 0) ∧ ∀ j > g, x e j ∈ Z j) :
    let V := representedSpace x
    let V' := fun g ↦ representedSpace (fun e : E' g ↦ x e.val g)
    {g | ¬ Regular (V' g)}.ncard ≤ layers V := by
  intro V V'
  -- Take the parts in reverse order, then add all unused columns.
  let F (i : ℕ) : Set E := {e | q < i ∨ ∃ j, q ≤ i + j.val ∧ e ∈ E' j}
  have mono : Monotone F := by
    rintro i j hij e (h | ⟨k,h,he⟩)
    · exact .inl (h.trans_le hij)
    · exact .inr ⟨k, by omega, he⟩
  have start : F 0 = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    rintro e (h | ⟨j,h,_⟩) <;> omega
  have stop : F (q + 1) = Set.univ := Set.eq_univ_of_forall fun _ ↦ .inl (by omega)
  rw [layers_eq]
  refine le_trans ?_ (Flag.bad_le V (by omega) mono start stop)
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, ← Fintype.card_coe]
  let pos (g : Fin q) := q - 1 - g.val
  have earlier (g : Fin q) (e : E) : e ∈ F (pos g) ↔ ∃ j > g, e ∈ E' j := by
    dsimp [F, pos]
    constructor
    · rintro (h | ⟨j,h,he⟩)
      · omega
      · exact ⟨j, by omega, he⟩
    · rintro ⟨j,h,he⟩
      exact .inr ⟨j, by omega, he⟩
  have bad (g : Fin q) (hg : ¬ Regular (V' g)) : pos g ∈ Flag.bad V F (q+1) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by dsimp [pos]; omega), ?_⟩
    let pick : E' g → ↥(F (pos g + 1) \ F (pos g)) := fun e ↦
      ⟨e.val, .inr ⟨g, by dsimp [pos]; omega, e.property⟩, by
        intro h
        obtain ⟨j,hj,he⟩ := (earlier g e.val).mp h
        exact Set.disjoint_left.mp (hdisjoint hj.ne) e.property he⟩
    have equal : Replication.copies (Flag.grade V (F (pos g)) (F (pos g + 1))) pick = V' g := by
      ext y
      rw [Replication.mem_copies]
      constructor
      · rintro ⟨u,hu,rfl⟩
        obtain ⟨w, hw, pins, reads⟩ := Flag.mem_grade.mp hu
        obtain ⟨φ, rfl⟩ := LinearMap.mem_range.mp hw
        have kill (j : Fin q) (hj : g < j) (z : A j) (hz : z ∈ Z j) :
            φ (Pi.single j z) = 0 := by
          -- A form pinned on the later columns vanishes on their entire span.
          have le : Submodule.span (ZMod 2) (x '' E' j) ≤ LinearMap.ker φ := by
            rw [Submodule.span_le]
            rintro _ ⟨e,he,rfl⟩
            exact pins e ((earlier g e).mpr ⟨j,hj,he⟩)
          exact le (hspan j ⟨z,hz,rfl⟩)
        refine LinearMap.mem_range.mpr ⟨φ.comp (LinearMap.single (ZMod 2) A g), ?_⟩
        funext e
        change φ (Pi.single g (x e.val g)) = u (pick e)
        refine Eq.trans ?_ (reads (pick e))
        change _ = φ (x e.val)
        have sum := congrArg φ (LinearMap.sum_single_apply A (x e.val))
        rw [map_sum, Finset.sum_eq_single g] at sum
        · exact sum
        · intro j _ ne
          rcases ne.lt_or_gt with lt | gt
          · rw [(htri g e.val e.property).1 j lt, Pi.single_zero, map_zero]
          · exact kill j gt _ ((htri g e.val e.property).2 j gt)
        · simp
      · intro hy
        obtain ⟨ψ,rfl⟩ := LinearMap.mem_range.mp hy
        let φ := ψ.comp (LinearMap.proj g : (∀ j, A j) →ₗ[ZMod 2] A g)
        refine ⟨fun e ↦ φ (x e.val), Flag.mem_grade.mpr
          ⟨fun e ↦ φ (x e), LinearMap.mem_range.mpr ⟨φ,rfl⟩, ?_, fun _ ↦ rfl⟩, rfl⟩
        intro e he
        obtain ⟨j,hj,h⟩ := (earlier g e).mp he
        change ψ (x e g) = 0
        rw [(htri j e h).1 g hj, map_zero]
    intro reg
    apply hg
    rw [← equal]
    exact Replication.regular pick reg
  apply Fintype.card_le_of_injective (fun g ↦ ⟨pos g.val, bad g.val g.property⟩)
  intro g j eq
  have h : pos g.val = pos j.val := congrArg Subtype.val eq
  apply Subtype.ext
  apply Fin.ext
  dsimp [pos] at h
  omega

/-- Lemma D.48 (Lanes). For distinct integer positions with uniform comparisons,
after deleting the two end items the roles split into lanes with disjoint convex
hulls. In each lane the item blocks run forward or backward. The equivalence
classes of the setoid are the lanes. -/
theorem lanes {O : Type} [Fintype O] {ℓ : ℕ} (hℓ : 5 ≤ ℓ) (p : Fin ℓ → O → ℤ)
    (hdistinct : Injective (uncurry p))
    (horder : ∀ α β i j k l, compare i j = compare k l → (p i α < p j β ↔ p k α < p l β)) :
    ∃ lane : Setoid O,
      (∀ α β, ¬ lane.r α β → LaneBefore p lane α β ∨ LaneBefore p lane β α) ∧
      ∀ α, ∃ increasing, LaneOrder p lane α increasing := by
  -- Translate the finite range into positions along one side of a square.
  let B := Finset.univ.sup fun t : Fin ℓ × O ↦ (p t.1 t.2).natAbs
  have bound (i a) : (p i a).natAbs ≤ B :=
    Finset.le_sup (f := fun t : Fin ℓ × O ↦ (p t.1 t.2).natAbs) (Finset.mem_univ (i, a))
  let v (i a) : SquareTest.Rim (2 * B) :=
    SquareTest.slot 0 ⟨(p i a + B).toNat, by
      have := bound i a
      omega⟩
  have lt (i j a b) : v i a < v j b ↔ p i a < p j b := by
    have hi := bound i a
    have hj := bound j b
    simp only [v, SquareTest.slot, Fin.lt_def, finProdFinEquiv, Equiv.coe_fn_mk,
      Fin.val_zero, Nat.mul_zero, Nat.add_zero]
    omega
  have ord : Records.Orderly v := by
    refine ⟨fun i j a ↦ by simp [Records.side, v, SquareTest.slot], ?_, ?_, ?_⟩
    · intro i j a b
      rw [lt, lt]
      exact horder a b i i j j (by simp)
    · intro i j k l ij kl a b
      rw [lt, lt]
      exact horder a b i j k l ((compare_lt_iff_lt.mpr ij).trans
        (compare_lt_iff_lt.mpr kl).symm)
    · intro i j ij a b eq
      have h : p i a = p j b := le_antisymm
        (le_of_not_gt (mt (lt j i b a).mpr (not_lt_of_ge eq.le)))
        (le_of_not_gt (mt (lt i j a b).mpr (not_lt_of_ge eq.ge)))
      exact ij.ne (congrArg Prod.fst (hdistinct (a₁ := (i, a)) (a₂ := (j, b)) h))
  have size : 3 ≤ ℓ := by omega
  obtain ⟨equiv, blocks⟩ := Rails.cohorts v size ord
  let lane : Setoid O := ⟨Rails.together v, equiv⟩
  have inside {a b} (h : lane.r b a) (i) : v i b ∈ RailOrder.track v a :=
    ⟨_, ⟨i, b, h, rfl⟩, _, ⟨i, b, h, rfl⟩, le_rfl, le_rfl⟩
  have before {a b} (h : RailOrder.precedes (RailOrder.track v a) (RailOrder.track v b)) :
      LaneBefore p lane a b :=
    fun c d ca db i j _ _ ↦ (lt i j c d).mp (h _ (inside ca i) _ (inside db j))
  refine ⟨lane, fun a b diff ↦ (RailOrder.trackOrder v size ord a b diff).imp before before, ?_⟩
  intro a
  refine ⟨Rails.forward v a, ?_⟩
  intro b c ba ca i j _ _ ij
  have h := (blocks b c (equiv.trans ba (equiv.symm ca))).2 i j ij
  simpa only [Rails.before, (blocks b a ba).1, lt] using h

/-! ### Appendix D.22. Residual heights in the proof of Lemma 9.8 -/

section
open CylinderNetwork (Node)
variable {U E : Type} [Fintype U] [Fintype E] {d n : ℕ}
    {A : CylinderNetwork U E d n} {f : A.Arc → ℕ} {x y v : Node U} {S : Set (Node U)}
    {z w : ℤ}

-- A signed change along a path from v to x. The set S contains the
-- origins of its residual steps, in their direction of traversal.
private def residualHeights_aux_change (A : CylinderNetwork U E d n) (f : A.Arc → ℕ)
    (v x : Node U) (z : ℤ) (S : Set (Node U)) : Prop :=
  ∃ b : A.Arc → ℤ, (∑ a, b a * A.cost a) = z ∧
    (∀ i : Node U, (∑ a, b a * ((if A.tail a = i then 1 else 0) -
      (if A.head a = i then 1 else 0))) = (if v = i then 1 else 0) - (if x = i then 1 else 0)) ∧
    ∀ a, (0 ≤ (f a : ℤ) + b a ∧ (f a : ℤ) + b a ≤ A.capacity a) ∧
      (0 < b a → A.tail a ∈ S) ∧ (b a < 0 → A.head a ∈ S)

private theorem residualHeights_aux_zero (hf : A.Feasible f) (x : Node U) (S : Set (Node U)) :
    residualHeights_aux_change A f x x 0 S := by
  refine ⟨0,by simp,fun i ↦ by simp,fun a ↦ ?_⟩
  simp [hf.1 a]

private theorem residualHeights_aux_add (left : residualHeights_aux_change A f v x z S)
    (right : residualHeights_aux_change A f x y w {x}) (fresh : x ∉ S) :
    residualHeights_aux_change A f v y (z + w) (insert x S) := by
  obtain ⟨b,hb,db,cb⟩ := left
  obtain ⟨c,hc,dc,cc⟩ := right
  refine ⟨b+c,by simp only [Pi.add_apply,add_mul,Finset.sum_add_distrib,hb,hc],?_,?_⟩
  · intro i
    simp only [Pi.add_apply,add_mul,Finset.sum_add_distrib,db,dc]
    omega
  intro a
  obtain ⟨cap,p,q⟩ := cb a
  obtain ⟨cap',p',q'⟩ := cc a
  have pos (h : 0 < c a) : b a ≤ 0 := by
    by_contra! h'
    exact fresh ((show A.tail a = x from p' h) ▸ p h')
  have neg (h : c a < 0) : 0 ≤ b a := by
    by_contra! h'
    exact fresh ((show A.head a = x from q' h) ▸ q h')
  simp only [Pi.add_apply]
  refine ⟨by omega,fun h ↦ ?_,fun h ↦ ?_⟩
  · by_cases t : 0 < b a
    · exact .inr (p t)
    · exact .inl (p' (by omega))
  · by_cases t : b a < 0
    · exact .inr (q t)
    · exact .inl (q' (by omega))

private theorem residualHeights_aux_unit (hf : A.Feasible f) (a : A.Arc) (t : ℤ)
    (cap : 0 ≤ (f a : ℤ) + t ∧ (f a : ℤ) + t ≤ A.capacity a)
    (ends : (t = 1 ∧ A.tail a = x ∧ A.head a = y) ∨
      (t = -1 ∧ A.head a = x ∧ A.tail a = y)) :
    residualHeights_aux_change A f x y (t * A.cost a) {x} := by
  let b := fun j : A.Arc ↦ if j = a then t else 0
  have single (g : A.Arc → ℤ) : (∑ j, b j * g j) = t * g a := by
    rw [Finset.sum_eq_single a]
    · simp [b]
    · intro j _ ne
      simp [b,ne]
    · simp
  refine ⟨b,single _,fun i ↦ ?_,fun j ↦ ?_⟩
  · rw [single]
    rcases ends with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;> simp
  · by_cases h : j = a
    · subst j
      rcases ends with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;> simp [b,cap]
    · simp [b,h,hf.1 j]

-- Ahuja, Magnanti and Orlin, Theorem 9.1 (necessity). Augmenting by
-- one unit around a negative residual cycle would lower the cost.
private theorem residualHeights_aux_cycle (hf : A.Optimal f)
    (cycle : residualHeights_aux_change A f x x z S) : 0 ≤ z := by
  obtain ⟨b,price,bal,cap⟩ := cycle
  let g : A.Arc → ℕ := fun a ↦ ((f a : ℤ) + b a).toNat
  have cast (a) : (g a : ℤ) = (f a : ℤ) + b a := Int.toNat_of_nonneg (cap a).1.1
  have feas : A.Feasible g := by
    refine ⟨fun a ↦ ?_,fun i ↦ ?_⟩
    · have := cast a
      have := (cap a).1.2
      omega
    · have eq := hf.1.2 i
      have circ := bal i
      simp only [sub_self,mul_sub,mul_ite,mul_one,mul_zero,Finset.sum_sub_distrib] at circ
      have add (r : A.Arc → Node U) :
          (∑ a, if r a = i then g a else 0 : ℕ) =
          (∑ a, if r a = i then f a else 0 : ℕ) + (∑ a, if r a = i then b a else 0 : ℤ) := by
        push_cast
        simp only [cast,← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro a _
        split <;> simp
      have tail := add A.tail
      have head := add A.head
      omega
  have best := (hf.2 g feas).1
  change (∑ a, (f a : ℤ) * A.cost a) ≤ ∑ a, (g a : ℤ) * A.cost a at best
  simp only [cast,add_mul,Finset.sum_add_distrib,price] at best
  omega

private theorem residualHeights_aux_bound (change : residualHeights_aux_change A f v x z S) :
    -(∑ a, (f a : ℤ) * A.cost a) ≤ z := by
  obtain ⟨b,rfl,_,cap⟩ := change
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_le_sum
  intro a _
  have cost : 0 ≤ A.cost a := by
    rcases a with i | q | q | j <;> simp [CylinderNetwork.cost]
    split <;> decide
  rw [← neg_mul]
  exact mul_le_mul_of_nonneg_right (by have := (cap a).1.1; omega) cost
end

section
open CylinderNetwork (Node)
variable {U E : Type} [Fintype U] [Fintype E] {d n : ℕ}
    {A : CylinderNetwork U E d n} {f : A.Arc → ℕ} {x y : Node U} {S : Set (Node U)}
    {z w : ℤ}

-- S lists all visited nodes except the last one.
private inductive residualHeights_aux_path (A : CylinderNetwork U E d n) (f : A.Arc → ℕ) :
    Node U → ℤ → Set (Node U) → Prop where
  | start (v) : residualHeights_aux_path A f v 0 ∅
  | step {x y z c S} : residualHeights_aux_path A f x z S →
      residualHeights_aux_change A f x y c {x} → A.WalkCost f y (z+c) →
      y ∉ insert x S → residualHeights_aux_path A f y (z+c) (insert x S)

-- Cutting a simple path at a visited node gives a shorter path and
-- a feasible change of the flow along the remaining suffix.
private theorem residualHeights_aux_cut (hf : A.Feasible f)
    (path : residualHeights_aux_path A f x z S) :
    x ∉ S ∧ A.WalkCost f x z ∧ (∃ v, residualHeights_aux_change A f v x z S) ∧
      ∀ y ∈ insert x S, ∃ w T, residualHeights_aux_path A f y w T ∧
        residualHeights_aux_change A f y x (z-w) S := by
  induction path with
  | start v =>
    have zero := residualHeights_aux_zero hf v ∅
    refine ⟨by simp,.start _,⟨v,zero⟩,?_⟩
    intro y hy
    have : y = v := by simpa using hy
    subst y
    exact ⟨0,∅,.start _,by simpa using zero⟩
  | @step x y z c S path edge walk fresh ih =>
    obtain ⟨last,_,⟨v,full⟩,cut⟩ := ih
    refine ⟨fresh,walk,⟨v,residualHeights_aux_add full edge last⟩,?_⟩
    rintro u (rfl | hu)
    · refine ⟨z+c,insert x S,.step path edge walk fresh,?_⟩
      rw [sub_self]
      exact residualHeights_aux_zero hf _ _
    · obtain ⟨w,T,pre,post⟩ := cut u hu
      refine ⟨w,T,pre,?_⟩
      rw [show z + c - w = z - w + c by omega]
      exact residualHeights_aux_add post edge last

private theorem residualHeights_aux_extend (hf : A.Optimal f)
    (pre : ∃ w ≤ z, ∃ S, residualHeights_aux_path A f x w S)
    (edge : residualHeights_aux_change A f x y w {x})
    (extend : ∀ k, A.WalkCost f x k → A.WalkCost f y (k+w)) :
    ∃ k ≤ z + w, ∃ S, residualHeights_aux_path A f y k S := by
  obtain ⟨k,hk,S,path⟩ := pre
  obtain ⟨last,walk,_,cut⟩ := residualHeights_aux_cut hf.1 path
  by_cases hy : y ∈ insert x S
  · obtain ⟨j,T,prefix',suffix'⟩ := cut y hy
    have := residualHeights_aux_cycle hf (residualHeights_aux_add suffix' edge last)
    exact ⟨j,by omega,T,prefix'⟩
  · exact ⟨k+w,by omega,insert x S,.step path edge (extend k walk) hy⟩

private theorem residualHeights_aux_shorten (hf : A.Optimal f) (walk : A.WalkCost f x z) :
    ∃ w ≤ z, ∃ S, residualHeights_aux_path A f x w S := by
  induction walk with
  | start x => exact ⟨0,le_rfl,∅,.start _⟩
  | forward a _ spare ih =>
    refine residualHeights_aux_extend hf ih ?_ (fun _ h ↦ .forward a h spare)
    simpa using (residualHeights_aux_unit (x := A.tail a) (y := A.head a) hf.1 a 1
      (by omega) (.inl ⟨rfl,rfl,rfl⟩))
  | backward a _ used ih =>
    rw [sub_eq_add_neg]
    refine residualHeights_aux_extend hf ih ?_ (fun _ h ↦ ?_)
    · have := hf.1.1 a
      simpa using (residualHeights_aux_unit (x := A.head a) (y := A.tail a) hf.1 a (-1)
        (by omega) (.inr ⟨rfl,rfl,rfl⟩))
    · rw [← sub_eq_add_neg]
      exact .backward a h used

private theorem residualHeights_aux_least (hf : A.Optimal f) :
    ∃ h, A.Heights f h := by
  have least (x : Node U) : ∃ w, IsLeast {z | A.WalkCost f x z} w := by
    have lower (z) (hz : A.WalkCost f x z) : -(∑ a, (f a : ℤ) * A.cost a) ≤ z := by
      obtain ⟨w,le,S,p⟩ := residualHeights_aux_shorten hf hz
      obtain ⟨v,change⟩ := (residualHeights_aux_cut hf.1 p).2.2.1
      exact (residualHeights_aux_bound change).trans le
    obtain ⟨w,hw,small⟩ := Int.exists_least_of_bdd (P := A.WalkCost f x)
      ⟨_,lower⟩ ⟨0,.start _⟩
    exact ⟨w,hw,fun _ h ↦ small _ h⟩
  exact Classical.axiomOfChoice least
end

-- The split is the only outgoing arc of the minus node at the
-- traversal's head. Its capacity bounds the entire incoming flow.
private theorem residualHeights_aux_spare {U E : Type} [Fintype U] [Fintype E] {d n : ℕ}
    {A : CylinderNetwork U E (d + 1) n} {f : A.Arc → ℕ} (hf : A.Feasible f)
    (a : A.Traversal) : f (A.traverse a) < A.capacity (A.traverse a) := by
  let q := a.val.2.2
  let x : CylinderNetwork.Node U := .inr (q,false)
  have out : (∑ b, if A.tail b = x then f b else 0) = f (A.split q) := by
    rw [Finset.sum_eq_single (A.split q)]
    · simp [CylinderNetwork.split,CylinderNetwork.tail,x]
    · intro b _ ne
      rcases b with i | r | w | b
      · simp [CylinderNetwork.tail,x]
      · simp [CylinderNetwork.tail,x]
      · have diff : w ≠ q := fun e ↦ ne (congrArg A.split e)
        simp [CylinderNetwork.tail,x,diff]
      · simp [CylinderNetwork.tail,x]
    · simp
  have eq := hf.2 x
  rw [out,ite_eq_right (show x ≠ .inl true by simp [x]),
    ite_eq_right (show x ≠ .inl false by simp [x]),add_zero,add_zero] at eq
  have le : f (A.traverse a) ≤ f (A.split q) := by
    rw [eq]
    have b := Finset.single_le_sum
      (f := fun b ↦ if A.head b = x then f b else 0) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_univ (A.traverse a))
    rw [ite_eq_left (show A.head (A.traverse a) = x from rfl)] at b
    exact b
  have bound : f (A.split q) ≤ 1 := hf.1 _
  change f (A.traverse a) < d + 1 + 1
  omega

section
open CylinderNetwork (Node)
variable {U E : Type} {d n : ℕ} {A : CylinderNetwork U E d n}
    {P : Fin d → Disk.Path A.G}

-- Index a unit of flow by a path and a position on it. The first two
-- summands select its source and sink arcs, followed by splits and traversals.
private abbrev residualHeights_aux_positions {G : Disk.Graph U E} (p : Disk.Path G) :=
  Unit ⊕ Unit ⊕ Fin (p.len + 1) ⊕ Fin p.len

private def residualHeights_aux_arc (hp : Disk.disjointPaths A.outer A.inner P)
    (i : Fin d) : residualHeights_aux_positions (P i) → A.Arc
  | .inl _ => .inl i
  | .inr (.inl _) => .inr (.inl ⟨_,(hp.2 i).2⟩)
  | .inr (.inr (.inl j)) => A.split ((P i).v j)
  | .inr (.inr (.inr j)) =>
      A.traverse ⟨((P i).e j,(P i).v j.castSucc,(P i).v j.succ),(P i).step j⟩

private theorem residualHeights_aux_distinct (hp : Disk.disjointPaths A.outer A.inner P) :
    Injective (fun z : (i : Fin d) × residualHeights_aux_positions (P i) ↦
      residualHeights_aux_arc hp z.1 z.2) := by
  let vertex : A.Arc → U
    | .inl i => A.outer i
    | .inr (.inl q) => q.val
    | .inr (.inr (.inl q)) => q
    | .inr (.inr (.inr a)) => a.val.2.1
  have mem (i) (j) : vertex (residualHeights_aux_arc hp i j) ∈ Set.range (P i).v := by
    rcases j with _ | _ | j | j
    · exact ⟨0,(hp.2 i).1⟩
    · exact ⟨Fin.last _,rfl⟩
    · exact ⟨j,rfl⟩
    · exact ⟨j.castSucc,rfl⟩
  rintro ⟨i,j⟩ ⟨k,l⟩ eq
  change residualHeights_aux_arc hp i j = residualHeights_aux_arc hp k l at eq
  have same : i = k := by
    by_contra ne
    exact Set.disjoint_left.mp (hp.1 ne) (mem i j) (eq.symm ▸ mem k l)
  subst k
  apply congrArg (Sigma.mk i)
  rcases j with _ | _ | j | j <;> rcases l with _ | _ | l | l <;>
    simp [residualHeights_aux_arc,CylinderNetwork.split,CylinderNetwork.traverse] at eq ⊢
  all_goals exact eq

-- Each internal node occurs once as a head and once as a tail.
private theorem residualHeights_aux_balance (hp : Disk.disjointPaths A.outer A.inner P)
    (i : Fin d) (r : Node U → ℕ) :
    (∑ j, r (A.tail (residualHeights_aux_arc hp i j))) + r (.inl true) =
    (∑ j, r (A.head (residualHeights_aux_arc hp i j))) + r (.inl false) := by
  let minus (j : Fin ((P i).len + 1)) := r (.inr ((P i).v j,false))
  let plus (j : Fin ((P i).len + 1)) := r (.inr ((P i).v j,true))
  simp only [residualHeights_aux_positions,Fintype.sum_sum_type,Fintype.sum_unique,
    residualHeights_aux_arc,CylinderNetwork.split,CylinderNetwork.traverse,
    CylinderNetwork.tail,CylinderNetwork.head,← (hp.2 i).1]
  change r (.inl false) + (plus (Fin.last _) + ((∑ j, minus j) +
      ∑ j : Fin (P i).len, plus j.castSucc)) + r (.inl true) =
    minus 0 + (r (.inl true) + ((∑ j, plus j) +
      ∑ j : Fin (P i).len, minus j.succ)) + r (.inl false)
  rw [Fin.sum_univ_succ minus,Fin.sum_univ_castSucc plus]
  ac_rfl

variable [Fintype U] [Fintype E]

private theorem residualHeights_aux_feasible (hp : Disk.disjointPaths A.outer A.inner P) :
    ∃ f, A.Feasible f := by
  let route := fun z : (i : Fin d) × residualHeights_aux_positions (P i) ↦
    residualHeights_aux_arc hp z.1 z.2
  let f := fun a : A.Arc ↦ if a ∈ Set.range route then 1 else 0
  refine ⟨f,fun a ↦ ?_,fun x ↦ ?_⟩
  · have pos : 1 ≤ A.capacity a := by
      rcases a with _ | _ | _ | _ <;> simp [CylinderNetwork.capacity]
    unfold f
    split <;> omega
  let r (y : Node U) : ℕ := if y = x then 1 else 0
  have count (endpt : A.Arc → Node U) :
      (∑ a, if endpt a = x then f a else 0) =
        ∑ i, ∑ j, r (endpt (residualHeights_aux_arc hp i j)) := by
    have eq : (∑ z, r (endpt (route z))) = ∑ a, if endpt a = x then f a else 0 := by
      refine Fintype.sum_of_injective route (residualHeights_aux_distinct hp) _ _ ?_ ?_
      · intro a ha
        have zero : f a = 0 := ite_eq_right ha
        rw [zero,ite_self]
      · intro z
        have one : f (route z) = 1 :=
          ite_eq_left (show route z ∈ Set.range route from ⟨z,rfl⟩)
        rw [one]
    rw [← eq,Fintype.sum_sigma]
  rw [count,count]
  have bal := Finset.sum_congr (s₁ := Finset.univ) rfl
    (fun i _ ↦ residualHeights_aux_balance hp i r)
  simpa only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    smul_eq_mul,r,mul_ite,mul_one,mul_zero,eq_comm] using bal

private theorem residualHeights_aux_optimum (hp : Disk.disjointPaths A.outer A.inner P) :
    ∃ f, A.Optimal f := by
  let feasible := {f | A.Feasible f}
  let price (f : A.Arc → ℕ) := ∑ a, (f a : ℤ) * A.cost a
  have finite : feasible.Finite := by
    apply (Set.Finite.pi' (fun a : A.Arc ↦ Set.finite_Iic (A.capacity a))).subset
    exact fun _ hf ↦ hf.1
  obtain ⟨g,hg,best⟩ := Set.exists_min_image feasible price finite
    (residualHeights_aux_feasible hp)
  let cheap := {f ∈ feasible | price f = price g}
  have fin : cheap.Finite := finite.subset fun _ hf ↦ hf.1
  obtain ⟨f,⟨hf,cost⟩,least⟩ := Set.exists_min_image cheap (fun f ↦ ∑ a, f a) fin ⟨g,hg,rfl⟩
  exact ⟨f,hf,fun u hu ↦ ⟨cost.trans_le (best u hu),
    fun same ↦ least u ⟨hu,same.symm.trans cost⟩⟩⟩
end

/-- Lemma 9.8, Heights 1–3. The disjoint paths give a feasible flow of value d + 1.
Among the finitely many feasible flows an optimum exists. For every optimum the least
residual costs increase by the cost on used traversals, are nondecreasing on used splits
and nonincreasing on unused splits, and never increase along a listed cycle edge. -/
theorem residualHeights {U E : Type} [Fintype U] [Fintype E] {d n t : ℕ}
    (A : CylinderNetwork U E (d + 1) n) (hA : A.InAnnulus t) :
    (∃ f, A.Optimal f) ∧
    ∀ f : A.Arc → ℕ, A.Optimal f →
      ∃ h, A.Heights f h ∧
        (∀ a, 0 < f (A.traverse a) →
          h (A.head (A.traverse a)) - h (A.tail (A.traverse a)) = A.cost (A.traverse a)) ∧
        -- The split at q goes from q⁻ = .inr (q, false) to q⁺ = .inr (q, true).
        (∀ q, (0 < f (A.split q) → h (.inr (q, false)) ≤ h (.inr (q, true))) ∧
          (f (A.split q) = 0 → h (.inr (q, true)) ≤ h (.inr (q, false)))) ∧
        ∀ a : A.Traversal, A.Listed a.val.1 →  -- a.val.1 is the edge e in (e, q, q').
          h (A.head (A.traverse a)) ≤ h (A.tail (A.traverse a)) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨_,_,_,_,_,_,P,_,_,_,hp,_⟩ := hA
    exact residualHeights_aux_optimum hp
  intro f hf
  obtain ⟨h,least⟩ := residualHeights_aux_least hf
  have forward (a) (spare : f a < A.capacity a) : h (A.head a) ≤ h (A.tail a) + A.cost a :=
    (least _).2 (show A.WalkCost f _ _ from .forward a (least _).1 spare)
  have backward (a) (used : 0 < f a) : h (A.tail a) ≤ h (A.head a) - A.cost a :=
    (least _).2 (show A.WalkCost f _ _ from .backward a (least _).1 used)
  have trav (a) := forward (A.traverse a) (residualHeights_aux_spare hf.1 a)
  refine ⟨h,least,fun a used ↦ ?_,fun q ↦ ⟨fun used ↦ ?_,fun unused ↦ ?_⟩,fun a listed ↦ ?_⟩
  · have upper := trav a
    have lower := backward _ used
    omega
  · simpa [CylinderNetwork.split,CylinderNetwork.tail,CylinderNetwork.head,CylinderNetwork.cost]
      using backward _ used
  · have spare : f (A.split q) < A.capacity (A.split q) := by rw [unused]; exact Nat.one_pos
    simpa [CylinderNetwork.split,CylinderNetwork.tail,CylinderNetwork.head,CylinderNetwork.cost]
      using forward _ spare
  · have free : A.cost (A.traverse a) = 0 := by
      simp [CylinderNetwork.traverse,CylinderNetwork.cost,listed]
    simpa [free] using trav a

/-- Equation (D.4) (Gap and vertex relations). For the solutions of Rw = Hu(a),
the gap relation consists of the pairs with even u and Rw = Hu. The vertex
relation is parametrized by the transposes of R and dif H = H Inc_gap.
The nonempty boundary list has length n+1. -/
theorem gapAndVertexRelations {C E : Type} [Fintype C] [Fintype E] {n : ℕ}
    (R : Matrix C E (ZMod 2)) (H : Matrix C (Fin (n + 1)) (ZMod 2)) :
    let S := solutions R H
    gapRelation S = {z | (∑ j, z (.inr j)) = 0 ∧ R *ᵥ (z ∘ Sum.inl) = H *ᵥ (z ∘ Sum.inr)} ∧
      (dual S : Set _) = Set.range fun z ↦ Sum.elim (Rᵀ *ᵥ z) ((H * gapIncidence n)ᵀ *ᵥ z) := by
  intro S
  constructor
  · ext z
    have eq (a) : Sum.elim (z ∘ Sum.inl) a ∈ S ↔
        R *ᵥ (z ∘ Sum.inl) = H *ᵥ (gapDifferences n a) := by
      dsimp only [S]
      rw [solutions, LinearMap.mem_ker,
        mulVecLin_apply, fromCols_mulVec_sumElim, ← mulVec_mulVec, gapIncidence,
        LinearMap.toMatrix'_mulVec, add_eq_zero_iff_eq_neg]
      rw [show -(H *ᵥ gapDifferences n a) = H *ᵥ gapDifferences n a from
        funext fun i ↦ CharTwo.neg_eq _]
    obtain ⟨_, even, full⟩ := PairRepair.cycleLaws n
    constructor
    · rintro ⟨a, ha, h⟩
      change (∑ j, (z ∘ Sum.inr) j) = 0 ∧ _
      rw [← h]
      exact ⟨even a, (eq a).mp ha⟩
    · rintro ⟨hz, hw⟩
      obtain ⟨a, ha⟩ := full (z ∘ Sum.inr) hz
      exact ⟨a, (eq a).mpr (by rw [show gapDifferences n a = _ from ha, hw]), ha⟩
  · let M := fromCols R (H * gapIncidence n)
    have ker : S = Binary.dual (LinearMap.range Mᵀ.mulVecLin) := by
      ext x
      change M *ᵥ x = 0 ↔ _
      rw [Binary.mem_dual, ← dotProduct_eq_zero_iff]
      simp only [LinearMap.mem_range, forall_exists_index, forall_apply_eq_imp_iff,
        mulVecLin_apply, mulVec_transpose, ← dotProduct_mulVec, dotProduct_comm (M *ᵥ x)]
    rw [dual_eq, ker, Binary.dual_dual]
    ext z
    simp only [SetLike.mem_coe, LinearMap.mem_range, mulVecLin_apply, M,
      transpose_fromCols, fromRows_mulVec, Set.mem_range]

/-- Lemma D.49 (Three bases near pairs). If V has three disjoint coordinate bases
and is within ρ of a space spanned by vectors of weight at most two, its dimension
a is at most 5ρ. -/
theorem threeBasesNearPairs {E : Type} [Fintype E] (V V' : BinarySpace E) (a ρ : ℕ)
    (hdim : finrank (ZMod 2) V = a) (I : Fin 3 → Set E)
    (hbasis : ∀ i, CoordinateBasis V (I i)) (hdisjoint : Pairwise fun i j ↦ Disjoint (I i) (I j))
    (hspan : GraphicReadouts.PairSpanned V')
    (hnear : dist V V' ≤ ρ) : a ≤ 5 * ρ := by
  have three : PairRepair.Three V Set.univ := by
    refine ⟨I, hdisjoint, fun i ↦ ⟨Set.subset_univ _, ?_⟩⟩
    intro x hx hzero
    exact congrArg Subtype.val ((hbasis i).1 (a₁ := ⟨x, hx⟩) (a₂ := 0)
      (funext fun j ↦ hzero j.val j.property))
  rw [← hdim]
  exact (PairRepair.witnessBound V ρ three ⟨V', hspan, hnear⟩).trans
    (Nat.mul_le_mul_right ρ (by decide))

section
open PlaneWall Real
variable {V E : Type} {G : PlaneWall.Graph V E}
    {v : V → ℂ} {P : E → PolygonalPath} {C : PolygonalPath}

def Disk.DrawingFacts.mid (C : PolygonalPath) := (C.w 0 + C.w 1) / 2

theorem Disk.DrawingFacts.edgeMidpoint (h : PlaneWall.Drawing G v P) (e : E) :
    Disk.DrawingFacts.mid (P e) ∈ locus (P e).parts \ (P e).bends := by
  obtain ⟨size,simple,_⟩ := Disk.DrawingFacts.simple h e
  have ne := simple.1 0 size
  have mid : Disk.DrawingFacts.mid (P e) = midpoint ℝ ((P e).w 0) ((P e).w 1) := by
    simp [Disk.DrawingFacts.mid, midpoint_eq_smul_add, invOf_eq_inv, Complex.real_smul]
    ring
  rw [mid]
  have mem : midpoint ℝ ((P e).w 0) ((P e).w 1) ∈ linePart ((P e).step 0) :=
    midpoint_mem_segment _ _
  refine ⟨Disk.DrawingFacts.piece size mem, fun hb ↦ ?_⟩
  have endpt := Disk.DrawingFacts.atEnd simple size mem hb (Disk.DrawingFacts.closed h e)
  simp [ne] at endpt

theorem Disk.DrawingFacts.off (h : PlaneWall.Drawing G v P) (e : E) :
    (∀ q, Disk.DrawingFacts.mid (P e) ≠ v q) ∧
    ∀ f, e ≠ f → Disk.DrawingFacts.mid (P e) ∉ locus (P f).parts := by
  obtain ⟨he,hb⟩ := Disk.DrawingFacts.edgeMidpoint h e
  have miss (q) (eq : Disk.DrawingFacts.mid (P e) = v q) : False := by
    apply hb
    rw [eq]
    exact Disk.DrawingFacts.bend h e ((h.1.2.1 e q).mp (eq ▸ he))
  refine ⟨miss, fun f ne hf ↦ ?_⟩
  obtain ⟨q,_,eq⟩ := h.1.2.2 e f ne ⟨he,hf⟩
  exact miss q eq.symm

theorem Disk.DrawingFacts.normals {Ξ : PolygonalSet} {r : ℝ} {S T : Set ℂ}
    {O U : Set Sphere} (ne : C.w 0 ≠ C.w 1) (step : C.step 0 ∈ Ξ) (hr : 0 < r)
    (rad : Radial Ξ (Disk.DrawingFacts.mid C) r)
    (size : (directions Ξ (Disk.DrawingFacts.mid C)).ncard ≤ 2)
    (fin : (directions Ξ (Disk.DrawingFacts.mid C)).Finite)
    (pair : sectors (Disk.DrawingFacts.mid C) r (directions Ξ (Disk.DrawingFacts.mid C)) =
      {S,T}) (so : liftPlane S ⊆ O) (tu : liftPlane T ⊆ U) :
    (SideOnFace C true O ∧ SideOnFace C false U) ∨
      (SideOnFace C true U ∧ SideOnFace C false O) := by
  let p := Disk.DrawingFacts.mid C
  let d := C.w 1 - p
  have mid : p = midpoint ℝ (C.w 0) (C.w 1) := by
    simp [p, Disk.DrawingFacts.mid, midpoint_eq_smul_add, invOf_eq_inv, Complex.real_smul]
    ring
  have dn : d ≠ 0 := sub_ne_zero.mpr (by rw [mid]; simp [ne])
  have hp : p ∈ openSegment ℝ (C.w 0) (C.w 1) := mid ▸ midpoint_mem_openSegment _ _
  have hs := openSegment_subset_segment ℝ _ _ hp
  have pos := norm_pos_iff.mpr dn
  let a := Complex.arg d
  have scale : (↑‖d‖ : ℂ) * ray a = d := Complex.norm_mul_exp_arg_mul_I d
  have dir : direction p (C.w 1) = ray a :=
    (div_eq_iff (Complex.ofReal_ne_zero.mpr pos.ne')).mpr ((mul_comm _ _).trans scale).symm
  have opp : ray (a+π) = -ray a := by
    rw [Disk.DrawingFacts.ray_add, show ray π = -1 from Complex.exp_pi_mul_I, mul_neg_one]
  have eqR : directions Ξ p = {ray a, -ray a} := by
    symm
    apply Set.eq_of_subset_of_ncard_le _ _ fin
    · apply Set.pair_subset_iff.mpr
      exact ⟨⟨(C.step 0,C.w 1), ⟨step,hs,.inr rfl,sub_ne_zero.mp dn⟩,dir⟩,
        ⟨(C.step 0,C.w 0), ⟨step,hs,.inl rfl,by change C.w 0 ≠ p; rw [mid]; simp [ne]⟩,
          (rad.2.1 _ step hp).trans (congrArg Neg.neg dir)⟩⟩
    · rw [Set.ncard_pair (show ray a ≠ -ray a by
        rw [← opp]; exact Disk.DrawingFacts.ray_ne (by linarith [pi_pos]) (by linarith [pi_pos]))]
      exact size
  let H (t : ℝ) := PlaneWall.sector p r t (t+π)
  have mem (t : ℝ) (eq : directions Ξ p = {ray t,-ray t}) : H t ∈ ({S,T} : Set (Set ℂ)) := by
    rw [← pair]
    change H t ∈ sectors p r (directions Ξ p)
    rw [eq, sectors, ite_eq_right (show ({ray t,-ray t} : Set ℂ) ≠ ∅ from Set.Nonempty.ne_empty ⟨ray t,.inl rfl⟩)]
    exact ⟨_,_,Disk.DrawingFacts.half t,rfl⟩
  have one := mem a eqR
  have two := mem (a+π) (by rw [opp, neg_neg, Set.pair_comm]; exact eqR)
  have diff : H a ≠ H (a+π) := by
    intro eq
    obtain ⟨s,hs'⟩ := exists_between hr
    have pt : p + s • ray (a+π/2) ∈ H a :=
      ⟨_,⟨by linarith [pi_pos],by linarith [pi_pos]⟩,s,hs',rfl⟩
    rw [eq] at pt
    obtain ⟨t,⟨lo,hi⟩,u,hu,he⟩ := pt
    have hsu : s = u := by
      simpa only [norm_smul, ray, Real.norm_of_nonneg hs'.1.le, Real.norm_of_nonneg hu.1.le,
        Complex.norm_exp_ofReal_mul_I, mul_one]
        using congrArg norm (add_left_cancel he)
    subst u
    exact Disk.DrawingFacts.ray_ne (show a+π/2 < t by linarith [pi_pos]) (by linarith [pi_pos])
      (smul_right_injective ℂ hs'.1.ne' (add_left_cancel he))
  have approach (b : Bool) (t : ℝ) (f : Set Sphere) (incl : liftPlane (H t) ⊆ f)
      (hd : (if b then Complex.I * (C.w 1 - C.w 0) else -(Complex.I * (C.w 1 - C.w 0))) =
        (2*‖d‖ : ℝ) • ray (t+π/2)) : SideOnFace C b f := by
    refine ⟨r / (2*‖d‖), by positivity, fun u hu ↦ incl ⟨_,?_,rfl⟩⟩
    refine ⟨t+π/2, ⟨by linarith [pi_pos],by linarith [pi_pos]⟩, u*(2*‖d‖),
      ⟨mul_pos hu.1 (by positivity), (lt_div_iff₀ (by positivity)).mp hu.2⟩, ?_⟩
    rw [hd, ← mul_smul]
    rfl
  have dt : C.w 1 - C.w 0 = 2*d := by dsimp [d,p,Disk.DrawingFacts.mid]; ring
  have plus (f) (inc : liftPlane (H a) ⊆ f) := approach true a f inc (by
    rw [Disk.DrawingFacts.ray_add, show ray (π/2) = Complex.I by
      simp [ray, Complex.exp_pi_div_two_mul_I], dt, Complex.real_smul]
    simp only [ite_true, Complex.ofReal_mul, Complex.ofReal_ofNat]
    linear_combination -2 * Complex.I * scale)
  have minus (f) (inc : liftPlane (H (a+π)) ⊆ f) := approach false (a+π) f inc (by
    rw [Disk.DrawingFacts.ray_add, opp, show ray (π/2) = Complex.I by
      simp [ray, Complex.exp_pi_div_two_mul_I], dt, Complex.real_smul]
    simp only [Bool.false_eq_true, ite_false, Complex.ofReal_mul, Complex.ofReal_ofNat]
    linear_combination 2 * Complex.I * scale)
  rcases one with o | o <;> rcases two with t | t
  · exact (diff (o.trans t.symm)).elim
  · exact .inl ⟨plus O (o.symm ▸ so),minus U (t.symm ▸ tu)⟩
  · exact .inr ⟨plus U (o.symm ▸ tu),minus O (t.symm ▸ so)⟩
  · exact (diff (o.trans t.symm)).elim

theorem Disk.DrawingFacts.sideUnique {X : Set ℂ} {O U : Set Sphere} {b : Bool}
    (ho : Side X O) (hu : Side X U) (so : SideOnFace C b O) (su : SideOnFace C b U) :
    O = U := by
  obtain ⟨r,hr,m⟩ := so
  obtain ⟨s,hs,n⟩ := su
  obtain ⟨t,ht,lt⟩ := exists_between (lt_min hr hs)
  exact Disk.DrawingFacts.unique ho hu (m t ⟨ht,(lt_min_iff.mp lt).1⟩)
    (n t ⟨ht,(lt_min_iff.mp lt).2⟩)

variable [Fintype V] [Fintype E]

theorem Disk.DrawingFacts.faces (h : PlaneWall.Drawing G v P) {faces : E → Set (Set Sphere)}
    (edge : EdgeSides G v P faces) :
    ∃ F : E → Bool → Set Sphere, ∀ e, faces e = {F e true,F e false} ∧
      ∀ b, Face v P (F e b) ∧ SideOnFace (P e) b (F e b) := by
  suffices ∀ e, ∃ F : Bool → Set Sphere, faces e = {F true,F false} ∧
      ∀ b, Face v P (F b) ∧ SideOnFace (P e) b (F b) from Classical.axiomOfChoice this
  intro e
  let p := Disk.DrawingFacts.mid (P e)
  obtain ⟨u,hu,good⟩ := planeLocalStructure.1 _ p (Disk.DrawingFacts.parts h)
    (Disk.DrawingFacts.segments h)
  have miss : p ∈ (Set.range v)ᶜ := by
    rintro ⟨q,eq⟩
    exact (Disk.DrawingFacts.off h e).1 q eq.symm
  obtain ⟨s,hs,sub⟩ := Metric.isOpen_iff.mp (Set.finite_range v).isClosed.isOpen_compl p miss
  let r := min u (s/2)
  have hr : 0 < r := lt_min hu (half_pos hs)
  have rad := (good r ⟨hr,min_le_left ..⟩).1
  have far (q : V) : r < Dist.dist p (v q) := by
    by_contra! le
    have lt : Dist.dist (v q) p < s := by
      rw [dist_comm]
      exact le.trans_lt ((min_le_right ..).trans_lt (half_lt_self hs))
    exact sub (Metric.mem_ball.mpr lt) (Set.mem_range_self q)
  obtain ⟨S,T,O,U,⟨z,dir⟩,pair,_,ho,hu,so,tu,eq⟩ :=
    edge e p (Disk.DrawingFacts.edgeMidpoint h e) r hr rad (fun q _ ↦ far q)
  have size : (directions (drawingParts P) p).ncard ≤ 2 := by
    rw [dir]
    simpa using Set.ncard_insert_le z {-z}
  have fin : (directions (drawingParts P) p).Finite := by rw [dir]; exact (Set.finite_singleton _).insert _
  obtain ⟨len,simp',_⟩ := Disk.DrawingFacts.simple h e
  have step : (P e).step 0 ∈ drawingParts P := Finset.mem_biUnion.mpr
    ⟨e,Finset.mem_univ _,Finset.mem_image.mpr ⟨0,Finset.mem_range.mpr len,rfl⟩⟩
  rcases Disk.DrawingFacts.normals (simp'.1 0 len) step hr rad size fin pair so tu with h' | h'
  · refine ⟨fun b ↦ if b then O else U,eq,?_⟩
    rintro (_|_)
    · exact ⟨hu,h'.2⟩
    · exact ⟨ho,h'.1⟩
  · refine ⟨fun b ↦ if b then U else O,eq.trans (Set.pair_comm ..),?_⟩
    rintro (_|_)
    · exact ⟨ho,h'.2⟩
    · exact ⟨hu,h'.1⟩

-- Around a vertex the sector following one end precedes the next end.
private theorem planarGradients_aux_rotation (h : PlaneWall.Drawing G v P)
    {faces : E → Set (Set Sphere)} (vertex : VertexSectors G v P faces) :
    ∃ (L R : E × Bool → Set Sphere) (σ : Equiv.Perm (E × Bool)),
      ∀ i, faces i.1 = {L i,R i} ∧ G (σ i).1 (σ i).2 = G i.1 i.2 ∧ L (σ i) = R i := by
  let q (i : E × Bool) := G i.1 i.2
  let u (i : E × Bool) := endRay (P i.1) i.2
  let D (z : V) := directions (drawingParts P) (v z)
  have bij (i : E × Bool) : Set.BijOn u {j | q j = q i} (D (q i)) :=
    (vertex (q i) ⟨i.1,i.2,rfl⟩).1
  have small (z : V) : ∃ r : ℝ, 0 < r ∧ Radial (drawingParts P) (v z) r ∧
      ∀ w, z ≠ w → r < Dist.dist (v z) (v w) := by
    obtain ⟨u,hu,good⟩ := planeLocalStructure.1 _ (v z) (Disk.DrawingFacts.parts h)
      (Disk.DrawingFacts.segments h)
    have miss : v z ∈ (Set.range v \ {v z})ᶜ := fun hz ↦ hz.2 rfl
    obtain ⟨s,hs,sub⟩ := Metric.isOpen_iff.mp
      ((Set.finite_range v).sdiff (t := {v z})).isClosed.isOpen_compl (v z) miss
    have pos := lt_min hu (half_pos hs)
    refine ⟨_,pos,(good _ ⟨pos,min_le_left ..⟩).1,fun w ne ↦ ?_⟩
    by_contra! le
    have lt : Dist.dist (v w) (v z) < s := by
      rw [dist_comm]
      exact le.trans_lt ((min_le_right ..).trans_lt (half_lt_self hs))
    exact sub (Metric.mem_ball.mpr lt) ⟨Set.mem_range_self w,fun e ↦ ne (h.1.1 e).symm⟩
  choose r pos rad far using small
  let S (i : E × Bool) (a b) := sector (v (q i)) (r (q i)) a b
  have pick (i : E × Bool) : ∃ a t b O U,
      ray t = u i ∧ Consecutive (D (q i)) a t ∧ Consecutive (D (q i)) t b ∧
      Face v P O ∧ Face v P U ∧ faces i.1 = {O,U} ∧
      liftPlane (S i a t) ⊆ O ∧ liftPlane (S i t b) ⊆ U := by
    have fin : (D (q i)).Finite := (Set.toFinite _).image u |>.subset (bij i).surjOn
    have mem := (bij i).mapsTo (show i ∈ {j | q j = q i} from rfl)
    have unit : ‖u i‖ = 1 := by
      obtain ⟨⟨s,z⟩,⟨_,_,_,ne⟩,eq⟩ := mem
      rw [← eq]
      change ‖direction (v (q i)) z‖ = 1
      change z ≠ v (q i) at ne
      simp [direction, div_self (norm_ne_zero_iff.mpr (sub_ne_zero.mpr ne))]
    obtain ⟨t,ht⟩ := (Complex.norm_eq_one_iff _).mp unit
    change ray t = u i at ht
    obtain ⟨a,b,ha,hb⟩ := Disk.DrawingFacts.angles fin (ht.symm ▸ mem : ray t ∈ D (q i))
    have loc := (vertex (q i) ⟨i.1,i.2,rfl⟩).2 _ (pos (q i))
      (rad (q i)) (fun w iso ↦ far (q i) w (iso i.1 i.2))
    obtain ⟨O,U,ho,hu,eq,so,su,_⟩ := loc.2 i.1 i.2 rfl a t b ha hb ht
    exact ⟨a,t,b,O,U,ht,ha,hb,ho,hu,eq,so,su⟩
  choose a t b L R ht ha hb hl hr eq left right using pick
  have next (i : E × Bool) : ∃ j, q j = q i ∧ u j = ray (b i) :=
    (bij i).surjOn (hb i).2.2.2.1
  choose next hq hu using next
  have gap (i) : ray (t i) = ray (a (next i)) ∧
      ∀ p r, sector p r (t i) (b i) ⊆ sector p r (a (next i)) (t (next i)) :=
    Disk.DrawingFacts.gap (hb i) (by rw [← hq i]; exact ha (next i))
      ((ht (next i)).trans (hu i)).symm
  have inj : Injective next := by
    intro i j e
    have same : q j = q i := (hq j).symm.trans ((congrArg q e.symm).trans (hq i))
    apply (bij i).injOn (show i ∈ {j | q j = q i} from rfl)
      (show j ∈ {j | q j = q i} from same)
    rw [← ht i, ← ht j, (gap i).1, (gap j).1, e]
  refine ⟨L,R,Equiv.ofBijective next ⟨inj,Finite.injective_iff_surjective.mp inj⟩,fun i ↦
    ⟨eq i,hq i,?_⟩⟩
  obtain ⟨z,hz⟩ := Disk.DrawingFacts.sector (p := v (q i)) (hb i).1 (pos (q i))
  have hz' : z ∈ S (next i) (a (next i)) (t (next i)) := by
    unfold S
    rw [hq i]
    exact (gap i).2 _ _ hz
  exact Disk.DrawingFacts.unique (hl (next i)) (hr i)
    (left (next i) ⟨z,hz',rfl⟩) (right i ⟨z,hz,rfl⟩)

private theorem planarGradients_aux_forward (h : PlaneWall.Drawing G v P)
    {faces : E → Set (Set Sphere)} (vertex : VertexSectors G v P faces)
    {F : E → Bool → Set Sphere} (pair : ∀ e, faces e = {F e true,F e false})
    (a : V → ZMod 2) (f : Set Sphere) :
    (∑ e, ∑ s : Bool, if F e s = f then a (G e false) + a (G e true) else 0) = 0 := by
  obtain ⟨L,R,σ,rot⟩ := planarGradients_aux_rotation h vertex
  let term (T : E × Bool → Set Sphere) (i : E × Bool) :=
    if T i = f then a (G i.1 i.2) else 0
  have each (e : E) (s : Bool) :
      (∑ b : Bool, if F e b = f then a (G e s) else 0) =
        term L (e,s) + term R (e,s) := by
    have he := Set.pair_eq_pair_iff.mp ((pair e).symm.trans (rot (e,s)).1)
    rw [Fintype.sum_bool]
    rcases he with ⟨l,r⟩ | ⟨r,l⟩
    · rw [l,r]
    · rw [l,r,add_comm]
  have sum : (∑ i, term L i) = ∑ i, term R i := by
    rw [← Equiv.sum_comp σ (term L)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [term,(rot i).2.2,(rot i).2.1]
  calc
    _ = ∑ i : E × Bool, (term L i + term R i) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [Fintype.sum_bool (fun s ↦ term L (e,s) + term R (e,s)), ← each, ← each,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      split <;> simp [add_comm]
    _ = 0 := by rw [Finset.sum_add_distrib, sum, CharTwo.add_self_eq_zero]

private def planarGradients_aux_reach (X : Set ℂ) (x y : ℂ) :=
  ∃ A : PolygonalPath, A.w 0 = x ∧ A.w A.n = y ∧ locus A.parts ⊆ X

private theorem planarGradients_aux_travel {X : Set ℂ} {x : ℂ}
    (sub : locus C.parts ⊆ X) :
    planarGradients_aux_reach X x (C.w 0) ↔ planarGradients_aux_reach X x (C.w C.n) := by
  have step {a b : ℂ} (inc : segment ℝ a b ⊆ X) (reach : planarGradients_aux_reach X x a) :
      planarGradients_aux_reach X x b := by
    obtain ⟨A,ax,ay,sa⟩ := reach
    let B : PolygonalPath := ⟨1,fun i ↦ if i = 0 then a else b⟩
    obtain ⟨D,n,l,r,_,_,sd⟩ := Disk.DrawingFacts.append A B ay
    refine ⟨D,(l _ (Nat.zero_le _)).trans ax,by rw [n,r]; rfl,sd.subset.trans (Set.union_subset sa ?_)⟩
    simpa [locus,B,PolygonalPath.parts,PolygonalPath.step,linePart] using inc
  have go (i : ℕ) (hi : i ≤ C.n) :
      planarGradients_aux_reach X x (C.w 0) ↔ planarGradients_aux_reach X x (C.w i) := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have si : segment ℝ (C.w i) (C.w (i+1)) ⊆ X := (Disk.DrawingFacts.piece hi).trans sub
      exact (ih (by omega)).trans ⟨step si, step ((segment_symm ..).subset.trans si)⟩
  exact go _ le_rfl

-- When a new edge has its ends already connected, close it with a simple
-- return arc in the old drawing. A loop already supplies the curve.
omit [Fintype V] [Fintype E] in
private theorem planarGradients_aux_cycle (h : PlaneWall.Drawing G v P) (e : E)
    (T : Finset E) (out : e ∉ T)
    (path : planarGradients_aux_reach (⋃ f ∈ T, locus (P f).parts)
      (v (G e true)) (v (G e false))) :
    ∃ D : PolygonalPath, D.Curve ∧ (P e).step 0 ∈ D.parts ∧
      locus D.parts ⊆ locus (P e).parts ∪ ⋃ f ∈ T, locus (P f).parts := by
  have draw := (h.2 e).2.2
  split at draw
  · exact ⟨P e,draw,Finset.mem_image.mpr
      ⟨0,Finset.mem_range.mpr (lt_of_lt_of_le (by decide) draw.1),rfl⟩,Set.subset_union_left⟩
  obtain ⟨A,hx,hy,sub⟩ := path
  obtain ⟨B,arc,inc,_⟩ := polygonalPaths.1 A (by rw [hx,hy]; exact draw.2.2.2.1.symm)
  rw [hx,hy] at arc
  have meet : locus (P e).parts ∩ locus B.parts ⊆ ({v (G e false),v (G e true)} : Set ℂ) := by
    intro z hz
    obtain ⟨f,hf,zf⟩ := Set.mem_iUnion₂.mp (sub (inc hz.2))
    obtain ⟨q,⟨⟨b,rfl⟩,_⟩,rfl⟩ := h.1.2.2 e f (by rintro rfl; contradiction) ⟨hz.1,zf⟩
    cases b
    · exact .inl rfl
    · exact .inr rfl
  obtain ⟨D,hd,step,cover⟩ := Disk.DrawingFacts.close draw arc meet
  exact ⟨D,hd,step,cover.subset.trans (Set.union_subset_union_right _ (inc.trans sub))⟩

private theorem planarGradients_aux_split {D : PolygonalPath} (hd : D.Curve)
    (ne : C.w 0 ≠ C.w 1) (step : C.step 0 ∈ D.parts) :
    ∃ O U, Side (locus D.parts) O ∧ Side (locus D.parts) U ∧ O ≠ U ∧
      SideOnFace C true O ∧ SideOnFace C false U := by
  let p := Disk.DrawingFacts.mid C
  have hp : p ∈ locus D.parts := by
    refine Set.mem_iUnion₂.mpr ⟨_,step,?_⟩
    have eq : p = midpoint ℝ (C.w 0) (C.w 1) := by
      simp [p, Disk.DrawingFacts.mid, midpoint_eq_smul_add, invOf_eq_inv, Complex.real_smul]
      ring
    rw [eq]
    exact midpoint_mem_segment _ _
  obtain ⟨r,hr,good⟩ := planeLocalStructure.1 D.parts p
    (Disk.DrawingFacts.common hd.2.2 (fun _ ↦ hd.1) (fun _ ↦ hd.2.1))
    (Disk.DrawingFacts.nonzero hd.2.2)
  obtain ⟨rad,_,sides⟩ := good r ⟨hr,le_rfl⟩
  obtain ⟨size,S,T,O,U,pair,_,ho,hu,diff,so,tu⟩ := sides ⟨D,hd,rfl⟩ hp
  have fin := Set.finite_of_ncard_ne_zero (size.trans_ne (by decide))
  rcases Disk.DrawingFacts.normals ne step hr rad size.le fin pair so tu with h | h
  · exact ⟨O,U,ho,hu,diff,h⟩
  · exact ⟨U,O,hu,ho,diff.symm,h⟩

-- At a point off the curve, both normal directions stay in a single side.
private theorem planarGradients_aux_same {D : PolygonalPath}
    (off : Disk.DrawingFacts.mid C ∉ locus D.parts) :
    ∃ W, Side (locus D.parts) W ∧ ∀ b, SideOnFace C b W := by
  let p := Disk.DrawingFacts.mid C
  have closed : IsClosed (locus D.parts) := by
    apply D.parts.finite_toSet.isClosed_biUnion
    intro s _
    rw [linePart,segment_eq_image]
    exact (isCompact_Icc.image (by fun_prop)).isClosed
  obtain ⟨r,hr,sub⟩ := Metric.isOpen_iff.mp closed.isOpen_compl p off
  let z : Sphere := ↑p
  let X := (liftPlane (locus D.parts))ᶜ
  have incl : liftPlane (Metric.ball p r) ⊆ X := by
    rintro _ ⟨a,ha,rfl⟩ ⟨b,hb,eq⟩
    exact sub ha (OnePoint.coe_injective eq ▸ hb)
  have mem : z ∈ liftPlane (Metric.ball p r) := ⟨p,Metric.mem_ball_self hr,rfl⟩
  have pre : IsPreconnected (liftPlane (Metric.ball p r)) :=
    (convex_ball p r).isPreconnected.image _ OnePoint.continuous_coe.continuousOn
  refine ⟨connectedComponentIn X z,⟨z,incl mem,rfl⟩,fun b ↦ ?_⟩
  let d := Complex.I * (C.w 1 - C.w 0)
  let u := if b then d else -d
  have ct : Continuous (fun t : ℝ ↦ p + t • u) := by fun_prop
  obtain ⟨ε,he,small⟩ := Metric.isOpen_iff.mp ((Metric.isOpen_ball (x := p) (ε := r)).preimage ct)
    0 (by simpa using Metric.mem_ball_self (x := p) hr)
  refine ⟨ε,he,fun t ht ↦ pre.subset_connectedComponentIn mem incl ⟨p+t • u,small ?_,rfl⟩⟩
  simpa [Metric.mem_ball,abs_of_pos ht.1] using ht.2

private theorem planarGradients_aux_inside {X Y : Set ℂ} {O f : Set Sphere} {b : Bool}
    (sub : X ⊆ Y) (side : Side X O) (face : Side Y f) (so : SideOnFace C b O)
    (sf : SideOnFace C b f) : f ⊆ O := by
  obtain ⟨r,hr,m⟩ := so
  obtain ⟨s,hs,n⟩ := sf
  obtain ⟨t,ht,lt⟩ := exists_between (lt_min hr hs)
  obtain ⟨x,_,rfl⟩ := side
  obtain ⟨y,_,rfl⟩ := face
  rw [connectedComponentIn_eq (m t ⟨ht,(lt_min_iff.mp lt).1⟩),
    connectedComponentIn_eq (n t ⟨ht,(lt_min_iff.mp lt).2⟩)]
  exact connectedComponentIn_mono _ (Set.compl_subset_compl.mpr (Set.image_mono sub))

private theorem planarGradients_aux_monotone {O U : Set Sphere} {b : Bool}
    (h : SideOnFace C b O) (sub : O ⊆ U) : SideOnFace C b U := by
  obtain ⟨r,hr,m⟩ := h
  exact ⟨r,hr,fun t ht ↦ sub (m t ht)⟩

-- Sum only over incident faces. This does not require an enumeration of
-- all components of the complement of the drawing.
omit [Fintype V] in
private theorem planarGradients_aux_sum {F : E → Bool → Set Sphere}
    (hf : ∀ e b, Face v P (F e b)) (y : E → ZMod 2)
    (even : ∀ f, Face v P f → (∑ e, ∑ b, if F e b = f then y e else 0) = 0)
    (O : Set Sphere) :
    (∑ e, ∑ b, if F e b ⊆ O then y e else 0) = 0 := by
  let S := (Finset.univ.image (uncurry F)).filter fun f ↦ f ⊆ O
  have mem (e b) : F e b ∈ S ↔ F e b ⊆ O := by
    rw [Finset.mem_filter]
    exact and_iff_right (Finset.mem_image.mpr ⟨(e,b),Finset.mem_univ _,rfl⟩)
  have each (e b) : (if F e b ⊆ O then y e else 0) =
      ∑ f ∈ S, if F e b = f then y e else 0 := by simp [mem]
  simp_rw [each]
  calc
    _ = ∑ e, ∑ f ∈ S, ∑ b, if F e b = f then y e else 0 :=
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ f ∈ S, ∑ e, ∑ b, if F e b = f then y e else 0 := Finset.sum_comm
    _ = 0 := by
      apply Finset.sum_eq_zero
      intro f h
      obtain ⟨⟨e,b⟩,_,rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp h).1
      exact even _ (hf e b)

-- If all old edges read zero, summing on one side of a cycle through the
-- new edge detects its value. Edges outside the cycle contribute twice or
-- not at all, so it suffices to know where the cycle is supported.
omit [Fintype V] in
private theorem planarGradients_aux_detect (h : PlaneWall.Drawing G v P)
    {F : E → Bool → Set Sphere}
    (hf : ∀ e b, Face v P (F e b) ∧ SideOnFace (P e) b (F e b))
    (y : E → ZMod 2) (even : ∀ f, Face v P f → (∑ e, ∑ b, if F e b = f then y e else 0) = 0)
    (e : E) (T : Finset E) (out : e ∉ T) (zero : ∀ i ∈ T, y i = 0)
    (path : planarGradients_aux_reach (⋃ f ∈ T, locus (P f).parts)
      (v (G e true)) (v (G e false))) : y e = 0 := by
  obtain ⟨D,hd,step,cover⟩ := planarGradients_aux_cycle h e T out path
  obtain ⟨len,simple,_⟩ := Disk.DrawingFacts.simple h e
  obtain ⟨O,U,ho,hu,diff,so,su⟩ := planarGradients_aux_split hd (simple.1 0 len) step
  have part (i : E) : locus (P i).parts ⊆ locus (drawingParts P) ∪ Set.range v := by
    intro z hz
    obtain ⟨s,hs,hz⟩ := Set.mem_iUnion₂.mp hz
    exact .inl (Set.mem_iUnion₂.mpr ⟨s,Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hs⟩,hz⟩)
  have sub : locus D.parts ⊆ locus (drawingParts P) ∪ Set.range v := by
    refine cover.trans (Set.union_subset (part e) ?_)
    intro z hz
    obtain ⟨i,_,hi⟩ := Set.mem_iUnion₂.mp hz
    exact part i hi
  have inside {i b W} (hw : Side (locus D.parts) W) (sw : SideOnFace (P i) b W) :
      F i b ⊆ O ↔ W = O := by
    constructor
    · exact fun inc ↦ Disk.DrawingFacts.sideUnique hw ho sw
        (planarGradients_aux_monotone (hf i b).2 inc)
    · rintro rfl
      exact planarGradients_aux_inside sub hw (hf i b).1 sw (hf i b).2
  have sum := planarGradients_aux_sum (fun i b ↦ (hf i b).1) y even O
  rw [Finset.sum_eq_single e] at sum
  · simpa only [Fintype.sum_bool, inside ho so, inside hu su, ite_true,
      ite_eq_right diff.symm, add_zero] using sum
  · intro i _ ne
    by_cases hit : i ∈ T
    · simp [zero i hit]
    have miss : Disk.DrawingFacts.mid (P i) ∉ locus D.parts := by
      intro mem
      rcases cover mem with he | rest
      · exact (Disk.DrawingFacts.off h i).2 e ne he
      obtain ⟨j,hj,hz⟩ := Set.mem_iUnion₂.mp rest
      exact (Disk.DrawingFacts.off h i).2 j (by rintro rfl; contradiction) hz
    obtain ⟨W,hw,sw⟩ := planarGradients_aux_same miss
    rw [Fintype.sum_bool, inside hw (sw true), inside hw (sw false), CharTwo.add_self_eq_zero]
  · simp

end

/-- Lemma D.50 (Planar gradients). In a finite multigraph embedded in the sphere,
an edge vector is a gradient exactly when its sum around every face vanishes.
Sum over both sides of every edge, counting an edge twice on the same face. -/
theorem planarGradients {V E : Type} [Fintype V] [Fintype E] (Γ : BinaryCharts.Graph V E)
    (v : V → ℂ) (P : E → PolygonalPath) (hΓ : Drawing Γ v P) (x : E → ZMod 2) :
    (∃ a : V → ZMod 2, ∀ e, x e = a (Γ e false) + a (Γ e true)) ↔
      ∀ f, Face v P f → (∑ e, ∑ s : Bool, if SideOnFace (P e) s f then x e else 0) = 0 := by
  obtain ⟨faces,edge,vertex⟩ := planeLocalStructure.2 Γ v P hΓ
  obtain ⟨F,pair⟩ := Disk.DrawingFacts.faces hΓ edge
  have test (f) (hf : Face v P f) (e b) : SideOnFace (P e) b f ↔ F e b = f := by
    constructor
    · exact Disk.DrawingFacts.sideUnique ((pair e).2 b).1 hf ((pair e).2 b).2
    · rintro rfl
      exact ((pair e).2 b).2
  have grad := planarGradients_aux_forward hΓ vertex (F := F) (fun e ↦ (pair e).1)
  constructor
  · rintro ⟨a,ha⟩ f hf
    simp only [test f hf, ha]
    exact grad a f
  intro even
  have residual (a : V → ZMod 2) (f) (hf : Face v P f) :
      (∑ e, ∑ b, if F e b = f then x e + (a (Γ e false) + a (Γ e true)) else 0) = 0 := by
    have hx := even f hf
    simp only [test f hf] at hx
    refine Eq.trans ?_ ((congrArg₂ (· + ·) hx (grad a f)).trans (add_zero _))
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    split <;> simp
  -- Grow a spanning forest implicitly. Joining two components permits a
  -- constant shift on one of them. A closing edge is forced by its cycle.
  have fit (T : Finset E) : ∃ a : V → ZMod 2, ∀ i ∈ T, x i = a (Γ i false) + a (Γ i true) := by
    induction T using Finset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | @insert e T out ih =>
      obtain ⟨a,ha⟩ := ih
      let X := ⋃ i ∈ T, locus (P i).parts
      let reach := fun q ↦ planarGradients_aux_reach X (v (Γ e true)) (v q)
      by_cases path : reach (Γ e false)
      · have z := planarGradients_aux_detect hΓ (fun i ↦ (pair i).2)
          (fun i ↦ x i + (a (Γ i false) + a (Γ i true))) (residual a) e T out
          (fun i hi ↦ by rw [ha i hi, CharTwo.add_self_eq_zero]) path
        refine ⟨a,fun i hi ↦ ?_⟩
        rcases Finset.mem_insert.mp hi with rfl | old
        · exact (add_eq_zero_iff_eq_neg.mp z).trans (CharTwo.neg_eq _)
        · exact ha i old
      · let d := x e + (a (Γ e false) + a (Γ e true))
        have start : reach (Γ e true) :=
          ⟨⟨0,fun _ ↦ v (Γ e true)⟩,rfl,rfl,by simp [locus, PlaneWall.PolygonalPath.parts]⟩
        refine ⟨fun q ↦ a q + if reach q then d else 0,fun i hi ↦ ?_⟩
        dsimp only
        rcases Finset.mem_insert.mp hi with eq | old
        · subst i
          rw [ite_eq_right path, ite_eq_left start, add_zero, ← add_assoc]
          dsimp [d]
          rw [add_left_comm, CharTwo.add_self_eq_zero, add_zero]
        have both : reach (Γ i false) ↔ reach (Γ i true) := by
          have sub : locus (P i).parts ⊆ X := fun _ hz ↦ Set.mem_iUnion₂.mpr ⟨i,old,hz⟩
          unfold reach
          rw [← (hΓ.2 i).1, ← (hΓ.2 i).2.1]
          exact planarGradients_aux_travel sub
        simp only [ha i old, both]
        rw [add_add_add_comm, CharTwo.add_self_eq_zero, add_zero]
  obtain ⟨a,ha⟩ := fit Finset.univ
  exact ⟨a,fun e ↦ ha e (Finset.mem_univ _)⟩

end GroupOptimization.DeltaModularIP
