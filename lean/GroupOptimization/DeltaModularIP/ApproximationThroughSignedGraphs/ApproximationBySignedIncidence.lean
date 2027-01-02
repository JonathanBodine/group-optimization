import GroupOptimization.DeltaModularIP.ApproximationThroughSignedGraphs.SpacesWithMuOneHelpers
import GroupOptimization.DeltaModularIP.ApproximationThroughSignedGraphs.SplittingDefect
import GroupOptimization.DeltaModularIP.ApproximationThroughSignedGraphs.TreeWithTUBranchesHelpers
import GroupOptimization.DeltaModularIP.Shared.Actual.Square
import GroupOptimization.DeltaModularIP.Shared.ForestCode.ForestStitch

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Matrix Module GroupSFM.Machine
open scoped Classical
open Approx

section Stars

open Shared Shared.StarRepair Shared.Subdivision
open Finset

variable {n m r : ℕ} (B : Matrix (Fin r) (Fin n) ℤ) (a z : Fin n → Fin m)

private theorem approximationBySignedIncidence_aux_sweep (Z : Finset (Fin m)) :
    let T := StarCode.sweep B a z Z m
    Disjoint T Z ∧ T.card ≤ defect (row B) (tension (ZMod 2) a z) ∧
    StarCode.failures B a z Z T = ∅ := by
  let L := row B
  let W := tension (ZMod 2) a z
  let Y := star a z
  let rem (T : Finset (Fin m)) := defect (proj L (domain Y T)) (proj W (domain Y T))
  have inv (j : ℕ) :
      let T := StarCode.sweep B a z Z j
      Disjoint T Z ∧ T.card + rem T ≤ defect L W ∧
        ((StarCode.failures B a z Z T).Nonempty → j = T.card) := by
    induction j with
    | zero =>
      simp only [StarCode.sweep, card_empty, zero_add]
      exact ⟨by simp, (Nat.le_add_right ..).trans (splittingDefect L W (domain Y ∅)), fun _ ↦ trivial⟩
    | succ j ih =>
      let T := StarCode.sweep B a z Z j
      obtain ⟨dis, size, live⟩ := ih
      change Disjoint T Z at dis
      change T.card + rem T ≤ defect L W at size
      rw [StarCode.sweep]
      dsimp only [StarCode.step]
      by_cases live' : (StarCode.failures B a z Z T).Nonempty
      · rw [dite_eq_left live']
        let v := (StarCode.failures B a z Z T).min' live'
        have hv : v ∈ StarCode.failures B a z Z T := min'_mem _ live'
        obtain ⟨out, fail⟩ := (mem_filter.mp hv).2
        obtain ⟨hz, ht⟩ := not_or.mp (mt mem_union.mpr out)
        have dirty := mt (StarCode.pass B a z (domain Y T) v) fail
        have bad : ¬ Exact (sect (proj L (domain Y T)) (localSet Y T v))
            (sect (proj W (domain Y T)) (localSet Y T v)) :=
          fun he ↦ dirty ((spacesWithMuOne_aux_exact _ _).mp he)
        have drop := splittingDefect (proj L (domain Y T)) (proj W (domain Y T)) (localSet Y T v)ᶜ
        have nz {E : Type} [Fintype E] (U : RationalSpace E) (V : BinarySpace E)
            (S : Set E) (bad : ¬ Exact (sect U S) (sect V S)) :
            defect (sect U Sᶜᶜ) (sect V Sᶜᶜ) ≠ 0 := by
          have h (X : Set E) (he : X = S) : defect (sect U X) (sect V X) ≠ 0 := by
            subst X
            exact bad
          have same := h Sᶜᶜ (compl_compl S)
          convert same using 2
        have failSection := nz _ _ _ bad
        have strict : rem (insert v T) < rem T := by
          obtain ⟨cap, loss⟩ := StarRepair.reindex Y T v L W
          have dec : (fun a b : Fin m ↦ Classical.propDecidable (a = b)) =
              (inferInstance : DecidableEq (Fin m)) := Subsingleton.elim ..
          rw [dec] at cap loss
          have eq : defect (proj (proj L (domain Y T)) (localSet Y T v)ᶜ)
              (proj (proj W (domain Y T)) (localSet Y T v)ᶜ) = rem (insert v T) := by
            unfold rem defect
            exact congrArg₂ (· + ·) loss (congrArg (fun t ↦ 2 * Nat.log 2 t) cap)
          rw [← eq]
          refine (Nat.lt_add_of_pos_right (Nat.pos_of_ne_zero failSection)).trans_le ?_
          unfold rem
          convert drop using 3
        refine ⟨Finset.disjoint_insert_left.mpr ⟨hz,dis⟩, ?_, ?_⟩
        · change (insert v T).card + rem (insert v T) ≤ _
          rw [card_insert_of_notMem ht]
          omega
        · intro _
          change j + 1 = (insert v T).card
          rw [card_insert_of_notMem ht, live live']
      rw [dite_eq_right live']
      exact ⟨dis, size, fun bad ↦ (live' bad).elim⟩
  obtain ⟨dis, size, live⟩ := inv m
  refine ⟨dis, (Nat.le_add_right ..).trans size, not_nonempty_iff_eq_empty.mp ?_⟩
  intro h
  obtain ⟨v, hv⟩ := h
  have ht := not_or.mp (mt mem_union.mpr (mem_filter.mp hv).2.1)
  have eq := live ⟨v,hv⟩
  have all := eq_univ_of_card _ (eq.symm.trans (Fintype.card_fin m).symm)
  exact ht.2 (all.symm ▸ mem_univ v)

open StarCode
open private mem_removed total_size from GroupOptimization.DeltaModularIP.Shared.StarCode.StarMachine

private theorem approximationBySignedIncidence_aux_passes
    (H : Matrix (Fin r) (Fin n) ℤ) (a z : Fin n → Fin m) (h : ℕ) :
    let A := sequence H a z m h
    (Pairwise fun i j ↦ Disjoint (A i) (A j)) ∧
    (∀ i, (A i).card ≤ defect (DeltaModularIP.row H) (tension (ZMod 2) a z)) ∧
      ∀ i, ∀ v ∉ removed A, accepts H (domain (star a z) (A i)) (star a z v) := by
  induction h with
  | zero => exact ⟨fun i ↦ Fin.elim0 i,fun i ↦ Fin.elim0 i,fun i ↦ Fin.elim0 i⟩
  | succ h ih =>
    let A := sequence H a z m h
    let T := sweep H a z (removed A) m
    obtain ⟨dis,bound,pass⟩ := approximationBySignedIncidence_aux_sweep H a z (removed A)
    let C : Fin (h+1) → Finset (Fin m) := Fin.cons T A
    have head : C 0 = T := Fin.cons_zero ..
    have tail (i : Fin h) : C i.succ = A i := Fin.cons_succ ..
    have sep (i : Fin h) : Disjoint T (A i) :=
      dis.mono_right (fun v hv ↦ mem_removed.mpr ⟨i,hv⟩)
    have sub : removed A ∪ T ⊆ removed C := by
      intro v hv
      apply mem_removed.mpr
      rcases mem_union.mp hv with old | fresh
      · obtain ⟨i,hi⟩ := mem_removed.mp old
        exact ⟨i.succ,by rwa [tail]⟩
      exact ⟨0,by rwa [head]⟩
    change (Pairwise fun i j ↦ Disjoint (C i) (C j)) ∧ (∀ i, (C i).card ≤ defect (DeltaModularIP.row H) (tension (ZMod 2) a z)) ∧
      ∀ i, ∀ v ∉ removed C, accepts H (domain (star a z) (C i)) (star a z v)
    refine ⟨?_,?_,?_⟩
    · intro i j ne
      cases i using Fin.cases with
      | zero =>
        cases j using Fin.cases with
        | zero => exact (ne rfl).elim
        | succ j => rw [head,tail]; exact sep j
      | succ i =>
        cases j using Fin.cases with
        | zero => rw [head,tail]; exact (sep i).symm
        | succ j =>
          rw [tail,tail]
          exact ih.1 (fun eq ↦ ne (congrArg Fin.succ eq))
    · intro i
      cases i using Fin.cases with
      | zero => rw [head]; exact bound
      | succ j => rw [tail]; exact ih.2.1 j
    intro i v hv
    have out : v ∉ removed A ∪ T := fun h ↦ hv (sub h)
    cases i using Fin.cases with
    | zero =>
      rw [head]
      by_contra ne
      have bad : v ∈ failures H a z (removed A) T := mem_filter.mpr ⟨mem_univ _,out,ne⟩
      change failures H a z (removed A) T = ∅ at pass
      rw [pass] at bad
      exact (notMem_empty v) bad
    | succ j =>
      rw [tail]
      exact ih.2.2 j v (fun h ↦ out (mem_union.mpr (Or.inl h)))

private theorem approximationBySignedIncidence_aux_charts
    (H : Matrix (Fin r) (Fin n) ℤ) (a z : Fin n → Fin m) (h : ℕ) :
    let A := sequence H a z m h
    Atlas (DeltaModularIP.row H) a z A (charts H a z A)
      (defect (DeltaModularIP.row H) (tension (ZMod 2) a z)) := by
  intro A
  obtain ⟨sep,small,good⟩ := approximationBySignedIncidence_aux_passes H a z h
  refine ⟨sep,small,total_size A small,?_,?_⟩
  · intro i v e
    by_cases hv : v ∈ removed A
    · simp [charts, StarCode.row,hv]
    by_cases hit : e ∈ star a z v
    · by_cases pos : positive H (domain (star a z) (A i)) (star a z v) e <;>
        simp [charts, StarCode.row,trial,hv,hit,pos]
    simp [charts, StarCode.row,trial,hv,hit]
  intro i Y
  rw [Binary.project,generated,Submodule.map_span]
  apply Submodule.span_le.mpr
  rintro _ ⟨_,⟨v,rfl⟩,rfl⟩
  by_cases hv : v ∈ removed A
  · simp [charts, StarCode.row,hv]
  simp only [charts, StarCode.row,ite_eq_right hv]
  exact good i v hv

private theorem approximationBySignedIncidence_aux_rounds (H : Graph (Fin n)) :
    let A := sequence B H.left H.right H.vertices 6
    let M := charts B H.left H.right A
    Atlas (DeltaModularIP.row B) H.left H.right A M (2 * H.β' (DeltaModularIP.row B)) ∧
      ∀ i, let Y := domain (star H.left H.right) (A i)
           dist (proj (DeltaModularIP.row B) Y) (proj (generated (M i)) Y) ≤
             13 * H.β' (DeltaModularIP.row B) := by
  intro A M
  let L := DeltaModularIP.row B
  let V := tension (ZMod 2) H.left H.right
  have bound : defect L V ≤ 2 * H.β' L := by
    rw [Graph.β', approximationBySignedIncidence_aux_cut, mul_add, defect, dsym_eq, dist_eq]
    exact Nat.add_le_add (Binary.codimSum_le_twice_distance _ _) le_rfl
  have h := approximationBySignedIncidence_aux_charts B H.left H.right 6
  have total := h.total.trans (Nat.mul_le_mul_left 6 bound)
  refine ⟨⟨h.apart, fun i ↦ (h.small i).trans bound, total, h.signs, h.inside⟩, ?_⟩
  intro i Y
  have close : Binary.distance (Saturation.modTwo L) V ≤ dist (bin L) H.cut := by
    rw [approximationBySignedIncidence_aux_cut]
    exact le_rfl
  have near := StarRepair.near H.left H.right L (D := μ L) le_rfl close
    (removed A) (M i) (h.signs i) Y (h.inside i)
  apply near.trans
  change H.β' L + (removed A).card ≤ 13 * H.β' L
  change (removed A).card ≤ 6 * (2 * H.β' L) at total
  omega

open GroupSFM GroupSFM.Machine

variable {Ω : Type} {E : Env Ω} {N m r : Ω → ℕ}
    {H : ∀ i, Matrix (Fin (r i)) (Fin (N i)) ℤ}
    {a z : ∀ i, Fin (N i) → Fin (m i)} {Z : ∀ i, Finset (Fin (m i))}

private theorem approximationBySignedIncidence_aux_sweepCode
    (src : SP E (fun i ↦ pack (H i) (a i) (z i)))
    (avoid : SP E (fun i ↦ .mask (Z i))) :
    SP E (fun i ↦ .mask (sweep (H i) (a i) (z i) (Z i) (m i))) := by
  let state := fun i ↦ sweep (H i) (a i) (z i) (Z i)
  have store : Storage E m (fun i t ↦ .mask (state i t)) (fun _ _ _ ↦ True) :=
    Storage.masks src.fst.idx_time
  have init : SP E (fun i ↦ .mask (state i 0)) := src.fst.empty
  refine src.fst.fold init store fun _ l _ current ↦ ?_
  exact stepCode current (failuresCode (src.pull l) (avoid.pull l) current)

private theorem approximationBySignedIncidence_aux_sequenceCode
    (src : SP E (fun i ↦ pack (H i) (a i) (z i))) (h : ℕ) :
    let A := fun i ↦ sequence (H i) (a i) (z i) (m i) h
    SP E (fun i ↦ .mask (removed (A i))) ∧ ∀ j : Fin h, SP E (fun i ↦ .mask (A i j)) := by
  induction h with
  | zero =>
    refine ⟨src.fst.empty.congr fun i ↦ ?_,fun j ↦ Fin.elim0 j⟩
    simp [removed]
  | succ h ih =>
    obtain ⟨old,each⟩ := ih
    have new := approximationBySignedIncidence_aux_sweepCode src old
    refine ⟨(unionCode new old).congr fun i ↦ ?_,?_⟩
    · simp only [StarCode.sequence, removed_cons]
    intro j
    cases j using Fin.cases with
    | zero => exact new
    | succ j => exact each j

private theorem approximationBySignedIncidence_aux_chartsCode
    (src : SP E (fun i ↦ pack (H i) (a i) (z i))) :
    let A := fun i ↦ sequence (H i) (a i) (z i) (m i) 6
    SP E (fun i ↦ .mask (removed (A i))) ∧
      ∀ j : Fin 6, SP E (fun i ↦ .mask (A i j)) ∧
        SP E (fun i ↦ makeChart (charts (H i) (a i) (z i) (A i) j)) := by
  obtain ⟨all,each⟩ := approximationBySignedIncidence_aux_sequenceCode src 6
  exact ⟨all,fun j ↦ ⟨each j,chartCode src (each j) all⟩⟩

private theorem approximationBySignedIncidence_aux_input {t : Ω → ℕ}
    {G : ∀ i, Graph (Fin (N i))} {R : ∀ i, Fin (t i) → IP.Fractions (N i)}
    (data : SP E (fun i ↦ (G i).liftInput (H i) (R i))) :
    SP E (fun i ↦ pack (H i) (G i).left (G i).right) := by
  have ends := data.snd.fst.snd
  have left : SP E (fun i ↦ Gain.Reading.Path.labels (G i).left) := by
    refine ends.len.vec fun _ l j ↦ ?_
    exact ((ends.pull l).get (i := fun a ↦ a.2) j).fst
  have right : SP E (fun i ↦ Gain.Reading.Path.labels (G i).right) := by
    refine ends.len.vec fun _ l j ↦ ?_
    exact ((ends.pull l).get (i := fun a ↦ a.2) j).snd
  exact data.snd.fst.fst.both (data.fst.both (left.both right))

end Stars

section FinalSelection

open Shared Shared.StarRepair Shared.Subdivision
open Shared.Gain.Reading (Simple grounded physical unit)
open Shared.Stable.Box (act)
open private entry from GroupOptimization.DeltaModularIP.Shared.Actual.Square
open Finset

variable {n p q b : ℕ} {H : Graph (Fin n)}
  {s : Fin p → Fin H.vertices} {Y : Matrix (Fin n) (Fin p) ℤ}

/-- Identify the retained, numbered columns with vertices of the original graph. -/
private theorem approximationBySignedIncidence_aux_identify (inj : Function.Injective s)
    (simple : ∀ e, Simple (Y e)) (hit : Actual.Exact H.left H.right s Y) :
    ∃ (P : H.Lift) (g : Fin p ≃ P.keep), (∀ i, (g i).val = s i) ∧
      ∀ i e, P.matrix (g i) e = Y e i := by
  have chooseSign (e : Fin n) (v : Fin H.vertices) :
      ∃ a : ℤˣ, ∀ i, s i = v → Y e i ≠ 0 → (a : ℤ) = Y e i := by
    by_cases h : ∃ i, s i = v ∧ Y e i ≠ 0
    · obtain ⟨i,rfl,hi⟩ := h
      obtain h|h := entry (simple e) hi
      · exact ⟨1,fun j hj _ ↦ inj hj ▸ h.symm⟩
      exact ⟨-1,fun j hj _ ↦ inj hj ▸ h.symm⟩
    exact ⟨1,fun i eq he ↦ False.elim (h ⟨i,eq,he⟩)⟩
  choose α ha using chooseSign
  let P : H.Lift := ⟨Set.range s,fun e ↦ α e (H.left e), fun e ↦ α e (H.right e)⟩
  let g : Fin p ≃ P.keep := Equiv.ofInjective s inj
  refine ⟨P,g,fun _ ↦ rfl,fun i e ↦ ?_⟩
  have law : Y e i ≠ 0 ↔ H.left e ≠ H.right e ∧ (H.left e = s i ∨ H.right e = s i) := hit e i
  change (if H.left e = H.right e then 0 else
    (if H.left e = s i then (α e (H.left e) : ℤ) else 0) +
    (if H.right e = s i then (α e (H.right e) : ℤ) else 0)) = _
  by_cases same : H.left e = H.right e
  · rw [ite_eq_left same]
    exact (not_ne_iff.mp fun h ↦ (law.mp h).1 same).symm
  rw [ite_eq_right same]
  by_cases hl : H.left e = s i
  · rw [ite_eq_left hl,ite_eq_right (show H.right e ≠ s i from fun eq ↦ same (hl.trans eq.symm)),add_zero]
    exact ha _ _ i hl.symm (law.mpr ⟨same,.inl hl⟩)
  rw [ite_eq_right hl,zero_add]
  split
  next hr => exact ha _ _ i hr.symm (law.mpr ⟨same,.inr hr⟩)
  next hr => exact (not_ne_iff.mp fun h ↦ (law.mp h).2.elim hl hr).symm

variable (P : H.Lift) (g : Fin p ≃ P.keep)

private theorem approximationBySignedIncidence_aux_root
    (labels : ∀ i, (g i).val = s i) (rows : ∀ i e, P.matrix (g i) e = Y e i)
    (hit : Actual.Exact H.left H.right s Y) (root : grounded Y) : P.Rooted := by
  let path := Relation.ReflTransGen (fun x y ↦ ∃ e, P.pairs.Joins e x y)
  let good (i : Fin p) := ∃ w f, path (g i) w ∧ Function.support (P.matrix.col f) = {w}
  let S := univ.filter good
  have all : S = univ := by
    by_contra ne
    obtain ⟨i,e,hi,he,next⟩ := root S ne
    apply hi
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    by_cases other : ∃ j, j ≠ i ∧ Y e j ≠ 0
    · obtain ⟨j,ne',hj⟩ := other
      obtain ⟨w,f,hw,hf⟩ := (mem_filter.mp (next j ne' hj)).2
      refine ⟨w,f,Relation.ReflTransGen.head ?_ hw,hf⟩
      have lt := (hit e i).mp he
      have rt := (hit e j).mp hj
      have iends : H.left e = (g i).val ∨ H.right e = (g i).val := by
        rw [labels]; exact lt.2
      have jends : H.left e = (g j).val ∨ H.right e = (g j).val := by
        rw [labels]; exact rt.2
      rcases iends with l|r <;> rcases jends with l'|r'
      · exact (ne' (g.injective (Subtype.ext (l'.symm.trans l)))).elim
      · exact ⟨⟨e,lt.1,l.symm ▸ (g i).property,r'.symm ▸ (g j).property⟩,
          Or.inl ⟨Subtype.ext l,Subtype.ext r'⟩⟩
      · exact ⟨⟨e,lt.1,l'.symm ▸ (g j).property,r.symm ▸ (g i).property⟩,
          Or.inr ⟨Subtype.ext l',Subtype.ext r⟩⟩
      exact (ne' (g.injective (Subtype.ext (r'.symm.trans r)))).elim
    refine ⟨g i,e,.refl,?_⟩
    ext u
    obtain ⟨j,rfl⟩ := g.surjective u
    change P.matrix (g j) e ≠ 0 ↔ g j = g i
    rw [rows,g.injective.eq_iff]
    exact ⟨fun h ↦ by_contra fun ne ↦ other ⟨j,ne,h⟩,fun eq ↦ eq.symm ▸ he⟩
  intro u
  obtain ⟨i,rfl⟩ := g.surjective u
  exact (mem_filter.mp (show i ∈ S from all.symm ▸ mem_univ i)).2

private theorem approximationBySignedIncidence_aux_pack
    (rows : ∀ i e, P.matrix (g i) e = Y e i)
    (pack : Stable.Clause.Packing (physical Y) q) : P.pairs.PackingAtMost q := by
  rintro ⟨C,negative,apart⟩
  let B (j : Fin (q + 1)) := univ.image (fun k ↦ g.symm ((C j).vertex k))
  have sep : Pairwise fun i j ↦ Disjoint (B i) (B j) := by
    intro i j ne
    apply Finset.disjoint_left.mpr
    intro u hi hj
    obtain ⟨v,_,rfl⟩ := mem_image.mp hi
    obtain ⟨w,_,eq⟩ := mem_image.mp hj
    exact Set.disjoint_left.mp (apart ne) ⟨v,rfl⟩ ⟨w,g.symm.injective eq⟩
  apply Nat.not_succ_le_self q
  refine pack B sep fun j bal ↦ ?_
  obtain ⟨c, hc⟩ := bal
  let χ (u : P.keep) : ℤˣ := if c (g.symm u) then 1 else -1
  have law (f : {f // P.Pair f}) (hl : g.symm (P.pairs.left f) ∈ B j)
      (hr : g.symm (P.pairs.right f) ∈ B j) :
      P.pairs.σ f = χ (P.pairs.left f) / χ (P.pairs.right f) := by
    let l := g.symm (P.pairs.left f)
    let r := g.symm (P.pairs.right f)
    have ne : l ≠ r := fun eq ↦ f.property.1 (congrArg Subtype.val (g.symm.injective eq))
    have signs (u : ℤˣ) : ∃ b : Bool, (u : ℤ) = act b 1 := by
      rcases Int.units_eq_one_or u with h|h
      · exact ⟨true,by simp [h,act]⟩
      exact ⟨false,by simp [h,act]⟩
    obtain ⟨a,ha⟩ := signs (P.ε f.val)
    obtain ⟨b,hb⟩ := signs (P.ε' f.val)
    have ban : (physical Y).ban (l,a) (r,b) := by
      refine ⟨ne,⟨f.val,true⟩,?_⟩
      funext i
      have left : H.left f.val = (g i).val ↔ i = l := by
        change (P.pairs.left f).val = _ ↔ _
        rw [← Subtype.ext_iff,g.eq_symm_apply,eq_comm]
      have right : H.right f.val = (g i).val ↔ i = r := by
        change (P.pairs.right f).val = _ ↔ _
        rw [← Subtype.ext_iff,g.eq_symm_apply,eq_comm]
      change Y f.val i = _
      rw [← rows]
      simp only [Graph.Lift.matrix,of_apply,ite_eq_right f.property.1,left,right,ha,hb,Pi.add_apply,unit]
    have opp : (c l == a) ≠ (c r == b) := hc (l,a) (r,b) hl hr ban
    have rule (x y a b : Bool) (h : (x == a) ≠ (y == b)) :
        -(act a (1 : ℤ) * act b 1) * (if y then 1 else -1) = (if x then 1 else -1) := by
      revert x y a b
      decide
    rw [eq_div_iff_mul_eq']
    apply Units.ext
    change ((-(P.ε f.val * P.ε' f.val) * χ (P.pairs.right f) : ℤˣ) : ℤ) = _
    simp only [Units.val_mul,Units.val_neg,ha,hb,χ,apply_ite Units.val,Units.val_one]
    exact rule _ _ _ _ opp
  let v := (C j).vertex
  have mem (k) : g.symm (v k) ∈ B j := mem_image_of_mem _ (mem_univ k)
  have eq (k) : P.pairs.σ ((C j).edge k) =
      χ (v k) / χ (v (SignedGraph.next k)) := by
    rcases (C j).follows k with ⟨l,r⟩|⟨l,r⟩
    · rw [law _ (l.symm ▸ mem k) (r.symm ▸ mem _),l,r]
    rw [law _ (l.symm ▸ mem _) (r.symm ▸ mem k),l,r]
    change χ (v _) / χ (v _) = _
    rcases Int.units_eq_one_or (χ (v k)) with h|h <;>
      rcases Int.units_eq_one_or (χ (v (SignedGraph.next k))) with t|t <;>
        simp [h,t]
  have succVal (i : Fin (C j).length) : (SignedGraph.next i).val =
      if i.val + 1 = (C j).length then 0 else i.val + 1 := by
    unfold SignedGraph.next
    dsimp
    split
    next h => rw [h,Nat.mod_self]
    exact Nat.mod_eq_of_lt (by omega)
  have inj : Function.Injective (@SignedGraph.next (C j).length) := by
    intro i k h
    have he := congrArg Fin.val h
    rw [succVal,succVal] at he
    apply Fin.ext
    split_ifs at he <;> omega
  let π := Equiv.ofBijective _ inj.bijective_of_finite
  have h := negative j
  unfold SignedGraph.Cycle.Unbalanced at h
  simp only [eq,prod_div_distrib] at h
  have shift := Equiv.prod_comp π (fun k ↦ χ (v k))
  change ∏ i, χ (v (SignedGraph.next i)) = ∏ i, χ (v i) at shift
  rw [shift,div_self'] at h
  exact (by decide : (1 : ℤˣ) ≠ -1) h

private theorem approximationBySignedIncidence_aux_solution
    {U : RationalSpace (Fin n)} {R : Fin b → IP.Fractions n} {t K : ℕ}
    (inj : Function.Injective s) (hit : Actual.Exact H.left H.right s Y)
    (ok : Actual.Solution U (Actual.listed R) Y t q) (small : t ≤ K) (limit : q ≤ K) :
    ∃ (P : H.Lift) (g : Fin p ≃ P.keep), (∀ i, (g i).val = s i) ∧
      (∀ i e, P.matrix (g i) e = Y e i) ∧ H.LiftOutput U R K P.output := by
  obtain ⟨P,g,labels,rows⟩ := approximationBySignedIncidence_aux_identify inj ok.simple hit
  have eq : row P.matrix = Actual.readings ℚ Y := by
    unfold row Actual.readings
    congr 1
    have h (i) : (overQ P.matrix).row (g i) = (Y.map (Int.castRingHom ℚ)).col i := by
      ext e
      simp [overQ,rows]
    ext w
    constructor
    · rintro ⟨u,rfl⟩
      obtain ⟨i,rfl⟩ := g.surjective u
      exact ⟨i,(h i).symm⟩
    rintro ⟨i,rfl⟩
    exact ⟨g i,h i⟩
  refine ⟨P,g,labels,rows,P,approximationBySignedIncidence_aux_root P g labels rows hit ok.root,
    ?_,?_,?_,?_,rfl⟩
  · have pack : Stable.Clause.Packing (physical Y) K :=
      fun B dis bad ↦ (ok.packing B dis bad).trans limit
    exact approximationBySignedIncidence_aux_pack P g rows pack
  · intro i
    have hr := ok.exactRelations (R i).val ⟨i,rfl⟩
    rw [← eq] at hr
    ext u
    exact Binary.mem_dual.mp hr _ (Submodule.subset_span ⟨u,rfl⟩)
  · rw [eq]
    exact ok.near.trans small
  rw [eq,μ_eq_rho]
  exact ok.cap.trans (Nat.pow_le_pow_right (by decide) limit)

private theorem approximationBySignedIncidence_aux_selection
    {U : RationalSpace (Fin n)} {R : Fin b → IP.Fractions n} {ω C : ℕ}
    (rels : ∀ i, (R i).val ∈ dual U)
    (width : ∀ i, (H.touched (R i).val).ncard ≤ ω)
    {S : Finset (Fin H.vertices)} (few : S.card ≤ 12 * H.β' U)
    {A : Matrix (Fin n) (Fin H.vertices) ℤ}
    (simple : ∀ e, Simple (A e))
    (support : ∀ e i, A e i ≠ 0 ↔ i ∉ S ∧ e ∈ star H.left H.right i)
    (close : dist U (Actual.readings ℚ A) ≤ C * H.β' U)
    (binary : Binary.distance (Actual.readings (ZMod 2) A)
      (tension (ZMod 2) H.left H.right) ≤ S.card)
    (sel : Actual.Retains A (Actual.keep A (Actual.listed R)) s) :
    let Y := A.submatrix id s
    ∃ (P : H.Lift) (g : Fin p ≃ P.keep), (∀ i, (g i).val = s i) ∧
      (∀ i e, P.matrix (g i) e = Y e i) ∧
      H.LiftOutput U R ((2*C + 13) * (ω + 1) * H.β' U) P.output := by
  have cmp : Binary.distance (bin U) (Actual.readings (ZMod 2) A) ≤
      dist (bin U) H.cut + 12 * H.β' U := by
    apply (Binary.distance_triangle _ H.cut _).trans
    refine Nat.add_le_add le_rfl ?_
    rw [Binary.distance_comm,approximationBySignedIncidence_aux_cut]
    exact binary.trans few
  have rank := Actual.compareRanks U A (D := μ U) le_rfl close cmp
  have sparse (r) (hr : r ∈ Actual.listed R) : r ∈ Binary.dual U ∧ Actual.thin A r ω := by
    obtain ⟨i,rfl⟩ := hr
    refine ⟨rels i,le_trans ((Actual.restrict (p := 0) _ _ _ _ support).1 _) ?_⟩
    have same : ↑(Actual.touches H.left H.right (R i).val) = H.touched (R i).val := by
      ext v
      simp [Actual.touches,Graph.touched,StarRepair.star,and_comm,eq_comm]
    rw [← Set.ncard_coe_finset,same]
    exact width i
  have ok := Actual.selectionSound A U _ simple close rank sparse s sel
  have hit := (Actual.restrict _ _ _ _ support).2 s ok.simple ok.root
  refine approximationBySignedIncidence_aux_solution sel.1 hit ok ?_ ?_ <;>
    unfold Graph.β' <;> ring_nf <;> omega

open GroupSFM GroupSFM.Machine

private theorem approximationBySignedIncidence_aux_output {Ω : Type} {E : Env Ω}
    {n p : Ω → ℕ} {G : ∀ i, Graph (Fin (n i))}
    {s : ∀ i, Fin (p i) → Fin (G i).vertices} {Y : ∀ i, Matrix (Fin (n i)) (Fin (p i)) ℤ}
    {P : ∀ i, (G i).Lift} {g : ∀ i, Fin (p i) ≃ (P i).keep}
    (count : SP E (fun i ↦ .idx (G i).vertices))
    (data : SP E (fun i ↦ Actual.result (s i) (Y i)))
    (labels : ∀ i j, (g i j).val = s i j)
    (rows : ∀ i j e, (P i).matrix (g i j) e = Y i e j) :
    SP E (fun i ↦ (P i).output) := by
  let m := fun i ↦ (G i).vertices
  let R (i : Machine.Steps m) (j : Fin (p i.1)) := s i.1 j = i.2
  have mem (i : Machine.Steps m) : (∃ j, R i j) ↔ i.2 ∈ (P i.1).keep := by
    constructor
    · rintro ⟨j,eq⟩
      exact ((labels i.1 j).trans eq) ▸ (g i.1 j).property
    intro h
    obtain ⟨j,hj⟩ := (g i.1).surjective ⟨i.2,h⟩
    exact ⟨j,(labels i.1 j).symm.trans (congrArg Subtype.val hj)⟩
  have mask : SP E (fun i ↦ .vec (m i) fun v ↦ .bit (decide (v ∈ (P i).keep))) := by
    refine count.vec fun _ l v ↦ ?_
    refine ((data.fst.pull l).len.any (R := R) ?_).iff mem
    intro _ r j
    exact (((data.fst.pull l).pull r).get (i := fun i ↦ i.2) j).eqFin (v.pull r)
  refine mask.both (count.vec fun F l v ↦ ?_)
  let C (i : Machine.Steps m) := i.2 ∈ (P i.1).keep
  have test : SP F (fun i ↦ .bit (decide (C i))) :=
    (mask.pull l).get (i := fun i ↦ i.2) v
  refine test.branch ?_ ?_
  · have x := (data.pull l).pull (F.on_lift C)
    have vertex := v.pull (F.on_lift C)
    have ex (i : Subtype C) : ∃ j, R i.val j := (mem _).mpr i.property
    have pos := x.fst.len.selectIndex (R := fun i j ↦ R i.val j) ex (by
      intro _ r j
      exact ((x.fst.pull r).get (i := fun i ↦ i.2) j).eqFin (vertex.pull r))
    refine (x.snd.get (i := fun i ↦ pick (ex i)) pos).congr fun i ↦ ?_
    have lab : g i.val.1 (pick (ex i)) = ⟨i.val.2,i.property⟩ :=
      Subtype.ext ((labels i.val.1 _).trans (pick_spec (ex i)))
    rw [dite_eq_left (show i.val.2 ∈ (P i.val.1).keep from i.property),← lab]
    exact congrArg Value.integerVector (funext fun e ↦ (rows _ _ e).symm)
  exact (Run.no _).congr fun i ↦ by simp [show i.val.2 ∉ (P i.val.1).keep from i.property]

private theorem approximationBySignedIncidence_aux_finish {Ω : Type} {E : Env Ω}
    {n b ω : Ω → ℕ} {G : ∀ i, Graph (Fin (n i))}
    {U : ∀ i, RationalSpace (Fin (n i))} {R : ∀ i, Fin (b i) → IP.Fractions (n i)}
    {S : ∀ i, Finset (Fin (G i).vertices)}
    {M : ∀ i, Fin (G i).vertices → Fin (n i) → ℚ} {C : ℕ}
    (rels : ∀ i j, (R i j).val ∈ dual (U i))
    (width : ∀ i j, ((G i).touched (R i j).val).ncard ≤ ω i)
    (len : SP E (fun i ↦ .idx (n i)))
    (count : SP E (fun i ↦ .idx (G i).vertices))
    (list : SP E (fun i ↦ Actual.listData (R i)))
    (code : SP E (fun i ↦ .vec (G i).vertices fun u ↦ .rats (M i u)))
    (few : ∀ i, (S i).card ≤ 12 * (G i).β' (U i))
    (signs : ∀ i, Marked (G i).left (G i).right (S i) (M i))
    (close : ∀ i, dist (U i) (generated (M i)) ≤ C * (G i).β' (U i)) :
    ∃ y, SP E y ∧ ∀ i, (G i).LiftOutput (U i) (R i)
      ((2*C + 13) * (ω i + 1) * (G i).β' (U i)) (y i) := by
  choose A simple shape span error cols using
    fun i ↦ Actual.realize _ _ _ _ (signs i)
  have tr : SP E (fun i ↦ .mat (overQ (A i))ᵀ) := by
    refine code.congr fun i ↦ ?_
    exact congrArg (fun f ↦ Value.vec (G i).vertices fun u ↦ .rats (f u)) (cols i).symm
  have raw : SP E (fun i ↦ Gain.Reading.raw (A i)) := by
    exact count.both (tr.transposed len)
  obtain ⟨p,s,sel,data⟩ := Actual.filterList raw list simple
  choose P g labels rows ok using fun i ↦
    approximationBySignedIncidence_aux_selection (rels i) (width i) (few i)
      (simple i) (shape i) (by rw [span i]; exact close i : dist (U i)
        (Actual.readings ℚ (A i)) ≤ C * (G i).β' (U i)) (error i) (sel i)
  exact ⟨_,approximationBySignedIncidence_aux_output count data labels rows,ok⟩

open GroupConstrainedIP GroupConstrainedIP.Certificates TrimodularIP.Program StarCode

private structure approximationBySignedIncidence_aux_task where
  n : ℕ
  r : ℕ
  m : ℕ
  B : Matrix (Fin r) (Fin n) ℤ
  H : Graph (Fin n)
  R : Fin m → IP.Fractions n
  ω : ℕ
  rels : ∀ i, (R i).val ∈ dual (DeltaModularIP.row B)
  width : ∀ i, (H.touched (R i).val).ncard ≤ ω

private def approximationBySignedIncidence_aux_merge (C : ℕ) : Prop :=
  ∀ {Ω : Type} {E : Env Ω} {n r : Ω → ℕ}
    {B : ∀ i, Matrix (Fin (r i)) (Fin (n i)) ℤ} {G : ∀ i, Graph (Fin (n i))}
    {A : ∀ i, Fin 6 → Finset (Fin (G i).vertices)}
    {M : ∀ i, Fin 6 → Fin (G i).vertices → Fin (n i) → ℚ},
    SP E (fun i ↦ pack (B i) (G i).left (G i).right) →
    (∀ j, SP E (fun i ↦ .mask (A i j)) ∧ SP E (fun i ↦ makeChart (M i j))) →
    (∀ i, Atlas (DeltaModularIP.row (B i)) (G i).left (G i).right (A i) (M i)
      (2 * (G i).β' (DeltaModularIP.row (B i)))) →
    ∃ Z : ∀ i, Fin (G i).vertices → Fin (n i) → ℚ,
      SP E (fun i ↦ makeChart (Z i)) ∧
      (∀ i, Marked (G i).left (G i).right (removed (A i)) (Z i)) ∧
      ∀ i, dist (DeltaModularIP.row (B i)) (generated (Z i)) ≤
        C * (G i).β' (DeltaModularIP.row (B i))

open Shared.ForestLift Shared.ForestCode

/-- Group three deletion sets in one barrier. The other two charts together
cover the common forest. The last chart is used on the complementary edges. -/
private def approximationBySignedIncidence_aux_group {m : ℕ} (A : Fin 6 → Finset (Fin m)) :
    Fin 4 → Finset (Fin m) :=
  ![A 0,A 1,A 2 ∪ A 3 ∪ A 4,A 5]

private theorem approximationBySignedIncidence_aux_cover {m : ℕ} (A : Fin 6 → Finset (Fin m)) :
    removed (approximationBySignedIncidence_aux_group A) = removed A := by
  ext v
  simp only [removed,mem_biUnion,mem_univ,true_and]
  simp [Fin.exists_fin_succ,approximationBySignedIncidence_aux_group,or_assoc]

private theorem approximationBySignedIncidence_aux_apart {m : ℕ} {A : Fin 6 → Finset (Fin m)}
    (h : Pairwise fun i j ↦ Disjoint (A i) (A j)) :
    Pairwise fun i j ↦ Disjoint (approximationBySignedIncidence_aux_group A i)
      (approximationBySignedIncidence_aux_group A j) := by
  intro i j ne
  fin_cases i <;> fin_cases j <;>
    simp [approximationBySignedIncidence_aux_group] at ne ⊢ <;>
    repeat' first | constructor | exact h (by decide)

private def approximationBySignedIncidence_aux_patch {m : ℕ} (J : Set (Fin n))
    (X Y : Fin m → Fin n → ℚ) (v : Fin m) (e : Fin n) := if e ∈ J then X v e else Y v e

private theorem approximationBySignedIncidence_aux_glue
    {L : RationalSpace (Fin n)} {C : ℕ}
    {A : Fin 6 → Finset (Fin H.vertices)}
    {M : Fin 6 → Fin H.vertices → Fin n → ℚ}
    {T : ForestLift.Tree (Fin H.vertices)} {J : Set (Fin n)}
    {X : Fin H.vertices → Fin n → ℚ}
    (trial : Atlas L H.left H.right A M (2 * H.β' L))
    (part : Sector H.left H.right (approximationBySignedIncidence_aux_group A) T J)
    (fixed : Fixed T (H.left ∘ (Subtype.val : J → Fin n)) (H.right ∘ Subtype.val)
      (fun e v ↦ X v e.val))
    (nearX : dist (proj L J) (generated (fun v (e : J) ↦ X v e.val)) ≤ C * H.β' L) :
    let Z := approximationBySignedIncidence_aux_patch J X (M 5)
    Marked H.left H.right (removed A) Z ∧
    dist L (generated Z) ≤ (53 + 2*C) * H.β' L := by
  intro Z
  have close : Binary.distance (Saturation.modTwo L) (tension (ZMod 2) H.left H.right) ≤
      dist (bin L) H.cut := by rw [approximationBySignedIncidence_aux_cut]; exact le_rfl
  have other := StarRepair.near _ _ L (D := μ L) le_rfl close _ _ (trial.signs 5) Jᶜ
    (inside_on (trial.inside 5) part.rest)
  rw [restricted] at other
  have separate := part.split
  have left := (part.mark _).mp fixed
  rw [approximationBySignedIncidence_aux_cover] at left separate
  obtain ⟨sign,space⟩ := patch_sides separate left (signed_on (trial.signs 5) Jᶜ)
    Z (fun _ e ↦ ite_eq_left e.property) (fun _ e ↦ ite_eq_right e.property)
  refine ⟨sign,?_⟩
  rw [space,dist_eq]
  apply (ForestLift.combine _ _ _ _).trans
  have split := thinCut _ _ L (D := μ L) le_rfl close _ _ separate
  apply (Nat.add_le_add split (Nat.add_le_add (Nat.mul_le_mul_left 2 nearX)
    (Nat.mul_le_mul_left 2 other))).trans
  have bound := trial.total
  change 2 * (removed A).card + 3 * H.β' L +
      (2 * (C * H.β' L) + 2 * (H.β' L + (removed A).card)) ≤ _
  rw [add_mul, mul_assoc 2 C]
  omega

private theorem approximationBySignedIncidence_aux_patchCode
    {Ω : Type} {E : Env Ω} {n m : Ω → ℕ} {J : ∀ i, Set (Fin (n i))}
    {X Y : ∀ i, Fin (m i) → Fin (n i) → ℚ}
    (mask : SP E (fun i ↦ .mask (J i).toFinset))
    (left : SP E (fun i ↦ makeChart (X i))) (right : SP E (fun i ↦ makeChart (Y i))) :
    SP E (fun i ↦ makeChart (approximationBySignedIncidence_aux_patch (J i) (X i) (Y i))) := by
  refine left.len.vec fun _ l v ↦ ?_
  have x := (left.pull l).get (i := fun i ↦ i.2) v
  have y := (right.pull l).get (i := fun i ↦ i.2) v
  refine (mask.len.pull l).vector fun _ k e ↦ ?_
  have inside := (mask.pull (k.trans l)).mem e
  refine (inside.ite ((x.pull k).entry e) ((y.pull k).entry e)).congr fun i ↦ ?_
  by_cases h : i.2 ∈ J i.1.1 <;> simp [approximationBySignedIncidence_aux_patch,h]

private def approximationBySignedIncidence_aux_subchart {m : ℕ}
    (M : Fin 6 → Fin m → Fin n → ℚ) : Fin 4 → Fin m → Fin n → ℚ :=
  ![M 0,M 1,M 2,M 5]

private theorem approximationBySignedIncidence_aux_subatlas
    {L : RationalSpace (Fin n)}
    {A : Fin 6 → Finset (Fin H.vertices)}
    {M : Fin 6 → Fin H.vertices → Fin n → ℚ}
    (h : Atlas L H.left H.right A M (2 * H.β' L)) :
    Atlas L H.left H.right (approximationBySignedIncidence_aux_group A)
      (approximationBySignedIncidence_aux_subchart M) (6 * H.β' L) := by
  refine ⟨approximationBySignedIncidence_aux_apart h.apart,?_,?_,?_,?_⟩
  · have sum := (card_union_le (A 2 ∪ A 3) (A 4)).trans
      (Nat.add_le_add (card_union_le _ _) le_rfl)
    have bound := h.small
    intro j
    fin_cases j
    · exact (bound 0).trans (by omega)
    · exact (bound 1).trans (by omega)
    · exact sum.trans ((Nat.add_le_add (Nat.add_le_add (bound 2) (bound 3)) (bound 4)).trans
        (by omega))
    exact (bound 5).trans (by omega)
  · rw [approximationBySignedIncidence_aux_cover]
    exact h.total.trans (by omega)
  · rw [approximationBySignedIncidence_aux_cover]
    intro j
    fin_cases j
    · exact h.signs 0
    · exact h.signs 1
    · exact h.signs 2
    exact h.signs 5
  intro j
  fin_cases j
  · exact h.inside 0
  · exact h.inside 1
  · refine inside_on (h.inside 2) ?_
    exact fun _ he v hv ↦ he v (mem_union.mpr (.inl (mem_union.mpr (.inl hv))))
  exact h.inside 5

open private charged old_mem sup_cost correction_cost from GroupOptimization.DeltaModularIP.Shared.ForestLift.ForestRegions

private theorem approximationBySignedIncidence_aux_rank {V E : Type} [Fintype V]
    {T : ForestLift.Tree V} {d : ℕ} (C : ForestLift.Charts T E) (B : E → V → ℚ)
    (cost : Charges C B d) (K : Finset V) (a : V → ℚ) (x y : E → ℚ)
    (err : ∀ e i, C.R e i →
      C.fresh a x y e - C.old i e ∈ correction T K a ⊔ correction T K (C.A i)) :
    finrank ℚ (colSpan (C.fresh a x y - B)) ≤ 2 * (2*K.card + d) := by
  let U (i : View) := (correction T K a ⊔ correction T K (C.A i)) ⊔ charged C B i
  have size (i : View) : finrank ℚ (U i) ≤ 2*K.card + d := by
    rw [two_mul]
    exact (sup_cost _ _).trans (Nat.add_le_add ((sup_cost _ _).trans
      (Nat.add_le_add (correction_cost T K a) (correction_cost T K (C.A i)))) (cost i))
  have inc (e : E) (i : View) (hi : C.R e i) : (C.fresh a x y - B) e ∈ U i := by
    change C.fresh a x y e - B e ∈ _
    rw [← sub_add_sub_cancel _ (C.old i e) _]
    exact Submodule.add_mem _ (Submodule.mem_sup_left (err e i hi))
      (Submodule.mem_sup_right (old_mem C B e i hi))
  have sub : colSpan (C.fresh a x y - B) ≤ U 0 ⊔ U 1 := by
    apply Submodule.span_le.mpr
    rintro _ ⟨e,rfl⟩
    rcases C.seen e with ⟨h,_⟩|⟨h,_⟩|⟨h,_⟩
    · exact Submodule.mem_sup_left (inc e 0 h)
    · exact Submodule.mem_sup_left (inc e 0 h)
    exact Submodule.mem_sup_right (inc e 1 h)
  rw [two_mul]
  exact (Submodule.finrank_mono sub).trans ((sup_cost _ _).trans (Nat.add_le_add (size 0) (size 1)))

section MarkedPaths

variable {V E : Type} {T : ForestLift.Tree V}

/-- The endpoints below an edge in a chosen set of paths. Nonempty sets of
this form are nested or disjoint. -/
private def approximationBySignedIncidence_aux_below (T : ForestLift.Tree V) (F : Finset V)
    (t : V) := F.filter fun v ↦ t ∈ T.P v

private theorem approximationBySignedIncidence_aux_nested {F : Finset V} {s t : V}
    (eq : approximationBySignedIncidence_aux_below T F t =
      approximationBySignedIncidence_aux_below T F s)
    (live : (approximationBySignedIncidence_aux_below T F t).Nonempty)
    (ht : T.ht t ≤ T.ht s) : t ∈ T.P s := by
  obtain ⟨v,hv⟩ := live
  have tv := (mem_filter.mp hv).2
  rw [eq] at hv
  exact T.chain tv (mem_filter.mp hv).2 ht

private theorem approximationBySignedIncidence_aux_count [Fintype V] (T : ForestLift.Tree V)
    (F : Finset V) :
    (univ.image (approximationBySignedIncidence_aux_below T F)).card ≤ 2 * F.card + 1 := by
  induction F using Finset.induction_on with
  | empty =>
    simp only [card_empty,mul_zero,zero_add]
    exact card_le_one.mpr (by simp [approximationBySignedIncidence_aux_below])
  | @insert u F hu ih =>
    let p := approximationBySignedIncidence_aux_below T F
    let a := univ.filter fun t ↦ t ∈ T.P u
    let b := univ.filter fun t ↦ t ∉ T.P u
    let X := a.image p
    let Y := b.image p
    have cov : X ∪ Y ⊆ univ.image p := union_subset
      (image_subset_image (subset_univ _)) (image_subset_image (subset_univ _))
    have overlap : (X ∩ Y).card ≤ 2 := by
      have uniq {L K : Finset V} (hl : L ∈ X ∩ Y) (hk : K ∈ X ∩ Y)
          (l : L.Nonempty) (k : K.Nonempty) : L = K := by
        obtain ⟨l₁,l₂⟩ := mem_inter.mp hl
        obtain ⟨k₁,k₂⟩ := mem_inter.mp hk
        obtain ⟨x,hx,rfl⟩ := mem_image.mp l₁
        obtain ⟨y,hy,rfl⟩ := mem_image.mp k₁
        have xu := (mem_filter.mp hx).2
        have yu := (mem_filter.mp hy).2
        have step {x y} (xu : x ∈ T.P u) (yu : y ∈ T.P u) (low : T.ht x ≤ T.ht y)
            (out : p x ∈ Y) (hit : (p y).Nonempty) : p x = p y := by
          obtain ⟨s,hs,eq⟩ := mem_image.mp out
          obtain ⟨w,hw⟩ := hit
          have yw := (mem_filter.mp hw).2
          have xy := T.chain xu yu low
          have xw : w ∈ p x := mem_filter.mpr ⟨(mem_filter.mp hw).1,T.nested yw xy⟩
          have sw := (mem_filter.mp (show w ∈ p s from eq.symm ▸ xw)).2
          have sy : T.ht y < T.ht s := by
            by_contra! le
            exact (mem_filter.mp hs).2 (T.nested yu (T.chain sw yw le))
          have ys := T.chain yw sw sy.le
          apply Finset.Subset.antisymm
          · intro v hv
            have sh : v ∈ p s := eq.symm ▸ hv
            obtain ⟨vf,sv⟩ := mem_filter.mp sh
            exact mem_filter.mpr ⟨vf,T.nested sv ys⟩
          intro v hv
          obtain ⟨vf,yv⟩ := mem_filter.mp hv
          exact mem_filter.mpr ⟨vf,T.nested yv (T.chain xu yu low)⟩
        rcases le_total (T.ht x) (T.ht y) with le|le
        · exact step xu yu le l₂ k
        exact (step yu xu le k₂ l).symm
      have one : ((X ∩ Y).erase ∅).card ≤ 1 := by
        apply card_le_one.mpr
        intro L hL K hK
        exact uniq (mem_erase.mp hL).2 (mem_erase.mp hK).2
          (nonempty_iff_ne_empty.mpr (mem_erase.mp hL).1)
          (nonempty_iff_ne_empty.mpr (mem_erase.mp hK).1)
      by_cases h : ∅ ∈ X ∩ Y
      · have := card_erase_add_one h
        omega
      rw [erase_eq_of_notMem h] at one
      omega
    have sub : univ.image (approximationBySignedIncidence_aux_below T (insert u F)) ⊆
        X.image (insert u) ∪ Y := by
      intro S hS
      obtain ⟨t,_,rfl⟩ := mem_image.mp hS
      by_cases h : t ∈ T.P u
      · exact mem_union.mpr (.inl (mem_image.mpr ⟨p t,
          mem_image_of_mem p (mem_filter.mpr ⟨mem_univ _,h⟩),
          by simp [approximationBySignedIncidence_aux_below,filter_insert,p,h]⟩))
      exact mem_union.mpr (.inr (mem_image.mpr ⟨t,mem_filter.mpr ⟨mem_univ _,h⟩,
        by simp [approximationBySignedIncidence_aux_below,filter_insert,p,h]⟩))
    refine (card_le_card sub).trans ((card_union_le _ _).trans
      ((Nat.add_le_add card_image_le le_rfl).trans ?_))
    have := (card_le_card cov).trans ih
    have := card_union_add_card_inter X Y
    rw [card_insert_of_notMem hu]
    omega

private def approximationBySignedIncidence_aux_bits (C : ForestLift.Charts T E) (t : V) :
    View → Bool := fun i ↦ decide (C.A i t = 1)

private theorem approximationBySignedIncidence_aux_signs (C : ForestLift.Charts T E)
    {s t : V} (h : approximationBySignedIncidence_aux_bits C t =
      approximationBySignedIncidence_aux_bits C s) (i : View) : C.A i t = C.A i s := by
  have hi : C.A i t = 1 ↔ C.A i s = 1 := by
    have hh := congrFun h i
    change decide (C.A i t = 1) = decide (C.A i s = 1) at hh
    exact ⟨fun e ↦ of_decide_eq_true (hh.symm.trans (decide_eq_true e)),
      fun e ↦ of_decide_eq_true (hh.trans (decide_eq_true e))⟩
  by_cases a : C.A i t = 1
  · exact a.trans (hi.mp a).symm
  exact ((C.signed i t).resolve_left a).trans ((C.signed i s).resolve_left (mt hi.mpr a)).symm

/-- Select a column basis for each difference. It suffices to remember the
endpoints of those columns when comparing rows. -/
private theorem approximationBySignedIncidence_aux_bases [Fintype V] [Fintype E]
    (C : ForestLift.Charts T E) {d : ℕ} (close : C.Close d) :
    ∃ F : Finset V, F.card ≤ 18*d ∧
      (∀ t, approximationBySignedIncidence_aux_below T F t = ∅ → ∀ i j e, C.gap i j e t = 0) ∧
      ∀ t s, approximationBySignedIncidence_aux_below T F t =
          approximationBySignedIncidence_aux_below T F s →
        approximationBySignedIncidence_aux_bits C t = approximationBySignedIncidence_aux_bits C s →
        ∀ i j e, C.gap i j e t = C.gap i j e s := by
  have basis (ij : View × View) :
      ∃ B : Finset E, B.card ≤ d ∧ ∀ e, C.gap ij.1 ij.2 e ∈
        Submodule.span ℚ (C.gap ij.1 ij.2 '' (B : Set E)) := by
    let f := C.gap ij.1 ij.2
    obtain ⟨B,_,_,spans,ind⟩ := exists_linearIndepOn_extension
      (linearIndepOn_empty ℚ f) (Set.empty_subset Set.univ)
    refine ⟨B.toFinset,?_,?_⟩
    · have hi : LinearIndependent ℚ (f ∘ (Subtype.val : B → E)) := ind
      rw [Set.toFinset_card,← finrank_span_eq_card hi,Set.range_comp,Subtype.range_coe]
      exact (Submodule.finrank_mono (Submodule.span_mono (Set.image_subset_range f B))).trans
        (close ij.1 ij.2)
    rw [Set.coe_toFinset]
    exact fun e ↦ spans (Set.mem_image_of_mem f (Set.mem_univ e))
  choose B small span using basis
  let S := univ.biUnion B
  let F := S.image C.u ∪ S.image C.v
  have size : S.card ≤ 9*d := by
    simpa [View] using card_biUnion_le_card_mul univ B d (fun i _ ↦ small i)
  have both (i j : View) (e : E) (h : e ∈ B (i,j)) : C.u e ∈ F ∧ C.v e ∈ F := by
    have he : e ∈ S := mem_biUnion.mpr ⟨(i,j),mem_univ _,h⟩
    exact ⟨mem_union_left _ (mem_image_of_mem _ he),mem_union_right _ (mem_image_of_mem _ he)⟩
  refine ⟨F,((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)).trans
    (by omega),?_,?_⟩
  · intro t empty i j e
    have off (v) (h : v ∈ F) : t ∉ T.P v := fun ht ↦
      notMem_empty v (empty ▸ (show v ∈ approximationBySignedIncidence_aux_below T F t
        from mem_filter.mpr ⟨h,ht⟩))
    let f : (V → ℚ) →ₗ[ℚ] ℚ := LinearMap.proj t
    apply LinearMap.mem_ker.mp (show C.gap i j e ∈ LinearMap.ker f from ?_)
    refine Submodule.span_le.mpr ?_ (span (i,j) e)
    rintro _ ⟨a,ha,rfl⟩
    apply LinearMap.mem_ker.mpr
    obtain ⟨l,r⟩ := both i j a ha
    simp [f,ForestLift.Charts.gap,delta,ForestLift.column,term,mark,off _ l,off _ r,
      ite_apply]
  intro t s eq signs i j e
  have same (v) (h : v ∈ F) : t ∈ T.P v ↔ s ∈ T.P v := by
    have q := Finset.ext_iff.mp eq v
    simpa [approximationBySignedIncidence_aux_below,h] using q
  let f := (LinearMap.proj t : (V → ℚ) →ₗ[ℚ] ℚ) - (LinearMap.proj s : (V → ℚ) →ₗ[ℚ] ℚ)
  apply sub_eq_zero.mp
  apply LinearMap.mem_ker.mp (show C.gap i j e ∈ LinearMap.ker f from ?_)
  refine Submodule.span_le.mpr ?_ (span (i,j) e)
  rintro _ ⟨a,ha,rfl⟩
  apply LinearMap.mem_ker.mpr
  obtain ⟨l,r⟩ := both i j a ha
  simp [f,ForestLift.Charts.gap,delta,ForestLift.column,term,mark,same _ l,same _ r,
    approximationBySignedIncidence_aux_signs C signs,ite_apply]

private theorem approximationBySignedIncidence_aux_dispute
    {a b : View → ℚ} {R : View → Prop}
    (ha : ∀ i, polarity (a i)) (hb : ∀ i, polarity (b i))
    (diff : ∃ i, R i ∧ ∃ j, R j ∧ a i ≠ a j)
    (same : ∃ r, R r ∧ a r = b r)
    {y y' : ℚ} (hy : y = y' ∨ y = 1 ∧ y' = 0)
    (eq : ∀ i, R i → ∀ j, R j →
      (a i * 1 + b i * y) - (a j * 1 + b j * y) =
      (a i * 0 + b i * y') - (a j * 0 + b j * y')) : False := by
  obtain ⟨i,hi,j,hj,ne⟩ := diff
  rcases hy with h|⟨h,h'⟩
  · subst y'
    exact ne (by linarith only [eq i hi j hj])
  obtain ⟨r,hr,e⟩ := same
  have constant (k : View) (hk : R k) : a k = a r := by
    have z := eq k hk r hr
    rw [h,h',← e] at z
    rcases ha k with u|u <;> rcases hb k with v|v <;> rcases ha r with w|w <;>
      linarith only [z,u,v,w]
  exact ne ((constant _ hi).trans (constant _ hj).symm)

private theorem approximationBySignedIncidence_aux_side
    {a b : View → ℚ} {R : View → Prop} {x y : V} {t s : V}
    (ha : ∀ i, polarity (a i)) (hb : ∀ i, polarity (b i))
    (diff : ∃ i, R i ∧ ∃ j, R j ∧ a i ≠ a j)
    (same : ∃ r, R r ∧ a r = b r) (ht : t ∈ T.P x)
    (cmp : t ∈ T.P s ∨ s ∈ T.P t ∨ ∀ v, s ∉ T.P v)
    (eq : ∀ i, R i → ∀ j, R j →
      (a i * mark (T.P x) t + b i * mark (T.P y) t) -
        (a j * mark (T.P x) t + b j * mark (T.P y) t) =
      (a i * mark (T.P x) s + b i * mark (T.P y) s) -
        (a j * mark (T.P x) s + b j * mark (T.P y) s)) : s ∈ T.P x := by
  by_contra hs
  have hy : mark (T.P y) t = mark (T.P y) s ∨
      mark (T.P y) t = 1 ∧ mark (T.P y) s = 0 := by
    by_cases h : s ∈ T.P y
    · have anc := cmp.resolve_right (fun h0 ↦ h0.elim (fun ht' ↦ hs (T.nested ht ht')) (fun dead ↦ dead y h))
      simp [mark,h,T.nested h anc]
    by_cases g : t ∈ T.P y <;> simp [mark,g,h]
  simp only [mark,ite_eq_left ht,ite_eq_right hs] at eq
  exact approximationBySignedIncidence_aux_dispute ha hb diff same hy eq

private theorem approximationBySignedIncidence_aux_arm
    {a b : View → ℚ} {R : View → Prop} {x y : V} {t s : V}
    (diff : ∃ i, R i ∧ ∃ j, R j ∧ a i ≠ a j)
    (opp : ∀ i, b i = -a i) (ht : t ∈ T.arm x y)
    (eq : ∀ i, R i → ∀ j, R j →
      (a i * mark (T.P x) t + b i * mark (T.P y) t) -
        (a j * mark (T.P x) t + b j * mark (T.P y) t) =
      (a i * mark (T.P x) s + b i * mark (T.P y) s) -
        (a j * mark (T.P x) s + b j * mark (T.P y) s)) : s ∈ T.arm x y := by
  obtain ⟨i,hi,j,hj,ne⟩ := diff
  have e := eq i hi j hj
  rw [opp,opp] at e
  by_cases hx : s ∈ T.P x <;> by_cases hy : s ∈ T.P y
  · simp [mark,ht.1,ht.2,hx,hy] at e
    exact (ne (by linarith only [e])).elim
  · exact ⟨hx,hy⟩
  all_goals
    simp only [mark,ite_eq_left ht.1,ite_eq_right ht.2, hx,hy,ite_true,ite_false] at e
    exact (ne (by linarith only [e])).elim

private def approximationBySignedIncidence_aux_class (C : ForestLift.Charts T E)
    (F : Finset V) (S : Set V) : Prop :=
  ∀ t ∈ S, (approximationBySignedIncidence_aux_below T F t).Nonempty ∧
    ∀ s, approximationBySignedIncidence_aux_below T F t =
        approximationBySignedIncidence_aux_below T F s →
      approximationBySignedIncidence_aux_bits C t = approximationBySignedIncidence_aux_bits C s →
      s ∈ S

private theorem approximationBySignedIncidence_aux_classify
    (C : ForestLift.Charts T E) (F : Finset V)
    (root : ∃ o, T.P o = ∅)
    (zero : ∀ t, approximationBySignedIncidence_aux_below T F t = ∅ →
      ∀ i j e, C.gap i j e t = 0)
    (same : ∀ t s, approximationBySignedIncidence_aux_below T F t =
          approximationBySignedIncidence_aux_below T F s →
        approximationBySignedIncidence_aux_bits C t = approximationBySignedIncidence_aux_bits C s →
        ∀ i j e, C.gap i j e t = C.gap i j e s)
    (e : E) (x y : V) (b c : View → ℚ) (left : ∀ i, polarity (b i))
    (right : ∀ i, polarity (c i)) (missing : (∀ i, C.R e i) ∨ b = c)
    (rep : ∀ i j, C.R e i → C.R e j → C.gap i j e =
      ForestLift.column T (C.A i) x y (b i) (c i) -
      ForestLift.column T (C.A j) x y (b j) (c j)) :
    approximationBySignedIncidence_aux_class C F
      ((if opposite (C.R e) b c then T.arm x y else T.P x) ∩ disagree C.A b (C.R e)) := by
  rintro t ⟨hit,diff⟩
  let a := fun i ↦ C.A i t * b i
  let z := fun i ↦ C.A i t * c i
  have transfer (s : V) (cmp : t ∈ T.P s ∨ s ∈ T.P t ∨ ∀ v, s ∉ T.P v)
      (sign : (∀ i, C.A i t = C.A i s) ∨ ∀ v, s ∉ T.P v)
      (h : ∀ i j, C.gap i j e t = C.gap i j e s) :
      s ∈ (if opposite (C.R e) b c then T.arm x y else T.P x) := by
    have eq (i) (hi : C.R e i) (j) (hj : C.R e j) :
        (a i * mark (T.P x) t + z i * mark (T.P y) t) -
        (a j * mark (T.P x) t + z j * mark (T.P y) t) =
        (a i * mark (T.P x) s + z i * mark (T.P y) s) -
        (a j * mark (T.P x) s + z j * mark (T.P y) s) := by
      have val := h i j
      rw [rep i j hi hj] at val
      rcases sign with sign|off
      · simpa only [ForestLift.column,term,a,z,Pi.sub_apply,Pi.add_apply,← sign] using val
      simpa [ForestLift.column,term,a,z,mark,off] using val
    by_cases opp : opposite (C.R e) b c
    · rw [ite_eq_left opp] at hit ⊢
      exact approximationBySignedIncidence_aux_arm (a := a) (b := z) diff
        (fun i ↦ by simp [z,a,opp.2]) hit eq
    rw [ite_eq_right opp] at hit ⊢
    have agree : ∃ r, C.R e r ∧ a r = z r := by
      rcases missing with all|equal
      · by_contra! no
        apply opp
        refine ⟨all,fun i ↦ ?_⟩
        have ne : b i ≠ c i := fun h ↦ no i (all i) (by simp [a,z,h])
        rcases left i with f|f <;> rcases right i with g|g <;> simp [f,g] at ne ⊢
      obtain ⟨i,hi,_⟩ := diff
      exact ⟨i,hi,by simp [a,z,equal]⟩
    have mul {p q : ℚ} (hp : polarity p) (hq : polarity q) : polarity (p*q) := by
      rcases hp with rfl|rfl <;> rcases hq with rfl|rfl <;> norm_num [polarity]
    exact approximationBySignedIncidence_aux_side (a := a) (b := z)
      (fun i ↦ mul (C.signed i t) (left i)) (fun i ↦ mul (C.signed i t) (right i))
      diff agree hit cmp eq
  have nonempty : (approximationBySignedIncidence_aux_below T F t).Nonempty := by
    by_contra! nil
    obtain ⟨o,ho⟩ := root
    have dead (v) : o ∉ T.P v := fun h ↦ by simpa [ho] using T.active h
    have h := transfer o (.inr (.inr dead)) (.inr dead) fun i j ↦ by
      rw [zero t nil]
      simp [ForestLift.Charts.gap,delta,ForestLift.column,term,mark,dead,ite_apply]
    split at h
    · exact dead x h.1
    exact dead x h
  refine ⟨nonempty,fun s eq bits ↦ ?_⟩
  have signs := approximationBySignedIncidence_aux_signs C bits
  have cmp : t ∈ T.P s ∨ s ∈ T.P t := by
    rcases le_total (T.ht t) (T.ht s) with le|le
    · exact .inl (approximationBySignedIncidence_aux_nested eq nonempty le)
    exact .inr (approximationBySignedIncidence_aux_nested eq.symm (eq ▸ nonempty) le)
  refine ⟨transfer s (cmp.imp_right Or.inl) (.inl signs) (fun i j ↦ same t s eq bits i j e),?_⟩
  obtain ⟨i,hi,j,hj,ne⟩ := diff
  exact ⟨i,hi,j,hj,by rwa [← signs,← signs]⟩

private theorem approximationBySignedIncidence_aux_endpoints [Fintype V]
    (C : ForestLift.Charts T E) (F : Finset V) :
    ∃ K : Finset V, K.card ≤ 48 * F.card ∧
      ∀ S : Set V, approximationBySignedIncidence_aux_class C F S →
        ∀ t, limits T S t → t ∈ K := by
  let below := approximationBySignedIncidence_aux_below T F
  let bits := approximationBySignedIncidence_aux_bits C
  let code (v : V) := (below v,bits v)
  let I := (univ.image below).erase ∅
  let B := I ×ˢ (univ : Finset (View → Bool))
  have count : I.card ≤ 3 * F.card := by
    by_cases h : F = ∅
    · subst F
      have e : I = ∅ := by
        ext u
        simp [I,below,approximationBySignedIncidence_aux_below,eq_comm]
        exact fun h _ ↦ h
      simp [e]
    have n : 0 < F.card := card_pos.mpr (nonempty_iff_ne_empty.mpr h)
    exact ((card_le_card (erase_subset ∅ _)).trans
      (approximationBySignedIncidence_aux_count T F)).trans (by omega)
  have amount : B.card ≤ 24 * F.card := by
    have eight : (univ : Finset (View → Bool)).card = 8 := by
      simp [View]
    unfold B
    rw [card_product,eight]
    omega
  let fiber (k : Finset V × (View → Bool)) := {v | code v = k}
  have pair (k : Finset V × (View → Bool)) :
      ∃ Y : Finset V, Y.card ≤ 2 ∧ (k.1.Nonempty →
        ∀ t, limits T (fiber k) t → t ∈ Y) := by
    by_cases h : (fiber k).Nonempty
    · obtain ⟨a,ha,high⟩ := Set.exists_max_image (fiber k) T.ht (Set.toFinite _) h
      obtain ⟨b,hb,low⟩ := Set.exists_min_image (fiber k) T.ht (Set.toFinite _) h
      by_cases good : k.1.Nonempty
      · have uniq {u v : V} (hu : u ∈ fiber k) (hv : v ∈ fiber k)
            (le : T.ht u ≤ T.ht v) (ge : T.ht v ≤ T.ht u) : u = v := by
          have left : below u = k.1 := congrArg Prod.fst (show code u = k from hu)
          have right : below v = k.1 := congrArg Prod.fst (show code v = k from hv)
          have live : (below u).Nonempty := left.symm ▸ good
          by_contra ne
          exact (T.depth (approximationBySignedIncidence_aux_nested
            (left.trans right.symm) live le) ne).not_ge ge
        refine ⟨{a,T.up b},(card_insert_le _ _).trans (by simp),?_⟩
        rintro _ t (⟨ht,hmax⟩|⟨v,hv,rfl,hmin⟩)
        · rw [uniq ht ha (high _ ht) (hmax _ ha)]
          simp
        rw [uniq hv hb (hmin _ hb) (low _ hv)]
        simp
      exact ⟨∅,by simp,fun live ↦ (good live).elim⟩
    exact ⟨∅,by simp,fun _ t ht ↦ False.elim (by
      rcases ht with ⟨ht,_⟩|⟨v,hv,_⟩
      · exact h ⟨t,ht⟩
      exact h ⟨v,hv⟩)⟩
  choose Y size rule using pair
  refine ⟨B.biUnion Y,(card_biUnion_le_card_mul B Y 2 (fun k _ ↦ size k)).trans
    (by omega),?_⟩
  intro S cls t ht
  have add (u : V) (hu : u ∈ S) (h : limits T (fiber (code u)) t) :
      t ∈ B.biUnion Y := by
    have hit := (cls u hu).1
    exact mem_biUnion.mpr ⟨code u,mem_product.mpr ⟨mem_erase.mpr
      ⟨hit.ne_empty,mem_image_of_mem _ (mem_univ _)⟩,mem_univ _⟩,rule _ hit t h⟩
  have sub {u v : V} (hu : u ∈ S) (hv : v ∈ fiber (code u)) : v ∈ S := by
    have eq : code u = code v := Eq.symm hv
    exact (cls u hu).2 _ (congrArg Prod.fst eq) (congrArg Prod.snd eq)
  rcases ht with ⟨ht,hi⟩|⟨v,hv,e,lo⟩
  · exact add t ht (.inl ⟨rfl,fun i h ↦ hi i (sub ht h)⟩)
  exact add v hv (.inr ⟨v,rfl,e,fun i h ↦ lo i (sub hv h)⟩)

/-- There are at most 18d endpoints from the nine bases. The nonempty
descendant sets and the three row signs specify at most 432d classes, each
requiring only the two extreme marks. -/
private theorem approximationBySignedIncidence_aux_marks [Fintype V] [Fintype E]
    (C : ForestLift.Charts T E) {d : ℕ} (root : ∃ o, T.P o = ∅) (close : C.Close d) :
    (marks T C).card ≤ 864*d := by
  obtain ⟨F,size,zero,same⟩ := approximationBySignedIncidence_aux_bases C close
  obtain ⟨K,bound,rule⟩ := approximationBySignedIncidence_aux_endpoints C F
  refine (card_le_card (show marks T C ⊆ K from ?_)).trans (bound.trans (by omega))
  intro t ht
  simp only [marks,mem_filter,mem_univ,true_and] at ht
  obtain ⟨e,h⟩ := ht
  have rep (i j) (hi : C.R e i) (hj : C.R e j) : C.gap i j e =
      ForestLift.column T (C.A i) (C.u e) (C.v e) (C.a e i) (C.b e i) -
      ForestLift.column T (C.A j) (C.u e) (C.v e) (C.a e j) (C.b e j) :=
    ite_eq_left ⟨hi,hj⟩
  have left := approximationBySignedIncidence_aux_classify C F root zero same e (C.u e) (C.v e)
    (C.a e) (C.b e) (C.left e) (C.right e) (C.missing e) rep
  have right := approximationBySignedIncidence_aux_classify C F root zero same e (C.v e) (C.u e)
    (C.b e) (C.a e) (C.right e) (C.left e) ((C.missing e).imp_right Eq.symm) (by
      intro i j hi hj
      rw [rep i j hi hj]
      unfold ForestLift.column
      rw [add_comm,add_comm (term (C.A j) (T.P (C.u e)) _)])
  have rev : opposite (C.R e) (C.b e) (C.a e) ↔ opposite (C.R e) (C.a e) (C.b e) := by
    unfold ForestLift.opposite
    exact and_congr_right fun _ ↦ forall_congr' fun i ↦
      ⟨fun h ↦ by rw [h,neg_neg],fun h ↦ by rw [h,neg_neg]⟩
  rw [rev] at right
  unfold ForestCode.slice at h
  by_cases opp : opposite (C.R e) (C.a e) (C.b e)
  · rw [ite_eq_left opp] at left right h
    have dis : disagree C.A (C.b e) (C.R e) = disagree C.A (C.a e) (C.R e) := by
      ext u
      simp [disagree,opp.2]
    rw [dis] at right
    exact h.elim (rule _ left t) (rule _ right t)
  rw [ite_eq_right opp] at left right h
  exact h.elim (rule _ left t) (rule _ right t)

/-- The additional root used for sign propagation has the zero path. It
contributes no dimension to the space of corrections. -/
private theorem approximationBySignedIncidence_aux_terminals
    {m n d : ℕ} {D : Table n m} {P : Set (Fin n)} (T : ForestLift.Tree (Fin m))
    (w : FitsTable D P) (valid : Valid T) (root : ∃ o, T.P o = ∅) (close : (w.chart T).Close d) :
    let Q := D.merge T P
    Q.Signed ∧ ∃ K : Finset (Fin m), K.card ≤ 864*d ∧
      ∀ e ∈ P, passes D T K Q.r e (Q.x e) (Q.y e) := by
  intro Q
  obtain ⟨_,base,clean⟩ := terminals_ok T w valid root close
  obtain ⟨sign,err⟩ := repaired T w _ _ (representative_ok T _ base) clean
  have eq : D.cuts T P = marks T (w.chart T) := by
    ext t
    simp only [Table.cuts,marks,mem_filter,mem_univ,true_and]
    constructor
    · rintro ⟨e,he,h⟩
      exact ⟨⟨e,he⟩,h⟩
    rintro ⟨e,h⟩
    exact ⟨e.val,e.property,h⟩
  have chosen : (roots T).Nonempty := by
    obtain ⟨o,ho⟩ := root
    exact ⟨o,mem_filter.mpr ⟨mem_univ _,by simpa [live] using (show o ∉ T.P o by simp [ho])⟩⟩
  have remove (a : Fin m → ℚ) :
      correction T (D.terminals T P) a ≤ correction T (D.cuts T P) a := by
    apply Submodule.span_le.mpr
    rintro _ ⟨t,ht,rfl⟩
    change t ∈ D.terminals T P at ht
    rcases mem_union.mp ht with old|new
    · exact Submodule.subset_span ⟨t,old,rfl⟩
    have ht : t ∈ roots T := by
      simp only [StarCode.step,dite_eq_left chosen,mem_insert,notMem_empty,or_false] at new
      exact new.symm ▸ min'_mem _ _
    have off := valid.1 t (mem_filter.mp ht).2
    have vanish : term a (T.P t) 1 = 0 := by ext; simp [term,mark,off]
    change term a (T.P t) 1 ∈ correction T (D.cuts T P) a
    rw [vanish]
    exact Submodule.zero_mem _
  refine ⟨sign,D.cuts T P,by rw [eq]; exact approximationBySignedIncidence_aux_marks _ root close,?_⟩
  intro e he i hi
  exact (sup_le_sup (remove _) (remove _)) (err e he i hi)

end MarkedPaths

private theorem approximationBySignedIncidence_aux_sector
    {L : RationalSpace (Fin n)}
    {A : Fin 6 → Finset (Fin H.vertices)}
    {M : Fin 6 → Fin H.vertices → Fin n → ℚ}
    {T : ForestLift.Tree (Fin H.vertices)} {J : Set (Fin n)}
    (trial : Atlas L H.left H.right A M (2 * H.β' L))
    (part : Sector H.left H.right (approximationBySignedIncidence_aux_group A) T J) :
    let Q := (views H.left H.right (approximationBySignedIncidence_aux_group A)
      (approximationBySignedIncidence_aux_subchart M) T J).merge T J
    let X := fun v e ↦ Q.matrix T H.left H.right e v
    let Z := approximationBySignedIncidence_aux_patch J X (M 5)
    Marked H.left H.right (removed A) Z ∧
    dist L (generated Z) ≤ (53 + 2*(75+4*43200)) * H.β' L := by
  intro Q
  have close : Binary.distance (Saturation.modTwo L) (tension (ZMod 2) H.left H.right) ≤
      dist (bin L) H.cut := by rw [approximationBySignedIncidence_aux_cut]; exact le_rfl
  obtain ⟨w,F,common⟩ := views_ok H.left H.right L (d := μ L) le_rfl close
    (approximationBySignedIncidence_aux_subatlas trial) part
  let D := w.chart T
  let x := Q.x ∘ (Subtype.val : J → Fin n)
  let y := Q.y ∘ (Subtype.val : J → Fin n)
  obtain ⟨B,cost,near⟩ := reference D (proj L J) F common
  obtain ⟨sign,K,few,err⟩ := approximationBySignedIncidence_aux_terminals T w part.valid part.root
    (control T D B cost)
  have fit (e : J) (i : View) (hi : D.R e i) :
      D.fresh Q.r x y e - D.old i e ∈ correction T K Q.r ⊔ correction T K (D.A i) :=
    err _ e.property i hi
  have rank := approximationBySignedIncidence_aux_rank D B cost K Q.r x y fit
  refine approximationBySignedIncidence_aux_glue (C := 75+4*43200) trial part ?_ ?_
  · apply (columns T D.u D.v (fun e ↦ part.links e.val e.property) _).mpr
    exact ⟨x,y,fun e ↦ sign.2.1 e.val,fun e ↦ sign.2.2 e.val,rfl⟩
  change Binary.distance (proj L J) (rows (incidence T D.u D.v x y)) ≤ _
  rw [← normalize T D.u D.v Q.r x y part.valid sign.1]
  apply (Binary.distance_triangle _ (rows B) _).trans
  apply (Nat.add_le_add near ((span_comparison (D.fresh Q.r x y) B).trans rank)).trans
  change H.β' L + 4 * (6 * H.β' L) +
      2 * (2 * K.card + (H.β' L + 4 * (6 * H.β' L))) ≤ _
  change K.card ≤ 864 * (2 * (H.β' L + 4 * (6 * H.β' L))) at few
  omega

private theorem approximationBySignedIncidence_aux_positive
    {Ω : Type} {E : Env Ω} {n r : Ω → ℕ}
    {B : ∀ i, Matrix (Fin (r i)) (Fin (n i)) ℤ} {G : ∀ i, Graph (Fin (n i))}
    {A : ∀ i, Fin 6 → Finset (Fin (G i).vertices)}
    {M : ∀ i, Fin 6 → Fin (G i).vertices → Fin (n i) → ℚ}
    [∀ i, Nonempty (Fin (G i).vertices)]
    (src : SP E (fun i ↦ pack (B i) (G i).left (G i).right))
    (info : ∀ j, SP E (fun i ↦ .mask (A i j)) ∧ SP E (fun i ↦ makeChart (M i j)))
    (trial : ∀ i, Atlas (DeltaModularIP.row (B i)) (G i).left (G i).right (A i) (M i)
      (2 * (G i).β' (DeltaModularIP.row (B i)))) :
    ∃ Z : ∀ i, Fin (G i).vertices → Fin (n i) → ℚ,
      SP E (fun i ↦ makeChart (Z i)) ∧
      ∀ i, Marked (G i).left (G i).right (removed (A i)) (Z i) ∧
        dist (DeltaModularIP.row (B i)) (generated (Z i)) ≤
          (53 + 2*(75+4*43200)) * (G i).β' (DeltaModularIP.row (B i)) := by
  have masks (j) : SP E (fun i ↦ .mask (approximationBySignedIncidence_aux_group (A i) j)) := by
    fin_cases j
    · exact (info 0).1
    · exact (info 1).1
    · exact unionCode (unionCode (info 2).1 (info 3).1) (info 4).1
    exact (info 5).1
  obtain ⟨T,J,forest,edge,part⟩ := sectorCode src masks
    (fun i ↦ approximationBySignedIncidence_aux_apart (trial i).apart)
  have pivot := pivotCode src masks forest edge
  have charts (j : Fin 5) := formCode src forest pivot (info j.castSucc).2
  let D := fun i ↦ views (G i).left (G i).right (approximationBySignedIncidence_aux_group (A i))
    (approximationBySignedIncidence_aux_subchart (M i)) (T i) (J i)
  have table : Given E D := by
    refine ⟨src.snd.snd.fst,src.snd.snd.snd,onDomainCode src masks,?_,?_,?_⟩
    · intro j
      fin_cases j
      · exact (charts 0).fst
      · exact (charts 1).fst
      exact (charts 2).fst
    · intro j
      fin_cases j
      · exact (charts 0).snd.fst
      · exact (charts 1).snd.fst
      exact (charts 2).snd.fst
    intro j
    fin_cases j
    · exact (charts 0).snd.snd
    · exact (charts 1).snd.snd
    exact (charts 2).snd.snd
  have mat := mergeCode forest table edge
  exact ⟨_,approximationBySignedIncidence_aux_patchCode edge mat (info 5).2,
    fun i ↦ approximationBySignedIncidence_aux_sector (trial i) (part i)⟩

private theorem approximationBySignedIncidence_aux_combine :
    ∃ C, approximationBySignedIncidence_aux_merge C := by
  refine ⟨53 + 2*(75+4*43200),?_⟩
  intro Ω E n r B G A M src info trial
  let D := fun i ↦ (G i).vertices = 0
  let I := {i // ¬ D i}
  let l := E.on_lift (fun i ↦ ¬ D i)
  let _ : ∀ i : I, Nonempty (Fin (G i.val).vertices) :=
    fun i ↦ ⟨⟨0,Nat.pos_of_ne_zero i.property⟩⟩
  obtain ⟨Z,code,ok⟩ := approximationBySignedIncidence_aux_positive
    (G := fun i : I ↦ G i.val) (A := fun i ↦ A i.val) (M := fun i ↦ M i.val)
    (src.pull l) (fun j ↦ ⟨(info j).1.pull l,(info j).2.pull l⟩)
    (fun i ↦ trial i.val)
  let Y (i : Ω) := if h : D i then M i 5 else Z ⟨i,h⟩
  refine ⟨Y,?_,?_,?_⟩
  · have test : SP E (fun i ↦ .bit (decide (D i))) := src.fst.eq (Run.zero _)
    refine test.branch ?_ ?_
    · exact ((info 5).2.pull (E.on_lift D)).congr fun i ↦ by simp [Y,i.property]
    exact code.congr fun i ↦ by simp [Y,i.property]; rfl
  · intro i
    unfold Y
    split
    · exact (trial i).signs 5
    next h => exact (ok ⟨i,h⟩).1
  intro i
  unfold Y
  split
  next h =>
    have : IsEmpty (Fin (n i)) := ⟨fun e ↦ by
      have hlt := ((G i).left e).isLt
      unfold D at h
      omega⟩
    rw [Subsingleton.elim (DeltaModularIP.row (B i)) (generated (M i 5)),dist_eq,
      Binary.distance_self]
    exact Nat.zero_le _
  next h => exact (ok ⟨i,h⟩).2

private theorem approximationBySignedIncidence_aux_program
    (merge : ∃ C, approximationBySignedIncidence_aux_merge C) :
    ∃ (c₀ : ℕ) (q : Program) (d e : ℕ), 0 < c₀ ∧ ∀ {n r m : ℕ}
      (B : Matrix (Fin r) (Fin n) ℤ) (H : Graph (Fin n)) (R : Fin m → IP.Fractions n)
      (ω : ℕ),
      (∀ i, (R i).val ∈ dual (DeltaModularIP.row B)) → (∀ i, (H.touched (R i).val).ncard ≤ ω) →
      let K' := c₀ * (ω + 1) * H.β' (DeltaModularIP.row B)
      StrongRun q d e (n + r + H.vertices + m) (H.liftInput B R)
        (H.LiftOutput (DeltaModularIP.row B) R K') := by
  obtain ⟨C,combine⟩ := merge
  let Ω := approximationBySignedIncidence_aux_task
  let N := fun i : Ω ↦ i.n + i.r + i.H.vertices + i.m
  let src := fun i : Ω ↦ start (i.H.liftInput i.B i.R)
  let L := fun i : Ω ↦ DeltaModularIP.row i.B
  let accept := fun i : Ω ↦ i.H.LiftOutput (L i) i.R ((2*C+13) * (i.ω+1) * i.H.β' (L i))
  have words : Time N (fun i ↦ (src i).words) := by
    have n : Time N (fun i ↦ i.n) := Small.base.mono fun i ↦ by unfold N; omega
    have r : Time N (fun i ↦ i.r) := Small.base.mono fun i ↦ by unfold N; omega
    have v : Time N (fun i ↦ i.H.vertices) := Small.base.mono fun i ↦ by unfold N; omega
    have b : Time N (fun i ↦ i.m) := Small.base.mono fun i ↦ by unfold N; omega
    have rv := (n.add n).add (.const 1)
    have mat := ((r.mul rv).add r).add (.const 1)
    have rel := ((b.mul ((rv.add rv).add (.const 1))).add b).add (.const 1)
    have ends : Time N (fun i ↦ ∑ f : Fin i.n,
        ((i.H.left f).val + 1 + ((i.H.right f).val + 1) + 1)) := by
      refine (n.mul ((v.add v).add (.const 1))).mono fun i ↦ ?_
      calc
        _ ≤ ∑ _ : Fin i.n, (i.H.vertices + i.H.vertices + 1) :=
          sum_le_sum fun f _ ↦ by have := (i.H.left f).isLt; have := (i.H.right f).isLt; omega
        _ = _ := by simp
    have graph := ((v.add (.const 1)).add ((ends.add n).add (.const 1))).add (.const 1)
    simp only [src,start,Graph.liftInput,Value.integerMatrix,Value.fractions,Value.words,
      Value.integerVector,Value.rats_words,sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
    exact ((Small.const _).add ((mat.add ((graph.add rel).add (.const 1))).add (.const 1))).add
      (.const 1)
  let E := make N src words
  have arg : Act E src := Act.arg _ rfl
  have proc : Computes E accept := by
    refine Gain.Reading.Core.chooseAct arg.fst arg.snd fun F data ↦ ?_
    have initial := approximationBySignedIncidence_aux_input data
    obtain ⟨_,info⟩ := approximationBySignedIncidence_aux_chartsCode initial
    have rounds := fun i : Ω ↦ approximationBySignedIncidence_aux_rounds i.B i.H
    obtain ⟨Z,code,signs,close⟩ := combine (G := fun i : Ω ↦ i.H)
      initial info (fun i ↦ (rounds i).1)
    exact approximationBySignedIncidence_aux_finish (fun i ↦ i.rels) (fun i ↦ i.width)
      data.snd.fst.snd.len initial.fst data.snd.snd code
      (fun i ↦ ((rounds i).1.total.trans (by unfold L; omega))) signs close
  obtain ⟨_,data,ok⟩ := proc
  obtain ⟨q,d,e,run⟩ := Act.finish (N := N) (src := src) (h := words)
    (accept := accept) data ok
  exact ⟨2*C+13,.code q,d,e,by omega,fun {_ _ _} B H R ω rels width ↦
    strongRun_code.mpr (run ⟨_,_,_,B,H,R,ω,rels,width⟩)⟩

end FinalSelection
open Shared in
private theorem approximationBySignedIncidence_aux_loops : Graph.LinearLowerBound := by
  refine ⟨1, by decide, fun n ↦ ?_⟩
  let H : Graph (Fin n) := ⟨1, fun _ ↦ 0, fun _ ↦ 0⟩
  let B : Matrix (Fin n) (Fin n) ℤ := 1
  have full : LinearIndependent ℚ (overQ B).row := by
    apply linearIndependent_rows_of_det_ne_zero
    have e : overQ B = 1 := by ext i j; simp [B, overQ, Matrix.one_apply]
    rw [e, det_one]
    exact one_ne_zero
  have dim : finrank ℚ (row B) = n := (finrank_span_eq_card full).trans (Fintype.card_fin n)
  have top : row B = ⊤ := Submodule.eq_top_of_finrank_eq (by simpa using dim)
  have cut : H.cut = ⊥ := by
    apply eq_bot_iff.mpr
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    change _ = (0 : Fin n → ZMod 2)
    ext j
    have two : (2 : ZMod 2) = 0 := by decide
    simp [H, Subsingleton.elim (0 : Fin 1) i, two]
  have size : finrank (ZMod 2) (bin (row B)) = n :=
    (Saturation.finrank_modTwo (row B)).trans dim
  have cap : μ (row B) = 1 := by rw [top, μ_eq_rho, Cap.rho_top]
  have err : H.β' (row B) = n := by
    rw [Graph.β', cut, cap, dist, inf_bot_eq]
    simp [size]
  refine ⟨n, n, H, B, full, err.ge, fun P _ ↦ ?_⟩
  have vanish : row P.matrix = ⊥ := by
    apply eq_bot_iff.mpr
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    change _ = (0 : Fin n → ℚ)
    ext j
    simp [overQ, Graph.Lift.matrix, show H.left j = H.right j from rfl]
  rw [err, vanish, dist, inf_bot_eq]
  simp [dim]

/-- Theorem 10.9 (Approximation by a signed incidence matrix). A single
strongly polynomial algorithm constructs a rooted lift with the prescribed
support, packing, relations, distance and minor bounds. Neither β' nor μ is
an input. With no relations a linear distance is sometimes necessary. -/
theorem approximationBySignedIncidence :
    (∃ (c₀ : ℕ) (q : Program) (d e : ℕ), 0 < c₀ ∧ ∀ {n r m : ℕ}
      (B : Matrix (Fin r) (Fin n) ℤ) (H : Graph (Fin n)) (R : Fin m → IP.Fractions n)
      (ω : ℕ), LinearIndependent ℚ (overQ B).row →
      (∀ i, (R i).val ∈ dual (row B)) → (∀ i, (H.touched (R i).val).ncard ≤ ω) →
      let K' := c₀ * (ω + 1) * H.β' (row B)
      StrongRun q d e (n + r + H.vertices + m) (H.liftInput B R)
        (H.LiftOutput (row B) R K')) ∧
    Graph.LinearLowerBound := by
  obtain ⟨c,q,d,e,pos,run⟩ :=
    approximationBySignedIncidence_aux_program approximationBySignedIncidence_aux_combine
  exact ⟨⟨c,q,d,e,pos,fun {_ _ _} B H R ω _ ↦ run B H R ω⟩,
    approximationBySignedIncidence_aux_loops⟩

end GroupOptimization.DeltaModularIP
end
