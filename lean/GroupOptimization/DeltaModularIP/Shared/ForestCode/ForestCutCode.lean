import GroupOptimization.DeltaModularIP.Shared.ForestCode.ForestForm
import GroupOptimization.DeltaModularIP.Shared.StarCode.StarTransfer

/-! # Computing layers of a forest by iterating a vertex mask -/

namespace GroupOptimization.DeltaModularIP.Shared.ForestCode

open GroupSFM GroupSFM.Machine StarCode ForestLift
open scoped Classical

variable {Ω : Type} {E : Env Ω} {N m r j : Ω → ℕ}
    {H : ∀ i, Matrix (Fin (r i)) (Fin (N i)) ℤ}
    {a z : ∀ i, Fin (N i) → Fin (m i)} {x y : ∀ i, Fin (m i)}
    {F G : ∀ i, Finset (Fin (m i))}

theorem neighborsCode (src : SP E (fun i ↦ pack (H i) (a i) (z i)))
    (left : SP E (fun i ↦ .idx (x i).val)) (right : SP E (fun i ↦ .idx (y i).val)) :
    SP E (fun i ↦ .bit (decide (neighbors (a i) (z i) (x i) (y i)))) := by
  have ends := src.snd.snd
  refine (ends.fst.len.any (R := fun i e ↦ adjacent (a i) (z i) e (x i) (y i)) ?_).iff
    fun _ ↦ Iff.rfl
  intro _ l e
  have p := (ends.fst.pull l).get (i := fun i ↦ i.2) e
  have q := (ends.snd.pull l).get (i := fun i ↦ i.2) e
  have forward := (p.eqFin (left.pull l)).conj (q.eqFin (right.pull l))
  have backward := (q.eqFin (left.pull l)).conj (p.eqFin (right.pull l))
  exact (forward.disj backward).iff fun _ ↦ Iff.rfl

private theorem expandCode (src : SP E (fun i ↦ pack (H i) (a i) (z i)))
    (avoid : SP E (fun i ↦ .mask (F i))) (seen : SP E (fun i ↦ .mask (G i))) :
    SP E (fun i ↦ .mask (expand (a i) (z i) (F i) (G i))) := by
  refine seen.len.mask fun _ l v ↦ ?_
  have old := (seen.pull l).mem v
  have outside := ((avoid.pull l).mem v).neg
  have hit := (seen.len.pull l).any (R := fun (i : Steps m) u ↦
    u ∈ G i.1 ∧ neighbors (a i.1) (z i.1) i.2 u) ?_
  · exact (old.disj (outside.conj hit)).iff fun _ ↦ by simp [expand]
  intro _ k u
  exact ((seen.pull (k.trans l)).mem u).conj (neighborsCode (src.pull (k.trans l)) (v.pull k) u)

theorem ballCode (src : SP E (fun i ↦ pack (H i) (a i) (z i)))
    (avoid : SP E (fun i ↦ .mask (F i))) (roots : SP E (fun i ↦ .mask (G i)))
    (count : SP E (fun i ↦ .idx (j i))) :
    SP E (fun i ↦ .mask (ball (a i) (z i) (F i) (G i) (j i))) := by
  let state := fun i ↦ ball (a i) (z i) (F i) (G i)
  have store : Storage E j (fun i t ↦ .mask (state i t)) (fun _ _ _ ↦ True) :=
    Storage.masks roots.len.idx_time
  have init : SP E (fun i ↦ .mask (state i 0)) := roots
  refine count.fold init store fun _ l _ current ↦ ?_
  exact expandCode (G := fun i : Steps j ↦ state i.1 i.2.val) (src.pull l) (avoid.pull l) current

end GroupOptimization.DeltaModularIP.Shared.ForestCode

/-! # Computing depths and parent pointers from the reachable sets -/

namespace GroupOptimization.DeltaModularIP.Shared.ForestCode

open GroupSFM GroupSFM.Machine StarCode
open scoped Classical

variable {Ω : Type} {E : Env Ω} {N m r : Ω → ℕ}
    {H : ∀ i, Matrix (Fin (r i)) (Fin (N i)) ℤ}
    {a z : ∀ i, Fin (N i) → Fin (m i)} {x : ∀ i, Fin (m i)}
    {F G S : ∀ i, Finset (Fin (m i))}

theorem preferCode (key : SP E (fun i ↦ .idx (x i).val))
    (mask : SP E (fun i ↦ .mask (S i))) :
    SP E (fun i ↦ .idx (prefer (x i) (S i)).val) := by
  -- A sweep step starting from the empty set selects just the least member.
  have first := stepCode mask.len.empty mask
  have pick := mask.len.sumIdx (x := fun i v ↦ if v ∈ step ∅ (S i) then v.val else 0)
    fun D l j ↦ (((first.pull l).mem j).ite j (Run.zero D)).congr fun _ ↦ by split <;> rfl
  have hit := mask.len.any (R := fun i v ↦ v ∈ S i) fun _ l v ↦ (mask.pull l).mem v
  refine (hit.ite pick key).congr fun i ↦ ?_
  by_cases h : (S i).Nonempty
  · have yes : ∃ v, v ∈ S i := h
    simp [yes,step,prefer,h]
  have no : ¬∃ v, v ∈ S i := h
  simp [no,prefer,h]

theorem layerCode (src : SP E (fun i ↦ pack (H i) (a i) (z i)))
    (avoid : SP E (fun i ↦ .mask (F i))) (roots : SP E (fun i ↦ .mask (G i))) :
    SP E (fun i ↦ Value.indices (layer (a i) (z i) (F i) (G i))) := by
  refine src.fst.vec fun _ l v ↦ ?_
  unfold layer
  refine Run.card (P := fun _ _ ↦ True) ?_
  refine (avoid.len.pull l).mask fun _ k j ↦ ?_
  have reach := ballCode (src.pull (k.trans l)) (avoid.pull (k.trans l))
    (roots.pull (k.trans l)) j
  exact (reach.mem (v.pull k)).neg.iff fun _ ↦ by simp

private theorem earlierCode (src : SP E (fun i ↦ pack (H i) (a i) (z i)))
    (avoid : SP E (fun i ↦ .mask (F i))) (roots : SP E (fun i ↦ .mask (G i)))
    (v : SP E (fun i ↦ .idx (x i).val)) :
    SP E (fun i ↦ .mask (earlier (a i) (z i) (F i) (G i) (x i))) := by
  have reach := ballCode src avoid roots src.fst
  have depth := layerCode src avoid roots
  have d := depth.get (i := x) v
  refine src.fst.mask fun _ l u ↦ ?_
  have adj := neighborsCode (src.pull l) (v.pull l) u
  have low := ((depth.pull l).get (i := fun i ↦ i.2) u).lt (d.pull l)
  exact (((reach.pull l).mem u).conj (adj.conj low)).iff fun _ ↦ by simp [earlier]

theorem parentCode (src : SP E (fun i ↦ pack (H i) (a i) (z i)))
    (avoid : SP E (fun i ↦ .mask (F i))) (roots : SP E (fun i ↦ .mask (G i))) :
    SP E (fun i ↦ Gain.Reading.Path.labels (parent (a i) (z i) (F i) (G i))) := by
  have reach := ballCode src avoid roots src.fst
  refine src.fst.vec fun _ l v ↦ ?_
  have options := earlierCode (src.pull l) (avoid.pull l) (roots.pull l) v
  refine (((reach.pull l).mem v).ite (preferCode v options) v).congr fun i ↦ ?_
  unfold parent
  split <;> rfl

end GroupOptimization.DeltaModularIP.Shared.ForestCode

/-! # Computing representatives by minimizing height within each region -/

namespace GroupOptimization.DeltaModularIP.Shared.ForestCode

open Finset ForestLift GroupSFM GroupSFM.Machine
open scoped Classical

theorem representative_ok :
    open Matrix Module Binary Function Cap Saturation in
    open StarRepair StarCode in
    open Gain.Reading in
    ∀ {m : ℕ} (T : ForestLift.Tree (Fin m)) (K : Finset (Fin m)),
      (∃ o ∈ K, T.P o = ∅) → T.Regions K (representative T K) := by
  intro m T K root
  apply regions_of_least root
  intro i active
  have self : i ∈ RegionProof.pool T K i := by
    refine ⟨active,fun z _ zi ne iz ↦ ?_⟩
    exact (T.depth zi ne).not_ge (T.depth iz ne.symm).le
  obtain ⟨u,hu⟩ := Set.exists_min_image _ T.ht (RegionProof.pool T K i).toFinite ⟨i,self⟩
  have nonempty : (options T K i).Nonempty := ⟨u,mem_filter.mpr ⟨mem_univ _,hu⟩⟩
  rw [representative,prefer,dite_eq_left nonempty]
  exact (mem_filter.mp ((options T K i).min'_mem nonempty)).2

variable {Ω : Type} {E : Env Ω} {m : Ω → ℕ}
    {T : ∀ i, ForestLift.Tree (Fin (m i))} {K : ∀ i, Finset (Fin (m i))}
    {x y : ∀ i, Fin (m i)}

private theorem eligibleCode
    (paths : SP E (fun i ↦ Value.vec (m i) fun v ↦ .mask ((T i).P v).toFinset))
    (terminals : SP E (fun i ↦ .mask (K i)))
    (start : SP E (fun i ↦ .idx (x i).val)) (key : SP E (fun i ↦ .idx (y i).val)) :
    SP E (fun i ↦ .bit (decide (eligible (T i) (K i) (x i) (y i)))) := by
  have path := paths.get (i := x) start
  have ok := terminals.len.all (R := fun i z ↦ z ∈ K i → z ∈ (T i).P (x i) →
    z ≠ x i → y i ∉ (T i).P z) ?_
  · exact ((path.mem key).conj ok).iff fun i ↦ by rw [Set.mem_toFinset]; rfl
  intro _ l z
  have ancestor := (paths.pull l).get (i := fun i ↦ i.2) z
  have check := (z.eqFin (start.pull l)).neg.imp (ancestor.mem (key.pull l)).neg
  refine (((terminals.pull l).mem z).imp (((path.pull l).mem z).imp check)).iff fun _ ↦ ?_
  rw [Set.mem_toFinset,Set.mem_toFinset]

private theorem optionsCode
    (paths : SP E (fun i ↦ Value.vec (m i) fun v ↦ .mask ((T i).P v).toFinset))
    (depth : SP E (fun i ↦ Value.vec (m i) fun v ↦ .idx ((T i).ht v)))
    (terminals : SP E (fun i ↦ .mask (K i)))
    (start : SP E (fun i ↦ .idx (x i).val)) :
    SP E (fun i ↦ .mask (options (T i) (K i) (x i))) := by
  refine terminals.len.mask fun _ l j ↦ ?_
  have ok := eligibleCode (paths.pull l) (terminals.pull l) (start.pull l) j
  have height := (depth.pull l).get (i := fun i ↦ i.2) j
  have first := (terminals.len.pull l).all (R := fun i t ↦ eligible (T i.1) (K i.1) (x i.1) t →
    (T i.1).ht i.2 ≤ (T i.1).ht t) ?_
  · exact (ok.conj first).iff fun i ↦ by simp only [options,mem_filter,mem_univ,true_and]
  intro _ k t
  have other := eligibleCode (paths.pull (k.trans l)) (terminals.pull (k.trans l))
    (start.pull (k.trans l)) t
  have h := (depth.pull (k.trans l)).get (i := fun i ↦ i.2) t
  exact (other.imp ((height.pull k).le h)).iff fun _ ↦ Iff.rfl

theorem representativeCode :
    open Matrix Module Binary Function Cap Saturation in
    open StarRepair StarCode in
    open Gain.Reading in
    ∀ {Ω : Type} {E : Env Ω} {m : Ω → ℕ}
      {T : ∀ i, ForestLift.Tree (Fin (m i))} {K : ∀ i, Finset (Fin (m i))},
      Known E T → SP E (fun i ↦ .mask (K i)) →
      SP E (fun i ↦ Path.labels (representative (T i) (K i))) := by
  intro Ω E m T K known terminals
  refine terminals.len.vec fun _ l i ↦ ?_
  exact preferCode i (optionsCode (known.paths.pull l) (known.ht.pull l) (terminals.pull l) i)

end GroupOptimization.DeltaModularIP.Shared.ForestCode

/-! # Computing the common sector and all its forest data -/

namespace GroupOptimization.DeltaModularIP.Shared.ForestCode

open ForestLift StarCode GroupSFM GroupSFM.Machine Gain.Reading
open scoped Classical

private theorem barrier_eq {m : ℕ} (A : Fin 4 → Finset (Fin m)) :
    A 0 ∪ A 1 ∪ A 2 = barrier A := by
  ext v
  simp only [barrier,StarRepair.removed,Finset.mem_union,Finset.mem_biUnion,Finset.mem_univ,true_and]
  constructor
  · rintro ((h|h)|h)
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
    exact ⟨2,h⟩
  rintro ⟨i,h⟩
  fin_cases i
  · exact Or.inl (Or.inl h)
  · exact Or.inl (Or.inr h)
  exact Or.inr h

private theorem edgeCode {Ω : Type} {E : Env Ω} {N m r : Ω → ℕ}
    {H : ∀ i, Matrix (Fin (r i)) (Fin (N i)) ℤ}
    {a z : ∀ i, Fin (N i) → Fin (m i)} {U : ∀ i, Finset (Fin (m i))}
    (src : SP E (fun i ↦ pack (H i) (a i) (z i))) (mask : SP E (fun i ↦ .mask (U i))) :
    SP E (fun i ↦ .mask (edgeSet (a i) (z i) ↑(U i)).toFinset) := by
  have ends := src.snd.snd
  refine ends.fst.len.mask fun _ l e ↦ ?_
  have p := (ends.fst.pull l).get (i := fun i ↦ i.2) e
  have q := (ends.snd.pull l).get (i := fun i ↦ i.2) e
  have hit := ((mask.pull l).mem p).disj ((mask.pull l).mem q)
  refine ((p.eqFin q).neg.conj hit).iff fun i ↦ ?_
  rw [Set.mem_toFinset]
  rfl

theorem sectorCode :
    open Finset Matrix Module Binary Function Cap Saturation in
    open StarRepair in
    ∀ {Ω : Type} {E : Env Ω} {N m r : Ω → ℕ} [∀ i, Nonempty (Fin (m i))]
      {H : ∀ i, Matrix (Fin (r i)) (Fin (N i)) ℤ}
      {a z : ∀ i, Fin (N i) → Fin (m i)}
      {A : ∀ i, Fin 4 → Finset (Fin (m i))},
      SP E (fun i ↦ pack (H i) (a i) (z i)) → (∀ j, SP E (fun i ↦ .mask (A i j))) →
      (∀ i, Pairwise fun j k ↦ Disjoint (A i j) (A i k)) →
      ∃ (T : ∀ i, ForestLift.Tree (Fin (m i))) (P : ∀ i, Set (Fin (N i))),
        Known E T ∧ SP E (fun i ↦ .mask (P i).toFinset) ∧
        ∀ i, Sector (a i) (z i) (A i) (T i) (P i) := by
  intro Ω E N m r _ H a z A src masks disj
  have avoid : SP E (fun i ↦ .mask (barrier (A i))) :=
    (unionCode (unionCode (masks 0) (masks 1)) (masks 2)).congr fun i ↦
      congrArg Value.mask (barrier_eq _)
  let U := fun i ↦ ball (a i) (z i) (barrier (A i)) (A i 3) (m i)
  have seen : SP E (fun i ↦ .mask (U i)) := ballCode src avoid (masks 3) src.fst
  choose T real bound good using fun i ↦ buildSector (a i) (z i) (A i) (disj i)
  have up : SP E (fun i ↦ Path.labels (T i).up) :=
    (parentCode src avoid (masks 3)).congr fun i ↦ by rw [(real i).1]
  have ht : SP E (fun i ↦ Value.indices (T i).ht) :=
    (layerCode src avoid (masks 3)).congr fun i ↦ by rw [(real i).2.1]
  have active (i : Ω) (v : Fin (m i)) : v ∈ (T i).P v ↔ (T i).up v ≠ v := by
    rw [(real i).1]
    exact (real i).2.2.1 v
  have paths := pathsCode (T := T) (fun i ↦ (good i).valid) active bound up
  refine ⟨T,fun i ↦ edgeSet (a i) (z i) ↑(U i),⟨up,ht,paths,?_⟩,edgeCode src seen,good⟩
  refine src.fst.mask fun _ l v ↦ ?_
  have next := (up.pull l).get (i := fun i ↦ i.2) v
  refine (next.eqFin v).neg.iff fun i ↦ ?_
  rw [Set.mem_toFinset]
  exact (active _ _).symm

end GroupOptimization.DeltaModularIP.Shared.ForestCode

/-! # Testing disagreement and recognizing extremal vertices in a mask -/

namespace GroupOptimization.DeltaModularIP.Shared.ForestCode

open ForestLift StarCode GroupSFM GroupSFM.Machine
open scoped Classical

variable {Ω : Type} {E : Env Ω} {N m : Ω → ℕ}
    {T : ∀ i, ForestLift.Tree (Fin (m i))} {D : ∀ i, Table (N i) (m i)}
    {t : ∀ i, Fin (m i)} {e : ∀ i, Fin (N i)}

theorem anyView (R : Ω → View → Prop) [∀ i, DecidablePred (R i)]
    (code : ∀ j, SP E (fun i ↦ .bit (decide (R i j)))) :
    SP E (fun i ↦ .bit (decide (∃ j, R i j))) := by
  refine ((code 0).disj ((code 1).disj (code 2))).iff fun i ↦ ?_
  constructor
  · rintro (h|h|h)
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
    exact ⟨2,h⟩
  rintro ⟨j,h⟩
  fin_cases j
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  exact Or.inr (Or.inr h)

theorem allView (R : Ω → View → Prop) [∀ i, DecidablePred (R i)]
    (code : ∀ j, SP E (fun i ↦ .bit (decide (R i j)))) :
    SP E (fun i ↦ .bit (decide (∀ j, R i j))) :=
  (anyView (fun i j ↦ ¬ R i j) (fun j ↦ (code j).neg)).neg.iff fun _ ↦ by simp

theorem givenMem (data : Given E D) (edge : SP E (fun i ↦ .idx (e i).val)) (j : View) :
    SP E (fun i ↦ .bit (decide ((D i).R (e i) j))) :=
  ((data.dom j).mem edge).iff fun i ↦ by simp

theorem oppositeCode (data : Given E D) (edge : SP E (fun i ↦ .idx (e i).val)) :
    SP E (fun i ↦ .bit (decide (ForestLift.opposite ((D i).R (e i))
      ((D i).x (e i)) ((D i).y (e i))))) := by
  have dom := allView (fun i ↦ (D i).R (e i)) (givenMem data edge)
  have neg := allView (E := E) (fun i j ↦ (D i).y (e i) j = -(D i).x (e i) j)
    fun j ↦ ((data.y j).entry edge).eqQ ((data.x j).entry edge).negQ
  exact (dom.conj neg).iff fun _ ↦ Iff.rfl

theorem disagreeCode (data : Given E D) (edge : SP E (fun i ↦ .idx (e i).val))
    (b : Ω → View → ℚ) (bits : ∀ j, SP E (fun i ↦ .rat (b i j))) :
    SP E (fun i ↦ .mask (disagree (D i).r (b i) ((D i).R (e i))).toFinset) := by
  refine (data.r 0).len.mask fun F l v ↦ ?_
  have hit (j) := (givenMem data edge j).pull l
  have term (j) := (((data.r j).pull l).entry v).mulQ ((bits j).pull l)
  let d (i : Steps m) (j : View) := (D i.1).r j i.2 * b i.1 j
  let seen (i : Steps m) (j : View) := (D i.1).R (e i.1) j
  refine (anyView (fun i j ↦ seen i j ∧ ∃ k, seen i k ∧ d i j ≠ d i k) ?_).iff
    fun i ↦ by rw [Set.mem_toFinset]; rfl
  intro j
  have other := anyView (E := F) (fun i k ↦ seen i k ∧ d i j ≠ d i k)
    fun k ↦ ((hit k).conj ((term j).eqQ (term k)).neg).iff fun _ ↦ Iff.rfl
  exact ((hit j).conj other).iff fun _ ↦ Iff.rfl

theorem limitsCode (forest : Known E T) (S : ∀ i, Set (Fin (m i)))
    (mask : SP E (fun i ↦ .mask (S i).toFinset)) (key : SP E (fun i ↦ .idx (t i).val)) :
    SP E (fun i ↦ .bit (decide (limits (T i) (S i) (t i)))) := by
  have height := forest.ht.get (i := t) key
  have high := mask.len.all (R := fun i v ↦ v ∈ S i → (T i).ht v ≤ (T i).ht (t i))
    fun _ l v ↦ (((mask.pull l).mem v).imp
      (((forest.ht.pull l).get (i := fun i ↦ i.2) v).le (height.pull l))).iff
      fun _ ↦ by rw [Set.mem_toFinset]
  have low := mask.len.any (R := fun i v ↦ v ∈ S i ∧ (T i).up v = t i ∧
    ∀ w ∈ S i, (T i).ht v ≤ (T i).ht w) ?_
  · exact (((mask.mem key).conj high).disj low).iff fun i ↦ by rw [Set.mem_toFinset]; rfl
  intro _ l v
  have up := ((forest.up.pull l).get (i := fun i ↦ i.2) v).eqFin (key.pull l)
  have h := (forest.ht.pull l).get (i := fun i ↦ i.2) v
  have least := (mask.len.pull l).all (R := fun (i : Steps m) w ↦
      w ∈ S i.1 → (T i.1).ht i.2 ≤ (T i.1).ht w) ?_
  · exact (((mask.pull l).mem v).conj (up.conj least)).iff fun i ↦ by rw [Set.mem_toFinset]
  intro _ k w
  have wht := (forest.ht.pull (k.trans l)).get (i := fun i ↦ i.2) w
  exact (((mask.pull (k.trans l)).mem w).imp ((h.pull k).le wht)).iff
    fun _ ↦ by rw [Set.mem_toFinset]

end GroupOptimization.DeltaModularIP.Shared.ForestCode

/-! # Computing all terminal cuts and adding one root -/

namespace GroupOptimization.DeltaModularIP.Shared.ForestCode

open ForestLift StarCode GroupSFM GroupSFM.Machine
open scoped Classical

variable {Ω : Type} {E : Env Ω} {N m : Ω → ℕ}
    {T : ∀ i, ForestLift.Tree (Fin (m i))} {D : ∀ i, Table (N i) (m i)}
    {t u v : ∀ i, Fin (m i)} {e : ∀ i, Fin (N i)}

private theorem armMask (forest : Known E T) (left : SP E (fun i ↦ .idx (u i).val))
    (right : SP E (fun i ↦ .idx (v i).val)) :
    SP E (fun i ↦ .mask ((T i).arm (u i) (v i)).toFinset) := by
  have p := forest.paths.get (i := u) left
  have q := forest.paths.get (i := v) right
  refine p.len.mask fun _ l j ↦ ?_
  refine (((p.pull l).mem j).conj ((q.pull l).mem j).neg).iff fun _ ↦ ?_
  rw [Set.mem_toFinset,Set.mem_toFinset,Set.mem_toFinset]
  rfl

private theorem interLimits (forest : Known E T) (key : SP E (fun i ↦ .idx (t i).val))
    {S R : ∀ i, Set (Fin (m i))}
    (left : SP E (fun i ↦ .mask (S i).toFinset))
    (right : SP E (fun i ↦ .mask (R i).toFinset)) :
    SP E (fun i ↦ .bit (decide (limits (T i) (S i ∩ R i) (t i)))) := by
  refine limitsCode forest (fun i ↦ S i ∩ R i) ?_ key
  exact (left.inter right).congr fun i ↦ congrArg Value.mask (by ext; simp)

theorem sliceCode (forest : Known E T) (data : Given E D)
    (edge : SP E (fun i ↦ .idx (e i).val)) (key : SP E (fun i ↦ .idx (t i).val)) :
    SP E (fun i ↦ .bit (decide (slice (T i) (D i).r ((D i).R (e i))
      ((D i).u (e i)) ((D i).v (e i)) ((D i).x (e i)) ((D i).y (e i)) (t i)))) := by
  have p := data.u.get (i := e) edge
  have q := data.v.get (i := e) edge
  have x := disagreeCode data edge (fun i ↦ (D i).x (e i)) fun j ↦ (data.x j).entry edge
  have y := disagreeCode data edge (fun i ↦ (D i).y (e i)) fun j ↦ (data.y j).entry edge
  have special := (interLimits forest key (armMask forest p q) x).disj
    (interLimits forest key (armMask forest q p) x)
  have ordinary := (interLimits forest key (forest.paths.get (i := fun i ↦ (D i).u (e i)) p) x).disj
    (interLimits forest key (forest.paths.get (i := fun i ↦ (D i).v (e i)) q) y)
  refine ((oppositeCode data edge).ite special ordinary).congr fun i ↦ ?_
  unfold slice
  split <;> simp [*]

theorem cutCode :
    open Finset Matrix Module Binary Function Cap Saturation in
    open StarRepair in
    open Gain.Reading in
    ∀ {Ω : Type} {E : Env Ω} {N m : Ω → ℕ}
      {T : ∀ i, ForestLift.Tree (Fin (m i))} {D : ∀ i, Table (N i) (m i)}
      {P : ∀ i, Set (Fin (N i))}, Known E T → Given E D →
      SP E (fun i ↦ .mask (P i).toFinset) →
      SP E (fun i ↦ .mask ((D i).cuts (T i) (P i))) := by
  intro Ω E N m T D P forest data mask
  refine forest.up.len.mask fun _ l t ↦ ?_
  refine ((mask.len.pull l).any (R := fun (i : Steps m) e ↦ e ∈ P i.1 ∧
    slice (T i.1) (D i.1).r ((D i.1).R e) ((D i.1).u e) ((D i.1).v e)
      ((D i.1).x e) ((D i.1).y e) i.2) ?_).iff fun _ ↦ by simp [Table.cuts]
  intro F k e
  have tree : Known F (fun i ↦ T i.1.1) :=
    ⟨forest.up.pull (k.trans l),forest.ht.pull (k.trans l),forest.paths.pull (k.trans l),
      forest.liveMask.pull (k.trans l)⟩
  have rows : Given F (fun i ↦ D i.1.1) :=
    ⟨data.u.pull (k.trans l),data.v.pull (k.trans l),fun j ↦ (data.dom j).pull (k.trans l),
      fun j ↦ (data.r j).pull (k.trans l),fun j ↦ (data.x j).pull (k.trans l),
      fun j ↦ (data.y j).pull (k.trans l)⟩
  exact (((mask.pull (k.trans l)).mem e).conj (sliceCode tree rows e (t.pull k))).iff
    fun _ ↦ by rw [Set.mem_toFinset]

theorem terminalCode :
    open Finset Matrix Module Binary Function Cap Saturation in
    open StarRepair in
    open Gain.Reading in
    ∀ {Ω : Type} {E : Env Ω} {N m : Ω → ℕ}
      {T : ∀ i, ForestLift.Tree (Fin (m i))} {D : ∀ i, Table (N i) (m i)}
      {P : ∀ i, Set (Fin (N i))}, Known E T → Given E D →
      SP E (fun i ↦ .mask (P i).toFinset) →
      SP E (fun i ↦ .mask ((D i).terminals (T i) (P i))) := by
  intro Ω E N m T D P forest data mask
  have root : SP E (fun i ↦ .mask (roots (T i))) := by
    refine forest.liveMask.len.mask fun _ l v ↦ ?_
    exact ((forest.liveMask.pull l).mem v).neg.iff fun _ ↦ by simp [roots]
  exact unionCode (cutCode forest data mask) (stepCode root.len.empty root)

end GroupOptimization.DeltaModularIP.Shared.ForestCode

/-! # Voting on forest rows and testing candidate endpoint signs -/

namespace GroupOptimization.DeltaModularIP.Shared.ForestCode

open ForestLift GroupSFM GroupSFM.Machine Gain.Reading
open scoped Classical

variable {Ω : Type} {E : Env Ω} {N m : Ω → ℕ}
    {T : ∀ i, ForestLift.Tree (Fin (m i))} {D : ∀ i, Table (N i) (m i)}
    {K : ∀ i, Finset (Fin (m i))} {f : ∀ i, Fin (m i) → Fin (m i)}
    {s : ∀ i, Fin (m i) → ℚ} {x y : Ω → ℚ} {u v : ∀ i, Fin (m i)}
    {e : ∀ i, Fin (N i)}

private theorem chooseRowCode (data : Given E D) (rep : SP E (fun i ↦ Path.labels (f i))) :
    SP E (fun i ↦ .rats (chooseRow (D i).r (f i))) := by
  refine rep.len.vector fun F l t ↦ ?_
  have ft := (rep.pull l).get (i := fun i ↦ i.2) t
  have a (j) := ((data.r j).pull l).entry t |>.mulQ (((data.r j).pull l).entry ft)
  have sum := ((a 0).addQ (a 1)).addQ (a 2)
  have prod := ((a 0).mulQ (a 1)).mulQ (a 2)
  have two : SP F (fun _ ↦ .rat 2) :=
    ((Run.oneQ F).addQ (Run.oneQ F)).congr fun _ ↦ by norm_num
  exact (sum.subQ prod).divQ two (fun _ ↦ by norm_num)

private theorem termCode (tree : Known E T) (row : SP E (fun i ↦ .rats (s i)))
    (vertex : SP E (fun i ↦ .idx (u i).val)) (a : SP E (fun i ↦ .rat (x i))) :
    SP E (fun i ↦ .rats (term (s i) ((T i).P (u i)) (x i))) := by
  have path := tree.paths.get (i := u) vertex
  refine path.len.vector fun F l j ↦ ?_
  have num := ((row.pull l).entry j).mulQ (a.pull l)
  refine (((path.pull l).mem j).ite num (Run.zeroQ F)).congr fun i ↦ ?_
  by_cases h : i.2 ∈ (T i.1).P (u i.1) <;> simp [term,mark,h]

private theorem columnCode (tree : Known E T) (row : SP E (fun i ↦ .rats (s i)))
    (left : SP E (fun i ↦ .idx (u i).val)) (right : SP E (fun i ↦ .idx (v i).val))
    (a : SP E (fun i ↦ .rat (x i))) (b : SP E (fun i ↦ .rat (y i))) :
    SP E (fun i ↦ .rats (column (T i) (s i) (u i) (v i) (x i) (y i))) := by
  have p := termCode tree row left a
  have q := termCode tree row right b
  exact row.len.vector fun _ l j ↦ ((p.pull l).entry j).addQ ((q.pull l).entry j)

private theorem passesCode (tree : Known E T) (data : Given E D)
    (mask : SP E (fun i ↦ .mask (K i))) (row : SP E (fun i ↦ .rats (s i)))
    (edge : SP E (fun i ↦ .idx (e i).val))
    (a : SP E (fun i ↦ .rat (x i))) (b : SP E (fun i ↦ .rat (y i))) :
    SP E (fun i ↦ .bit (decide (passes (D i) (T i) (K i) (s i) (e i) (x i) (y i)))) := by
  have left := data.u.get (i := e) edge
  have right := data.v.get (i := e) edge
  have cand := columnCode tree row left right a b
  have hit := allView (E := E) (fun i j ↦ (D i).R (e i) j →
    column (T i) (s i) ((D i).u (e i)) ((D i).v (e i)) (x i) (y i) -
    column (T i) ((D i).r j) ((D i).u (e i)) ((D i).v (e i))
      ((D i).x (e i) j) ((D i).y (e i) j) ∈
      correction (T i) (K i) (s i) ⊔ correction (T i) (K i) ((D i).r j)) ?_
  · exact hit.iff fun _ ↦ Iff.rfl
  intro j
  have old := columnCode tree (data.r j) left right ((data.x j).entry edge) ((data.y j).entry edge)
  refine ((givenMem data edge j).imp (Q := fun _ _ ↦ True) ?_).iff fun _ ↦ Iff.rfl
  refine correctionCode tree mask row (data.r j) ?_
  exact row.len.vector fun _ l t ↦ ((cand.pull l).entry t).subQ ((old.pull l).entry t)

private theorem trySignsCode (tree : Known E T) (data : Given E D)
    (mask : SP E (fun i ↦ .mask (K i))) (row : SP E (fun i ↦ .rats (s i)))
    (edge : SP E (fun i ↦ .idx (e i).val)) :
    SP E (fun i ↦ let p := trySigns (passes (D i) (T i) (K i) (s i) (e i))
      Value.pair (.rat p.1) (.rat p.2)) := by
  have pos := Run.oneQ E
  have neg := pos.negQ
  have pp := passesCode tree data mask row edge pos pos
  have pn := passesCode tree data mask row edge pos neg
  have np := passesCode tree data mask row edge neg pos
  refine (pp.ite (pos.both pos) (pn.ite (pos.both neg)
    (np.ite (neg.both pos) (neg.both neg)))).congr fun i ↦ ?_
  simp only [trySigns]
  split_ifs <;> rfl

theorem repairCode :
    open Finset Matrix Module Binary Function Cap Saturation in
    open StarRepair StarCode in
    ∀ {Ω : Type} {E : Env Ω} {N m : Ω → ℕ}
      {T : ∀ i, ForestLift.Tree (Fin (m i))} {D : ∀ i, Table (N i) (m i)}
      {K : ∀ i, Finset (Fin (m i))} {f : ∀ i, Fin (m i) → Fin (m i)}, Known E T → Given E D →
      SP E (fun i ↦ .mask (K i)) → SP E (fun i ↦ Path.labels (f i)) →
      SP E (fun i ↦ (repair (D i) (T i) (K i) (f i)).output) := by
  intro Ω E N m T D K f tree data mask rep
  have row := chooseRowCode data rep
  have pairs : SP E (fun i ↦ Value.vec (N i) fun e ↦
      let q := repair (D i) (T i) (K i) (f i)
      Value.pair (.rat (q.x e)) (.rat (q.y e))) := by
    refine data.u.len.vec fun F l e ↦ ?_
    have forest : Known F (fun i ↦ T i.1) :=
      ⟨tree.up.pull l,tree.ht.pull l,tree.paths.pull l,tree.liveMask.pull l⟩
    have rows : Given F (fun i ↦ D i.1) :=
      ⟨data.u.pull l,data.v.pull l,fun j ↦ (data.dom j).pull l,fun j ↦ (data.r j).pull l,
        fun j ↦ (data.x j).pull l,fun j ↦ (data.y j).pull l⟩
    exact trySignsCode forest rows (mask.pull l) (row.pull l) e
  unfold Form.output
  refine row.both (Q := fun _ _ ↦ True) ?_
  refine Run.both (P := fun _ _ ↦ True) (Q := fun _ _ ↦ True) ?_ ?_
  · exact pairs.len.vector fun _ l e ↦ ((pairs.pull l).get (i := fun i ↦ i.2) e).fst
  exact pairs.len.vector fun _ l e ↦ ((pairs.pull l).get (i := fun i ↦ i.2) e).snd

end GroupOptimization.DeltaModularIP.Shared.ForestCode

/-! # Recovering the signed incidence matrix from the merged form -/

namespace GroupOptimization.DeltaModularIP.Shared.ForestCode

open ForestLift StarCode GroupSFM GroupSFM.Machine Gain.Reading
open scoped Classical

private theorem matrixCode {Ω : Type} {E : Env Ω} {N m : Ω → ℕ}
    {T : ∀ i, ForestLift.Tree (Fin (m i))} {Q : ∀ i, Form (N i) (m i)}
    {a z : ∀ i, Fin (N i) → Fin (m i)}
    (forest : Known E T) (left : SP E (fun i ↦ Path.labels (a i)))
    (right : SP E (fun i ↦ Path.labels (z i))) (form : SP E (fun i ↦ (Q i).output)) :
    SP E (fun i ↦ makeChart (fun v e ↦ (Q i).matrix (T i) (a i) (z i) e v)) := by
  refine forest.liveMask.len.vec fun _ l v ↦ (left.len.pull l).vector fun F k e ↦ ?_
  have active := ((forest.liveMask.pull l).mem v).pull k
  have p := (left.pull (k.trans l)).get (i := fun i ↦ i.2) e
  have q := (right.pull (k.trans l)).get (i := fun i ↦ i.2) e
  have x := (form.snd.fst.pull (k.trans l)).entry e
  have y := (form.snd.snd.pull (k.trans l)).entry e
  have first := ((v.pull k).eqFin p).ite x (Run.zeroQ F)
  have last := ((v.pull k).eqFin q).ite y (Run.zeroQ F)
  have h : SP F (fun i ↦ .rat (if i.1.2 = a i.1.1 i.2 then (Q i.1.1).x i.2 else 0)) :=
    first.congr fun _ ↦ by split <;> rfl
  have g : SP F (fun i ↦ .rat (if i.1.2 = z i.1.1 i.2 then (Q i.1.1).y i.2 else 0)) :=
    last.congr fun _ ↦ by split <;> rfl
  refine (active.ite (h.addQ g) (Run.zeroQ F)).congr fun i ↦ ?_
  by_cases hv : i.1.2 ∈ live (T i.1.1) <;> simp [Form.matrix,incidence,hv]
  split_ifs <;> rfl

theorem mergeCode_of (machine : (
    open Finset Matrix Module Binary Function Cap Saturation in
    open StarRepair in
    ∀ {Ω : Type} {E : Env Ω} {N m : Ω → ℕ}
      {T : ∀ i, ForestLift.Tree (Fin (m i))} {D : ∀ i, Table (N i) (m i)}
      {K : ∀ i, Finset (Fin (m i))} {f : ∀ i, Fin (m i) → Fin (m i)}, Known E T → Given E D →
      SP E (fun i ↦ .mask (K i)) → SP E (fun i ↦ Path.labels (f i)) →
      SP E (fun i ↦ (repair (D i) (T i) (K i) (f i)).output))) :
    open Finset Matrix Module Binary Function Cap Saturation in
    open StarRepair in
    ∀ {Ω : Type} {E : Env Ω} {N m : Ω → ℕ}
      {T : ∀ i, ForestLift.Tree (Fin (m i))} {D : ∀ i, Table (N i) (m i)}
      {P : ∀ i, Set (Fin (N i))}, Known E T → Given E D →
      SP E (fun i ↦ .mask (P i).toFinset) →
      SP E (fun i ↦ makeChart (fun v e ↦
        ((D i).merge (T i) (P i)).matrix (T i) (D i).u (D i).v e v)) := by
  intro Ω E N m T D P forest data mask
  have terms := terminalCode forest data mask
  have reps := representativeCode forest terms
  exact matrixCode (Q := fun i ↦ (D i).merge (T i) (P i))
    forest data.u data.v (machine forest data terms reps)

end GroupOptimization.DeltaModularIP.Shared.ForestCode

/-! # Selecting and computing common pivot edges -/

namespace GroupOptimization.DeltaModularIP.Shared.ForestCode

open Finset ForestLift StarCode GroupSFM GroupSFM.Machine
open scoped Classical

theorem pick :
    open Matrix Module Binary Function Cap Saturation in
    open StarRepair in
    open Gain.Reading in
    ∀ {N m : ℕ} (a z : Fin N → Fin m) (A : Fin 4 → Finset (Fin m))
      (T : ForestLift.Tree (Fin m)) (P : Set (Fin N)), Sector a z A T P →
      ∃ B, Selects a z A T P B := by
  intro N m a z A T P h
  let C (v : live T) := candidates a z A T P v.val
  have nonempty (v : live T) : (C v).Nonempty := by
    obtain ⟨e,he,adj,all⟩ := h.steps v v.property
    exact ⟨e,mem_filter.mpr ⟨mem_univ _,v.property,he,adj,all⟩⟩
  let edge (v : live T) := (C v).min' (nonempty v)
  have chosen (v : live T) : edge v ∈ P ∧ adjacent a z (edge v) v (T.up v) ∧
      ∀ j, onDomain a z A (edge v) j :=
    (mem_filter.mp (show edge v ∈ candidates a z A T P v.val from
      min'_mem _ (nonempty v))).2.2
  let B : ForestLift.Basis T (a ∘ (Subtype.val : P → Fin N)) (z ∘ Subtype.val) :=
    ⟨fun v ↦ ⟨edge v,(chosen v).1⟩,fun v ↦ (chosen v).2.1⟩
  refine ⟨B,?_,fun v ↦ (chosen v).2.2,?_⟩
  · intro v
    change step ∅ (C v) = {edge v}
    rw [step,dite_eq_left (nonempty v)]
    rfl
  intro v hv
  simp [pivots,candidates,hv,step]

variable {Ω : Type} {E : Env Ω} {N m r : Ω → ℕ}
    {H : ∀ i, Matrix (Fin (r i)) (Fin (N i)) ℤ}
    {a z : ∀ i, Fin (N i) → Fin (m i)}
    {A : ∀ i, Fin 4 → Finset (Fin (m i))}

theorem onDomainCode (src : SP E (fun i ↦ pack (H i) (a i) (z i)))
    (masks : ∀ j, SP E (fun i ↦ .mask (A i j))) (j : View) :
    SP E (fun i ↦ .mask {e | onDomain (a i) (z i) (A i) e j}) := by
  refine (domainCode src (masks j.castSucc)).congr fun i ↦ ?_
  congr 1
  ext e
  rw [Set.mem_toFinset,mem_filter,and_iff_right (mem_univ _)]
  rfl

private theorem forall_view (p : View → Prop) :
    (p 0 ∧ p 1 ∧ p 2) ↔ ∀ j, p j := by
  constructor
  · rintro ⟨a,b,c⟩ j
    fin_cases j
    · exact a
    · exact b
    exact c
  exact fun h ↦ ⟨h 0,h 1,h 2⟩

theorem pivotCode :
    open Matrix Module Binary Function Cap Saturation in
    open StarRepair in
    open Gain.Reading in
    ∀ {Ω : Type} {E : Env Ω} {N m r : Ω → ℕ}
      {H : ∀ i, Matrix (Fin (r i)) (Fin (N i)) ℤ}
      {a z : ∀ i, Fin (N i) → Fin (m i)}
      {A : ∀ i, Fin 4 → Finset (Fin (m i))} {T : ∀ i, ForestLift.Tree (Fin (m i))}
      {P : ∀ i, Set (Fin (N i))},
      SP E (fun i ↦ pack (H i) (a i) (z i)) → (∀ j, SP E (fun i ↦ .mask (A i j))) →
      Known E T → SP E (fun i ↦ .mask (P i).toFinset) →
      SP E (fun i ↦ Value.vec (m i) fun v ↦ .mask (pivots (a i) (z i) (A i) (T i) (P i) v)) := by
  intro Ω E N m r H a z A T P src masks known subset
  refine src.fst.vec fun _ l v ↦ ?_
  have edges := src.snd.snd
  have liveTest := (known.liveMask.pull l).mem v
  have up := (known.up.pull l).get (i := fun i ↦ i.2) v
  refine stepCode (edges.fst.len.pull l).empty ?_
  refine (edges.fst.len.pull l).mask fun _ k e ↦ ?_
  have p := (edges.fst.pull (k.trans l)).get (i := fun i ↦ i.2) e
  have q := (edges.snd.pull (k.trans l)).get (i := fun i ↦ i.2) e
  have forward := (p.eqFin (v.pull k)).conj (q.eqFin (up.pull k))
  have backward := (q.eqFin (v.pull k)).conj (p.eqFin (up.pull k))
  have test := fun j ↦ ((onDomainCode src masks j).pull (k.trans l)).mem e
  have all := (test 0).conj ((test 1).conj (test 2))
  have good := ((subset.pull (k.trans l)).mem e).conj ((forward.disj backward).conj all)
  refine ((liveTest.pull k).conj good).iff fun i ↦ ?_
  simp only [candidates,mem_filter,mem_univ,true_and,Set.mem_toFinset,adjacent,← forall_view]

end GroupOptimization.DeltaModularIP.Shared.ForestCode

/-! # Normalizing three views and stitching their merge to the fourth chart -/

namespace GroupOptimization.DeltaModularIP.Shared.ForestCode

open ForestLift StarCode GroupSFM GroupSFM.Machine
open scoped Classical

theorem mergeCode :
    open Finset Matrix Module Binary Function Cap Saturation in
    open StarRepair in
    open Gain.Reading in
    ∀ {Ω : Type} {E : Env Ω} {N m : Ω → ℕ}
      {T : ∀ i, ForestLift.Tree (Fin (m i))} {D : ∀ i, Table (N i) (m i)}
      {P : ∀ i, Set (Fin (N i))}, Known E T → Given E D →
      SP E (fun i ↦ .mask (P i).toFinset) →
      SP E (fun i ↦ makeChart (fun v e ↦
        ((D i).merge (T i) (P i)).matrix (T i) (D i).u (D i).v e v)) := mergeCode_of repairCode

theorem viewsCode :
    open Finset Matrix Module Binary Function Cap Saturation in
    open StarRepair in
    open Gain.Reading Subdivision in
    ∀ {Ω : Type} {E : Env Ω} {N m r : Ω → ℕ}
      {H : ∀ i, Matrix (Fin (r i)) (Fin (N i)) ℤ}
      {a z : ∀ i, Fin (N i) → Fin (m i)}
      {A : ∀ i, Fin 4 → Finset (Fin (m i))} {X : ∀ i, Fin 4 → Fin (m i) → Fin (N i) → ℚ}
      {T : ∀ i, ForestLift.Tree (Fin (m i))} {P : ∀ i, Set (Fin (N i))},
      SP E (fun i ↦ pack (H i) (a i) (z i)) → (∀ j, SP E (fun i ↦ .mask (A i j))) →
      (∀ j, SP E (fun i ↦ makeChart (X i j))) → Known E T → SP E (fun i ↦ .mask (P i).toFinset) →
      Given E (fun i ↦ views (a i) (z i) (A i) (X i) (T i) (P i)) := by
  intro Ω E N m r H a z A X T P src masks charts forest sector
  have pivot := pivotCode src masks forest sector
  have normalized (j : View) := formCode src forest pivot (charts j.castSucc)
  exact ⟨src.snd.snd.fst,src.snd.snd.snd,onDomainCode src masks,
    fun j ↦ (normalized j).fst,fun j ↦ (normalized j).snd.fst,fun j ↦ (normalized j).snd.snd⟩

theorem stitchCode :
    open Finset Matrix Module Binary Function Cap Saturation in
    open StarRepair in
    open Gain.Reading Subdivision in
    ∀ {Ω : Type} {E : Env Ω} {N m r : Ω → ℕ}
      {H : ∀ i, Matrix (Fin (r i)) (Fin (N i)) ℤ}
      {a z : ∀ i, Fin (N i) → Fin (m i)}
      {A : ∀ i, Fin 4 → Finset (Fin (m i))} {X : ∀ i, Fin 4 → Fin (m i) → Fin (N i) → ℚ}
      {T : ∀ i, ForestLift.Tree (Fin (m i))} {P : ∀ i, Set (Fin (N i))},
      SP E (fun i ↦ pack (H i) (a i) (z i)) → (∀ j, SP E (fun i ↦ .mask (A i j))) →
      (∀ j, SP E (fun i ↦ makeChart (X i j))) → Known E T → SP E (fun i ↦ .mask (P i).toFinset) →
      SP E (fun i ↦ makeChart (stitch (a i) (z i) (A i) (X i) (T i) (P i))) := by
  intro Ω E N m r H a z A X T P src masks charts forest sector
  have table := viewsCode src masks charts forest sector
  have merged := mergeCode forest table sector
  refine src.fst.vec fun _ l v ↦ ?_
  have row := (merged.pull l).get (i := fun i ↦ i.2) v
  have last := ((charts 3).pull l).get (i := fun i ↦ i.2) v
  refine (sector.len.pull l).vector fun _ k e ↦ ?_
  have inside := (sector.pull (k.trans l)).mem e
  refine (inside.ite ((row.pull k).entry e) ((last.pull k).entry e)).congr fun i ↦ ?_
  by_cases h : i.2 ∈ P i.1.1 <;> simp [stitch,h]

end GroupOptimization.DeltaModularIP.Shared.ForestCode
