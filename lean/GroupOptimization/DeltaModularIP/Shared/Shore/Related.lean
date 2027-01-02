import GroupOptimization.DeltaModularIP.Shared.PortChart.PortReaderCode
import GroupOptimization.DeltaModularIP.Shared.PortMap.PortPanelCode
import GroupOptimization.DeltaModularIP.Shared.Shore.Dual

/-! # Every physical label has exactly one position -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Shore

open Finset Matrix Module Function
open Binary PortMinor Saturation PortMap Replication DisplayTree
open PortChart (Bin)
open scoped Classical

variable {n : ℕ} {S : Family n} {p : Fin n → ℕ}

theorem label_mem (S : Family n) (i) (j : Domain S i) :
    label S i j ∈ S i := (S i).orderEmbOfFin_mem rfl j

theorem label_surj (S : Family n) (i j) (hj : j ∈ S i) :
    ∃ a, label S i a = j := by
  obtain ⟨a,h⟩ := ((S i).orderIsoOfFin rfl).surjective ⟨j,hj⟩
  exact ⟨a,congrArg Subtype.val h⟩

theorem columns :
    ∀ {n : ℕ} (S : Family n), Partition S → Bijective (physical S) := by
  intro n S h
  constructor
  · rintro (⟨i,x⟩|a) (⟨j,y⟩|b) eq
    · change label S i x = label S j y at eq
      have same := (h (label S j y)).unique (eq ▸ label_mem S i x) (label_mem S j y)
      subst j
      have ex : x = y := ((S i).orderEmbOfFin rfl).injective eq
      subst y
      rfl
    · exact b.elim
    · exact a.elim
    exact a.elim
  intro j
  obtain ⟨i,mem,_⟩ := h j
  obtain ⟨a,eq⟩ := label_surj S i j mem
  exact ⟨.inl ⟨i,a⟩,eq⟩

def cells (h : Partition S) : Fin n ≃ Cells S :=
  (Equiv.ofBijective _ (columns S h)).symm

end GroupOptimization.DeltaModularIP.Shared.Shore

end

namespace GroupOptimization.DeltaModularIP.Shared.Shore

open GroupSFM GroupSFM.Machine
open scoped Classical

theorem position :
    open Finset Matrix Module Function in
    open Binary PortMinor Saturation PortMap Replication DisplayTree in
    open PortChart (Bin) in
    open GroupConstrainedIP in
    ∀ {Ω : Type} {E : Env Ω} {n : Ω → ℕ} {S : ∀ i, Family (n i)}
      {e : ∀ i, Fin (n i) ≃ Cells (S i)} {x : ∀ i, Fin (n i)},
      SP E (fun i ↦ masks (S i)) → SP E (fun i ↦ .idx (x i).val) →
      (∀ i, ⇑(e i).symm = physical (S i)) →
      ∃ (a : ∀ i, Fin (n i)) (j : ∀ i, Domain (S i) (a i)),
        (∀ i, e i (x i) = .inl ⟨a i,j i⟩) ∧
        SP E (fun i ↦ .idx (a i).val) ∧ SP E (fun i ↦ .idx (j i).val) := by
  intro Ω E n S e x data key eq
  have ex (i) : ∃ a, x i ∈ S i a := by
    have h := (e i).symm_apply_apply (x i)
    rw [eq] at h
    rcases hx : e i (x i) with ⟨a,j⟩ | z
    · rw [hx] at h
      change label (S i) a j = x i at h
      exact ⟨a,h ▸ label_mem (S i) a j⟩
    exact z.elim
  let a := fun i ↦ pick (ex i)
  have code : SP E (fun i ↦ .idx (a i).val) := by
    refine data.len.selectIndex (R := fun i k ↦ x i ∈ S i k) ex fun _ l j ↦ ?_
    exact ((data.pull l).get (i := fun i ↦ i.2) j).mem (key.pull l)
  have sub : SP E (fun i ↦ .mask (S i (a i))) := data.get code
  have localEx (i) := label_surj (S i) (a i) (x i) (pick_spec (ex i))
  refine ⟨a,fun i ↦ pick (localEx i), ?_, code, ?_⟩
  · intro i
    apply (e i).symm.injective
    rw [Equiv.symm_apply_apply, eq]
    exact (pick_spec (localEx i)).symm
  have ids := sub.orderedIndices (r := fun i ↦ (S i (a i)).card) fun _ ↦ rfl
  refine sub.card.selectIndex (R := fun i k ↦ label (S i) (a i) k = x i)
    localEx fun _ l j ↦ ?_
  exact ((ids.pull l).get (i := fun i ↦ i.2) j).eqFin (key.pull l)

end GroupOptimization.DeltaModularIP.Shared.Shore

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Shore

open DisplayTree GroupSFM GroupSFM.Machine
open scoped Classical

private def emit {n : ℕ} (L : Rational n) (S : Family n)
    (a : Fin n) (j : Domain S a) : Finset (Fin n) :=
  let Q := segment L (S a) true
  if ∀ b, same Q j b → j ≤ b then (groupOf Q j).image (label S a) else ∅

private theorem emitCode (related : (
    open Finset Matrix Module Function in
    open Binary PortMinor Saturation PortMap Replication in
    open PortChart (Bin) in
    open GroupConstrainedIP in
    ∀ {Ω : Type} {E : Env Ω} {r n : Ω → ℕ}
      {M : ∀ i, Matrix (Fin (r i)) (Fin (n i)) ℤ}
      {a b : ∀ i, Fin (n i)}, SP E (fun i ↦ OddPivot.input (M i)) →
      SP E (fun i ↦ .idx (a i)) → SP E (fun i ↦ .idx (b i)) →
      (∀ i, Cap.rho (Cap.rowSpace (M i)) = 1) →
      SP E (fun i ↦ .bit (decide (same (Cap.rowSpace (M i)) (a i) (b i)))))) {Ω : Type} {E : Env Ω} {n r : Ω → ℕ}
    {S : ∀ i, Family (n i)} {H : ∀ i, Matrix (Fin (r i)) (Fin (n i)) ℤ}
    {a : ∀ i, Fin (n i)} {j : ∀ i, Domain (S i) (a i)}
    (data : SP E (fun i ↦ OddPivot.input (H i))) (mask : SP E (fun i ↦ .mask (S i (a i))))
    (key : SP E (fun i ↦ .idx (j i).val))
    (cap : ∀ i, Cap.rho (segment (Cap.rowSpace (H i)) (S i (a i)) true) = 1) :
    SP E (fun i ↦ .mask (emit (Cap.rowSpace (H i)) (S i) (a i) (j i))) := by
  obtain ⟨d,B,mat,eq⟩ :=
    rationalSegment true (H := H) (X := fun i ↦ S i (a i)) data mask
  let Q i := segment (Cap.rowSpace (H i)) (S i (a i)) true
  have group : SP E (fun i ↦ .mask (groupOf (Q i) (j i))) := by
    refine mask.card.mask fun F l k ↦ ?_
    have h := related (E := F) (M := fun i ↦ B i.1) (a := fun i ↦ j i.1) (b := fun i ↦ i.2)
      (mat.pull l) (key.pull l) k (fun i ↦ by rw [eq]; exact cap _)
    exact h.iff fun i ↦ by simp [groupOf,eq,Q]
  have first : SP E (fun i ↦ .bit (decide (∀ b, same (Q i) (j i) b → j i ≤ b))) := by
    refine mask.card.all (R := fun i b ↦ same (Q i) (j i) b → j i ≤ b) fun _ l k ↦ ?_
    exact (((group.pull l).mem k).imp ((key.pull l).le k)).iff fun _ ↦ by
      simp [groupOf]
  have ids := mask.orderedIndices (r := fun i ↦ (S i (a i)).card) fun _ ↦ rfl
  refine mask.len.mask fun F l x ↦ ?_
  have hit : SP F (fun i ↦ .bit (decide (∃ b ∈ groupOf (Q i.1) (j i.1),
      label (S i.1) (a i.1) b = i.2))) := by
    refine (mask.card.pull l).any (R := fun (i : Steps n) (b : Domain (S i.1) (a i.1)) ↦ b ∈ groupOf (Q i.1) (j i.1) ∧
      label (S i.1) (a i.1) b = i.2) fun _ t b ↦ ?_
    have z := (ids.pull (t.trans l)).get (i := fun i ↦ i.2) b
    exact ((group.pull (t.trans l)).mem b).conj (z.eqFin (x.pull t))
  refine ((first.pull l).conj hit).iff fun i ↦ ?_
  unfold emit
  dsimp only [Q]
  split
  · next h => rw [and_iff_right h, Finset.mem_image]
  next h => simp [h]

private def refined {n : ℕ} (L : Rational n) {S : Family n} (part : Partition S) :
    Family n := fun x ↦ Sum.elim (fun z ↦ emit L S z.1 z.2) Empty.elim (cells part x)

theorem refineCodeOf (related : (
    open Finset Matrix Module Function in
    open Binary PortMinor Saturation PortMap Replication in
    open PortChart (Bin) in
    open GroupConstrainedIP in
    ∀ {Ω : Type} {E : Env Ω} {r n : Ω → ℕ}
      {M : ∀ i, Matrix (Fin (r i)) (Fin (n i)) ℤ}
      {a b : ∀ i, Fin (n i)}, SP E (fun i ↦ OddPivot.input (M i)) →
      SP E (fun i ↦ .idx (a i)) → SP E (fun i ↦ .idx (b i)) →
      (∀ i, Cap.rho (Cap.rowSpace (M i)) = 1) →
      SP E (fun i ↦ .bit (decide (same (Cap.rowSpace (M i)) (a i) (b i)))))) :
    open Finset Matrix Module Function in
    open Binary PortMinor Saturation PortMap Replication in
    open PortChart (Bin) in
    open GroupConstrainedIP in
    ∀ {Ω : Type} {E : Env Ω} {n r : Ω → ℕ} {S : ∀ i, Family (n i)}
      {H : ∀ i, Matrix (Fin (r i)) (Fin (n i)) ℤ},
      SP E (fun i ↦ OddPivot.input (H i)) → SP E (fun i ↦ masks (S i)) →
      (∀ i, Partition (S i) ∧ Promising (Cap.rowSpace (H i)) (S i)) →
      ∃ T : ∀ i, Family (n i), SP E (fun i ↦ masks (T i)) ∧
        ∀ i, Refinement (Cap.rowSpace (H i)) (S i) (T i) := by
  intro Ω E n r S H data masks ok
  refine ⟨fun i ↦ refined (Cap.rowSpace (H i)) (ok i).1, ?_, ?_⟩
  · refine masks.len.vec fun F l x ↦ ?_
    obtain ⟨a,j,eq,part,key⟩ := position (S := fun i : Steps n ↦ S i.1)
      (e := fun i ↦ cells (ok i.1).1) (x := fun i ↦ i.2) (masks.pull l) x (fun _ ↦ rfl)
    have code := emitCode related (E := F) (H := fun i ↦ H i.1) (S := fun i ↦ S i.1)
      (a := a) (j := j) (data.pull l) ((masks.pull l).get part) key
      (fun i ↦ ((ok i.1).2 (a i)).2.1)
    exact code.congr fun i ↦ by simp [refined,eq]
  intro i b k
  have h : cells (ok i).1 (label (S i) b k) = .inl ⟨b,k⟩ :=
    (cells (ok i).1).apply_symm_apply (.inl ⟨b,k⟩)
  simp [refined,h,emit]

end GroupOptimization.DeltaModularIP.Shared.Shore

end

namespace GroupOptimization.DeltaModularIP.Shared.Shore

open GroupSFM GroupSFM.Machine PortMinor PortMap
open scoped Classical

private theorem entry {n : ℕ} (S : Family n) {p : Fin n → ℕ} (D : Boards (Domain S) p)
    (g : Rows p) (a : Fin n) (j : Domain S a) :
    (privateMat (base D) Empty g (.inl ⟨a,j⟩) : ℚ) =
      ∑ k : Domain S g.1, if g.1 = a ∧ k.val = j.val then
        ((D g.1).T g.2 k : ℚ) else 0 := by
  rcases g with ⟨u,v⟩
  by_cases h : u = a
  · subst a
    simp [privateMat, base, ← Fin.ext_iff]
  simp [privateMat,h]

private theorem entryCode {Ω : Type} {E : Env Ω} {n : Ω → ℕ}
    {S : ∀ i, Family (n i)} {p : ∀ i, Fin (n i) → ℕ}
    {D : ∀ i, Boards (Domain (S i)) (p i)} {g : ∀ i, Rows (p i)}
    {a : ∀ i, Fin (n i)} {j : ∀ i, Domain (S i) (a i)}
    (data : SP E (fun i ↦ blocks (S i) (D i)))
    (row : SP E (fun i ↦ .pair (.idx (g i).1.val) (.idx (g i).2.val)))
    (part : SP E (fun i ↦ .idx (a i).val)) (col : SP E (fun i ↦ .idx (j i).val)) :
    SP E (fun i ↦ .rat (privateMat (base (D i)) Empty (g i) (.inl ⟨a i,j i⟩))) := by
  have info := data.get (i := fun i ↦ (g i).1) row.fst
  have line := info.fst.fst.get (i := fun i ↦ (g i).2) row.snd
  have hit := row.fst.eqFin part
  simp only [entry]
  refine line.len.sumQ fun F l k ↦ ?_
  have same := k.castQ.eqQ (col.pull l).castQ
  have val := (line.pull l).entry k
  refine (((hit.pull l).conj same).ite val (Run.zeroQ F)).congr fun i ↦ ?_
  simp [apply_ite Value.rat]

theorem privateCode :
    open Finset Matrix Module Function in
    open Binary Saturation Replication DisplayTree in
    open PortChart (Bin) in
    open GroupConstrainedIP in
    ∀ {Ω : Type} {E : Env Ω} {n : Ω → ℕ} {S : ∀ i, Family (n i)}
      {p : ∀ i, Fin (n i) → ℕ} {D : ∀ i, Boards (Domain (S i)) (p i)} {e : ∀ i, Fin (n i) ≃ Cells (S i)}
      {f : Ω → ℕ} {ρ : ∀ i, Fin (f i) ≃ Rows (p i)},
      SP E (fun i ↦ masks (S i)) → SP E (fun i ↦ blocks (S i) (D i)) →
      (∀ i, ⇑(e i).symm = physical (S i)) → SP E (fun i ↦ rowKeys (ρ i)) →
      SP E (fun i ↦ .integerMatrix ((privateMat (base (D i)) Empty).submatrix (ρ i) (e i))) := by
  intro Ω E n S p D e f ρ masks data eq rows
  refine rows.len.vec fun _ l r ↦ (masks.len.pull l).vector fun F t c ↦ ?_
  have keys := ((rows.pull l).get (i := fun i ↦ i.2) r).pull t
  obtain ⟨a,j,h,part,col⟩ := position (e := fun i ↦ e i.1.1)
    (x := fun i ↦ i.2) (masks.pull (t.trans l)) c (fun i ↦ eq i.1.1)
  refine (entryCode (g := fun i ↦ ρ i.1.1 i.1.2) (a := a) (j := j)
    (data.pull (t.trans l)) keys part col).congr fun i ↦ ?_
  simp [h]

end GroupOptimization.DeltaModularIP.Shared.Shore

namespace GroupOptimization.DeltaModularIP.Shared.Shore

open Finset DisplayTree
open scoped Classical

variable {n : ℕ}

private theorem least_member (Q : Rational n) (j : Fin n) :
    ∃ m, same Q m j ∧ ∀ b, same Q m b → m ≤ b := by
  have live : (groupOf Q j).Nonempty :=
    ⟨j,mem_filter.mpr ⟨mem_univ _,fun _ _ ↦ Iff.rfl⟩⟩
  have hm : same Q j ((groupOf Q j).min' live) :=
    (mem_filter.mp (min'_mem _ live)).2
  refine ⟨_,fun X h ↦ (hm X h).symm,fun b hb ↦ min'_le _ b ?_⟩
  exact mem_filter.mpr ⟨mem_univ _,fun X h ↦ (hm X h).trans (hb X h)⟩

private theorem empty_piece (Q : Rational n) : subpiece Q ∅ := by
  constructor
  · intro z _
    simp
    exact Q.zero_mem
  intro X _
  exact .inl (Set.eq_empty_of_forall_notMem fun i ↦ by
    have := i.isLt
    simp at this)

theorem partitionRefined :
    open Matrix Module Function in
    open Binary PortMinor Saturation PortMap Replication in
    open PortChart (Bin) in
    ∀ {n : ℕ} {S T : Family n} {L : Rational n}, Partition S → Refinement L S T →
      Partition T ∧ ∀ k, ∃ (i : Fin n) (A : Finset (Domain S i)),
        T k = A.image (label S i) ∧ subpiece (segment L (S i) true) A := by
  intro n S T L part refineT
  constructor
  · intro x
    obtain ⟨i,hx,_⟩ := part x
    obtain ⟨j,rfl⟩ := label_surj S i x hx
    let Q := segment L (S i) true
    obtain ⟨m,hm,least⟩ := least_member Q j
    refine ⟨label S i m,?_,?_⟩
    · change label S i j ∈ T (label S i m)
      rw [refineT i m,ite_eq_left least]
      exact mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,hm⟩)
    intro y hy
    obtain ⟨k,hk,_⟩ := part y
    obtain ⟨c,rfl⟩ := label_surj S k y hk
    rw [refineT k c] at hy
    split at hy
    · rename_i first
      obtain ⟨b,hb,eq⟩ := mem_image.mp hy
      have ki : k = i := (part (label S i j)).unique (eq ▸ label_mem S k b) hx
      subst k
      have bj : b = j := ((S i).orderEmbOfFin rfl).injective eq
      subst b
      have hc : same Q c j := (mem_filter.mp hb).2
      have cm : same Q c m := fun X h ↦ (hc X h).trans (hm X h).symm
      exact congrArg (label S i) (le_antisymm (first m cm)
        (least c fun X h ↦ (cm X h).symm))
    simp at hy
  intro k
  obtain ⟨i,hi,_⟩ := part k
  obtain ⟨j,rfl⟩ := label_surj S i k hi
  refine ⟨i,?_⟩
  rw [refineT i j]
  split
  · exact ⟨_,rfl,component _ j⟩
  exact ⟨∅,by simp,empty_piece _⟩

end GroupOptimization.DeltaModularIP.Shared.Shore

namespace GroupOptimization.DeltaModularIP.Shared.Shore

open PortMap GroupSFM GroupSFM.Machine

theorem assemblePanel :
    open Finset Matrix Module Function in
    open Binary PortMinor Saturation Replication DisplayTree in
    open PortChart (Bin) in
    open scoped Classical in
    open GroupConstrainedIP in
    ∀ {Ω : Type} {E : Env Ω} {n : Ω → ℕ} {S : ∀ i, Family (n i)}
      {p : ∀ i, Fin (n i) → ℕ} {D : ∀ i, Boards (Domain (S i)) (p i)} {e : ∀ i, Fin (n i) ≃ Cells (S i)},
      SP E (fun i ↦ masks (S i)) → SP E (fun i ↦ blocks (S i) (D i)) →
      (∀ i, ⇑(e i).symm = physical (S i)) → (∀ i j, p i j ≤ (S i j).card) →
      ∃ (f : Ω → ℕ) (F : ∀ i, PortMap.Panel (n i) (n i * 3) (f i)),
        SP E (fun i ↦ (F i).encode) ∧ ∀ i,
          f i ≤ n i * n i ∧ panelMatches (D i) (ports (n i)) (e i) (F i) := by
  intro Ω E n S p D e masks blocks eq bound
  have small (i j) : p i j ≤ n i :=
    (bound i j).trans (by simpa using Finset.card_le_univ (S i j))
  obtain ⟨f,ρ,limit,rows⟩ := keys (D := D) blocks small
  have mat := privateCode (D := D) masks blocks eq rows
  obtain ⟨sendCode, receiveCode⟩ := toPortsOf position (D := D) masks blocks eq
  exact ⟨f, fun i ↦ panel (D i) (ports (n i)) (e i) (ρ i),
    (masks.len.mul (Run.const E 3)).both (mat.both (sendCode.both receiveCode)),
    fun i ↦ ⟨limit i, numbered _ _ _⟩⟩

end GroupOptimization.DeltaModularIP.Shared.Shore

/-! # Restrictions of supported words to stable sets -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Shore

open Finset Matrix Module Function
open Binary PortMinor Saturation PortMap Replication DisplayTree
open PortChart (Bin)
open scoped Classical

variable {n : ℕ} {X Y : Finset (Fin n)} {A : Finset (Fin X.card)}

private theorem numbering (X : Finset (Fin n)) (A : Finset (Fin X.card))
    {Y : Finset (Fin n)} (eq : Y = A.image (X.orderEmbOfFin rfl)) :
    ∃ e : Fin Y.card ≃ Fin A.card, X.orderEmbOfFin rfl ∘ A.orderEmbOfFin rfl ∘ e =
      Y.orderEmbOfFin rfl := by
  let i := X.orderEmbOfFin rfl
  let j := A.orderEmbOfFin rfl
  let k := Y.orderEmbOfFin rfl
  have valid (a) : ∃ b, i (j b) = k a := by
    have ha : k a ∈ A.image i := eq ▸ Y.orderEmbOfFin_mem rfl a
    obtain ⟨c,hc,h⟩ := mem_image.mp ha
    obtain ⟨b,rfl⟩ := (A.range_orderEmbOfFin rfl).ge hc
    exact ⟨b,h⟩
  choose f hf using valid
  refine ⟨Equiv.ofBijective f ⟨?_,?_⟩,funext hf⟩
  · intro a b h
    exact k.injective ((hf a).symm.trans (by rw [h,hf b]))
  intro b
  have hb : i (j b) ∈ Y := eq.symm ▸ mem_image_of_mem _ (A.orderEmbOfFin_mem rfl b)
  obtain ⟨a,h⟩ := (Y.range_orderEmbOfFin rfl).ge hb
  exact ⟨a,j.injective (i.injective ((hf a).trans h))⟩

theorem segment_word {K : Type} [Field K] (L : Submodule K (Fin n → K))
    (X : Finset (Fin n)) (p : Bool) (z : Fin X.card → K) :
    z ∈ segment L X p ↔ ∃ w ∈ L, (p = true → ∀ j ∉ X, w j = 0) ∧
      w ∘ X.orderEmbOfFin rfl = z := by
  cases p
  · constructor
    · rintro ⟨_,⟨w,hw,rfl⟩,rfl⟩
      exact ⟨w,hw,by simp,rfl⟩
    rintro ⟨w,hw,_,rfl⟩
    exact ⟨_,mem_project.mpr ⟨w,hw,rfl⟩,rfl⟩
  constructor
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨w,hw,off,rfl⟩ := mem_sectionSpace.mp hy
    exact ⟨w,hw,fun _ j hj ↦ congrFun off ⟨j,hj⟩,rfl⟩
  rintro ⟨w,hw,off,rfl⟩
  exact ⟨_,mem_sectionSpace.mpr ⟨w,hw,funext fun j ↦ off rfl j j.property,rfl⟩,rfl⟩

theorem segment_project {K : Type} [Field K] (L : Submodule K (Fin n → K))
    (X : Finset (Fin n)) : segment L X false = copies L (X.orderEmbOfFin rfl) := by
  ext z
  simp only [segment_word, Bool.false_eq_true, false_implies, true_and]
  rfl

private theorem split (L : Rational n) (X : Finset (Fin n)) (A : Finset (Fin X.card))
    {Y : Finset (Fin n)} (eq : Y = A.image (X.orderEmbOfFin rfl))
    (d : Fin Y.card → Fin X.card) (hd : X.orderEmbOfFin rfl ∘ d = Y.orderEmbOfFin rfl)
    (cl : stays (segment L X true) ↑A) (p : Bool) :
    segment L Y p = copies (segment L X p) d := by
  let g := X.orderEmbOfFin rfl
  have sub : Y ⊆ X := by
    rw [eq]
    exact image_subset_iff.mpr fun j _ ↦ X.orderEmbOfFin_mem rfl j
  have test (i) : g i ∈ Y ↔ i ∈ A := by
    rw [eq]
    exact ⟨fun h ↦ by
      obtain ⟨j,hj,eq⟩ := mem_image.mp h
      exact g.injective eq ▸ hj, mem_image_of_mem _⟩
  ext z
  rw [segment_word]
  constructor
  · rintro ⟨w,hw,off,rfl⟩
    refine ⟨w ∘ g,(segment_word ..).mpr ⟨w,hw,fun hp j hj ↦
      off hp j (mt (@sub j) hj),rfl⟩,?_⟩
    exact funext fun j ↦ congrArg w (congrFun hd j)
  rintro ⟨x,hx,rfl⟩
  cases p
  · obtain ⟨w,hw,_,rfl⟩ := (segment_word ..).mp hx
    exact ⟨w,hw,by simp,funext fun j ↦ congrArg w (congrFun hd j).symm⟩
  obtain ⟨w,hw,off,ans⟩ := (segment_word ..).mp (cl x hx)
  refine ⟨w,hw,?_,?_⟩
  · intro _ j hj
    by_cases h : j ∈ X
    · obtain ⟨i,rfl⟩ := (X.range_orderEmbOfFin rfl).ge h
      have hi : i ∉ A := mt (test i).mpr hj
      exact (congrFun ans i).trans (Set.indicator_of_notMem hi _)
    exact off rfl j h
  funext j
  have hh : g (d j) = Y.orderEmbOfFin rfl j := congrFun hd j
  have ha : d j ∈ A := (test _).mp (hh.symm ▸ Y.orderEmbOfFin_mem rfl j)
  rw [Function.comp_apply,← hh]
  exact (congrFun ans (d j)).trans (Set.indicator_of_mem ha _)

end GroupOptimization.DeltaModularIP.Shared.Shore

end

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Shore

open Finset Matrix GroupSFM GroupSFM.Machine GroupConstrainedIP OddPivot Stable
open scoped Classical

open private selectRows from GroupOptimization.DeltaModularIP.Shared.PortSign.PortProgram
open private pivot chartSpan from GroupOptimization.DeltaModularIP.Shared.PortSign.PortCharts

variable {n r : ℕ} {M : Matrix (Fin r) (Fin n) ℚ} {I : Fin r → Fin n}

private def edges (M : Matrix (Fin r) (Fin n) ℚ) :=
  univ.filter fun e : Fin n × Fin n ↦ ∃ i, M i e.1 ≠ 0 ∧ M i e.2 ≠ 0

private theorem edge {a b : Fin n} :
    (a,b) ∈ edges M ↔ ∃ i, M i a ≠ 0 ∧ M i b ≠ 0 := by
  simp [edges]

private theorem read_pivots (eye : M.submatrix id I = 1) {x : Fin n → ℚ}
    (hx : x ∈ Submodule.span ℚ (Set.range M.row)) : (x ∘ I) ᵥ* M = x := by
  have mem : ∃ c, c ᵥ* M = x := by
    rw [Submodule.mem_span_range_iff_exists_fun] at hx
    simp only [vecMul_eq_sum]
    exact hx
  obtain ⟨c,rfl⟩ := mem
  change (c ᵥ* M.submatrix id I) ᵥ* M = _
  rw [eye,vecMul_one]

private theorem stable_edge (eye : M.submatrix id I = 1) {X : Set (Fin n)}
    (closed : stays (Submodule.span ℚ (Set.range M.row)) X)
    {a b : Fin n} (h : (a,b) ∈ edges M) : a ∈ X ↔ b ∈ X := by
  obtain ⟨i,ha,hb⟩ := edge.mp h
  have here : M.row i ∈ Submodule.span ℚ (Set.range M.row) :=
    Submodule.subset_span (Set.mem_range_self i)
  have eq (j) : M i (I j) = if i = j then 1 else 0 := by
    simpa [Matrix.one_apply] using congrArg (fun A ↦ A i j) eye
  have masked := read_pivots eye (closed _ here)
  by_cases hi : I i ∈ X
  · have keys : X.indicator (M.row i) ∘ I = M.row i ∘ I := by
      funext j
      by_cases ij : i = j
      · subst j
        simp [hi]
      by_cases hj : I j ∈ X <;> simp [hj,eq,ij]
    rw [keys,read_pivots eye here] at masked
    have inside (j) (nz : M i j ≠ 0) : j ∈ X := by
      by_contra off
      exact nz (by simpa [off] using congrFun masked j)
    exact iff_of_true (inside a ha) (inside b hb)
  have keys : X.indicator (M.row i) ∘ I = 0 := by
    funext j
    by_cases ij : i = j
    · subst j
      simp [hi]
    by_cases hj : I j ∈ X <;> simp [hj,eq,ij]
  rw [keys,zero_vecMul] at masked
  have outside (j) (nz : M i j ≠ 0) : j ∉ X := by
    intro onX
    exact nz (by simpa [onX] using congrFun masked.symm j)
  exact iff_of_false (outside a ha) (outside b hb)

private theorem reachable (eye : M.submatrix id I = 1) (a b : Fin n) :
    CanReach (edges M) a b ↔ same (Submodule.span ℚ (Set.range M.row)) a b := by
  constructor
  · intro h X closed
    induction h with
    | refl => rfl
    | tail _ step ih => exact ih.trans (stable_edge eye closed step)
  intro h
  let X := {j | CanReach (edges M) a j}
  suffices stays (Submodule.span ℚ (Set.range M.row)) X from (h X this).mp .refl
  have both (i j) (nz : M i j ≠ 0) : I i ∈ X ↔ j ∈ X := by
    have one : M i (I i) ≠ 0 := by
      change M.submatrix id I i i ≠ 0
      rw [eye,Matrix.one_apply_eq]
      exact one_ne_zero
    exact ⟨fun r ↦ Relation.ReflTransGen.tail r (edge.mpr ⟨i,one,nz⟩),
      fun r ↦ Relation.ReflTransGen.tail r (edge.mpr ⟨i,nz,one⟩)⟩
  intro x hx
  rw [Submodule.mem_span_range_iff_exists_fun] at hx ⊢
  obtain ⟨c,rfl⟩ := hx
  refine ⟨fun i ↦ if I i ∈ X then c i else 0,?_⟩
  funext j
  by_cases hj : j ∈ X
  · rw [Set.indicator_of_mem hj,Finset.sum_apply,Finset.sum_apply]
    refine sum_congr rfl fun i _ ↦ ?_
    by_cases z : M i j = 0
    · simp [z]
    simp [(both i j z).mpr hj]
  rw [Set.indicator_of_notMem hj,Finset.sum_apply]
  refine sum_eq_zero fun i _ ↦ ?_
  by_cases z : M i j = 0
  · simp [z]
  simp [mt (both i j z).mp hj]

private theorem edgeCode {Ω : Type} {E : Env Ω} {n r : Ω → ℕ}
    {A : ∀ i, Matrix (Fin (r i)) (Fin (n i)) ℚ}
    (size : SP E (fun i ↦ .idx (n i))) (data : SP E (fun i ↦ matrix (A i))) :
    SP E (fun i ↦ (Numbering.fin (n i)).edges (edges (A i))) := by
  unfold Numbering.edges Numbering.table Numbering.fin
  refine size.vec fun _ l a ↦ (size.pull l).vec fun _ m b ↦ ?_
  refine ((data.len.pull (m.trans l)).any
    (R := fun (i : Steps (fun j : Steps n ↦ n j.1)) k ↦
      A i.1.1 k i.1.2 ≠ 0 ∧ A i.1.1 k i.2 ≠ 0) ?_).congr fun _ ↦
        congrArg Value.bit (decide_eq_decide.mpr edge.symm)
  intro F t k
  have row := (data.pull (t.trans (m.trans l))).get (i := fun i ↦ i.2) k
  have x := row.entry (a.pull (t.trans m))
  have y := row.entry (b.pull t)
  exact (x.eqQ (Run.zeroQ F)).neg.conj (y.eqQ (Run.zeroQ F)).neg

theorem related :
    open Module Function in
    open Binary PortMinor Saturation PortMap Replication DisplayTree in
    open PortChart (Bin) in
    ∀ {Ω : Type} {E : Env Ω} {r n : Ω → ℕ}
      {M : ∀ i, Matrix (Fin (r i)) (Fin (n i)) ℤ}
      {a b : ∀ i, Fin (n i)}, SP E (fun i ↦ OddPivot.input (M i)) →
      SP E (fun i ↦ .idx (a i)) → SP E (fun i ↦ .idx (b i)) →
      (∀ i, Cap.rho (Cap.rowSpace (M i)) = 1) →
      SP E (fun i ↦ .bit (decide (same (Cap.rowSpace (M i)) (a i) (b i)))) := by
  intro Ω E r n M a b data first last _
  obtain ⟨p,H,mat,h⟩ := selectRows (A := M) data.snd
  let I := fun i ↦ Normal.cols (h i).1
  have v (i) : valid (H i) (I i) := (Normal.unit (h i).1).ne_zero
  have rat : SP E (fun i ↦ .mat (overQ (H i))) := mat
  have tr := rat.transposed data.fst
  have order : SP E (fun i ↦ indices (I i)) :=
    tr.greedyOrder tr.len.empty (fun i ↦ Normal.rank (h i).1)
  let A := fun i ↦ chart (H i) (I i)
  have code := chartCode (H := H) order data.fst mat v
  have reach := Numbering.canReachCode (L := fun i ↦ Numbering.fin (n i))
    (D := fun i ↦ edges (A i)) (s := a) (t := b)
    (edgeCode (A := A) data.fst code) first last
  refine reach.iff fun i ↦ ?_
  rw [← (h i).2,← chartSpan (v i)]
  exact reachable (pivot (v i)) _ _

end GroupOptimization.DeltaModularIP.Shared.Shore

end

namespace GroupOptimization.DeltaModularIP.Shared.Shore

open GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates
open TrimodularIP.Margin TrimodularIP.Program
open DisplayTree RecoverRegular
open scoped Classical

private theorem segmentCode (p : Bool) {Ω : Type} {src : Ω → Value} {n r : Ω → ℕ}
    {H : ∀ i, Matrix (Fin (r i)) (Fin (n i)) ℤ} {X : ∀ i, Finset (Fin (n i))}
    (arg : Binary src (fun i ↦ capSource (H i)))
    (mask : Binary src (fun i ↦ .mask (X i))) :
    ∃ (d : Ω → ℕ) (B : ∀ i, Matrix (Fin (d i)) (Fin (X i).card) ℤ),
      Binary src (fun i ↦ OddPivot.input (B i)) ∧
      ∀ i, Cap.rowSpace (B i) = segment (Cap.rowSpace (H i)) (X i) p := by
  have run : Computes (binaryEnv src) (fun i y ↦
      ∃ (d : ℕ) (B : Matrix (Fin d) (Fin (X i).card) ℤ),
        y = OddPivot.input B ∧ Cap.rowSpace B = segment (Cap.rowSpace (H i)) (X i) p) := by
    refine Gain.Reading.Core.chooseAct arg.fst (arg.snd.pair mask) fun _ data ↦ ?_
    obtain ⟨d,B,out,eq⟩ := rationalSegment p (H := H) (X := X) data.fst data.snd
    exact ⟨_,out,fun i ↦ ⟨d i,B i,rfl,eq i⟩⟩
  obtain ⟨_,out,ok⟩ := run
  choose d B enc eq using ok
  exact ⟨d,B,actCongr out enc,eq⟩

theorem compile :
    open Finset Matrix Module Function in
    open Binary PortMinor Saturation PortMap Replication in
    open PortChart (Bin) in
    ∀ {Ω : Type} {src : Ω → Value} {n r : Ω → ℕ} {S : ∀ i, Family (n i)}
      {H : ∀ i, Matrix (Fin (r i)) (Fin (n i)) ℤ},
      BitData src (fun i ↦ RecoverRegular.capSource (H i)) → BitData src (fun i ↦ masks (S i)) →
      (∀ i, Fitted (Cap.rowSpace (H i)) (S i)) →
      ∃ (p : ∀ i, Fin (n i) → ℕ) (D : ∀ i, Boards (Domain (S i)) (p i)),
        BitData src (fun i ↦ blocks (S i) (D i)) ∧
        ∀ i, (∀ j, p i j ≤ (S i j).card) ∧ Correct (Cap.rowSpace (H i)) (S i) (D i) := by
  intro Ω src n r S H data code fit
  have arg := bitData_iff.mp data
  have enc := bitData_iff.mp code
  let d := Binary.arg (fun i : Steps n ↦ src i.1) (fun i ↦ .idx i.2.val)
  have mat := d.fst.seq (arg.pull Sigma.fst)
  have family := d.fst.seq (enc.pull Sigma.fst)
  let X := fun i : Steps n ↦ S i.1 i.2
  have mask : Binary _ (fun i ↦ .mask (X i)) :=
    Binary.map mat.fst (family.pair d.snd) fun _ h ↦ h.fst.get (i := fun i ↦ i.2) h.snd
  obtain ⟨_,U,left,lu⟩ := segmentCode true (H := fun i : Steps n ↦ H i.1) (X := X) mat mask
  obtain ⟨_,V,right,rv⟩ := segmentCode false (H := fun i : Steps n ↦ H i.1) (X := X) mat mask
  obtain ⟨p,B,out,ok⟩ := PortChart.blockProgram (U := U) (V := V)
    (bitData_iff.mpr mat.fst) (bitData_iff.mpr left.fst)
    (bitData_iff.mpr left.snd) (bitData_iff.mpr right.snd) (fun i ↦ by
      rw [lu,rv]
      exact fit i.1 i.2)
  refine ⟨fun i j ↦ p ⟨i,j⟩,fun i j ↦ B ⟨i,j⟩,bitData_iff.mpr ?_,fun i ↦
    ⟨fun j ↦ (ok ⟨i,j⟩).1,fun j ↦ ?_⟩⟩
  · exact Binary.tab arg.snd.fst (bitData_iff.mp out)
  have read := (ok ⟨i,j⟩).2
  rw [lu,rv] at read
  exact read

end GroupOptimization.DeltaModularIP.Shared.Shore

namespace GroupOptimization.DeltaModularIP.Shared.Shore

open GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates
open TrimodularIP.Margin TrimodularIP.Program PortMap
open scoped Classical

theorem attemptOf (assembled : (
    open Finset Matrix Module Function in
    open Binary PortMinor Saturation Replication DisplayTree in
    open PortChart (Bin) in
    ∀ {Ω : Type} {E : Env Ω} {n : Ω → ℕ} {S : ∀ i, Family (n i)}
      {p : ∀ i, Fin (n i) → ℕ} {D : ∀ i, Boards (Domain (S i)) (p i)} {e : ∀ i, Fin (n i) ≃ Cells (S i)},
      SP E (fun i ↦ masks (S i)) → SP E (fun i ↦ blocks (S i) (D i)) →
      (∀ i, ⇑(e i).symm = physical (S i)) → (∀ i j, p i j ≤ (S i j).card) →
      ∃ (f : Ω → ℕ) (F : ∀ i, PortMap.Panel (n i) (n i * 3) (f i)),
        SP E (fun i ↦ (F i).encode) ∧ ∀ i,
          f i ≤ n i * n i ∧ panelMatches (D i) (ports (n i)) (e i) (F i))) (hs : (
    open Finset Matrix Module Function in
    open Binary PortMinor Saturation Replication DisplayTree in
    open PortChart (Bin) in
    ∀ {n f r h k : ℕ} (S : Family n) {p : Fin n → ℕ} (D : Boards (Domain S) p)
      (e : Fin n ≃ Cells S) (F : PortMap.Panel n (n*3) f) (H : Matrix (Fin r) (Fin n) ℤ),
      Partition S → Correct (Cap.rowSpace H) S D → ⇑e.symm = physical S →
      panelMatches D (ports n) e F → Cap.rho (Cap.rowSpace H) ≤ h →
      Cap.rho (Cap.rowSpace (H * F.X)) ≤ h ∧
        ∀ y, F.answer h (2*k) H y → answer h k (Cap.rowSpace H) S (wrap S D F y))) :
    open Finset Matrix Module Function in
    open Binary PortMinor Saturation Replication DisplayTree in
    open PortChart (Bin) in
    ∀ h k {Ω : Type} {src : Ω → Value} {n r : Ω → ℕ} {S : ∀ i, Family (n i)}
      {H : ∀ i, Matrix (Fin (r i)) (Fin (n i)) ℤ},
      BitData src (fun i ↦ RecoverRegular.capSource (H i)) → BitData src (fun i ↦ masks (S i)) →
      (∀ i, Partition (S i) ∧ Fitted (Cap.rowSpace (H i)) (S i) ∧ Cap.rho (Cap.rowSpace (H i)) ≤ h) →
      BitRun src (fun i ↦ answer h k (Cap.rowSpace (H i)) (S i)) := by
  intro h k Ω src n r S H input sets pre
  obtain ⟨p,D,tables,good⟩ := compile (S := S) (H := H) input sets fun i ↦ (pre i).2.1
  let e := fun i ↦ cells (pre i).1
  have phys (i) : ⇑(e i).symm = physical (S i) := rfl
  have arg := bitData_iff.mp input
  have enc := bitData_iff.mp sets
  have tab := bitData_iff.mp tables
  have build : Computes (binaryEnv src) (fun i y ↦
      ∃ (f : ℕ) (F : PortMap.Panel (n i) (n i * 3) f),
        y = F.encode ∧ panelMatches (D i) (ports (n i)) (e i) F) := by
    refine Gain.Reading.Core.chooseAct arg.fst (enc.pair tab) fun _ a ↦ ?_
    obtain ⟨f,F,code,spec⟩ := assembled (S := S) (D := D) (e := e)
      a.fst a.snd phys (fun i ↦ (good i).1)
    exact ⟨_,code,fun i ↦ ⟨f i,F i,rfl,(spec i).2⟩⟩
  obtain ⟨_,code,spec⟩ := build
  choose f F eq matchesF using spec
  have panel : Binary src (fun i ↦ (F i).encode) := actCongr code eq
  have sound := fun i ↦ hs (h := h) (k := k) (S i) (D i) (e i) (F i) (H i)
    (pre i).1 (good i).2 (phys i) (matchesF i) (pre i).2.2
  have dim := (((indexBound arg.snd.fst).add (indexBound panel.fst)).add
    (indexBound (Act.len panel.snd.fst))).add (indexBound (Act.len arg.snd.snd))
  obtain ⟨_,_,_,run⟩ := panelCode h (2*k)
  obtain ⟨y,raw,ok⟩ := subroutine (arg.pair panel) dim fun i ↦ run (F i) (H i) (sound i).1
  have shape (i) : ∃ (b : Bool) (v : Value), y i = .pair (.bit b) v := by
    rcases ok i with ⟨_,no⟩|⟨_,_,_,yes⟩
    · exact ⟨false,_,no⟩
    exact ⟨true,_,yes⟩
  choose b v read using shape
  have out := (show Binary src y from raw).congr read
  have valid := fun i ↦ (sound i).2 (y i) (ok i)
  apply bitRun_iff.mpr
  refine Procedure.branch (C := fun i ↦ b i = true) (out.fst.congr fun _ ↦ by simp) ?_ ?_
  · have yes : Binary src (fun _ ↦ .bit true) := Act.bool arg.snd.fst true
    refine ((yes.pair (enc.pair (tab.pair (panel.pair out.snd)))).pull Subtype.val).result
      fun i ↦ ?_
    have h := valid i.val
    rw [read,i.property] at h
    exact h
  have no : Binary src (fun _ ↦ .bit false) := Act.bool arg.snd.fst false
  refine ((no.pair no).pull Subtype.val).result fun i ↦ ?_
  have h := valid i.val
  rw [read,Bool.eq_false_iff.mpr i.property] at h
  exact h

end GroupOptimization.DeltaModularIP.Shared.Shore

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Shore

open Finset DisplayTree
open GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates
open TrimodularIP.Margin TrimodularIP.Program
open scoped Classical

variable {P Q : Gain.Encoding}

private theorem leafProcess (run : Process P Q) : Process (leaf P) (leaf Q) := by
  intro Ω src z n L units dim data ok
  have seed := bitData_iff.mp units
  have size := bitData_iff.mp dim
  have raw := bitData_iff.mp data
  have test : Binary src (fun i ↦ .bit (decide (0 < n i))) :=
    Binary.map seed size fun E d ↦ (Run.zero E).lt d
  have no : Binary src (fun _ ↦ .bit false) := Act.bool seed.fst false
  apply bitRun_iff.mpr
  refine Procedure.branch test ?_ ?_
  · let π := fun i : {i // 0 < n i} ↦ i.val
    have live (i : {i // 0 < n i}) : ∃ v, P (n (π i)) (L (π i)) v ∧
        z (π i) = .pair (.bit false) v :=
      (ok (π i)).resolve_left fun h ↦ (Nat.ne_of_gt i.property) h.1
    choose v hv eq using live
    have step := run (z := v) (L := fun i ↦ L (π i))
      (bitData_iff.mpr (seed.pull π)) (bitData_iff.mpr (size.pull π))
      (bitData_iff.mpr ((raw.pull π).congr eq).snd) hv
    obtain ⟨_,res,valid⟩ := Procedure.iff_binary.mp (bitRun_iff.mp step)
    exact ((no.pull π).pair res).result fun i ↦ .inr ⟨_,valid i,rfl⟩
  exact ((no.pair no).pull Subtype.val).result fun i ↦
    .inl ⟨Nat.eq_zero_of_not_pos i.property,rfl⟩

private structure ForkData (P : Gain.Encoding) (h : ℕ) {n : ℕ} (L : Rational n) where
  X : Finset (Fin n)
  V : Rational X.card
  Y : Rational Xᶜ.card
  l : Value
  r : Value
  eq : L = assemble X V Y
  left : products P h _ V l
  right : products P h _ Y r

private theorem liftStep (run : Process P Q) (h : ℕ)
    (ih : Process (products P h) (products Q h)) :
    Process (products P (h+1)) (products Q (h+1)) := by
  intro Ω src z n L units dim data ok
  have seed := bitData_iff.mp units
  have size := bitData_iff.mp dim
  have raw := bitData_iff.mp data
  let A := fun i ↦ {v : Value // leaf P _ (L i) (.pair (.bit false) v)}
  let B := fun i ↦ ForkData P h (L i)
  apply bitRun_iff.mpr
  refine Gain.tagged (A := A) (B := B) (fun _ v ↦ v.val)
    (fun _ w ↦ .pair (.mask w.X) (.pair w.l w.r)) raw ?_ ?_ ?_
  · intro i
    rcases ok i with leafOK | ⟨X,V,Y,l,r,eq,left,right,ans⟩
    · rcases leafOK with ⟨zero,eq⟩ | ⟨v,hv,eq⟩
      · exact .inl ⟨⟨.bit false,.inl ⟨zero,rfl⟩⟩,eq⟩
      exact .inl ⟨⟨v,.inr ⟨v,hv,rfl⟩⟩,eq⟩
    exact .inr ⟨⟨X,V,Y,l,r,eq,left,right⟩,ans⟩
  · intro Ξ π v code
    have no : Binary src (fun _ ↦ .bit false) := Act.bool seed.fst false
    have step := leafProcess run (L := fun i ↦ L (π i))
      (bitData_iff.mpr (seed.pull π)) (bitData_iff.mpr (size.pull π))
      (bitData_iff.mpr ((no.pull π).pair code)) (fun i ↦ (v i).property)
    exact (bitRun_iff.mp step).mono fun _ _ hx ↦ .inl hx
  intro Ξ π w code
  have leftSize : Binary (fun i ↦ src (π i)) (fun i ↦ .idx (w i).X.card) :=
    Binary.map (seed.pull π) code.fst fun _ g ↦ g.card
  have rightSize : Binary (fun i ↦ src (π i)) (fun i ↦ .idx (w i).Xᶜ.card) := by
    have other : Binary (fun i ↦ src (π i)) (fun i ↦ .mask (w i).Xᶜ) := by
      refine Binary.map (seed.pull π) code.fst fun _ g ↦ g.len.mask fun _ l j ↦ ?_
      exact ((g.pull l).mem j).neg.iff fun _ ↦ Finset.mem_compl.symm
    exact Binary.map (seed.pull π) other fun _ g ↦ g.card
  have shared := bitData_iff.mpr (seed.pull π)
  have left := ih (L := fun i ↦ (w i).V) shared (bitData_iff.mpr leftSize)
    (bitData_iff.mpr code.snd.fst) fun i ↦ (w i).left
  have right := ih (L := fun i ↦ (w i).Y) shared (bitData_iff.mpr rightSize)
    (bitData_iff.mpr code.snd.snd) fun i ↦ (w i).right
  obtain ⟨l,leftCode,hl⟩ := Procedure.iff_binary.mp (bitRun_iff.mp left)
  obtain ⟨r,rightCode,hr⟩ := Procedure.iff_binary.mp (bitRun_iff.mp right)
  have yes : Binary src (fun _ ↦ .bit true) := Act.bool seed.fst true
  exact ((yes.pull π).pair (code.fst.pair (leftCode.pair rightCode))).result fun i ↦
    .inr ⟨(w i).X,(w i).V,(w i).Y,l i,r i,(w i).eq,hl i,hr i,rfl⟩

theorem liftProcess :
    open Matrix Module Function in
    open Binary PortMinor Saturation PortMap Replication in
    open PortChart (Bin) in
    ∀ {P Q : Gain.Encoding}, Process P Q → ∀ h, Process (products P h) (products Q h) := by
  intro P Q run h
  induction h with
  | zero => exact leafProcess run
  | succ h ih => exact liftStep run h ih

end GroupOptimization.DeltaModularIP.Shared.Shore

end
