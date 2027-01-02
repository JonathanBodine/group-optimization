import GroupOptimization.DeltaModularIP.Shared.Binary.SparseRepair
import GroupOptimization.DeltaModularIP.Shared.SignLift.Support

/-! # Cleaning sections by a bounded set of deletions -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.StarRepair

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication Subdivision

variable {E V F : Type} {L : Submodule ℚ (E → ℚ)} {W : Space E}
    {D k c h r : ℕ} {S : Set E} {Y : V → Set E} {T B : Finset V}

def clean [Fintype E] (L : Submodule ℚ (E → ℚ)) (W : Space E) (S : Set E) :=
  rho (sectionSpace L S) = 1 ∧ modTwo (sectionSpace L S) = sectionSpace W S

def weight [Fintype E] (L : Submodule ℚ (E → ℚ)) (W : Space E) (c : ℕ) :=
  (rho L - 1) * c + codimSum (modTwo L) W

def budget (D k : ℕ) := 2*k + Nat.log 2 D + 1

def domain (Y : V → Set E) (T : Finset V) := {e | ∀ v ∈ T, e ∉ Y v}

def localSet (Y : V → Set E) (T : Finset V) (v : V) :=
  (Subtype.val : domain Y T → E) ⁻¹' Y v

end GroupOptimization.DeltaModularIP.Shared.StarRepair

end

/-! # Any fixed number of disjoint deletion sets -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.StarRepair

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication Subdivision

variable {E V F : Type} {L : Submodule ℚ (E → ℚ)} {W : Space E}
    {D k c h r : ℕ} {S : Set E} {Y : V → Set E} {T B : Finset V}

def removed (A : Fin h → Finset V) := univ.biUnion A

structure Trials [Fintype E] (L : Submodule ℚ (E → ℚ)) (W : Space E)
    (Y : V → Set E) (A : Fin h → Finset V) (r : ℕ) : Prop where
  apart : Pairwise fun i j ↦ Disjoint (A i) (A j)
  small : ∀ i, (A i).card ≤ r
  pass : ∀ i, ∀ v ∉ removed A,
    clean (project L (domain Y (A i))) (project W (domain Y (A i))) (localSet Y (A i) v)

def star (a z : E → V) (v : V) := {e | a e ≠ z e ∧ (a e = v ∨ z e = v)}

def Marked (a z : E → V) (S : Finset V) (M : V → E → ℚ) :=
  ∀ v e, if v ∉ S ∧ e ∈ star a z v then M v e = 1 ∨ M v e = -1 else M v e = 0

def generated (M : V → E → ℚ) := Submodule.span ℚ (Set.range M)

end GroupOptimization.DeltaModularIP.Shared.StarRepair

end

/-! # Local signed matrices on common vertex and edge labels -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.StarRepair

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication Subdivision

variable {E V F : Type} {L : Submodule ℚ (E → ℚ)} {W : Space E}
    {D k c h r : ℕ} {S : Set E} {Y : V → Set E} {T B : Finset V}

structure Atlas [Fintype E] (L : Submodule ℚ (E → ℚ)) (a z : E → V)
    (A : Fin h → Finset V) (M : Fin h → V → E → ℚ) (r : ℕ) : Prop where
  apart : Pairwise fun i j ↦ Disjoint (A i) (A j)
  small : ∀ i, (A i).card ≤ r
  total : (removed A).card ≤ h*r
  signs : ∀ i, Marked a z (removed A) (M i)
  inside : ∀ i, let Y := domain (star a z) (A i)
                project (generated (M i)) Y ≤ project L Y

end GroupOptimization.DeltaModularIP.Shared.StarRepair

end

/-! # Deleting supports until all remaining local sections are clean -/

namespace GroupOptimization.DeltaModularIP.Shared.StarRepair

open Binary Replication Cap Saturation
open scoped Classical

private def labels {E V : Type} (Y : V → Set E) (T : Finset V) (v : V) :
    ↥((localSet Y T v)ᶜ) ≃ domain Y (insert v T) where
  toFun x := ⟨x.val.val, by
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | h
    · exact x.property
    exact x.val.property w h⟩
  invFun y := ⟨⟨y.val,fun w hw ↦ y.property w (Finset.mem_insert_of_mem hw)⟩,
    y.property v (Finset.mem_insert_self _ _)⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem reread {K E V : Type} [Field K] (Y : V → Set E) (T : Finset V)
    (v : V) (U : Submodule K (E → K)) :
    project (project U (domain Y T)) (localSet Y T v)ᶜ =
      copies (project U (domain Y (insert v T))) (labels Y T v) := by
  rw [project,project,project,copies,← Submodule.map_comp,← Submodule.map_comp]
  rfl

theorem reindex :
    open Finset Matrix Module Function in
    open Relations Subdivision in
    ∀ {E V : Type} [Fintype E] (Y : V → Set E) (T : Finset V) (v : V)
      (L : Submodule ℚ (E → ℚ)) (W : Space E),
      let P := (localSet Y T v)ᶜ
      let U := project (project L (domain Y T)) P
      let X := project (project W (domain Y T)) P
      let R := domain Y (insert v T)
      rho U = rho (project L R) ∧
        codimSum (modTwo U) X = codimSum (modTwo (project L R)) (project W R) := by
  intro E V _ Y T v L W
  dsimp only
  rw [reread Y T v L,reread Y T v W,rho_copies (labels Y T v).surjective,
    modTwo_copies (labels Y T v).surjective,codimSum_equiv]
  exact ⟨rfl,rfl⟩

/-- Minimize the remaining weight subject to the joint deletion budget. -/
theorem filter_of (cost : (
    open Finset Matrix Module Function in
    open Relations Subdivision in
    ∀ {E : Type} [Fintype E] {D k : ℕ} (L : Submodule ℚ (E → ℚ)) (W : Space E),
      rho L ≤ D → distance (modTwo L) W ≤ k → ∀ S : Set E,
      codimSum (modTwo (project L S)) (project W S) < budget D k ∧
        weight (project L S) (project W S) (budget D k) < D * budget D k)) (step : (
    open Finset Matrix Module Function in
    open Relations Subdivision in
    ∀ {E : Type} [Fintype E] {c : ℕ} (L : Submodule ℚ (E → ℚ)) (W : Space E) (S : Set E),
      codimSum (modTwo (project L Sᶜ)) (project W Sᶜ) < c → ¬ clean L W S →
        weight (project L Sᶜ) (project W Sᶜ) c < weight L W c)) :
    open Finset Matrix Module Function in
    open Relations Subdivision in
    ∀ {E V : Type} [Fintype E] [Fintype V] {D k : ℕ}
      (L : Submodule ℚ (E → ℚ)) (W : Space E), rho L ≤ D → distance (modTwo L) W ≤ k →
      ∀ (Y : V → Set E) (B : Finset V), ∃ T : Finset V,
      Disjoint T B ∧ T.card ≤ D * budget D k ∧
      ∀ v ∉ B ∪ T, clean (project L (domain Y T)) (project W (domain Y T)) (localSet Y T v) := by
  intro E V _ _ D k L W cap near Y B
  let c := budget D k
  let remaining (T : Finset V) := weight (project L (domain Y T)) (project W (domain Y T)) c
  let choices := {T : Finset V | Disjoint T B ∧ T.card + remaining T ≤ D*c}
  have start : ∅ ∈ choices := by
    refine ⟨by simp,?_⟩
    rw [Finset.card_empty,zero_add]
    exact (cost L W cap near (domain Y ∅)).2.le
  obtain ⟨T,⟨dis,bound⟩,least⟩ := Set.exists_min_image choices remaining choices.toFinite ⟨∅,start⟩
  refine ⟨T,dis,(Nat.le_add_right _ _).trans bound,?_⟩
  intro v out
  by_contra dirty
  obtain ⟨hv,ht⟩ := not_or.mp (mt Finset.mem_union.mpr out)
  obtain ⟨rho_eq,loss_eq⟩ := reindex Y T v L W
  have small := (cost L W cap near (domain Y (insert v T))).1
  rw [← loss_eq] at small
  have less : remaining (insert v T) < remaining T := by
    have drop := step _ _ _ small dirty
    unfold weight at drop
    rw [rho_eq,loss_eq] at drop
    exact drop
  apply less.not_ge
  apply least
  refine ⟨Finset.disjoint_insert_left.mpr ⟨hv,dis⟩,?_⟩
  rw [Finset.card_insert_of_notMem ht]
  omega

end GroupOptimization.DeltaModularIP.Shared.StarRepair

/-! # A decreasing budget for unclean sections -/

namespace GroupOptimization.DeltaModularIP.Shared.StarRepair

open Binary Cap Saturation Relations

private theorem weight_lt {E : Type} [Fintype E] {L : Submodule ℚ (E → ℚ)}
    {W : Space E} {D c : ℕ} (bound : rho L ≤ D)
    (small : codimSum (modTwo L) W < c) : weight L W c < D * c := by
  have pos := rho_pos L
  calc
    weight L W c < (rho L - 1) * c + c := Nat.add_lt_add_left small _
    _ = rho L * c := by rw [← Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel pos]
    _ ≤ D * c := Nat.mul_le_mul_right _ bound

theorem spending :
    open Finset Matrix Module Function in
    open scoped Classical in
    open Replication Subdivision in
    ∀ {E : Type} [Fintype E] {D k : ℕ} (L : Submodule ℚ (E → ℚ)) (W : Space E),
      rho L ≤ D → distance (modTwo L) W ≤ k → ∀ S : Set E,
      codimSum (modTwo (project L S)) (project W S) < budget D k ∧
        weight (project L S) (project W S) (budget D k) < D * budget D k := by
  classical
  intro E _ D k L W cap close S
  suffices small : codimSum (modTwo (project L S)) (project W S) < budget D k from
    ⟨small,weight_lt ((rho_project_le L S).trans cap) small⟩
  have cost := codimSum_triangle (modTwo (project L S)) (project (modTwo L) S) (project W S)
  rw [codimSum_comm (modTwo (project L S)) (project (modTwo L) S),
    codimSum_of_le (project_modTwo_le L S),
    finrank_modTwo] at cost
  have loss := (rank_loss_le_log_rho L S).trans (Nat.log_mono_right cap)
  have near := (distance_project_le _ _ S).trans close
  have twice := codimSum_le_twice_distance (project (modTwo L) S) (project W S)
  unfold budget
  omega

theorem improve :
    open Finset Matrix Module Function in
    open scoped Classical in
    open Replication Subdivision in
    ∀ {E : Type} [Fintype E] {c : ℕ} (L : Submodule ℚ (E → ℚ)) (W : Space E) (S : Set E),
      codimSum (modTwo (project L Sᶜ)) (project W Sᶜ) < c → ¬ clean L W S →
        weight (project L Sᶜ) (project W Sᶜ) c < weight L W c := by
  classical
  intro E _ c L W S small bad
  rcases (rho_project_le L Sᶜ).eq_or_lt with eq|lt
  · have one : rho (sectionSpace L S) = 1 := by
      have cap := rho_project_mul_section_le L S
      rw [eq] at cap
      exact le_antisymm (Nat.le_of_mul_le_mul_left (by simpa using cap) (rho_pos L)) (rho_pos _)
    have same := (project_of_rho_eq L Sᶜ eq).1
    have nonzero : 0 < codimSum (sectionSpace (modTwo L) S) (sectionSpace W S) := by
      by_contra! zero
      have equal := (distance_eq_zero_iff _ _).mp
        (Nat.eq_zero_of_le_zero ((distance_le_codimSum _ _).trans zero))
      exact bad ⟨one,((modTwo_sectionSpace_eq_iff L S).mpr same).trans equal⟩
    have cut := codimSum_section_project_le (modTwo L) W S
    rw [weight,weight,eq,← same]
    exact Nat.add_lt_add_left (by omega) _
  exact (weight_lt (show rho (project L Sᶜ) ≤ rho L - 1 by omega) small).trans_le
    (Nat.le_add_right _ _)

end GroupOptimization.DeltaModularIP.Shared.StarRepair

/-! # Repeated filtering with disjoint deletion sets -/

namespace GroupOptimization.DeltaModularIP.Shared.StarRepair

open Finset
open scoped Classical

theorem filterTrial :
    open Matrix Module Binary Function Cap Saturation in
    open Relations Replication Subdivision in
    ∀ {E V : Type} [Fintype E] [Fintype V] {D k : ℕ}
      (L : Submodule ℚ (E → ℚ)) (W : Space E), rho L ≤ D → distance (modTwo L) W ≤ k →
      ∀ (Y : V → Set E) (B : Finset V), ∃ T : Finset V,
      Disjoint T B ∧ T.card ≤ D * budget D k ∧
      ∀ v ∉ B ∪ T, clean (project L (domain Y T)) (project W (domain Y T)) (localSet Y T v) := filter_of spending improve

theorem repeatTrials :
    open Matrix Module Binary Function Cap Saturation in
    open Relations Replication Subdivision in
    ∀ {E V : Type} [Fintype E] [Fintype V] {D k : ℕ}
      (L : Submodule ℚ (E → ℚ)) (W : Space E), rho L ≤ D → distance (modTwo L) W ≤ k →
      ∀ (Y : V → Set E) (h : ℕ), ∃ A : Fin h → Finset V, Trials L W Y A (D * budget D k) := by
  intro E V _ _ D k L W cap close Y h
  induction h with
  | zero =>
    exact ⟨Fin.elim0,fun i ↦ Fin.elim0 i,fun i ↦ Fin.elim0 i,fun i ↦ Fin.elim0 i⟩
  | succ h ih =>
    obtain ⟨A,prev⟩ := ih
    obtain ⟨T,dis,bound,pass⟩ := filterTrial L W cap close Y (removed A)
    let C : Fin (h+1) → Finset V := Fin.cons T A
    have head : C 0 = T := Fin.cons_zero ..
    have tail (i : Fin h) : C i.succ = A i := Fin.cons_succ ..
    have sep (i : Fin h) : Disjoint T (A i) :=
      dis.mono_right (fun v hv ↦ mem_biUnion.mpr ⟨i,mem_univ _,hv⟩)
    have sub : removed A ∪ T ⊆ removed C := by
      intro v hv
      apply mem_biUnion.mpr
      rcases mem_union.mp hv with old | fresh
      · obtain ⟨i,_,hi⟩ := mem_biUnion.mp old
        exact ⟨i.succ,mem_univ _,by rwa [tail]⟩
      exact ⟨0,mem_univ _,by rwa [head]⟩
    refine ⟨C,?_,?_,?_⟩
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
          exact prev.apart (fun eq ↦ ne (congrArg Fin.succ eq))
    · intro i
      cases i using Fin.cases with
      | zero => rw [head]; exact bound
      | succ j => rw [tail]; exact prev.small j
    intro i v hv
    have out : v ∉ removed A ∪ T := fun h ↦ hv (sub h)
    cases i using Fin.cases with
    | zero => rw [head]; exact pass v out
    | succ j =>
      rw [tail]
      exact prev.pass j v (fun h ↦ out (mem_union.mpr (Or.inl h)))

end GroupOptimization.DeltaModularIP.Shared.StarRepair

/-! # Binary stars retained by a signed realization -/

namespace GroupOptimization.DeltaModularIP.Shared.StarRepair

open Binary Module Subdivision Saturation Relations
open scoped Classical

variable {E V : Type}

private theorem retained (a z : E → V) (S : Finset V) :
    Submodule.span (ZMod 2) (Set.range (fun v : V ↦
      if v ∈ S then 0 else diff (ZMod 2) a z (Pi.single v 1))) ≤ tension (ZMod 2) a z := by
  apply Submodule.span_le.mpr
  rintro _ ⟨v,rfl⟩
  dsimp only
  split
  · exact Submodule.zero_mem _
  exact ⟨_,rfl⟩

theorem parity (a z : E → V) (S : Finset V) [Fintype E] [Fintype V] :
    distance (Submodule.span (ZMod 2) (Set.range (fun v : V ↦
      if v ∈ S then 0 else diff (ZMod 2) a z (Pi.single v 1))))
      (tension (ZMod 2) a z) ≤ S.card := by
  let col (v : V) := diff (ZMod 2) a z (Pi.single v 1)
  let W := Submodule.span (ZMod 2) (Set.range (fun v : V ↦ if v ∈ S then 0 else col v))
  let D := Submodule.span (ZMod 2) (col '' (S : Set V))
  have cost : finrank (ZMod 2) D ≤ S.card := by
    refine (finrank_span_le_ncard _ (Set.toFinite _)).trans (le_trans Set.ncard_image_le ?_)
    rw [Set.ncard_coe_finset]
  have cover : tension (ZMod 2) a z ≤ W ⊔ D := by
    rintro _ ⟨x,rfl⟩
    have eq : x = ∑ v, x v • (Pi.single v 1 : Bits V) := by
      funext i
      rw [Finset.sum_apply,Finset.sum_eq_single i]
      · simp
      · intro j _ ne
        simp [ne.symm]
      simp
    rw [eq,map_sum]
    refine Submodule.sum_mem _ fun v _ ↦ ?_
    rw [map_smul]
    apply Submodule.smul_mem
    by_cases hv : v ∈ S
    · exact Submodule.mem_sup_right (Submodule.subset_span ⟨v,hv,rfl⟩)
    exact Submodule.mem_sup_left (Submodule.subset_span ⟨v,ite_eq_right hv⟩)
  rw [distance_of_le (retained a z S)]
  change finrank (ZMod 2) (tension (ZMod 2) a z) - finrank (ZMod 2) W ≤ S.card
  have upper := Submodule.finrank_mono cover
  have dim := Submodule.finrank_sup_add_finrank_inf_eq W D
  omega

private theorem bit (a z : E → V) (v : V) (e : E) :
    diff (ZMod 2) a z (Pi.single v 1) e = if e ∈ star a z v then 1 else 0 := by
  change (Pi.single v 1 : Bits V) (z e) - (Pi.single v 1 : Bits V) (a e) = _
  by_cases same : a e = z e
  · simp [star,same]
  have neg : (-1 : ZMod 2) = 1 := by decide
  by_cases ha : a e = v
  · have hz : z e ≠ v := fun h ↦ same (ha.trans h.symm)
    simp [star,ha,hz,hz.symm,neg]
  by_cases hz : z e = v
  · simp [star,hz,ha]
  simp [star,same,hz,ha]

theorem binarySpan :
    open Finset Matrix Function Cap in
    open Replication in
    ∀ {E V : Type} [Fintype E] [Fintype V] (a z : E → V) (S : Finset V)
      (M : V → E → ℚ), Marked a z S M →
        distance (modTwo (generated M)) (tension (ZMod 2) a z) ≤
          S.card + (finrank ℚ (generated M) - finrank (ZMod 2) (tension (ZMod 2) a z)) ∧
        finrank (ZMod 2) (tension (ZMod 2) a z) ≤ finrank ℚ (generated M) + S.card := by
  intro E V _ _ a z S M marked
  let W := Submodule.span (ZMod 2) (Set.range (fun v : V ↦
    if v ∈ S then 0 else diff (ZMod 2) a z (Pi.single v 1)))
  have sub : W ≤ modTwo (generated M) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨v,rfl⟩
    dsimp only
    split
    · exact Submodule.zero_mem _
    rename_i hv
    have lift (e : E) : ∃ r : ℤ, (r : ℚ) = M v e ∧
        (r : ZMod 2) = diff (ZMod 2) a z (Pi.single v 1) e := by
      rw [bit]
      have h := marked v e
      by_cases he : e ∈ star a z v
      · rw [ite_eq_left he]
        rw [ite_eq_left (And.intro hv he)] at h
        rcases h with h|h
        · exact ⟨1,by simp [h],by simp⟩
        exact ⟨-1,by simp [h],by decide⟩
      rw [ite_eq_right he]
      rw [ite_eq_right (show ¬ (v ∉ S ∧ e ∈ star a z v) from fun h ↦ he h.2)] at h
      exact ⟨0,by simp [h],by simp⟩
    choose r integral red using lift
    refine mem_modTwo.mpr ⟨r,?_,funext red⟩
    rw [show (fun i ↦ (r i : ℚ)) = M v from funext integral]
    exact Submodule.subset_span ⟨v,rfl⟩
  have inc : W ≤ tension (ZMod 2) a z := retained a z S
  have cost : distance W (tension (ZMod 2) a z) ≤ S.card := parity a z S
  rw [distance_of_le inc] at cost
  have overlap := Submodule.finrank_mono (le_inf sub inc)
  have rank := Submodule.finrank_mono sub
  rw [finrank_modTwo] at rank
  rw [distance,finrank_modTwo]
  omega

end GroupOptimization.DeltaModularIP.Shared.StarRepair
