import GroupOptimization.DeltaModularIP.Shared.SignLift.Unit
import GroupOptimization.DeltaModularIP.Shared.StarCode.StarMachine

/-! # Recognizing signed equality by reduction modulo two -/

namespace GroupOptimization.DeltaModularIP.Shared.StarCode

open Module Binary Cap Saturation

theorem transfer :
    open Finset Matrix Function in
    open StarRepair Subdivision Relations Replication in
    open scoped Classical in
    ∀ {E : Type} [Fintype E] (L : Submodule ℚ (E → ℚ)), rho L ≤ 1 →
      (∀ e, ∃ x ∈ modTwo L, x e ≠ 0) →
      ∀ e f, twin (modTwo L) e f ↔ related L e f := by
  classical
  intro E _ L cap live e f
  constructor
  · intro same
    let S : Set E := {e,f}
    let i : S := ⟨e,by simp [S]⟩
    let j : S := ⟨f,by simp [S]⟩
    have line : project (modTwo L) S ≤ Submodule.span (ZMod 2) {(1 : S → ZMod 2)} := by
      intro v hv
      obtain ⟨u,hu,rfl⟩ := mem_project.mp hv
      refine Submodule.mem_span_singleton.mpr ⟨u e,?_⟩
      funext t
      change u e * 1 = u t.val
      rw [mul_one]
      rcases t with ⟨t,ht⟩
      rcases Set.mem_insert_iff.mp ht with rfl | h
      · rfl
      exact (same u hu).trans (congrArg u (Set.mem_singleton_iff.mp h).symm)
    have nz : (1 : S → ZMod 2) ≠ 0 := fun h ↦ one_ne_zero (congrFun h i)
    have small := (Submodule.finrank_mono line).trans_eq (finrank_span_singleton nz)
    have loss := rank_loss_le_log_of_atMost (rho_le_iff.mp cap) S
    rw [Nat.log_one_right] at loss
    obtain ⟨y,hy,ne⟩ := live e
    obtain ⟨x,hx,unit⟩ := SignLift.unitLift L cap y hy
    have left := unit e
    have right := unit f
    rw [ite_eq_right ne] at left
    rw [← same y hy,ite_eq_right ne] at right
    have liveX : restrictCoords ℚ S x ≠ 0 := by
      intro h
      have eq : x e = 0 := congrFun h i
      rcases left with h | h <;> simp [h] at eq
    have span : Submodule.span ℚ {restrictCoords ℚ S x} = project L S := by
      apply Submodule.eq_of_le_of_finrank_le
      · exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (mem_project.mpr ⟨x,hx,rfl⟩))
      rw [finrank_span_singleton liveX]
      omega
    have mult (u) (hu : u ∈ L) : ∃ t : ℚ, t * x e = u e ∧ t * x f = u f := by
      have mem : restrictCoords ℚ S u ∈ project L S := mem_project.mpr ⟨u,hu,rfl⟩
      rw [← span,Submodule.mem_span_singleton] at mem
      obtain ⟨t,ht⟩ := mem
      exact ⟨t,congrFun ht i,congrFun ht j⟩
    have sign : x e = x f ∨ x e = -x f := by
      rcases left with h | h <;> rcases right with g | g <;> simp [h,g]
    rcases sign with h | h
    · left
      intro u hu
      obtain ⟨t,he,hf⟩ := mult u hu
      rw [← he,← hf,h]
    right
    intro u hu
    obtain ⟨t,he,hf⟩ := mult u hu
    rw [← he,← hf,h,mul_neg]
  intro rel y hy
  obtain ⟨x,hx,rfl⟩ := mem_modTwo.mp hy
  change (x e : ZMod 2) = x f
  rcases rel with h | h
  · have eq : (x e : ℚ) = x f := h _ hx
    rw [Int.cast_injective eq]
  have eq : (x e : ℚ) = - (x f : ℚ) := h _ hx
  rw [← Int.cast_neg] at eq
  rw [Int.cast_injective eq,Int.cast_neg]
  exact (show ∀ b : ZMod 2, -b = b by decide) _

end GroupOptimization.DeltaModularIP.Shared.StarCode

/-! # Every clean star passes the deterministic sign test -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.StarCode

open Finset Matrix Module Binary Function Cap Saturation
open StarRepair Subdivision Relations Replication
open scoped Classical

theorem liftPieces :
    ∀ {E V : Type} [Fintype E] (a z : E → V) (v : V) (L : Submodule ℚ (E → ℚ)),
      clean L (tension (ZMod 2) a z) (star a z v) → Pieces (sectionSpace L (star a z v)) := by
  intro E V _ a z v L good
  let W := sectionSpace L (star a z v)
  have piece (e) : (fun f ↦ if twin (modTwo W) e f then (1 : ZMod 2) else 0) ∈ modTwo W := by
    unfold W
    rw [good.2]
    exact groups a z v e
  have full (e) : ∃ x ∈ modTwo W, x e ≠ 0 := by
    refine ⟨_,piece e,?_⟩
    simp [twin]
  have eq := transfer W good.1.le full
  intro e
  obtain ⟨x,hx,unit⟩ := SignLift.unitLift W good.1.le _ (piece e)
  refine ⟨x,hx,fun f ↦ ?_⟩
  change if related W e f then x f = 1 ∨ x f = -1 else x f = 0
  by_cases h : related W e f <;> simpa [eq e f,h] using unit f

theorem recover :
    ∀ {E V : Type} [Fintype E] [LinearOrder E] (a z : E → V) (v : V)
      (L : Submodule ℚ (E → ℚ)), clean L (tension (ZMod 2) a z) (star a z v) →
      sign (sectionSpace L (star a z v)) ∈ sectionSpace L (star a z v) := by
  intro E V _ _ a z v L good
  exact assemble _ (liftPieces a z v L good)

end GroupOptimization.DeltaModularIP.Shared.StarCode

end

/-! # Membership on the full deletion domain -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.StarCode

open Finset Matrix Module Binary Function Cap Saturation
open StarRepair Subdivision Relations Replication
open scoped Classical

theorem pass :
    ∀ {N m r : ℕ} (H : Matrix (Fin r) (Fin N) ℤ) (a z : Fin N → Fin m)
      (Y : Set (Fin N)) (v : Fin m),
      clean (project (Cap.rowSpace H) Y) (project (tension (ZMod 2) a z) Y)
        ((Subtype.val : Y → Fin N) ⁻¹' star a z v) → accepts H Y (star a z v) := by
  intro N m r H a z Y v h
  let l := a ∘ (Subtype.val : Y → Fin N)
  let u := z ∘ (Subtype.val : Y → Fin N)
  let U := star l u v
  let L := project (Cap.rowSpace H) Y
  have eq : project (tension (ZMod 2) a z) Y = tension (ZMod 2) l u := by
    rw [project,tension,← LinearMap.range_comp]
    rfl
  rw [eq] at h
  obtain ⟨x,hx,zero,matchStar⟩ := mem_sectionSpace.mp (recover l u v L h)
  have total : restrictCoords ℚ Y (trial H Y (star a z v)) = x := by
    funext e
    by_cases he : e ∈ U
    · exact (sameSign H Y (star a z v) ⟨e,he⟩).trans
        (congrFun matchStar (⟨e,he⟩ : U)).symm
    have out : e.val ∉ star a z v := he
    rw [restrictCoords_apply,trial,ite_eq_right out]
    exact (congrFun zero (⟨e,he⟩ : ↥(Uᶜ))).symm
  unfold accepts
  rw [total]
  exact hx

end GroupOptimization.DeltaModularIP.Shared.StarCode

end

/-! # Termination of the bounded sweep of failing stars -/

namespace GroupOptimization.DeltaModularIP.Shared.StarCode

open Finset Binary StarRepair Subdivision
open scoped Classical

theorem sweep_ok :
    open Matrix Module Function Cap Saturation in
    open Relations Replication in
    ∀ {N m r D k : ℕ} (H : Matrix (Fin r) (Fin N) ℤ) (a z : Fin N → Fin m),
      rho (Cap.rowSpace H) ≤ D → distance (modTwo (Cap.rowSpace H)) (tension (ZMod 2) a z) ≤ k →
      ∀ B : Finset (Fin m),
      let T := sweep H a z B (D * budget D k)
      Disjoint T B ∧ T.card ≤ D * budget D k ∧ failures H a z B T = ∅ := by
  intro N m r D k H a z cap near B
  let L := Cap.rowSpace H
  let W := tension (ZMod 2) a z
  let Y := star a z
  let c := budget D k
  let remaining (T : Finset (Fin m)) :=
    weight (project L (domain Y T)) (project W (domain Y T)) c
  have inv (j : ℕ) :
      let T := sweep H a z B j
      Disjoint T B ∧ T.card ≤ j ∧
        ((failures H a z B T).Nonempty → j + remaining T < D * c) := by
    induction j with
    | zero =>
      rw [sweep]
      refine ⟨by simp,by simp,fun _ ↦ ?_⟩
      rw [zero_add]
      exact (spending L W cap near (domain Y ∅)).2
    | succ j ih =>
      let T := sweep H a z B j
      obtain ⟨dis,size,bound⟩ := ih
      change Disjoint T B at dis
      change T.card ≤ j at size
      rw [sweep]
      dsimp only [step]
      by_cases h : (failures H a z B T).Nonempty
      · rw [dite_eq_left h]
        let v := (failures H a z B T).min' h
        have hv : v ∈ failures H a z B T := min'_mem _ h
        obtain ⟨out,fail⟩ := (mem_filter.mp hv).2
        obtain ⟨hb,ht⟩ := not_or.mp (mt mem_union.mpr out)
        refine ⟨Finset.disjoint_insert_left.mpr ⟨hb,dis⟩,?_,fun _ ↦ ?_⟩
        · rw [card_insert_of_notMem ht]
          exact Nat.succ_le_succ size
        have dirty := mt (pass H a z (domain Y T) v) fail
        obtain ⟨rho_eq,loss_eq⟩ := reindex Y T v L W
        have dec : (fun a b : Fin m ↦ Classical.propDecidable (a = b)) =
            (inferInstance : DecidableEq (Fin m)) := Subsingleton.elim _ _
        rw [dec] at rho_eq loss_eq
        have small := (spending L W cap near (domain Y (insert v T))).1
        have less : remaining (insert v T) < remaining T := by
          have drop := improve (project L (domain Y T)) (project W (domain Y T))
            (localSet Y T v) (loss_eq.trans_lt small) dirty
          unfold weight at drop
          rw [rho_eq,loss_eq] at drop
          exact drop
        change j + 1 + remaining (insert v T) < D * c
        have prev : j + remaining T < D * c := bound h
        omega
      rw [dite_eq_right h]
      exact ⟨dis,size.trans (Nat.le_succ _),fun bad ↦ (h bad).elim⟩
  obtain ⟨dis,size,bound⟩ := inv (D * c)
  exact ⟨dis,size,Finset.not_nonempty_iff_eq_empty.mp fun h ↦
    (bound h).not_ge (Nat.le_add_right _ _)⟩

end GroupOptimization.DeltaModularIP.Shared.StarCode

/-! # Computing the whole family of local signed matrices -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.StarCode

open Finset Matrix Module Binary Function Cap Saturation
open StarRepair Subdivision Relations Replication
open scoped Classical

open GroupSFM GroupSFM.Machine Gain.Reading

variable {Ω : Type} {E : Env Ω} {N m r : Ω → ℕ}
    {H : ∀ i, Matrix (Fin (r i)) (Fin (N i)) ℤ}
    {a z : ∀ i, Fin (N i) → Fin (m i)} {v : ∀ i, Fin (m i)}
    {B T : ∀ i, Finset (Fin (m i))} {e : ∀ i, Fin (N i)}

theorem chartCode (src : SP E (fun i ↦ pack (H i) (a i) (z i)))
    (mask : SP E (fun i ↦ .mask (T i))) (all : SP E (fun i ↦ .mask (B i))) :
    SP E (fun i ↦ makeChart (StarCode.row (H i) (a i) (z i) (T i) (B i))) := by
  have cols := domainCode src mask
  refine src.fst.vec fun _ l v ↦ ?_
  have source := trialCode (src.snd.fst.pull l) (cols.pull l) (starCode (src.pull l) v)
  refine source.len.vector fun F k e ↦ ?_
  have blank := ((all.pull l).mem v).pull k
  refine (blank.ite (Run.zeroQ F) ((source.pull k).entry e)).congr fun i ↦ ?_
  by_cases h : i.1.2 ∈ B i.1.1 <;> simp [StarCode.row,h]

theorem buildCharts :
    ∀ (c h : ℕ) {Ω : Type} {E : Env Ω} {N m r : Ω → ℕ}
      {H : ∀ i, Matrix (Fin (r i)) (Fin (N i)) ℤ}
      {a z : ∀ i, Fin (N i) → Fin (m i)},
      SP E (fun i ↦ pack (H i) (a i) (z i)) →
      let A := fun i ↦ sequence (H i) (a i) (z i) c h
      SP E (fun i ↦ .mask (removed (A i))) ∧
        ∀ j : Fin h, SP E (fun i ↦ .mask (A i j)) ∧
          SP E (fun i ↦ makeChart (charts (H i) (a i) (z i) (A i) j)) := by
  intro c h Ω E N m r H a z src
  obtain ⟨all,each⟩ := sequenceCode src c h
  exact ⟨all,fun j ↦ ⟨each j,chartCode src (each j) all⟩⟩

theorem charts_ok :
    ∀ {N m r D k : ℕ} (H : Matrix (Fin r) (Fin N) ℤ) (a z : Fin N → Fin m),
      rho (Cap.rowSpace H) ≤ D → distance (modTwo (Cap.rowSpace H)) (tension (ZMod 2) a z) ≤ k →
      ∀ h : ℕ, let A := sequence H a z (D * budget D k) h
               Atlas (Cap.rowSpace H) a z A (charts H a z A) (D * budget D k) := charts_of sweep_ok

end GroupOptimization.DeltaModularIP.Shared.StarCode

end
