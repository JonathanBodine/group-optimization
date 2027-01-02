import GroupOptimization.DeltaModularIP.Shared.PortLinks.Place
import GroupOptimization.DeltaModularIP.Shared.PortMap.PortPanel
import GroupOptimization.DeltaModularIP.Shared.ThreeRead.ThreeCompute
import GroupOptimization.DeltaModularIP.Shared.IntegerProgramming.PortNear

/-! # Expanding replicated signed readings to a wing representation -/

namespace GroupOptimization.DeltaModularIP.Shared.PortMap

open Matrix PortMinor Replication

private theorem copies_space {R L J : Type} (M : Matrix R L ℚ) (d : J → L) :
    copies (Display.space M) d = Display.space (M.submatrix id d) := by
  rw [copies,Display.space,Submodule.map_span,← Set.range_comp]
  rfl

theorem signedOf (asm : (
    open Finset Module Function in
    open Binary PortSign Saturation in
    open scoped Classical in
    ∀ {I Y : Type} [Fintype I] [Fintype Y] {E : I → Type} [∀ i, Fintype (E i)]
      {p : I → ℕ} {D : Boards E p} {t : ℕ}, (∀ i, (D i).Valid) →
      ∀ A : Matrix (Fin t) (Ports I Y) ℚ, allowed ℚ D (Display.space A) →
        (∀ i, (parts D A i).Good) ∧ compact (parts D A) (plain A) = A)) (ex : (
    open Finset Module Function in
    open Binary PortSign Saturation in
    open scoped Classical in
    ∀ {I Y : Type} [Fintype I] [Fintype Y] {E : I → Type} [∀ i, Fintype (E i)]
      {p : I → ℕ} {D : Boards E p} {t : ℕ} (A : Matrix (Fin t) (Ports I Y) ℚ),
      Display.space (expanded (parts D A) (plain A)) = rebuild ℚ D (Display.space A))) :
    open Finset Module Function in
    open Binary PortSign Saturation in
    open scoped Classical in
    ∀ {I Y : Type} [Fintype I] [Fintype Y] {E : I → Type} [∀ i, Fintype (E i)]
      {p : I → ℕ} {D : Boards E p} {n N q t : ℕ}, (∀ i, (D i).Valid) →
      ∀ (A : Matrix (Fin N) (Fin t) ℤ) (σ : Ports I Y → Fin N) (e : Fin n ≃ Labels E Y),
      allowed ℚ D (Replication.copies (Actual.readings ℚ A) σ) →
      (∀ j, Gain.Reading.Simple (A j)) → Stable.Clause.Packing (Gain.Reading.physical A) q →
      Flow.WingFamily q n (Replication.copies (rebuild ℚ D
        (Replication.copies (Actual.readings ℚ A) σ)) e) := by
  classical
  intro I Y _ _ E _ p D n N q t valid A σ e ok simple packing
  let M := (A.map (Int.castRingHom ℚ))ᵀ.submatrix id σ
  have space : copies (Actual.readings ℚ A) σ = Display.space M :=
    copies_space (A.map (Int.castRingHom ℚ))ᵀ σ
  rw [space] at ok ⊢
  obtain ⟨good,eq⟩ := asm valid M ok
  have shows : PortLinks.shows (parts D M) (plain M) A σ := by
    intro i j
    rw [eq]
    rfl
  rw [← ex M,copies_space]
  exact PortLinks.represent _ _ A σ e shows good simple packing

end GroupOptimization.DeltaModularIP.Shared.PortMap

/-! # Rational and binary compression of disjoint private blocks -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PortMap

open Finset Matrix Module Function
open Binary PortMinor PortSign Saturation
open scoped Classical

theorem saturated :
    ∀ {I Y : Type} [Fintype I] [Fintype Y] {E : I → Type} [∀ i, Fintype (E i)]
      {p : I → ℕ} {D : Boards E p}, (∀ i, (D i).Valid) →
      ∀ L : Submodule ℚ (Labels E Y → ℚ), fits ℚ D L →
      modTwo (coefficients ℚ D L) = coefficients (ZMod 2) D (modTwo L) := saturatedOf roundTrip

theorem preserve :
    ∀ {I Y : Type} [Fintype I] [Fintype Y] {E : I → Type} [∀ i, Fintype (E i)]
      {p : I → ℕ} {D : Boards E p}, (∀ i, (D i).Valid) →
      ∀ U : Submodule ℚ (Ports I Y → ℚ), allowed ℚ D U →
        Cap.spectrum (rebuild ℚ D U) = Cap.spectrum U ∧ Cap.rho (rebuild ℚ D U) = Cap.rho U := preserveOf expand

theorem compress :
    ∀ {I Y : Type} [Fintype I] [Fintype Y] {E : I → Type} [∀ i, Fintype (E i)]
      {p : I → ℕ} {D : Boards E p}, (∀ i, (D i).Valid) →
      ∀ L : Submodule ℚ (Labels E Y → ℚ), fits ℚ D L →
        Cap.spectrum (coefficients ℚ D L) = Cap.spectrum L ∧ Cap.rho (coefficients ℚ D L) = Cap.rho L := compressOf roundTrip preserve

theorem signed :
    ∀ {I Y : Type} [Fintype I] [Fintype Y] {E : I → Type} [∀ i, Fintype (E i)]
      {p : I → ℕ} {D : Boards E p} {n N q t : ℕ}, (∀ i, (D i).Valid) →
      ∀ (A : Matrix (Fin N) (Fin t) ℤ) (σ : Ports I Y → Fin N) (e : Fin n ≃ Labels E Y),
      allowed ℚ D (Replication.copies (Actual.readings ℚ A) σ) →
      (∀ j, Gain.Reading.Simple (A j)) → Stable.Clause.Packing (Gain.Reading.physical A) q →
      Flow.WingFamily q n (Replication.copies (rebuild ℚ D
        (Replication.copies (Actual.readings ℚ A) σ)) e) := signedOf assemble expand

end GroupOptimization.DeltaModularIP.Shared.PortMap

end

/-! # A graphic comparison for the numbered coefficient space -/

namespace GroupOptimization.DeltaModularIP.Shared.PortMap

open Binary Replication Subdivision Saturation

variable {J R V W : Type}

theorem copies_tension (K : Type) [Field K] (a z : J → V) (σ : R → J) :
    copies (tension K a z) σ = tension K (a ∘ σ) (z ∘ σ) := by
  rw [copies,tension,← LinearMap.range_comp]
  rfl

/-- Changing the names of the vertices preserves all potential differences. -/
theorem reindex_tension (K : Type) [Field K] (a z : J → V) (e : V ≃ W) :
    tension K a z = tension K (e ∘ a) (e ∘ z) := by
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    refine ⟨x ∘ e.symm,?_⟩
    funext j
    simp [diff]
  rintro _ ⟨x,rfl⟩
  exact ⟨x ∘ e,rfl⟩

private theorem numberedStart {N k : ℕ} {U : Submodule (ZMod 2) (Fin N → ZMod 2)}
    [Fintype V] (a z : Fin N → V) (h : distance U (tension (ZMod 2) a z) ≤ k) :
    close U k ∧ RecoverGraph.near U (2*k) := by
  let e := Fintype.equivFin V
  rw [reindex_tension (ZMod 2) a z e] at h
  exact ⟨⟨_,e ∘ a,e ∘ z,h⟩,⟨tension (ZMod 2) (e ∘ a) (e ∘ z),⟨_,_,_,rfl⟩,
    (codimSum_le_twice_distance _ _).trans (Nat.mul_le_mul_left 2 h)⟩⟩

theorem start :
    open Finset Matrix Module Function in
    open PortMinor PortSign in
    open scoped Classical in
    open ThreeRead in
    ∀ {I Y : Type} [Fintype I] [Fintype Y] {E : I → Type} [∀ i, Fintype (E i)]
      {p : I → ℕ} {D : Boards E p} {N h k : ℕ}, (∀ i, (D i).Valid) →
      ∀ (σ : Fin N ≃ Ports I Y) (L : Submodule ℚ (Labels E Y → ℚ))
      (W : Submodule (ZMod 2) (Labels E Y → ZMod 2)), fits ℚ D L → Cap.rho L ≤ h →
      distance (modTwo L) W ≤ k → compatible D W →
        Cap.rho (code ℚ D σ L) ≤ h ∧
        close (modTwo (code ℚ D σ L)) k ∧ RecoverGraph.near (modTwo (code ℚ D σ L)) (2*k) := by
  intro I Y _ _ E _ p D N h k valid σ L W fit cap dist compat
  constructor
  · exact (rho_copies σ.surjective _).trans_le ((compress valid L fit).2.trans_le cap)
  obtain ⟨V,_,a,z,graph⟩ := compat
  have bound := (near (K := ZMod 2) (D := D) (Y := Y)).2 (modTwo L) W
  apply numberedStart (a ∘ σ) (z ∘ σ)
  rw [code,modTwo_copies σ.surjective,saturated valid L fit,
    ← copies_tension (ZMod 2) a z σ,← graph]
  exact (distance_map_le (coefficients (ZMod 2) D (modTwo L))
    (coefficients (ZMod 2) D W) (read (ZMod 2) σ)).trans (bound.trans dist)

end GroupOptimization.DeltaModularIP.Shared.PortMap

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PortMap

open Matrix Binary PortMinor PortSign Replication ThreeRead

private theorem allowed_of_respects {I Y : Type} {E : I → Type} {p : I → ℕ}
    {D : Boards E p} {N : ℕ} (σ : Fin N ≃ Ports I Y)
    {U V : Submodule ℚ (Fin N → ℚ)}
    (h : allowed ℚ D (copies U σ.symm)) (add : respects U V) :
    allowed ℚ D (copies V σ.symm) := by
  rintro _ ⟨v, hv, rfl⟩ i
  have rule (u) (hu : u ∈ U) := h (read ℚ σ.symm u) ⟨u, hu, rfl⟩ i
  refine ⟨?_, fun ha ↦ ?_, fun hb ↦ ?_⟩
  · exact (add (σ.symm (.inl (i,0))) (σ.symm (.inl (i,1))) (σ.symm (.inl (i,2)))
      (fun u hu ↦ (rule u hu).1.symm) v hv).symm
  · exact add.zero (σ.symm (.inl (i,0))) (fun u hu ↦ (rule u hu).2.1 ha) v hv
  · exact add.zero (σ.symm (.inl (i,1))) (fun u hu ↦ (rule u hu).2.2 hb) v hv

theorem finish :
    open Finset Module Function in
    open Saturation in
    open scoped Classical in
    open Subdivision in
    ∀ {I Y : Type} [Fintype I] [Fintype Y] {E : I → Type} [∀ i, Fintype (E i)]
      {p : I → ℕ} {D : Boards E p} {N n h k t : ℕ}, (∀ i, (D i).Valid) →
      ∀ (σ : Fin N ≃ Ports I Y) (e : Fin n ≃ Labels E Y)
      (L : Submodule ℚ (Labels E Y → ℚ)) (A : Matrix (Fin N) (Fin t) ℤ),
        fits ℚ D L → Answer h k (code ℚ D σ L) A →
          WingNear h k n (copies L e) (output D σ e A) := by
  intro I Y _ _ E _ p D N n h k t valid σ e L A fit ans
  obtain ⟨admiss, back⟩ := roundTrip valid L fit
  have undo : copies (code ℚ D σ L) σ.symm = coefficients ℚ D L :=
    copies_leftInverse _ σ.apply_symm_apply
  have ok := allowed_of_respects (D := D) σ (by rw [undo]; exact admiss) ans.exactAdd
  refine ⟨signed valid A σ.symm e ok ans.simple ans.packing, ?_, ?_⟩
  · rw [output, rho_copies e.surjective, (preserve valid _ ok).2,
      rho_copies σ.symm.surjective]
    exact ans.cap
  have dist := (distance_map_le _ _ (read ℚ σ.symm)).trans ans.near
  change distance (copies (code ℚ D σ L) σ.symm)
    (copies (Actual.readings ℚ A) σ.symm) ≤ radius h k at dist
  rw [undo] at dist
  have lift := ((near (D := D)).1 _ _).trans dist
  rw [back] at lift
  exact (distance_map_le _ _ (read ℚ e)).trans lift

end GroupOptimization.DeltaModularIP.Shared.PortMap

end

/-! # Lifting the graph on a clean collection of private blocks -/


/-! # Independence and private-block structure of the numbered stack -/

namespace GroupOptimization.DeltaModularIP.Shared.PortMap

open Matrix PortMinor Replication

variable {I Y : Type} {E : I → Type} {p : I → ℕ} {n N f t : ℕ}

private theorem numbered_rows (P : Parts E p t) (C : Matrix (Fin t) Y ℚ)
    (B : Matrix (Fin t) (Labels E Y) ℤ)
    (reading : B.map (Int.castRingHom ℚ) = readingMat P C)
    (ρ : Fin f ≃ Rows p) (e : Fin n ≃ Labels E Y)
    (ind : LinearIndependent ℚ (expanded P C).row) :
    LinearIndependent ℚ ((overQ (B.submatrix id e)).fromRows
      (overQ ((privateMat P Y).submatrix ρ e))).row := by
  let g := (Equiv.refl (Fin t)).sumCongr ρ
  have eq : ((overQ (B.submatrix id e)).fromRows
      (overQ ((privateMat P Y).submatrix ρ e))).row =
      read ℚ e ∘ ((expanded P C).row ∘ g) := by
    funext r j
    cases r with
    | inl i =>
      change B.map (Int.castRingHom ℚ) i (e j) = expanded P C (.inl i) (e j)
      rw [reading]
      cases e j <;> rfl
    | inr i =>
      change (privateMat P Y (ρ i) (e j) : ℚ) = expanded P C (.inr (ρ i)) (e j)
      cases e j with
      | inl l =>
        by_cases h : (ρ i).1 = l.1 <;> simp [privateMat,expanded,privateRows,h]
      | inr y => simp [privateMat,expanded]
  rw [eq]
  exact (ind.comp g g.injective).map' (read ℚ e) (LinearMap.ker_eq_bot.mpr
    (read_injective e.surjective))

private theorem back_eq [∀ i, Fintype (E i)] {D : Boards E p}
    {σ : Fin N ≃ Ports I Y} {e : Fin n ≃ Labels E Y} {F : Panel n N f}
    (ok : panelMatches D σ e F) (A : Matrix (Fin N) (Fin t) ℤ)
    (M : Matrix (Fin t) (Ports I Y) ℚ) :
    F.back A = (PortLinks.expand (parts D M) A σ.symm).submatrix id e := by
  ext r j
  apply Int.cast_injective (α := ℚ)
  have eq : ((F.back A r j : ℤ) : ℚ) =
      ((Aᵀ.map (Int.castRingHom ℚ)).row r ᵥ* overQ F.Y) j :=
    (Int.castRingHom ℚ).map_vecMul F.Y (Aᵀ.row r) j
  rw [eq,ok.2.2,read_apply,submatrix_apply]
  cases e j <;> simp [install,PortLinks.expand,parts]

theorem solid :
    open Finset Module Function in
    open Binary PortSign Saturation in
    open scoped Classical in
    open GroupSFM GroupSFM.Machine GroupConstrainedIP ThreeRead in
    ∀ {I Y : Type} [Fintype I] [Fintype Y] {E : I → Type} [∀ i, Fintype (E i)]
      {p : I → ℕ} {D : Boards E p} {n N f t : ℕ}, (∀ i, (D i).Valid) →
      ∀ (σ : Fin N ≃ Ports I Y) (e : Fin n ≃ Labels E Y) (F : Panel n N f)
      (A : Matrix (Fin N) (Fin t) ℤ), panelMatches D σ e F →
        allowed ℚ D (copies (Actual.readings ℚ A) σ.symm) → (∀ i, Gain.Reading.Simple (A i)) →
        Gain.Reading.grounded A → Stack F A := by
  classical
  intro I Y _ _ E _ p D n N f t valid σ e F A ok allowedA simple root
  let M := (A.map (Int.castRingHom ℚ))ᵀ.submatrix id σ.symm
  have space : copies (Actual.readings ℚ A) σ.symm = Display.space M := by
    rw [copies,Actual.readings,Submodule.map_span,← Set.range_comp]
    rfl
  rw [space] at allowedA
  obtain ⟨good,compact_eq⟩ := assemble valid M allowedA
  have shows : PortLinks.shows (parts D M) (plain M) A σ.symm := by
    intro i j
    rw [compact_eq]
    rfl
  obtain ⟨reading,⟨data⟩⟩ := PortLinks.realize _ _ A σ.symm shows good simple
  obtain ⟨ρ,hρ⟩ := ok.1
  have priv : F.M = (privateMat (parts D M) Y).submatrix ρ e := hρ
  unfold Stack
  rw [priv,back_eq ok A M]
  constructor
  · have li : LinearIndependent ℚ M.row :=
      (ThreeRead.powers A simple root).1.map' (read ℚ σ.symm)
        (LinearMap.ker_eq_bot.mpr (read_injective σ.symm.surjective))
    have ind := (multipleSpectra (parts D M) (plain M) good (by rw [compact_eq]; exact li)).1
    exact numbered_rows _ _ _ reading ρ e ind
  exact ⟨I ⊕ Y,inferInstance,PortLinks.number _ _ _ _ data ρ e⟩

end GroupOptimization.DeltaModularIP.Shared.PortMap

/-! # Computing a lift through the panel matrices -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PortMap

open GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates
open TrimodularIP.Program ThreeRead Matrix
open scoped Classical

private theorem productAct {Ω : Type} {E : Env Ω} {r m n : Ω → ℕ}
    {A : ∀ i, Matrix (Fin (r i)) (Fin (m i)) ℤ}
    {B : ∀ i, Matrix (Fin (m i)) (Fin (n i)) ℤ}
    (seed : Act E (fun _ ↦ Seed.seed true)) (cols : Act E (fun i ↦ .idx (n i)))
    (a : Act E (fun i ↦ .integerMatrix (A i))) (b : Act E (fun i ↦ .integerMatrix (B i))) :
    Act E (fun i ↦ .integerMatrix (A i * B i)) := by
  refine mapAct seed (cols.pair (a.pair b)) fun D data ↦ ?_
  have left : SP D (fun i ↦ .mat (overQ (A i))) := data.snd.fst
  have right : SP D (fun i ↦ .mat (overQ (B i))) := data.snd.snd
  change SP D (fun i ↦ .mat (overQ (A i * B i)))
  exact (left.matrixMul right data.fst).congr fun i ↦ congrArg Value.mat Matrix.map_mul.symm

private theorem solve {h : ℕ} (b : ℕ) {Ω : Type} {E : Env Ω} {n N f r : Ω → ℕ}
    {F : ∀ i, Panel (n i) (N i) (f i)} {H : ∀ i, Matrix (Fin (r i)) (Fin (n i)) ℤ}
    (arg : Act E (fun i ↦ (F i).input (H i)))
    (cap : ∀ i, Cap.rho (Cap.rowSpace (H i * (F i).X)) ≤ h) :
    Computes E (fun i ↦ (F i).answer h b (H i)) := by
  have prod := productAct arg.fst.fst arg.snd.fst arg.fst.snd.snd arg.snd.snd.snd.fst
  have input : Act E (fun i ↦ RecoverRegular.capSource (H i * (F i).X)) :=
    arg.fst.fst.pair (arg.snd.fst.pair prod)
  have dim := (indexBound prod.len).add (indexBound arg.snd.fst)
  obtain ⟨_,_,_,run⟩ := automatic h b
  obtain ⟨out,code,ok⟩ := subroutine input dim fun i ↦ run _ (cap i)
  let C := fun i ↦ out i ≠ noResult
  have shape (i) : ∃ v, out i = .pair (.bit (decide (C i))) v := by
    rcases ok i with ⟨_,eq⟩|⟨_,_,eq⟩
    · exact ⟨.bit false,by rw [decide_eq_false (show ¬ C i from fun h ↦ h eq)]; exact eq⟩
    have yes : C i := by simp [C,eq,noResult,withResult]
    exact ⟨_,by rw [decide_eq_true yes]; exact eq⟩
  choose v enc using shape
  refine branchAct (C := C) (actCongr code enc).fst ?_ ?_
  · have got (i : {i // C i}) : ∃ (t : ℕ) (A : Matrix (Fin (N i.val)) (Fin t) ℤ),
        Answer h (RecoverGraph.limit b) (Cap.rowSpace (H i.val * (F i.val).X)) A ∧
        out i.val = withResult (.integerMatrix Aᵀ) := by
      obtain ⟨_,⟨t,A,rfl,hA⟩,eq⟩ := (ok i.val).resolve_left fun bad ↦ i.property bad.2
      exact ⟨t,A,hA,eq⟩
    choose t A good eq using got
    have raw := actCongr (actOn code C) eq
    have src := actOn arg C
    have back := productAct src.fst.fst src.fst.snd.fst raw.snd src.snd.snd.snd.snd
    exact ⟨_,raw.fst.pair (raw.snd.pair (src.snd.snd.fst.pair back)),
      fun i ↦ .inr ⟨_,A i,good i,rfl⟩⟩
  refine ⟨_,actOn code (fun i ↦ ¬ C i),fun i ↦ .inl ?_⟩
  rcases ok i.val with no|⟨_,_,eq⟩
  · exact no
  exact (i.property (by simp [C,eq,noResult,withResult])).elim

private structure Task (h : ℕ) where
  n : ℕ
  N : ℕ
  f : ℕ
  r : ℕ
  F : Panel n N f
  H : Matrix (Fin r) (Fin n) ℤ
  cap : Cap.rho (Cap.rowSpace (H * F.X)) ≤ h

variable {h : ℕ}

private def Task.dim (i : Task h) := i.n + i.N + i.f + i.r
private def Task.src (i : Task h) := i.F.input i.H
private def Task.accept (b : ℕ) (i : Task h) := i.F.answer h b i.H

private theorem Task.words : Time (@Task.dim h) (fun i ↦ i.src.words) := by
  have n : Time (@Task.dim h) Task.n := Small.base.mono fun i ↦ by unfold Task.dim; omega
  have N : Time (@Task.dim h) Task.N := Small.base.mono fun i ↦ by unfold Task.dim; omega
  have f : Time (@Task.dim h) Task.f := Small.base.mono fun i ↦ by unfold Task.dim; omega
  have r : Time (@Task.dim h) Task.r := Small.base.mono fun _ ↦ Nat.le_add_left ..
  have row := (n.add n).add (.const 1)
  have wide := (N.add N).add (.const 1)
  have mat := ((r.mul row).add r).add (.const 1)
  have payload := ((n.add (.const 1)).add mat).add (.const 1)
  have cap := ((Small.const (Value.pair (.idx 1) (.rat 1)).words).add payload).add (.const 1)
  have M := ((f.mul row).add f).add (.const 1)
  have X := ((n.mul wide).add n).add (.const 1)
  have Y := ((N.mul row).add N).add (.const 1)
  have blocks := (M.add ((X.add Y).add (.const 1))).add (.const 1)
  simp only [Task.src,Panel.input,Panel.encode,RecoverRegular.capSource,OddPivot.input,
    Value.integerMatrix,Value.words,Value.integerVector,Value.rats_words,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,smul_eq_mul]
  exact (cap.add (((N.add (.const 1)).add blocks).add (.const 1))).add (.const 1)

theorem panelCode :
    open Finset Module Function in
    open Binary PortMinor PortSign Saturation in
    open Replication in
    ∀ h b, ∃ (q : ICode) (d l : ℕ),
      ∀ {n N f r : ℕ} (F : Panel n N f) (H : Matrix (Fin r) (Fin n) ℤ),
        Cap.rho (Cap.rowSpace (H * F.X)) ≤ h →
        Runs q d l (n + N + f + r) (F.input H) (F.answer h b H) := by
  intro h b
  let E := make (@Task.dim h) Task.src Task.words
  have arg : Act E Task.src := Act.arg _ rfl
  obtain ⟨_,data,ok⟩ := solve b (F := @Task.F h) (H := @Task.H h) arg Task.cap
  obtain ⟨q,d,e,run⟩ := Act.finish (N := @Task.dim h) (src := Task.src)
    (h := Task.words) (accept := Task.accept b) data ok
  exact ⟨q,d,e,fun {_ _ _ _} F H cap ↦ run ⟨_,_,_,_,F,H,cap⟩⟩

end GroupOptimization.DeltaModularIP.Shared.PortMap

end
