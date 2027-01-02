import GroupOptimization.DeltaModularIP.Shared.PathCube.Cover
import GroupOptimization.DeltaModularIP.Shared.PathSlots.SlotTrial

/-! # A two-fiber cover for a pair of inner blocks -/

namespace GroupOptimization.DeltaModularIP.Shared.PathPlacement

open Finset

theorem blockCover :
    open Matrix Module Function in
    open GroupSFM GroupSFM.Machine GroupConstrainedIP PathCube PathTest BinaryCode in
    open scoped Classical in
    ∀ {r n k p : ℕ} {D : Matrix (Fin r) (Fin n) (ZMod 2)} {P : Plan n k p}
      {X : Finset (Bits r)} {a c : Fin n → Bits r} {f : Fin r → Fin p},
      Draws D P X a c f → ∀ A ∈ blocks D P, ∀ B ∈ blocks D P, A ≠ B →
      ∃ u v, ∀ x ∈ X, keep A x = u ∨ keep B x = v := by
  intro r n k p D P X a c f draw A hA B hB ne
  obtain ⟨_,_,live,apart,_,_⟩ := partition D P
  have dis := apart A hA B hB ne
  obtain ⟨v,left⟩ := face draw A hA B dis
  obtain ⟨u,right⟩ := face draw B hB A dis.symm
  exact ⟨u,v,PathCube.cover draw.shape (subset_univ _) (subset_univ _)
    (live A hA) (live B hB) dis v u left right⟩

end GroupOptimization.DeltaModularIP.Shared.PathPlacement

/-! # Projecting the hidden tree to a compatible family of local trials -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PathPlacement

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP PathCube PathTest BinaryCode
open scoped Classical

variable {r n k p : ℕ} {D : Matrix (Fin r) (Fin n) (ZMod 2)}
    {L R : Fin k → Fin p} {I : Finset (Fin n)} {g : Fin n → Fin k}
    {X : Finset (Bits r)} {a c : Fin n → Bits r}
    {P : Plan n k p} {f : Fin r → Fin p} {A : Finset (Fin r)}
    {b : Fin r → Bool} {x : Fin r → Fin (1+(n+n)) → Bits r}

private theorem marks_mem (h : Draws D P X a c f) (j) : hidden P a c j ∈ X := by
  unfold hidden marks
  refine Fin.addCases (fun i ↦ ?_) (fun l ↦ ?_) j
  · rw [Fin.append_left]
    exact h.shape.root
  rw [Fin.append_right]
  refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) l
  · rw [Fin.append_left]
    split
    · exact h.shape.root
    exact h.start i
  rw [Fin.append_right]
  split
  · exact h.shape.root
  exact h.finish i

private theorem projected (h : Draws D P X a c f) (A : Finset (Fin r)) :
    ∃ Z, Shape univ Z ∧ (∀ j, link Z ((inside D P A).col j)) ∧
      ∀ j, keep A (hidden P a c j) ∈ Z := by
  obtain ⟨Z,hz,sub⟩ := extendAxes (PathCube.project h.shape A (subset_univ _))
  refine ⟨Z,hz,?_,fun j ↦ sub (mem_image_of_mem _ (marks_mem h j))⟩
  intro j
  change link Z (if j ∈ P.inner then keep A (D.col j) else 0)
  split
  · rename_i hj
    rw [← (h.inner j hj).1,keep_sub]
    exact ⟨_,sub (mem_image_of_mem _ (h.start j)),_,sub (mem_image_of_mem _ (h.finish j)),rfl⟩
  exact link_zero ⟨_,hz.root⟩

theorem supply_of (opt : (
    ∀ {r n k p : ℕ} {D : Matrix (Fin r) (Fin n) (ZMod 2)} {P : Plan n k p}
      {X : Finset (Bits r)} {a c : Fin n → Bits r} {f : Fin r → Fin p},
      Draws D P X a c f → ∀ A : Finset (Fin r), (A = ∅ ∨ A ∈ blocks D P) →
        ∃ b, check D P A (shifts D P A b) ∧
          PathSlots.agrees (groups P) (shifts D P A b) (keep A ∘ hidden P a c))) :
    ∀ {r n k p : ℕ} {D : Matrix (Fin r) (Fin n) (ZMod 2)} {P : Plan n k p},
      possible D P → PathSlots.possible (groups P) (tests D P) := by
  rintro r n k p D P ⟨X,a,c,f,h⟩
  obtain ⟨part,dis,_⟩ := cells D P
  choose b ok same using fun i ↦ opt h (cell D P i) (part i)
  refine ⟨b,fun i ↦ keep (cell D P i) ∘ hidden P a c,
    fun i ↦ ⟨ok i,same i,projected h _⟩,?_⟩
  intro i _ j _ ne
  rcases part i with e|hi
  · exact ⟨0,0,fun t ↦ .inl (by simp [e,keep,funext_iff])⟩
  rcases part j with e|hj
  · exact ⟨0,0,fun t ↦ .inr (by simp [e,keep,funext_iff])⟩
  have diff : cell D P i ≠ cell D P j := by
    intro eq
    obtain ⟨u,hu⟩ := (partition D P).2.2.1 _ hi
    exact disjoint_left.mp (dis _ _ ne) hu (eq ▸ hu)
  obtain ⟨u,v,cov⟩ := blockCover h _ hi _ hj diff
  exact ⟨u,v,fun j ↦ cov _ (marks_mem h j)⟩

end GroupOptimization.DeltaModularIP.Shared.PathPlacement

end

/-! # Reducing path placement to two trials per row with shared marks -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PathPlacement

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP PathCube PathTest BinaryCode
open scoped Classical

theorem supply :
    ∀ {r n k p : ℕ} {D : Matrix (Fin r) (Fin n) (ZMod 2)} {P : Plan n k p},
      possible D P → PathSlots.possible (groups P) (tests D P) := supply_of options
theorem assemble :
    ∀ {r n k p : ℕ} {D : Matrix (Fin r) (Fin n) (ZMod 2)} {P : Plan n k p}
      {b : Fin r → Bool} {x : Fin r → Fin (1+(n+n)) → Bits r},
      PathSlots.accepts (groups P) (tests D P) b x → solution D P (paint D P x) := assemble_of cells
theorem testsCode :
    ∀ {Ω : Type} {E : Env Ω} {r n k p : Ω → ℕ}
      {D : ∀ i, Matrix (Fin (r i)) (Fin (n i)) (ZMod 2)} {P : ∀ i, Plan (n i) (k i) (p i)},
      SP E (fun i ↦ input (D i) (P i)) →
      SP E (fun i ↦ PathSlots.input (groups (P i)) (tests (D i) (P i))) := testsCode_of cellsCode

end GroupOptimization.DeltaModularIP.Shared.PathPlacement

end

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PathPlacement

open GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates
open TrimodularIP.Margin TrimodularIP.Program
open scoped Classical

private structure Request (k p : ℕ) where
  r : ℕ
  n : ℕ
  D : Matrix (Fin r) (Fin n) (ZMod 2)
  P : Plan n k p

variable {k p : ℕ}

private def Request.dim (u : Request k p) := u.r + u.n
private def Request.src (u : Request k p) := input u.D u.P

private theorem sourceTime : Time (@Request.dim k p) (fun i ↦ size i.src) := by
  have rows : Time (@Request.dim k p) Request.r := Small.base.mono fun _ ↦ Nat.le_add_right ..
  have cols : Time (@Request.dim k p) Request.n := Small.base.mono fun _ ↦ Nat.le_add_left ..
  have mask : Time (@Request.dim k p) (fun i ↦ size (.mask i.P.inner)) := by
    have words : Time (@Request.dim k p) (fun i ↦ (Value.mask i.P.inner).words) := by
      simp only [Value.mask,Value.words,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
        smul_eq_mul,mul_one]
      exact (cols.add cols).add (.const 1)
    exact words.add ((Small.const 0).mono fun _ ↦ Finset.sup_le fun _ _ ↦ le_rfl)
  exact PathSize.pair (SignTable.sourceTime (A := Request.D) rows cols)
    (PathSize.pair (PathSize.pair mask
      (PathSize.pts (c := fun i : Request k p ↦ i.P.group) cols (.const k)))
      (PathSize.pair (PathSize.pts (c := fun i : Request k p ↦ i.P.left) (.const k) (.const p))
        (PathSize.pts (c := fun i : Request k p ↦ i.P.right) (.const k) (.const p))))

theorem finishRequest
    (program : ∀ {Ω : Type} {src : Ω → Value} {r n : Ω → ℕ}
      {D : ∀ i, Matrix (Fin (r i)) (Fin (n i)) (ZMod 2)} {P : ∀ i, Plan (n i) k p},
      Binary src (fun i ↦ input (D i) (P i)) → Procedure src (fun i ↦ reply (D i) (P i))) :
    Solve k p := by
  have arg : Binary (@Request.src k p) Request.src := Act.arg _ rfl
  obtain ⟨y,exec,ok⟩ := Procedure.iff_binary.mp (program (D := Request.D) (P := Request.P) arg)
  have words : Time (@Request.dim k p) (fun u ↦ u.src.words) :=
    sourceTime.mono fun _ ↦ Nat.le_add_right ..
  have active : Act (make Request.dim Request.src words) y := exec.rescale sourceTime
  obtain ⟨q,a,b,run⟩ := Act.finish active ok
  exact ⟨q,a,b,fun {_ _} D P ↦ run ⟨_,_,D,P⟩⟩

end GroupOptimization.DeltaModularIP.Shared.PathPlacement

end

/-! # Calling the two-option solver and building the completed chart -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PathPlacement

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP PathCube PathTest BinaryCode
open scoped Classical

open TrimodularIP.Margin TrimodularIP.Program Certificates

variable {r n k p : ℕ} {D : Matrix (Fin r) (Fin n) (ZMod 2)}
    {L R : Fin k → Fin p} {I : Finset (Fin n)} {g : Fin n → Fin k}
    {X : Finset (Bits r)} {a c : Fin n → Bits r}
    {P : Plan n k p} {f : Fin r → Fin p} {A : Finset (Fin r)}
    {b : Fin r → Bool} {x : Fin r → Fin (1+(n+n)) → Bits r}

theorem readSlots {y : Value} (h : PathSlots.reply (groups P) (tests D P) y) :
    ∃ (a : Bool) (v : Value), y = .pair (.bit a) v ∧ (a = false → ¬ possible D P) ∧
      (a = true → ∃ x t, solution D P (paint D P x) ∧ v = .pair t (PathSlots.positions x)) := by
  rcases h with ⟨bad,rfl⟩|⟨b,x,ok,rfl⟩
  · exact ⟨false,_,rfl,fun _ h ↦ bad (supply h),fun h ↦ by contradiction⟩
  exact ⟨true,_,rfl,fun h ↦ by contradiction,fun _ ↦ ⟨x,_,assemble ok,rfl⟩⟩

theorem afterSlots :
    PathSlots.Program → Program := by
  intro all k p
  apply finishRequest
  intro Ω src r n D P arg
  have data := Binary.map arg.fst.fst arg fun _ h ↦ testsCode (D := D) (P := P) h
  have row := indexBound data.snd.fst.fst
  have col := indexBound data.snd.fst.snd
  have len : Binary src (fun i ↦ .idx (1+(n i+n i))) :=
    Binary.map data.fst data.snd.snd.fst fun _ h ↦ h.len
  have bound := ((row.add row).add col).add (indexBound len)
  obtain ⟨_,_,_,run⟩ := all (1+(k+k))
  obtain ⟨v,dat,ans⟩ := subroutine data bound fun i ↦
    run (groups (P i)) (tests (D i) (P i)) (by omega)
  choose a z eq no yes using fun i ↦ readSlots (D := D i) (P := P i) (ans i)
  have raw := (show Binary src v from dat).congr eq
  refine Procedure.branch (C := fun i ↦ a i = true) (raw.fst.congr (fun _ ↦ by simp)) ?_ ?_
  · choose x t good enc using fun i : {i // a i = true} ↦ yes i.val i.property
    have pos := ((raw.snd.pull Subtype.val).congr enc).snd
    have mat := Binary.map (arg.fst.fst.pull Subtype.val)
      ((arg.pull Subtype.val).pair pos) fun _ h ↦ paintCode (x := x) h.fst h.snd
    have hit : Binary src (fun _ ↦ .bit true) := Act.bool len true
    exact ((hit.pull Subtype.val).pair mat).result fun i ↦ .inr ⟨_,good i,rfl⟩
  have miss : Binary src (fun _ ↦ .bit false) := Act.bool len false
  exact ((miss.pair miss).pull Subtype.val).result fun i ↦
    .inl ⟨no _ (Bool.eq_false_iff.mpr i.property),rfl⟩

end GroupOptimization.DeltaModularIP.Shared.PathPlacement

end

/-! # Constructing path matrices with all required group differences -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PathPlacement

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP PathCube PathTest BinaryCode
open scoped Classical

theorem program : Program := afterSlots PathSlots.program

end GroupOptimization.DeltaModularIP.Shared.PathPlacement

end
