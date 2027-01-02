import GroupOptimization.DeltaModularIP.Shared.PortLinks.PortPolarity
import GroupOptimization.DeltaModularIP.Shared.PortMap.PortReader
import GroupOptimization.DeltaModularIP.Shared.ThreeRead.ThreeCompile

/-! # Expanding a matrix on the ports -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PortMap

open Finset Matrix Module Function
open Binary PortMinor PortSign Saturation
open scoped Classical

variable {I Y : Type} {E : I → Type} {p : I → ℕ} {t : ℕ}

def parts (D : Boards E p) (A : Matrix (Fin t) (Ports I Y) ℚ) : Parts E p t :=
  fun i ↦ ⟨(D i).T,(D i).a,(D i).b,A.col (.inl (i,0)),A.col (.inl (i,1))⟩

def plain (A : Matrix (Fin t) (Ports I Y) ℚ) := A.submatrix id Sum.inr

end GroupOptimization.DeltaModularIP.Shared.PortMap

end

/-! # The rows of an expanded matrix span the rebuilt space -/

namespace GroupOptimization.DeltaModularIP.Shared.PortMap

open Matrix PortMinor
open scoped Classical

variable {I Y : Type} {E : I → Type} {p : I → ℕ} {t : ℕ}

private noncomputable def includeBlock (i : I) : (E i → ℚ) →ₗ[ℚ] (Labels E Y → ℚ) where
  toFun x := Sum.elim (fun j ↦ if h : i = j.1 then x (h.symm ▸ j.2) else 0) 0
  map_add' := by
    intro x y
    ext (⟨j,k⟩|l)
    · by_cases h : i = j <;> simp [h]
    simp
  map_smul' := by
    intro c x
    ext (⟨j,k⟩|l)
    · by_cases h : i = j <;> simp [h]
    simp

private theorem core_le [Fintype I] (D : Boards E p) (A : Matrix (Fin t) (Ports I Y) ℚ) :
    core ℚ D ≤ Display.space (expanded (parts D A) (plain A)) := by
  let M := expanded (parts D A) (plain A)
  have sub (i : I) : spanRows ℚ (D i).T ≤ (Display.space M).comap (includeBlock i) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨r,rfl⟩
    apply Submodule.subset_span
    refine ⟨.inr ⟨i,r⟩,?_⟩
    funext j
    cases j <;> rfl
  rintro z ⟨outside,inside⟩
  have eq : z = ∑ i, includeBlock i (blockWord ℚ z i) := by
    funext j
    rw [Finset.sum_apply]
    rcases j with ⟨i,k⟩|y
    · rw [Finset.sum_eq_single i]
      · simp [includeBlock,blockWord]
      · intro j _ ne
        simp [includeBlock,ne]
      simp
    simp [includeBlock,outside]
  rw [eq]
  exact Submodule.sum_mem _ fun i _ ↦ sub i (inside i)

theorem expand :
    open Finset Module Function in
    open Binary PortSign Saturation in
    ∀ {I Y : Type} [Fintype I] [Fintype Y] {E : I → Type} [∀ i, Fintype (E i)]
      {p : I → ℕ} {D : Boards E p} {t : ℕ} (A : Matrix (Fin t) (Ports I Y) ℚ),
      Display.space (expanded (parts D A) (plain A)) = rebuild ℚ D (Display.space A) := by
  intro I Y _ _ E _ p D t A
  let M := expanded (parts D A) (plain A)
  have pub (r : Fin t) : M.row (.inl r) = install ℚ D (A.row r) := by
    funext j
    cases j <;> rfl
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨r|⟨i,r⟩,rfl⟩
    · exact le_sup_right (b := (Display.space A).map (install ℚ D))
        ⟨_,Submodule.subset_span ⟨r,rfl⟩,(pub r).symm⟩
    apply (show core ℚ D ≤ rebuild ℚ D (Display.space A) from le_sup_left)
    refine ⟨fun _ ↦ rfl,fun j ↦ ?_⟩
    by_cases h : i = j
    · subst j
      apply Submodule.subset_span
      exact ⟨r,by funext k; simp [blockWord,expanded,privateRows,parts]⟩
    have zero : blockWord ℚ (M.row (.inr ⟨i,r⟩)) j = 0 := by
      funext k
      simp [M,blockWord,expanded,privateRows,h]
    exact zero.symm ▸ Submodule.zero_mem _
  refine sup_le (core_le D A) ?_
  rw [Submodule.map_le_iff_le_comap]
  apply Submodule.span_le.mpr
  rintro _ ⟨r,rfl⟩
  exact Submodule.subset_span ⟨_,pub r⟩

end GroupOptimization.DeltaModularIP.Shared.PortMap

/-! # A signed approximation from a graphic comparison on the coefficient space -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PortMap

open Finset Matrix Module Function
open Binary PortMinor PortSign Saturation
open scoped Classical

open Replication ThreeRead Subdivision

variable {I Y : Type} {E : I → Type} {p : I → ℕ} {t : ℕ}

variable [∀ i, Fintype (E i)] {N n : ℕ}

def code (K : Type) [Field K] (D : Boards E p) (σ : Fin N ≃ Ports I Y)
    (L : Submodule K (Labels E Y → K)) := copies (coefficients K D L) σ

def output (D : Boards E p) (σ : Fin N ≃ Ports I Y) (e : Fin n ≃ Labels E Y)
    (A : Matrix (Fin N) (Fin t) ℤ) :=
  copies (rebuild ℚ D (copies (Actual.readings ℚ A) σ.symm)) e

def compatible (D : Boards E p) (W : Submodule (ZMod 2) (Labels E Y → ZMod 2)) :=
  ∃ (V : Type) (_ : Fintype V) (a z : Ports I Y → V),
    coefficients (ZMod 2) D W = tension (ZMod 2) a z

def WingNear (h k n : ℕ) (L R : Submodule ℚ (Fin n → ℚ)) :=
  Flow.WingFamily (cost h k) n R ∧ Cap.rho R ≤ 2 ^ cost h k ∧ distance L R ≤ radius h k

def close (U : Submodule (ZMod 2) (Fin N → ZMod 2)) (k : ℕ) :=
  ∃ (m : ℕ) (a z : Fin N → Fin m), distance U (tension (ZMod 2) a z) ≤ k

end GroupOptimization.DeltaModularIP.Shared.PortMap

end

/-! # Integral input and output matrices between the two label sets -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PortMap

open Finset Matrix Module Function
open Binary PortMinor PortSign Saturation
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP Replication ThreeRead

variable {I Y : Type} {E : I → Type} {p : I → ℕ} {t : ℕ}
variable {n N r f h k : ℕ}

structure Panel (n N f : ℕ) where
  M : Matrix (Fin f) (Fin n) ℤ
  X : Matrix (Fin n) (Fin N) ℤ
  Y : Matrix (Fin N) (Fin n) ℤ

def base (D : Boards E p) : Parts E p 0 :=
  fun i ↦ ⟨(D i).T,(D i).a,(D i).b,0,0⟩

def panelMatches [∀ i, Fintype (E i)] (D : Boards E p) (σ : Fin N ≃ Ports I Y)
    (e : Fin n ≃ Labels E Y) (F : Panel n N f) :=
  (∃ ρ : Fin f ≃ Rows p, F.M = (privateMat (base D) Y).submatrix ρ e) ∧
  (∀ z : Fin n → ℚ, z ᵥ* overQ F.X = read ℚ σ (pull ℚ D (read ℚ e.symm z))) ∧
  (∀ z : Fin N → ℚ, z ᵥ* overQ F.Y = read ℚ e (install ℚ D (read ℚ σ.symm z)))

def Panel.back (F : Panel n N f) (A : Matrix (Fin N) (Fin t) ℤ) := Aᵀ * F.Y

def Panel.space (F : Panel n N f) (A : Matrix (Fin N) (Fin t) ℤ) :=
  Cap.rowSpace F.M ⊔ Cap.rowSpace (F.back A)

def Panel.encode (F : Panel n N f) : Value :=
  .pair (.idx N) (.pair (.integerMatrix F.M) (.pair (.integerMatrix F.X) (.integerMatrix F.Y)))

def Panel.input (F : Panel n N f) (H : Matrix (Fin r) (Fin n) ℤ) : Value :=
  .pair (RecoverRegular.capSource H) F.encode

def Panel.result (F : Panel n N f) (A : Matrix (Fin N) (Fin t) ℤ) : Value :=
  .pair (.integerMatrix Aᵀ) (.pair (.integerMatrix F.M) (.integerMatrix (F.back A)))

def Panel.answer (F : Panel n N f) (h b : ℕ) (H : Matrix (Fin r) (Fin n) ℤ) (y : Value) :=
  let U := Cap.rowSpace (H * F.X)
  (¬ RecoverGraph.near (modTwo U) b ∧ y = noResult) ∨
  ∃ (t : ℕ) (A : Matrix (Fin N) (Fin t) ℤ),
    Answer h (RecoverGraph.limit b) U A ∧ y = withResult (F.result A)

end GroupOptimization.DeltaModularIP.Shared.PortMap

end

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PortMap

open Matrix PortMinor Replication

private theorem row_mul {n N r : ℕ} (H : Matrix (Fin r) (Fin n) ℤ)
    (X : Matrix (Fin n) (Fin N) ℤ) (i : Fin r) :
    ((H * X).map (Int.castRingHom ℚ)).row i =
      ((H.map (Int.castRingHom ℚ)).row i) ᵥ* overQ X := by
  funext j
  exact (Int.castRingHom ℚ).map_vecMul X (H.row i) j

theorem forward :
    open Finset Module Function in
    open Binary PortSign Saturation in
    open scoped Classical in
    open GroupSFM GroupSFM.Machine GroupConstrainedIP ThreeRead in
    ∀ {I Y : Type} [Fintype I] [Fintype Y] {E : I → Type} [∀ i, Fintype (E i)]
      {p : I → ℕ} {D : Boards E p} {n N f r : ℕ}
      (σ : Fin N ≃ Ports I Y) (e : Fin n ≃ Labels E Y) (F : Panel n N f),
      panelMatches D σ e F → ∀ (H : Matrix (Fin r) (Fin n) ℤ),
        Cap.rowSpace (H * F.X) = code ℚ D σ (copies (Cap.rowSpace H) e.symm) := by
  intro I Y _ _ E _ p D n N f r σ e F ok H
  unfold code coefficients copies Cap.rowSpace
  simp only [Submodule.map_span, ← Set.range_comp]
  apply congrArg (Submodule.span ℚ)
  apply congrArg Set.range
  funext i
  exact (row_mul H F.X i).trans (ok.2.1 _)

private theorem private_space {I Y : Type} [Fintype I] [Fintype Y]
    {E : I → Type} [∀ i, Fintype (E i)] {p : I → ℕ} (D : Boards E p)
    {n f : ℕ} (e : Fin n ≃ Labels E Y) (ρ : Fin f ≃ Rows p) :
    Cap.rowSpace ((privateMat (base D) Y).submatrix ρ e) = copies (core ℚ D) e := by
  let A : Matrix (Fin 0) (Ports I Y) ℚ := 0
  have zero : Display.space A = ⊥ := by
    rw [Display.space, Set.range_eq_empty, Submodule.span_empty]
  have eq := expand (D := D) A
  rw [zero, rebuild, Submodule.map_bot, sup_bot_eq] at eq
  rw [← eq, Cap.rowSpace, copies, Display.space, Submodule.map_span, ← Set.range_comp]
  apply congrArg (Submodule.span ℚ)
  have row (i : Fin f) :
      (((privateMat (base D) Y).submatrix ρ e).map (Int.castRingHom ℚ)).row i =
        read ℚ e ((expanded (parts D A) (plain A)).row (.inr (ρ i))) := by
    funext j
    rw [read_apply, Matrix.row_apply, Matrix.map_apply, Matrix.submatrix_apply]
    cases e j with
    | inl l =>
      by_cases h : (ρ i).1 = l.1 <;>
        simp [privateMat, base, expanded, privateRows, parts, h]
    | inr l => simp [privateMat, expanded]
  ext x
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨.inr (ρ i), (row i).symm⟩
  rintro ⟨i|s,rfl⟩
  · exact Fin.elim0 i
  obtain ⟨i,rfl⟩ := ρ.surjective s
  exact ⟨i,row i⟩

theorem backward :
    open Finset Module Function in
    open Binary PortSign Saturation in
    open scoped Classical in
    open GroupSFM GroupSFM.Machine GroupConstrainedIP ThreeRead in
    ∀ {I Y : Type} [Fintype I] [Fintype Y] {E : I → Type} [∀ i, Fintype (E i)]
      {p : I → ℕ} {D : Boards E p} {n N f t : ℕ}
      (σ : Fin N ≃ Ports I Y) (e : Fin n ≃ Labels E Y) (F : Panel n N f),
      panelMatches D σ e F → ∀ (A : Matrix (Fin N) (Fin t) ℤ),
        F.space A = output D σ e A := by
  intro I Y _ _ E _ p D n N f t σ e F ok A
  obtain ⟨ρ,hρ⟩ := ok.1
  rw [Panel.space, hρ, output, rebuild, copies, Submodule.map_sup, private_space]
  refine congrArg (fun V ↦ copies (core ℚ D) e ⊔ V) ?_
  unfold Panel.back Cap.rowSpace Actual.readings copies
  simp only [Submodule.map_span, ← Set.range_comp]
  apply congrArg (Submodule.span ℚ)
  apply congrArg Set.range
  funext i
  exact (row_mul Aᵀ F.Y i).trans (ok.2.2 _)

end GroupOptimization.DeltaModularIP.Shared.PortMap

end

/-! # Numbering integral readers on a finite family of blocks -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PortMap

open Finset Matrix Module Function
open Binary PortMinor PortSign Saturation
open scoped Classical

open Replication

variable {I Y : Type} {E : I → Type} {p : I → ℕ} {t : ℕ}
variable {n N f : ℕ}

def send (D : Boards E p) : Matrix (Labels E Y) (Ports I Y) ℤ :=
  Matrix.of fun i j ↦ match i,j with
  | .inl ⟨g,k⟩,.inl (h,s) =>
    if g = h then ![(D g).x k,(D g).y k,(D g).x k + (D g).y k] s else 0
  | .inr u,.inr v => if u = v then 1 else 0
  | _,_ => 0

def receive (D : Boards E p) : Matrix (Ports I Y) (Labels E Y) ℤ :=
  Matrix.of fun i j ↦ match i,j with
  | .inl (h,s),.inl ⟨g,k⟩ => if h = g then ![(D g).a k,(D g).b k,0] s else 0
  | .inr u,.inr v => if u = v then 1 else 0
  | _,_ => 0

def panel (D : Boards E p) (σ : Fin N ≃ Ports I Y)
    (e : Fin n ≃ Labels E Y) (ρ : Fin f ≃ Rows p) : Panel n N f :=
  ⟨(privateMat (base D) Y).submatrix ρ e,
    (send D).submatrix e σ,(receive D).submatrix σ e⟩

end GroupOptimization.DeltaModularIP.Shared.PortMap

end

/-! The two integral matrices on numbered labels implement the port maps. -/

namespace GroupOptimization.DeltaModularIP.Shared.PortMap

open Finset Matrix PortMinor Replication
open scoped Classical

variable {I Y : Type} [Fintype I] [Fintype Y] {E : I → Type} {p : I → ℕ}

private theorem send_eq [∀ i, Fintype (E i)] (D : Boards E p) (z : Labels E Y → ℚ) :
    z ᵥ* overQ (send D) = pull ℚ D z := by
  ext (⟨i,s⟩ | y)
  · simp only [vecMul,dotProduct,Fintype.sum_sum_type,Fintype.sum_sigma]
    simp [overQ,send]
    fin_cases s <;> simp [pull,blockWord,dotProduct,mul_add,sum_add_distrib]
  simp [vecMul,dotProduct,Fintype.sum_sum_type,overQ,send,pull]

private theorem receive_eq (D : Boards E p) (z : Ports I Y → ℚ) :
    z ᵥ* overQ (receive D) = install ℚ D z := by
  ext (⟨i,k⟩ | y)
  · simp only [vecMul,dotProduct,Fintype.sum_sum_type,Fintype.sum_prod_type]
    simp [overQ,receive]
    simp [install,Fin.sum_univ_three]
  simp [vecMul,dotProduct,Fintype.sum_sum_type,overQ,receive,install]

private theorem reindex {U V : Type} [Fintype U] {m n : ℕ}
    (e : Fin m ≃ U) (f : Fin n ≃ V) (A : Matrix U V ℤ) (z : Fin m → ℚ) :
    z ᵥ* overQ (A.submatrix e f) = read ℚ f (read ℚ e.symm z ᵥ* overQ A) := by
  funext j
  simp only [read_apply,vecMul,dotProduct]
  rw [← Equiv.sum_comp e]
  simp [overQ]

theorem numbered :
    open Module Function in
    open Binary PortSign Saturation in
    ∀ {I Y : Type} [Fintype I] [Fintype Y] {E : I → Type} [∀ i, Fintype (E i)]
      {p : I → ℕ} {D : Boards E p} {n N f : ℕ} (σ : Fin N ≃ Ports I Y)
      (e : Fin n ≃ Labels E Y) (ρ : Fin f ≃ Rows p),
      panelMatches D σ e (panel D σ e ρ) := by
  intro I Y _ _ E _ p D n N f σ e ρ
  refine ⟨⟨ρ,rfl⟩,fun z ↦ ?_,fun z ↦ ?_⟩
  · rw [panel,reindex,send_eq]
  rw [panel,reindex,receive_eq]

end GroupOptimization.DeltaModularIP.Shared.PortMap

/-! # Rank, packing and primitive minors of the computed matrices -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PortMap

open Finset Matrix Module Function
open Binary PortMinor PortSign Saturation
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP Replication ThreeRead

variable {I Y : Type} {E : I → Type} {p : I → ℕ} {t : ℕ}
variable {n N r f h k q : ℕ}

/-- The returned public and private rows are independent together.
The link set uses the same signed readings as the packed graph. -/
def Stack (F : Panel n N f) (A : Matrix (Fin N) (Fin t) ℤ) :=
  LinearIndependent ℚ ((overQ (F.back A)).fromRows (overQ F.M)).row ∧
  ∃ (J : Type) (_ : Fintype J) (B : Flow.Wings J F.M (F.back A)), B.links = PortLinks.links A

def Success (F : Panel n N f) (h k : ℕ) (H : Matrix (Fin r) (Fin n) ℤ) (y : Value) :=
  ∃ (t : ℕ) (A : Matrix (Fin N) (Fin t) ℤ), y = withResult (F.result A) ∧
    Answer h k (Cap.rowSpace (H * F.X)) A ∧ Stack F A ∧ dyadic (F.space A) ∧
    WingNear h k n (Cap.rowSpace H) (F.space A)

end GroupOptimization.DeltaModularIP.Shared.PortMap

end

/-! # Reconstituting the private and public matrices on the same labels -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PortMap

open Finset Matrix Module Function
open Binary PortMinor PortSign Saturation
open scoped Classical

theorem assemble :
    ∀ {I Y : Type} [Fintype I] [Fintype Y] {E : I → Type} [∀ i, Fintype (E i)]
      {p : I → ℕ} {D : Boards E p} {t : ℕ}, (∀ i, (D i).Valid) →
      ∀ A : Matrix (Fin t) (Ports I Y) ℚ, allowed ℚ D (Display.space A) →
        (∀ i, (parts D A i).Good) ∧ compact (parts D A) (plain A) = A := by
  intro I Y _ _ E _ p D t valid A ok
  have rows (r : Fin t) := ok (A.row r) (Submodule.subset_span (Set.mem_range_self r))
  constructor
  · intro i
    refine ⟨(valid i).model _ _ ?_ ?_,(valid i).linked⟩
    · exact fun h ↦ funext fun r ↦ (rows r i).2.1 h
    exact fun h ↦ funext fun r ↦ (rows r i).2.2 h
  ext r (⟨i,j⟩|y)
  · fin_cases j
    · rfl
    · rfl
    exact (rows r i).1.symm
  rfl

theorem preserveOf (ex : (
    ∀ {I Y : Type} [Fintype I] [Fintype Y] {E : I → Type} [∀ i, Fintype (E i)]
      {p : I → ℕ} {D : Boards E p} {t : ℕ} (A : Matrix (Fin t) (Ports I Y) ℚ),
      Display.space (expanded (parts D A) (plain A)) = rebuild ℚ D (Display.space A))) :
    ∀ {I Y : Type} [Fintype I] [Fintype Y] {E : I → Type} [∀ i, Fintype (E i)]
      {p : I → ℕ} {D : Boards E p}, (∀ i, (D i).Valid) →
      ∀ U : Submodule ℚ (Ports I Y → ℚ), allowed ℚ D U →
        Cap.spectrum (rebuild ℚ D U) = Cap.spectrum U ∧ Cap.rho (rebuild ℚ D U) = Cap.rho U := by
  intro I Y _ _ E _ p D valid U ok
  obtain ⟨M,ind,eq⟩ := Cap.exists_presentation U
  let A := M.map (Int.castRingHom ℚ)
  change Display.space A = U at eq
  rw [← eq] at ok ⊢
  obtain ⟨good,same⟩ := assemble valid A ok
  have spec := (multipleSpectra (parts D A) (plain A) good (by rw [same]; exact ind)).2
  rwa [ex,same] at spec

theorem compressOf (rt : (
    ∀ {K : Type} [Field K] {I Y : Type} [Fintype I] [Fintype Y] {E : I → Type} [∀ i, Fintype (E i)]
      {p : I → ℕ} {D : Boards E p}, (∀ i, (D i).Valid) →
      ∀ L : Submodule K (Labels E Y → K), fits K D L →
        allowed K D (coefficients K D L) ∧ rebuild K D (coefficients K D L) = L)) (pr : (
    ∀ {I Y : Type} [Fintype I] [Fintype Y] {E : I → Type} [∀ i, Fintype (E i)]
      {p : I → ℕ} {D : Boards E p}, (∀ i, (D i).Valid) →
      ∀ U : Submodule ℚ (Ports I Y → ℚ), allowed ℚ D U →
        Cap.spectrum (rebuild ℚ D U) = Cap.spectrum U ∧ Cap.rho (rebuild ℚ D U) = Cap.rho U)) :
    ∀ {I Y : Type} [Fintype I] [Fintype Y] {E : I → Type} [∀ i, Fintype (E i)]
      {p : I → ℕ} {D : Boards E p}, (∀ i, (D i).Valid) →
      ∀ L : Submodule ℚ (Labels E Y → ℚ), fits ℚ D L →
        Cap.spectrum (coefficients ℚ D L) = Cap.spectrum L ∧ Cap.rho (coefficients ℚ D L) = Cap.rho L := by
  intro I Y _ _ E _ p D valid L fit
  obtain ⟨ok,eq⟩ := rt valid L fit
  have spec := pr valid _ ok
  rw [eq] at spec
  exact ⟨spec.1.symm,spec.2.symm⟩

end GroupOptimization.DeltaModularIP.Shared.PortMap

end
