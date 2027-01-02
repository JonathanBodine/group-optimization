import GroupOptimization.DeltaModularIP.Shared.Envelope.Enumerate

/-! # A bounded number of unknown corrections to a binary path matrix -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PathShift

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP Subdivision BinaryCode PathTest
open scoped Classical

variable {r n s m t k : ℕ} {A F : Matrix (Fin r) (Fin n) (ZMod 2)}
    {R : Matrix (Fin s) (Fin n) (ZMod 2)} {S : Finset (Fin r)}
    {V W : Submodule (ZMod 2) (Fin n → ZMod 2)}

def rows (A : Matrix (Fin r) (Fin n) (ZMod 2)) (S : Finset (Fin r)) :=
  A.submatrix (S.orderEmbOfFin rfl) id

def fits (F : Matrix (Fin r) (Fin n) (ZMod 2)) (R : Matrix (Fin s) (Fin n) (ZMod 2)) :=
  ∃ D : Matrix (Fin r) (Fin s) (ZMod 2), IsPath (F + D * R)

end GroupOptimization.DeltaModularIP.Shared.PathShift

end

/-! # Enumerating deletion sets for a path chart -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PathShift

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP Subdivision BinaryCode PathTest
open scoped Classical

variable {r n s m t k : ℕ} {A F : Matrix (Fin r) (Fin n) (ZMod 2)}
    {R : Matrix (Fin s) (Fin n) (ZMod 2)} {S : Finset (Fin r)}
    {V W : Submodule (ZMod 2) (Fin n → ZMod 2)}

def count (r t : ℕ) := (r+1)^t

def omitted (r t : ℕ) (i : Fin (count r t)) :=
  Stable.smallSet (Stable.Numbering.fin r) t i

def input (F : Matrix (Fin r) (Fin n) (ZMod 2)) (R : Matrix (Fin s) (Fin n) (ZMod 2)) :=
  Value.pair (SignTable.source F) (matrix R)

def trial (A : Matrix (Fin r) (Fin n) (ZMod 2)) (T : Finset (Fin (keys A).card)) :=
  input (rows (basis A) Tᶜ) (rows (basis A) T)

def reply (F : Matrix (Fin r) (Fin n) (ZMod 2)) (R : Matrix (Fin s) (Fin n) (ZMod 2))
    (k : ℕ) (y : Value) :=
  (¬ fits F R ∧ y = noResult) ∨ ∃ z, Envelope.accepted (space F) k z ∧ y = withResult z

def ShiftAt (t k : ℕ) :=
  ∃ (q : ICode) (d e : ℕ), ∀ {r n s : ℕ}
    (F : Matrix (Fin r) (Fin n) (ZMod 2)) (R : Matrix (Fin s) (Fin n) (ZMod 2)),
    s ≤ t → Runs q d e (r+n+s) (input F R) (reply F R k)

end GroupOptimization.DeltaModularIP.Shared.PathShift

end

/-! # Trial inputs for bounded deletions of basis rows -/

namespace GroupOptimization.DeltaModularIP.Shared.PathShift

open Matrix GroupSFM GroupSFM.Machine BinaryCode
open scoped Classical

variable {Ω : Type} {E : Env Ω} {r n : Ω → ℕ}
    {A : ∀ i, Matrix (Fin (r i)) (Fin (n i)) (ZMod 2)}
    {S : ∀ i, Finset (Fin (r i))}

theorem rowsCode (data : SP E (fun i ↦ matrix (A i))) (mask : SP E (fun i ↦ .mask (S i))) :
    SP E (fun i ↦ matrix (rows (A i) (S i))) := by
  have ids := mask.orderedIndices (r := fun i ↦ (S i).card) fun _ ↦ rfl
  refine mask.card.vec fun _ l j ↦ ?_
  have key := (ids.pull l).get (i := fun i ↦ i.2) j
  exact (data.pull l).get (i := fun i ↦ (S i.1).orderEmbOfFin rfl i.2) key

private theorem omittedCode (t : ℕ) {a : ∀ i, Fin (count (r i) t)}
    (size : SP E (fun i ↦ .idx (r i))) (idx : SP E (fun i ↦ .idx (a i).val)) :
    SP E (fun i ↦ .mask (omitted (r i) t (a i))) := by
  have code := Stable.smallCode t (L := fun i ↦ Stable.Numbering.fin (r i)) (a := a) size idx
  refine code.congr fun i ↦ ?_
  apply congrArg (Value.vec (r i))
  funext j
  exact congrArg Value.bit (decide_eq_decide.mpr Iff.rfl)

private theorem remaining (mask : SP E (fun i ↦ .mask (S i))) :
    SP E (fun i ↦ .mask (S i)ᶜ) := by
  refine mask.len.mask fun _ l j ↦ ?_
  exact ((mask.pull l).mem j).neg.iff fun _ ↦ Finset.mem_compl.symm

theorem trials :
    open Finset Module Function in
    open GroupConstrainedIP Subdivision PathTest in
    ∀ (t : ℕ) {Ω : Type} {E : Env Ω} {r n : Ω → ℕ}
      {A : ∀ i, Matrix (Fin (r i)) (Fin (n i)) (ZMod 2)},
      SP E (fun i ↦ SignTable.source (A i)) →
      SP E (fun i ↦ .vec (count (keys (A i)).card t) fun j ↦
        trial (A i) (omitted _ t j)) := by
  intro t Ω E r n A arg
  have mat := (basisCode arg.snd.fst arg.snd.snd).2.2
  refine (Stable.smallCount t mat.len).vec fun D l j ↦ ?_
  have mask := omittedCode t (E := D) (r := fun i ↦ (keys (A i.1)).card)
    (a := fun i ↦ i.2) (mat.len.pull l) j
  have main := rowsCode (mat.pull l) (remaining mask)
  have aux := rowsCode (mat.pull l) mask
  exact ((arg.fst.pull l).both ((arg.snd.fst.pull l).both main)).both aux

end GroupOptimization.DeltaModularIP.Shared.PathShift

/-! # Splitting a binary coordinate basis and reading the retained pivots -/

namespace GroupOptimization.DeltaModularIP.Shared.PathShift

open Finset Matrix Module BinaryCode

theorem split_ok :
    open Function in
    open GroupSFM GroupSFM.Machine GroupConstrainedIP Subdivision PathTest in
    open scoped Classical in
    ∀ {r n : ℕ} (A : Matrix (Fin r) (Fin n) (ZMod 2)) (S : Finset (Fin r)),
      space A = space (rows A S) ⊔ space (rows A Sᶜ) ∧
        Binary.codimSum (space A) (space (rows A S)) ≤ (Sᶜ).card := by
  intro r n A S
  have sub (T : Finset (Fin r)) : space (rows A T) ≤ space A := by
    apply Submodule.span_mono
    rintro _ ⟨i,rfl⟩
    exact ⟨T.orderEmbOfFin rfl i,rfl⟩
  have member (T : Finset (Fin r)) (i : Fin r) (hi : i ∈ T) :
      A.row i ∈ space (rows A T) := by
    obtain ⟨j,rfl⟩ := (T.range_orderEmbOfFin rfl).ge hi
    exact Submodule.subset_span ⟨j,rfl⟩
  have eq : space A = space (rows A S) ⊔ space (rows A Sᶜ) := by
    refine le_antisymm (Submodule.span_le.mpr ?_) (sup_le (sub _) (sub _))
    rintro _ ⟨i,rfl⟩
    by_cases hi : i ∈ S
    · exact Submodule.mem_sup_left (member S i hi)
    exact Submodule.mem_sup_right (member Sᶜ i (mem_compl.mpr hi))
  refine ⟨eq,?_⟩
  rw [Binary.codimSum_comm,Binary.codimSum_of_le (sub S),eq]
  have sum := Submodule.finrank_sup_add_finrank_inf_eq (space (rows A S)) (space (rows A Sᶜ))
  have bound : finrank (ZMod 2) (space (rows A Sᶜ)) ≤ (Sᶜ).card := by
    rw [rank_space]
    simpa using rank_le_card_height (rows A Sᶜ)
  omega

theorem correct :
    open Function in
    open GroupSFM GroupSFM.Machine GroupConstrainedIP Subdivision PathTest in
    open scoped Classical in
    ∀ {r n : ℕ} (A : Matrix (Fin r) (Fin n) (ZMod 2)) (S : Finset (Fin (keys A).card))
      (Y : Matrix (Fin S.card) (Fin n) (ZMod 2)), space Y ≤ space A →
      Y.submatrix id (order A ∘ (S.orderEmbOfFin rfl)) = 1 →
      ∃ D : Matrix (Fin S.card) (Fin (Sᶜ).card) (ZMod 2), Y = rows (basis A) S + D * rows (basis A) Sᶜ := by
  intro r n A S Y sub unit
  let f := order A ∘ (S.orderEmbOfFin rfl)
  obtain ⟨span,pivot,_⟩ := basisResult A
  have entry (i j) : basis A i (order A j) = if i = j then 1 else 0 := by
    change (basis A).submatrix id (order A) i j = _
    rw [pivot,Matrix.one_apply]
  have retained : (rows (basis A) S).submatrix id f = 1 := by
    ext i j
    simp [rows,f,entry,Matrix.one_apply]
  have omitted : (rows (basis A) Sᶜ).submatrix id f = 0 := by
    ext i j
    have ne : Sᶜ.orderEmbOfFin rfl i ≠ S.orderEmbOfFin rfl j := by
      intro eq
      exact mem_compl.mp (Sᶜ.orderEmbOfFin_mem rfl i) (eq.symm ▸ S.orderEmbOfFin_mem rfl j)
    simp [rows,f,entry,ne]
  rw [← span,(split_ok (basis A) S).1] at sub
  have perRow (i : Fin S.card) : ∃ d : Fin (Sᶜ).card → ZMod 2,
      Y.row i = (rows (basis A) S).row i + d ᵥ* rows (basis A) Sᶜ := by
    obtain ⟨x,hx,y,hy,eq⟩ := Submodule.mem_sup.mp (sub (Submodule.subset_span ⟨i,rfl⟩))
    obtain ⟨c,rfl⟩ := (mem_space_iff _ _).mp hx
    obtain ⟨d,rfl⟩ := (mem_space_iff _ _).mp hy
    have read : c ᵥ* (rows (basis A) S).submatrix id f +
        d ᵥ* (rows (basis A) Sᶜ).submatrix id f = (Y.submatrix id f).row i :=
      congrArg (fun w ↦ w ∘ f) eq
    rw [retained,omitted,vecMul_one,vecMul_zero,add_zero,unit] at read
    refine ⟨d,eq.symm.trans ?_⟩
    rw [read]
    change ((1 : Matrix (Fin S.card) (Fin S.card) (ZMod 2)) * rows (basis A) S).row i + _ = _
    rw [Matrix.one_mul]
  choose D hD using perRow
  exact ⟨Matrix.of D,Matrix.ext fun i j ↦ congrFun (hD i) j⟩

end GroupOptimization.DeltaModularIP.Shared.PathShift

/-! # Selecting pivot coordinates for a subspace of a binary row space -/

namespace GroupOptimization.DeltaModularIP.Shared.PathShift

open Matrix Module BinaryCode Function
open scoped Classical

private theorem keys_dim {r n : ℕ} (A : Matrix (Fin r) (Fin n) (ZMod 2)) :
    (keys A).card = finrank (ZMod 2) (space A) :=
  (basisResult A).2.2.2.trans (rank_eq_finrank_span_row A)

theorem pick_ok :
    open Finset in
    open GroupSFM GroupSFM.Machine GroupConstrainedIP Subdivision PathTest in
    ∀ {r n t : ℕ} (A : Matrix (Fin r) (Fin n) (ZMod 2))
      (W : Submodule (ZMod 2) (Fin n → ZMod 2)), W ≤ space A →
      finrank (ZMod 2) (space A) ≤ finrank (ZMod 2) W + t →
      ∃ S : Finset (Fin (keys A).card), (Sᶜ).card ≤ t ∧
        Bijective (fun x : W ↦ x.val ∘ order A ∘ (S.orderEmbOfFin rfl)) := by
  intro r n t A W sub bound
  let U := W.map (Envelope.takeKeys A)
  let b := finBasis (ZMod 2) U
  let B := Matrix.of (U.subtype ∘ b)
  have eq : space B = U := by
    change Submodule.span (ZMod 2) (Set.range (U.subtype ∘ b)) = U
    rw [Set.range_comp, ← Submodule.map_span, b.span_eq, Submodule.map_subtype_top]
  let read : W →ₗ[ZMod 2] space B :=
    ((Envelope.takeKeys A).domRestrict W).codRestrict (space B)
      (fun x ↦ eq.ge ⟨x.val, x.property, rfl⟩)
  have bij : Bijective read := by
    constructor
    · intro x y h
      have same := (SignTable.order_bijective A).1
        (a₁ := ⟨x.val, sub x.property⟩) (a₂ := ⟨y.val, sub y.property⟩)
        (congrArg Subtype.val h)
      exact Subtype.ext (congrArg (fun z : space A ↦ z.val) same)
    intro y
    obtain ⟨x, hx, hy⟩ := eq.le y.property
    exact ⟨⟨x, hx⟩, Subtype.ext hy⟩
  refine ⟨keys B, ?_, (SignTable.order_bijective B).comp bij⟩
  have dim := (LinearEquiv.ofBijective read bij).finrank_eq
  have total := Finset.card_add_card_compl (keys B)
  rw [Fintype.card_fin] at total
  have := keys_dim A
  have := keys_dim B
  omega

end GroupOptimization.DeltaModularIP.Shared.PathShift

/-! # Correcting retained rows to a path matrix on their pivot columns -/

namespace GroupOptimization.DeltaModularIP.Shared.PathShift

open BinaryCode PathTest Polyhedra

theorem chart :
    open Finset Matrix Module Function in
    open GroupSFM GroupSFM.Machine GroupConstrainedIP Subdivision in
    open scoped Classical in
    ∀ {r n t : ℕ} (A : Matrix (Fin r) (Fin n) (ZMod 2)),
      Envelope.contains (space A) t →
      ∃ S : Finset (Fin (keys A).card), (Sᶜ).card ≤ t ∧
        fits (rows (basis A) S) (rows (basis A) Sᶜ) := by
  rintro r n t A ⟨_,⟨m,a,c,rfl⟩,sub,bound⟩
  let G : Digraph m n := ⟨a,c⟩
  obtain ⟨S,size,bij⟩ := pick_ok A _ sub bound
  let s := order A ∘ S.orderEmbOfFin rfl
  have read : Function.Bijective (fun x : Binary.rowSpace G.incidence ↦ x.val ∘ s) := by
    rw [incidence_tension]
    exact bij
  obtain ⟨P,tree,pivot,span⟩ := pathBasis G s read
  let M := pathMatrix (P.select s) P
  let Y := M.map (Int.castRingHom (ZMod 2))
  have inside : space Y ≤ space A := by
    change Binary.rowSpace (pathMatrix (P.select s) P) ≤ space A
    rw [span,incidence_tension]
    exact sub
  have unit : Y.submatrix id s = 1 := by
    change ((pathMatrix (P.select s) P).submatrix id s).map (Int.castRingHom (ZMod 2)) = 1
    rw [pivot]
    simp
  obtain ⟨D,eq⟩ := correct A S Y inside unit
  exact ⟨S,size,D,P.select s,P,tree,eq⟩

end GroupOptimization.DeltaModularIP.Shared.PathShift
