import GroupOptimization.DeltaModularIP.Shared.OddPivot.OddReduce
import GroupOptimization.DeltaModularIP.Shared.RecoverGraph.Foundations

/-! # Recovery of regular binary spaces at fixed error -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.RecoverRegular

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP PathTest BinaryCode Binary
open scoped Classical

abbrev Space (n : ℕ) := Submodule (ZMod 2) (Fin n → ZMod 2)

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) (ZMod 2)

variable {n r p b k : ℕ} {A : Matrix (Fin r) (Fin n) (ZMod 2)}
    {U V W : Space n} {B C : Mat n} {S T : Finset (Fin n)}

def width (b : ℕ) := 2 + 2*b

def terminal (b h : ℕ) := max (RecoverGraph.limit b) (max 10 (4*h + 100*width b))

def budget : ℕ → ℕ
  | 0 => 0
  | b+1 => 4 * terminal (b+1) (budget b)

def close (U : Space n) (k : ℕ) (B : Mat n) := Regular (space B) ∧ codimSum U (space B) ≤ k

def output (U : Space n) (b k : ℕ) (y : Value) :=
  (¬ regularCost U ≤ b ∧ y = noResult) ∨
    ∃ B, close U k B ∧ y = withResult (matrix B)

def At (b k : ℕ) := ∃ (q : ICode) (d e : ℕ),
  ∀ {r n : ℕ} (A : Matrix (Fin r) (Fin n) (ZMod 2)),
    Runs q d e (r+n) (SignTable.source A) (output (space A) b k)

def Recovery : Prop := ∀ b, At b (budget b)

def TUAt (a k : ℕ) := ∃ (q : ICode) (d e : ℕ),
  ∀ {r n : ℕ} (A : Matrix (Fin r) (Fin n) (ZMod 2)), regularDistance (space A) ≤ a →
    Runs q d e (r+n) (SignTable.source A) fun y ↦
      ∃ (p : ℕ) (M : Matrix (Fin p) (Fin n) ℤ), SignTable.Realizes (rowSpace M) M ∧
        distance (space A) (rowSpace M) ≤ k ∧ y = .integerMatrix M

def Explicit : Prop := ∀ a, TUAt a (budget (2*a))

end GroupOptimization.DeltaModularIP.Shared.RecoverRegular

end

/-! # Explicit TU comparisons for saturated binary reductions -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.RecoverRegular

open GroupSFM GroupSFM.Machine GroupConstrainedIP BinaryCode Saturation

variable {r n : ℕ}

/-- The standard two machine units, column count and integral rows. -/
def capSource (H : Matrix (Fin r) (Fin n) ℤ) : Value :=
  .pair (.pair (.idx 1) (.rat 1)) (OddPivot.input H)

def comparison (U : Space n) (k : ℕ) (y : Value) :=
  ∃ (p : ℕ) (M : Matrix (Fin p) (Fin n) ℤ),
    SignTable.Realizes (Binary.rowSpace M) M ∧ Binary.distance U (Binary.rowSpace M) ≤ k ∧
    y = .integerMatrix M

end GroupOptimization.DeltaModularIP.Shared.RecoverRegular

end

/-! # Rectangles of a binary chart and the order of a separation -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.RecoverRegular

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP PathTest BinaryCode Binary
open scoped Classical

variable {n r p b k : ℕ} {A : Matrix (Fin r) (Fin n) (ZMod 2)}
    {U V W : Space n} {B C : Mat n} {S T : Finset (Fin n)}

def rect (B : Mat n) (S T : Finset (Fin n)) :=
  B.submatrix (Subtype.val : ↥S → Fin n) (Subtype.val : ↥T → Fin n)

def order (U : Space n) (S : Finset (Fin n)) := cutOrder U (↑S : Set (Fin n))

def boundary (A : Matrix (Fin r) (Fin n) (ZMod 2)) : Mat n :=
  table A + (table A)ᵀ

def Shown (U : Space n) (B : Mat n) :=
  ∀ S, (rect B S Sᶜ).rank = order U S

def subrect (B : Mat n) (S T : Finset (Fin n)) : Mat n :=
  Matrix.of fun i j ↦ if i ∈ S ∧ j ∈ T then B i j else 0

end GroupOptimization.DeltaModularIP.Shared.RecoverRegular

end

/-! # Bounded-rank predictions and closed sides of a separation -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.RecoverRegular

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP PathTest BinaryCode Binary
open scoped Classical

variable {n r p b k : ℕ} {A : Matrix (Fin r) (Fin n) (ZMod 2)}
    {U V W : Space n} {B C : Mat n} {S T : Finset (Fin n)}
variable {m h : ℕ}

def predict (B : Mat n) (a c : Fin m → Fin n) (F : Mat m) :=
  (B.submatrix id c * F) * B.submatrix a id

def faults (B C : Mat n) := univ.filter fun p : Fin n × Fin n ↦ B p.1 p.2 ≠ C p.1 p.2

def flood (B C : Mat n) (X : Finset (Fin n)) :=
  univ.filter fun j ↦ ∃ i ∈ X, Stable.CanReach (faults B C) i j

def lists {d : ℕ} (U : Space n) (m h : ℕ) (L : Fin d → Finset (Fin n)) :=
  (∀ i, order U (L i) ≤ m) ∧
  ∀ S : Finset (Fin n), (Sᶜ : Finset _).Nonempty → order U S ≤ m →
    ∀ X ⊆ S, X.Nonempty → X.card ≤ h → ∃ i, X ⊆ L i ∧ L i ⊆ S

end GroupOptimization.DeltaModularIP.Shared.RecoverRegular

end

/-! # Predicting a low-rank rectangle from samples on both sides -/

namespace GroupOptimization.DeltaModularIP.Shared.RecoverRegular

open Matrix Module Submodule Function
open scoped Classical

variable {I J : Type} [Fintype I] [Fintype J] {m : ℕ}

theorem spanningRows (M : Matrix I J (ZMod 2)) :
    ∃ B : Set I, B.ncard = M.rank ∧
      span (ZMod 2) (M.row '' B) = span (ZMod 2) (Set.range M.row) := by
  obtain ⟨B,_,_,spans,rows⟩ := exists_linearIndepOn_extension
    (linearIndepOn_empty (ZMod 2) M.row) (Set.empty_subset Set.univ)
  rw [Set.image_univ] at spans
  have same : span (ZMod 2) (M.row '' B) = span (ZMod 2) (Set.range M.row) :=
    le_antisymm (span_mono (Set.image_subset_range _ _)) (span_le.mpr spans)
  have hr : LinearIndependent (ZMod 2) (M.row ∘ (Subtype.val : B → I)) := rows
  refine ⟨B,?_,same⟩
  rw [← Nat.card_coe_set_eq,Nat.card_eq_fintype_card,← finrank_span_eq_card hr,
    Set.range_comp,Subtype.range_coe,same,← M.rank_eq_finrank_span_row]

/-- Repeat an arbitrary index to fill any unused sample positions. -/
theorem rowFactor (M : Matrix I J (ZMod 2)) (h : M.rank ≤ m) (base : I) :
    ∃ (a : Fin m → I) (D : Matrix I (Fin m) (ZMod 2)), D * M.submatrix a id = M := by
  obtain ⟨S,card,same⟩ := spanningRows M
  have bound : Fintype.card S ≤ Fintype.card (Fin m) := by
    rw [Fintype.card_fin,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq,card]
    exact h
  obtain ⟨e⟩ := Embedding.nonempty_of_card_le bound
  let a := Function.extend e (Subtype.val : S → I) (fun _ ↦ base)
  have sub : M.row '' S ⊆ Set.range (M.row ∘ a) := by
    rintro _ ⟨i,hi,rfl⟩
    exact ⟨e ⟨i,hi⟩,congrArg M.row (e.injective.extend_apply _ _ ⟨i,hi⟩)⟩
  have mem (i : I) : M.row i ∈ span (ZMod 2) (Set.range (M.row ∘ a)) := by
    apply span_mono sub
    rw [same]
    exact Submodule.subset_span ⟨i,rfl⟩
  simp only [Submodule.mem_span_range_iff_exists_fun] at mem
  choose d eq using mem
  refine ⟨a,Matrix.of d,?_⟩
  ext i j
  simpa [Matrix.mul_apply,Finset.sum_apply] using congrFun (eq i) j

private theorem generalized (M : Matrix I J (ZMod 2)) :
    ∃ N : Matrix J I (ZMod 2), M * N * M = M := by
  let f := M.mulVecLin
  obtain ⟨p,hp⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨q,hq⟩ := p.exists_extend
  let N := LinearMap.toMatrix' q
  have act (x : J → ZMod 2) : (M * N * M) *ᵥ x = M *ᵥ x := by
    dsimp only [N]
    rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,LinearMap.toMatrix'_mulVec]
    change f (q (f x)) = f x
    have eq : q (f x) = p (f.rangeRestrict x) := DFunLike.congr_fun hq (f.rangeRestrict x)
    rw [eq]
    exact congrArg Subtype.val (DFunLike.congr_fun hp (f.rangeRestrict x))
  refine ⟨N,?_⟩
  ext i j
  simpa [Matrix.mulVec_single] using congrFun (act (Pi.single j 1)) i

theorem predict_ok :
    open Finset in
    open GroupSFM GroupSFM.Machine GroupConstrainedIP PathTest BinaryCode Binary in
    ∀ {n m : ℕ} (B : Mat n) (S T : Finset (Fin n)), S.Nonempty → T.Nonempty →
      (rect B S T).rank ≤ m →
        ∃ (a c : Fin m → Fin n) (F : Mat m),
          (∀ i, a i ∈ S) ∧ (∀ i, c i ∈ T) ∧
          ∀ i ∈ S, ∀ j ∈ T, B i j = predict B a c F i j := by
  intro n m B S T hs ht rank
  let M := rect B S T
  obtain ⟨s,hs⟩ := hs
  obtain ⟨t,ht⟩ := ht
  obtain ⟨a,E,rows⟩ := rowFactor M rank ⟨s,hs⟩
  obtain ⟨c,D,cols⟩ := rowFactor Mᵀ ((rank_transpose M).trans_le rank) ⟨t,ht⟩
  have cols' : M.submatrix id c * Dᵀ = M := by
    have e := congrArg Matrix.transpose cols
    rw [transpose_mul,transpose_transpose] at e
    exact e
  obtain ⟨N,inv⟩ := generalized M
  let F := Dᵀ * N * E
  have representation : (M.submatrix id c * F) * M.submatrix a id = M := by
    unfold F
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,cols',Matrix.mul_assoc (M * N),rows,inv]
  refine ⟨Subtype.val ∘ a,Subtype.val ∘ c,F,fun i ↦ (a i).property,fun i ↦ (c i).property,?_⟩
  intro i hi j hj
  exact congrArg (fun A ↦ A ⟨i,hi⟩ ⟨j,hj⟩) representation.symm

end GroupOptimization.DeltaModularIP.Shared.RecoverRegular

/-! # Projections and sections kept on the original labels -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.RecoverRegular

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP PathTest BinaryCode Binary
open scoped Classical

variable {n r p b k : ℕ} {A : Matrix (Fin r) (Fin n) (ZMod 2)}
    {U V W : Space n} {B C : Mat n} {S T : Finset (Fin n)}

def upper (U : Space n) (S : Finset (Fin n)) : Space n := cutSum (↑S : Set (Fin n)) (project U (↑S)) ⊥

def lower (U : Space n) (S : Finset (Fin n)) : Space n := cutSum (↑S : Set (Fin n)) (sectionSpace U (↑S)) ⊥

def onSet (U : Space n) (S : Finset (Fin n)) := ∀ x ∈ U, ∀ i ∉ S, x i = 0

def same (U W : Space n) (S : Finset (Fin n)) :=
  upper U S = upper W S ∧ lower U S = lower W S

def clear (U : Space n) (S : Finset (Fin n)) :=
  Regular (upper U S) ∧ Regular (lower U S)

def cheap (U : Space n) (b : ℕ) (S : Finset (Fin n)) :=
  regularCost (upper U S) ≤ b ∨ regularCost (lower U S) ≤ b

end GroupOptimization.DeltaModularIP.Shared.RecoverRegular

end

/-! # Projection ranks of a reduced table -/

namespace GroupOptimization.DeltaModularIP.Shared.RecoverRegular

open Finset Matrix Module BinaryCode Binary
open scoped Classical

theorem projectionRank {n : ℕ} (B : Mat n) (red : Reduced B) (S : Finset (Fin n)) :
    finrank (ZMod 2) (project (space B) (↑S : Set (Fin n))) =
      (pivots B ∩ S).card + (rect B Sᶜ S).rank := by
  let P := pivots B ∩ S
  let v := fun (i : ↥P) ↦ (rect B P S).row i
  let w := (rect B Sᶜ S).row
  let U := Submodule.span (ZMod 2) (Set.range v)
  let V := Submodule.span (ZMod 2) (Set.range w)
  have span : project (space B) (↑S : Set (Fin n)) = U ⊔ V := by
    rw [project,space,Submodule.map_span,← Set.range_comp]
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      by_cases hs : i ∈ S
      · by_cases hp : i ∈ pivots B
        · exact (le_sup_left : U ≤ U ⊔ V)
            (Submodule.subset_span ⟨⟨i,mem_inter.mpr ⟨hp,hs⟩⟩,rfl⟩)
        have zero : B.row i = 0 := by
          change B i = 0
          simpa [pivots] using hp
        rw [Function.comp_apply,zero,map_zero]
        exact Submodule.zero_mem _
      exact (le_sup_right : V ≤ U ⊔ V)
        (Submodule.subset_span ⟨⟨i,mem_compl.mpr hs⟩,rfl⟩)
    refine sup_le (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨i,rfl⟩
      exact Submodule.subset_span ⟨i.val,rfl⟩
    rintro _ ⟨i,rfl⟩
    exact Submodule.subset_span ⟨i.val,rfl⟩
  let a : ↥P → ↥S := fun j ↦ ⟨j.val,(mem_inter.mp j.property).2⟩
  have entry (j i : ↥P) : v i (a j) = if i = j then 1 else 0 := by
    change B i.val j.val = _
    simp [red _ (mem_inter.mp j.property).1]
  have zero (j : ↥P) (i : ↥(Sᶜ)) : w i (a j) = 0 := by
    have ne : i.val ≠ j.val := fun h ↦
      mem_compl.mp i.property (h.symm ▸ (mem_inter.mp j.property).2)
    exact (red _ (mem_inter.mp j.property).1 i.val).trans (ite_eq_right ne)
  have ind : LinearIndependent (ZMod 2) v := by
    refine Fintype.linearIndependent_iff.mpr fun c h j ↦ ?_
    simpa [sum_apply,entry] using congrFun h (a j)
  have trivial : U ⊓ V = ⊥ := by
    apply eq_bot_iff.mpr
    rintro x ⟨hu,hv⟩
    change x ∈ Submodule.span (ZMod 2) (Set.range v) at hu
    change x ∈ Submodule.span (ZMod 2) (Set.range w) at hv
    rw [Submodule.mem_span_range_iff_exists_fun] at hu hv
    obtain ⟨c,rfl⟩ := hu
    obtain ⟨d,eq⟩ := hv
    have hc : c = 0 := by
      funext j
      simpa [sum_apply,entry,zero] using (congrFun eq (a j)).symm
    rw [hc]
    simp
  have dims := Submodule.finrank_sup_add_finrank_inf_eq U V
  rw [trivial,finrank_bot,add_zero] at dims
  rw [span,rank_eq_finrank_span_row]
  refine dims.trans ?_
  unfold U
  rw [finrank_span_eq_card ind,Fintype.card_coe]

theorem cutFormula :
    open Function in
    open GroupSFM GroupSFM.Machine GroupConstrainedIP PathTest in
    ∀ {n : ℕ} (B : Mat n), Reduced B → ∀ S,
      order (space B) S = (rect B S Sᶜ).rank + (rect B Sᶜ S).rank := by
  intro n B red S
  have eq := cutOrder_add_finrank (space B) (↑S : Set (Fin n))
  rw [dimension B red,projectionRank B red S,← Finset.coe_compl,
    projectionRank B red Sᶜ,compl_compl] at eq
  have count := card_sdiff_add_card_inter (pivots B) S
  rw [sdiff_eq_inter_compl] at count
  unfold order
  omega

end GroupOptimization.DeltaModularIP.Shared.RecoverRegular

/-! # The two crossing rectangles of a reduced binary table -/

namespace GroupOptimization.DeltaModularIP.Shared.RecoverRegular

open Matrix Module BinaryCode

private theorem rank_add {I J : Type} [Fintype I] [Fintype J]
    (A B : Matrix I J (ZMod 2)) (rows : ∀ i, A.row i = 0 ∨ B.row i = 0)
    (cols : ∀ j, A.col j = 0 ∨ B.col j = 0) :
    (A + B).rank = A.rank + B.rank := by
  let W := fun M : Matrix I J (ZMod 2) ↦ Submodule.span (ZMod 2) (Set.range M.row)
  have mem (M) (i) : M.row i ∈ W M := Submodule.subset_span ⟨i,rfl⟩
  have pair (i) : (A+B).row i = A.row i + B.row i := rfl
  have parts (i) : A.row i ∈ W (A+B) ∧ B.row i ∈ W (A+B) := by
    have h := mem (A+B) i
    rw [pair] at h
    rcases rows i with z|z
    · rw [z,zero_add] at h
      exact ⟨by rw [z]; exact Submodule.zero_mem _,h⟩
    rw [z,add_zero] at h
    exact ⟨h,by rw [z]; exact Submodule.zero_mem _⟩
  have sum : W (A+B) = W A ⊔ W B := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact Submodule.mem_sup.mpr ⟨_,mem A i,_,mem B i,(pair i).symm⟩
    apply sup_le
    · apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact (parts i).1
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact (parts i).2
  have vanish (M : Matrix I J (ZMod 2)) (j) (zero : M.col j = 0) :
      W M ≤ LinearMap.ker (LinearMap.proj j) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact congrFun zero i
  have meet : W A ⊓ W B = ⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    change x = 0
    funext j
    rcases cols j with z | z
    · exact LinearMap.mem_ker.mp (vanish A j z hx.1)
    exact LinearMap.mem_ker.mp (vanish B j z hx.2)
  have dim := Submodule.finrank_sup_add_finrank_inf_eq (W A) (W B)
  rw [← sum,meet,finrank_bot,add_zero] at dim
  rw [rank_eq_finrank_span_row,rank_eq_finrank_span_row,rank_eq_finrank_span_row]
  exact dim

theorem crossing :
    open Finset Function in
    open GroupSFM GroupSFM.Machine GroupConstrainedIP PathTest Binary in
    open scoped Classical in
    ∀ {n : ℕ} (B : Mat n), Reduced B → ∀ S,
      (rect (B+Bᵀ) S Sᶜ).rank = (rect B S Sᶜ).rank + (rect B Sᶜ S).rank := by
  intro n B red S
  let A := rect B S Sᶜ
  let C := (rect B Sᶜ S)ᵀ
  have sep (i : ↥S) (j : ↥(Sᶜ)) : i.val ≠ j.val :=
    fun eq ↦ (Finset.mem_compl.mp j.property) (eq ▸ i.property)
  have zero (i) (h : i ∉ pivots B) : B i = 0 := by simpa [pivots] using h
  have rows (i : ↥S) : A.row i = 0 ∨ C.row i = 0 := by
    by_cases hi : i.val ∈ pivots B
    · right
      funext j
      exact (red _ hi j.val).trans (ite_eq_right (sep i j).symm)
    exact Or.inl (funext fun j ↦ congrFun (zero _ hi) j.val)
  have cols (j : ↥(Sᶜ)) : A.col j = 0 ∨ C.col j = 0 := by
    by_cases hj : j.val ∈ pivots B
    · left
      funext i
      exact (red _ hj i.val).trans (ite_eq_right (sep i j))
    exact Or.inr (funext fun i ↦ congrFun (zero _ hj) i.val)
  rw [← rank_transpose (rect B Sᶜ S)]
  exact rank_add A C rows cols

end GroupOptimization.DeltaModularIP.Shared.RecoverRegular

/-! # The rank of a rectangle with all other positions zeroed -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.RecoverRegular

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP PathTest BinaryCode Binary
open scoped Classical

theorem discardRows {I J L : Type} [Fintype J] [Finite I] [Finite L]
    (A : Matrix I J (ZMod 2)) (f : L → I)
    (h : ∀ i, A i ≠ 0 → ∃ l, f l = i) :
    (A.submatrix f id).rank = A.rank := by
  refine (rank_submatrix_le _ _ _).antisymm ?_
  rw [rank_eq_finrank_span_row,rank_eq_finrank_span_row]
  apply Submodule.finrank_mono
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨i,rfl⟩
  by_cases hz : A i = 0
  · change A i ∈ _
    rw [hz]
    exact Submodule.zero_mem _
  obtain ⟨l,rfl⟩ := h i hz
  exact Submodule.subset_span ⟨l,rfl⟩

variable {n r p b k : ℕ} {A : Matrix (Fin r) (Fin n) (ZMod 2)}
    {U V W : Space n} {B C : Mat n} {S T : Finset (Fin n)}

theorem rectangle :
    ∀ {n : ℕ} (B : Mat n) (S T : Finset (Fin n)),
      (subrect B S T).rank = (rect B S T).rank := by
  intro n B S T
  let f := (Subtype.val : ↥S → Fin n)
  let g := (Subtype.val : ↥T → Fin n)
  let C := subrect B S T
  have r : (C.submatrix f id).rank = C.rank := by
    apply discardRows
    intro i hi
    by_cases hs : i ∈ S
    · exact ⟨⟨i,hs⟩,rfl⟩
    exact (hi (by ext; simp [C,subrect,hs])).elim
  have c : ((C.submatrix f id)ᵀ.submatrix g id).rank = (C.submatrix f id)ᵀ.rank := by
    apply discardRows
    intro j hj
    by_cases ht : j ∈ T
    · exact ⟨⟨j,ht⟩,rfl⟩
    exact (hj (by ext; simp [C,subrect,ht])).elim
  have eq : (C.submatrix f id)ᵀ.submatrix g id = (rect B S T)ᵀ := by
    ext i j
    simp [C,subrect,f,g,rect,i.property,j.property]
  rw [eq,rank_transpose,rank_transpose,r] at c
  exact c.symm

end GroupOptimization.DeltaModularIP.Shared.RecoverRegular

end

/-! # Marks controlling the widths of two smaller regions -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.RecoverRegular

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP PathTest BinaryCode Binary
open scoped Classical

variable {n r p b k : ℕ} {A : Matrix (Fin r) (Fin n) (ZMod 2)}
    {U V W : Space n} {B C : Mat n} {S T : Finset (Fin n)}

def spanned (B : Mat n) (Y H : Finset (Fin n)) :=
  H ⊆ Y ∧ (rect B H Yᶜ).rank = (rect B Y Yᶜ).rank

def narrow (U : Space n) (m : ℕ) (Y S : Finset (Fin n)) :=
  S ⊆ Y ∧ S.Nonempty ∧ order U S ≤ 7*m ∧ order U (Y \ S) ≤ 6*m

def mismatched (U W : Space n) (m : ℕ) :=
  ∃ P : Finset (Fin n), order U P ≤ m ∧ ¬ same U W P ∧ ¬ same U W Pᶜ

end GroupOptimization.DeltaModularIP.Shared.RecoverRegular

end

/-! # Row samples controlling the rank of an intersection cut -/

namespace GroupOptimization.DeltaModularIP.Shared.RecoverRegular

open Finset Matrix Module
open scoped Classical

variable {n : ℕ} {B : Mat n} {S T A C Y H : Finset (Fin n)}

theorem rect_mono (B : Mat n) (hs : S ⊆ A) (ht : T ⊆ C) :
    (rect B S T).rank ≤ (rect B A C).rank :=
  rank_submatrix_le (rect B A C) (fun i : ↥S ↦ ⟨i.val,hs i.property⟩)
    (fun j : ↥T ↦ ⟨j.val,ht j.property⟩)

theorem rect_rows_le (B : Mat n) (C : Finset (Fin n)) (inc : A ⊆ S ∪ T) :
    (rect B A C).rank ≤ (rect B S C).rank + (rect B T C).rank := by
  let U := Submodule.span (ZMod 2) (Set.range (rect B S C).row)
  let V := Submodule.span (ZMod 2) (Set.range (rect B T C).row)
  have sub : Submodule.span (ZMod 2) (Set.range (rect B A C).row) ≤ U ⊔ V := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    rcases mem_union.mp (inc i.property) with hs|ht
    · exact (le_sup_left : U ≤ U ⊔ V) (Submodule.subset_span ⟨⟨i.val,hs⟩,rfl⟩)
    exact (le_sup_right : V ≤ U ⊔ V) (Submodule.subset_span ⟨⟨i.val,ht⟩,rfl⟩)
  simp only [rank_eq_finrank_span_row]
  exact (Submodule.finrank_mono sub).trans
    ((Nat.le_add_right _ _).trans_eq (Submodule.finrank_sup_add_finrank_inf_eq U V))

theorem rect_transpose (B : Mat n) (S T : Finset (Fin n)) :
    (rect Bᵀ T S).rank = (rect B S T).rank :=
  rank_transpose (rect B S T)

theorem rect_cols_le (B : Mat n) (C : Finset (Fin n)) (inc : A ⊆ S ∪ T) :
    (rect B C A).rank ≤ (rect B C S).rank + (rect B C T).rank := by
  simpa only [rect_transpose] using rect_rows_le Bᵀ C inc

theorem mark :
    open Function in
    open GroupSFM GroupSFM.Machine GroupConstrainedIP PathTest BinaryCode Binary in
    ∀ {n k : ℕ} (B : Mat n) (Y : Finset (Fin n)), (rect B Y Yᶜ).rank ≤ k →
      k ≤ Y.card → ∃ H, spanned B Y H ∧ H.card = k := by
  intro n k B Y small enough
  obtain ⟨J,num,full⟩ := spanningRows (rect B Y Yᶜ)
  let A := J.toFinset.image Subtype.val
  have sub : A ⊆ Y := by
    intro i hi
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    exact j.property
  have size : A.card ≤ k := by
    unfold A
    rw [card_image_of_injective _ Subtype.val_injective,
      Set.toFinset_card,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq,num]
    exact small
  have count := card_sdiff_add_card_eq_card sub
  obtain ⟨D,inc,eq⟩ := exists_subset_card_eq (show k - A.card ≤ (Y \ A).card by omega)
  have dis : Disjoint A D := disjoint_left.mpr fun i hi hd ↦ (mem_sdiff.mp (inc hd)).2 hi
  have inside : A ∪ D ⊆ Y := union_subset sub (inc.trans sdiff_subset)
  refine ⟨A ∪ D,⟨inside,(rect_mono B inside (Subset.refl _)).antisymm ?_⟩,?_⟩
  · rw [rank_eq_finrank_span_row,rank_eq_finrank_span_row,← full]
    apply Submodule.finrank_mono
    apply Submodule.span_mono
    rintro _ ⟨j,hj,rfl⟩
    have ha : j.val ∈ A := mem_image_of_mem _ (Set.mem_toFinset.mpr hj)
    exact ⟨⟨j.val,mem_union_left _ ha⟩,rfl⟩
  rw [card_union_of_disjoint dis,eq]
  omega

theorem spanned.rank_eq (h : spanned B Y H) (sub : T ⊆ Yᶜ) :
    (rect B Y T).rank = (rect B H T).rank := by
  have equal : Submodule.span (ZMod 2) (Set.range (rect B H Yᶜ).row) =
      Submodule.span (ZMod 2) (Set.range (rect B Y Yᶜ).row) := by
    apply Submodule.eq_of_le_of_finrank_eq
    · apply Submodule.span_mono
      rintro _ ⟨i,rfl⟩
      exact ⟨⟨i.val,h.1 i.property⟩,rfl⟩
    simpa only [rank_eq_finrank_span_row] using h.2
  refine le_antisymm ?_ (rect_mono B h.1 (Subset.refl _))
  rw [rank_eq_finrank_span_row,rank_eq_finrank_span_row]
  apply Submodule.finrank_mono
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  have mem : (rect B Y Yᶜ).row i ∈ Submodule.span (ZMod 2) (Set.range (rect B H Yᶜ).row) := by
    rw [equal]
    exact Submodule.subset_span ⟨i,rfl⟩
  change (rect B Y T).row i ∈ Submodule.span (ZMod 2) (Set.range (rect B H T).row)
  rw [Submodule.mem_span_range_iff_exists_fun] at mem ⊢
  obtain ⟨f,hf⟩ := mem
  refine ⟨f,?_⟩
  funext j
  simpa only [Finset.sum_apply,Pi.smul_apply,rect,row_apply,submatrix_apply] using
    congrFun hf ⟨j.val,sub j.property⟩

theorem markBound :
    open Function in
    open GroupSFM GroupSFM.Machine GroupConstrainedIP PathTest BinaryCode Binary in
    ∀ {n : ℕ} (B : Mat n) (Y H P : Finset (Fin n)), Bᵀ = B → spanned B Y H →
      (rect B (Y ∩ P) (Y ∩ P)ᶜ).rank ≤ 2 * (rect B P Pᶜ).rank + (H ∩ P).card := by
  intro n B Y H P sym span
  have cols : (Y ∩ P)ᶜ ⊆ Pᶜ ∪ (P ∩ Yᶜ) := by
    intro i hi
    simp at hi ⊢
    tauto
  have rows : H ⊆ (H ∩ P) ∪ Pᶜ := by
    intro i hi
    simpa [hi] using em (i ∈ P)
  have flip : (rect B Pᶜ P).rank = (rect B P Pᶜ).rank := by
    simpa only [sym] using rect_transpose B P Pᶜ
  have small : (rect B (H ∩ P) (P ∩ Yᶜ)).rank ≤ (H ∩ P).card :=
    (rank_le_card_height _).trans (Fintype.card_coe _).le
  refine (rect_cols_le B (Y ∩ P) cols).trans ?_
  have left := rect_mono B (inter_subset_right (s₁ := Y) (s₂ := P)) (Subset.refl Pᶜ)
  have right := rect_mono B (inter_subset_left (s₁ := Y) (s₂ := P)) (Subset.refl (P ∩ Yᶜ))
  rw [span.rank_eq inter_subset_right] at right
  have extra := rect_rows_le B (P ∩ Yᶜ) rows
  have other := rect_mono B (Subset.refl Pᶜ) (show P ∩ Yᶜ ⊆ P from inter_subset_left)
  omega

theorem crossBound :
    open Function in
    open GroupSFM GroupSFM.Machine GroupConstrainedIP PathTest BinaryCode Binary in
    ∀ {n : ℕ} (B : Mat n) (Y P : Finset (Fin n)),
      (rect B (Y ∩ P) (Y ∩ P)ᶜ).rank ≤ (rect B Y Yᶜ).rank + (rect B P Pᶜ).rank := by
  intro n B Y P
  have sub : (Y ∩ P)ᶜ ⊆ Yᶜ ∪ Pᶜ := by
    intro i hi
    simp at hi ⊢
    tauto
  exact (rect_cols_le B (Y ∩ P) sub).trans
    (Nat.add_le_add (rect_mono B inter_subset_left (Subset.refl _))
      (rect_mono B inter_subset_right (Subset.refl _)))

end GroupOptimization.DeltaModularIP.Shared.RecoverRegular

/-! # Binary programs for the two comparisons on each shore -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.RecoverRegular

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP PathTest BinaryCode Binary
open scoped Classical

variable {n r p b k : ℕ} {A : Matrix (Fin r) (Fin n) (ZMod 2)}
    {U V W : Space n} {B C : Mat n} {S T : Finset (Fin n)}

def up (B : Mat n) (S : Finset (Fin n)) := subrect B univ S

def down (B : Mat n) (S : Finset (Fin n)) :=
  up (checks (up (checks B) S)) S

def combine (B C : Mat n) := table (Matrix.of (Fin.append B.row C.row))

end GroupOptimization.DeltaModularIP.Shared.RecoverRegular

end

/-! # Combining approximations on disjoint sets of labels -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.RecoverRegular

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP PathTest BinaryCode Binary
open scoped Classical

variable {n r p b k : ℕ} {A : Matrix (Fin r) (Fin n) (ZMod 2)}
    {U V W : Space n} {B C : Mat n} {S T : Finset (Fin n)}

def piece (U : Space n) (S : Finset (Fin n)) (k : ℕ) (V : Space n) :=
  Regular V ∧ onSet V S ∧ codimSum (lower U S) V ≤ k

end GroupOptimization.DeltaModularIP.Shared.RecoverRegular

end

/-! # Adding copies of boundary readings to a regular projection -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.RecoverRegular

open Binary
open scoped Classical

def marking {n p : ℕ} (S : Finset (Fin n))
    (f : Fin p → ((Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2)) :
    (Fin n → ZMod 2) →ₗ[ZMod 2] (↥S ⊕ Fin p → ZMod 2) where
  toFun x := Sum.elim (fun i : ↥S ↦ x i) (fun j ↦ f j x)
  map_add' x y := by
    funext i
    cases i <;> simp
  map_smul' a x := by
    funext i
    cases i <;> simp

end GroupOptimization.DeltaModularIP.Shared.RecoverRegular

end

/-! # Testing both comparisons on a shore and finding a smaller-budget region -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.RecoverRegular

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP PathTest BinaryCode Binary
open scoped Classical

variable {n r p b k : ℕ} {A : Matrix (Fin r) (Fin n) (ZMod 2)}
    {U V W : Space n} {B C : Mat n} {S T : Finset (Fin n)}
variable {h : ℕ} {Y : Finset (Fin n)}

def tries (U : Space n) (b h : ℕ) (S : Finset (Fin n)) (y : Value) :=
  (¬ cheap U b S ∧ y = noResult) ∨
    ∃ B : Mat n, piece U S (h + RecoverRegular.order U S) (space B) ∧ y = withResult (matrix B)

def ready (U : Space n) (b : ℕ) (Y : Finset (Fin n)) :=
  RecoverRegular.order U Y ≤ 6 * width (b+1) ∧ clear U Yᶜ

def stuck (U : Space n) (b : ℕ) :=
  ∀ W, Regular W → codimSum U W ≤ b+1 → ¬ mismatched U W (width (b+1))

def chosen (U : Space n) (b h : ℕ) (Y : Finset (Fin n)) (y : Value) :=
  (stuck U b ∧ y = noResult) ∨
    ∃ S, ∃ B : Mat n, narrow U (width (b+1)) Y S ∧
      piece U S (h + RecoverRegular.order U S) (space B) ∧
      y = withResult (.pair (.mask S) (matrix B))

def answer (U : Space n) (b h : ℕ) (y : Value) :=
  (stuck U b ∧ y = noResult) ∨
    ∃ B, close U (terminal (b+1) h) B ∧ y = withResult (matrix B)

def move (U : Space n) (b h : ℕ) (Y : Finset (Fin n)) (y : Value) :=
  (∃ z, answer U b h z ∧ y = .pair (.bit true) z) ∨
    ∃ R : Finset (Fin n), ready U b R ∧ R.card < Y.card ∧ y = .pair (.bit false) (.mask R)

def query (B : Mat n) (S : Finset (Fin n)) :=
  Value.pair (SignTable.source B) (.mask S)

def property (P : ∀ {n}, Space n → Finset (Fin n) → Value → Prop)
    (pre : ∀ {n}, Space n → Finset (Fin n) → Prop) :=
  ∃ (q : ICode) (d e : ℕ), ∀ {n : ℕ} (A : Mat n) (S : Finset (Fin n)), pre (space A) S →
    Runs q d e n (query A S) (P (space A) S)

def Smaller (b h : ℕ) := property (fun U ↦ tries U b h) (fun _ _ ↦ True)

def Selector (b h : ℕ) := property (fun U ↦ chosen U b h)
  (fun U Y ↦ ready U b Y ∧ 6*width (b+1) < Y.card)

def Advance (b h : ℕ) := property (fun U ↦ move U b h) (fun U ↦ ready U b)

def Search (b h : ℕ) := ∃ (q : ICode) (d e : ℕ), ∀ {n : ℕ} (A : Mat n),
  Runs q d e n (SignTable.source A) (answer (space A) b h)

end GroupOptimization.DeltaModularIP.Shared.RecoverRegular

end

/-! # Graphic and cographic terminal comparisons -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.RecoverRegular

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP PathTest BinaryCode Binary
open scoped Classical

variable {n r p b k : ℕ} {A : Matrix (Fin r) (Fin n) (ZMod 2)}
    {U V W : Space n} {B C : Mat n} {S T : Finset (Fin n)}

def incidence (a c : Fin n → Fin p) : Matrix (Fin p) (Fin n) (ZMod 2) :=
  Matrix.of fun v j ↦ (if c j = v then 1 else 0) - (if a j = v then 1 else 0)

def either (U : Space n) (b : ℕ) :=
  n ≤ 10 ∨ RecoverGraph.near U b ∨ RecoverGraph.near (dual U) b

def shortcut (U : Space n) (b : ℕ) (y : Value) :=
  (¬ either U b ∧ y = noResult) ∨
    ∃ B, close U (max (RecoverGraph.limit b) 10) B ∧ y = withResult (matrix B)

end GroupOptimization.DeltaModularIP.Shared.RecoverRegular

end

/-! # Presenting the boundary of a cut by zero, one, or three ports -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.RecoverRegular

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP PathTest BinaryCode Binary
open scoped Classical

variable {n r p b k : ℕ} {A : Matrix (Fin r) (Fin n) (ZMod 2)}
    {U V W : Space n} {B C : Mat n} {S T : Finset (Fin n)}

abbrev Box (n p : ℕ) := Matrix (Fin n) (Fin p) (ZMod 2)

def parity (y : Fin p → ZMod 2) :=
  ∀ h : p = 3, y (Fin.cast h.symm 2) = y (Fin.cast h.symm 0) + y (Fin.cast h.symm 1)

structure Ports (U : Space n) (S : Finset (Fin n)) (F : Box n p) : Prop where
  count : p = 2 ^ order U S - 1
  kernel : ∀ x ∈ upper U S, x ᵥ* F = 0 ↔ x ∈ lower U S
  image : ∀ y, (∃ x ∈ upper U S, x ᵥ* F = y) ↔ parity y

end GroupOptimization.DeltaModularIP.Shared.RecoverRegular

end

/-! # Composition of binary linear relations on variable ground sets -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.RecoverRegular

open Matrix GroupSFM GroupSFM.Machine BinaryCode

variable {n p k : ℕ}

def link (M : Mat (n+p)) (x : Fin n → ZMod 2) (y : Fin p → ZMod 2) :=
  Fin.append x y ∈ space M

namespace RelationMatrix

abbrev Rect (r s : ℕ) := Matrix (Fin r) (Fin s) (ZMod 2)

def beside (A : Rect n p) (B : Rect n k) : Rect n (p+k) :=
  Matrix.of fun i ↦ Fin.append (A i) (B i)

def stack (A : Rect n k) (B : Rect p k) : Rect (n+p) k :=
  Matrix.of (Fin.append A.row B.row)

def left (p : ℕ) (A : Rect n (k+p)) : Rect n k :=
  A.submatrix id (Fin.castAdd p)

def right (k : ℕ) (A : Rect n (k+p)) : Rect n p :=
  A.submatrix id (Fin.natAdd k)

end RelationMatrix

open RelationMatrix

def identityLink (n : ℕ) : Mat (n+n) := table (beside (1 : Mat n) (1 : Mat n))

/-- The middle columns test equality of the two readings. The outer columns
record the input and output of a pair of compatible row combinations. -/
def chain (M : Mat (n+p)) (N : Mat (p+k)) : Mat (n+k) :=
  let middle := stack (right n M) (left k N)
  let outer := stack (beside (left p M) (0 : Rect (n+p) k))
    (beside (0 : Rect (p+k) n) (right p N))
  table (checks middleᵀ * outer)

def back (M : Mat (n+p)) (B : Mat p) : Mat n := chain (n := n) (p := p) (k := 0) M B

end GroupOptimization.DeltaModularIP.Shared.RecoverRegular

end

/-! # Eliminating the intermediate word in a binary linear relation -/

namespace GroupOptimization.DeltaModularIP.Shared.RecoverRegular

open Matrix BinaryCode RelationMatrix

variable {n p k r s : ℕ}

private theorem pair_eq {x x' : Fin n → ZMod 2} {y y' : Fin p → ZMod 2} :
    Fin.append x y = Fin.append x' y' ↔ x = x' ∧ y = y' := by
  constructor
  · intro h
    exact ⟨funext fun i ↦ by simpa using congrFun h (i.castAdd p),
      funext fun i ↦ by simpa using congrFun h (i.natAdd n)⟩
  rintro ⟨rfl,rfl⟩
  rfl

private theorem splitWord (u : Fin (n+p) → ZMod 2) :
    ∃ (x : Fin n → ZMod 2) (y : Fin p → ZMod 2), u = Fin.append x y := by
  refine ⟨u ∘ Fin.castAdd p,u ∘ Fin.natAdd n,?_⟩
  funext i
  cases i using Fin.addCases <;> simp

private theorem beside_eq (A : Rect r (n+p)) :
    beside (left p A) (right n A) = A := by
  ext i j
  cases j using Fin.addCases <;> simp [beside,left,right]

private theorem mul_beside (u : Fin r → ZMod 2) (A : Rect r n) (B : Rect r p) :
    u ᵥ* beside A B = Fin.append (u ᵥ* A) (u ᵥ* B) := by
  funext j
  cases j using Fin.addCases <;> simp [beside,vecMul,dotProduct]

private theorem mul_stack (u : Fin r → ZMod 2) (v : Fin s → ZMod 2)
    (A : Rect r n) (B : Rect s n) :
    Fin.append u v ᵥ* stack A B = u ᵥ* A + v ᵥ* B := by
  funext j
  simp only [vecMul,dotProduct,Fin.sum_univ_add,stack,of_apply,Fin.append_left,
    Fin.append_right,Pi.add_apply]
  rfl

private theorem outer_eq (u : Fin r → ZMod 2) (v : Fin s → ZMod 2)
    (A : Rect r n) (B : Rect s k) :
    Fin.append u v ᵥ* stack (beside A (0 : Rect r k)) (beside (0 : Rect s n) B) =
      Fin.append (u ᵥ* A) (v ᵥ* B) := by
  rw [mul_stack,mul_beside,mul_beside,vecMul_zero,vecMul_zero]
  funext j
  cases j using Fin.addCases <;> simp

private theorem process (D : Rect r p) (Y : Rect r k) (z : Fin k → ZMod 2) :
    z ∈ space (table (checks Dᵀ * Y)) ↔ ∃ u, u ᵥ* D = 0 ∧ u ᵥ* Y = z := by
  have compatible (u : Fin r → ZMod 2) :
      u ∈ space (checks Dᵀ) ↔ u ᵥ* D = 0 := by
    rw [BinaryCode.dual,mem_dual_space,mulVec_transpose]
  rw [(sweep _).2,mem_space_iff]
  constructor
  · rintro ⟨w,rfl⟩
    refine ⟨w ᵥ* checks Dᵀ,(compatible _).mp ((mem_space_iff _ _).mpr ⟨w,rfl⟩),?_⟩
    rw [vecMul_vecMul]
  rintro ⟨u,hu,rfl⟩
  obtain ⟨w,rfl⟩ := (mem_space_iff _ _).mp ((compatible _).mpr hu)
  exact ⟨w,(vecMul_vecMul ..).symm⟩

private theorem link_iff (A : Mat (n+p)) (x : Fin n → ZMod 2) (y : Fin p → ZMod 2) :
    link A x y ↔ ∃ u, u ᵥ* left p A = x ∧ u ᵥ* right n A = y := by
  rw [link,mem_space_iff]
  refine exists_congr fun u ↦ ?_
  rw [← pair_eq,← mul_beside,beside_eq]

theorem link_identity :
    open GroupSFM GroupSFM.Machine in
    ∀ {n : ℕ} (x y : Fin n → ZMod 2), link (identityLink n) x y ↔ x = y := by
  intro n x y
  rw [link,identityLink,(sweep _).2,mem_space_iff]
  simp only [mul_beside,vecMul_one,pair_eq]
  exact ⟨fun ⟨_,a,b⟩ ↦ a.symm.trans b,fun eq ↦ ⟨x,rfl,eq⟩⟩

private theorem binary_sum (x y : Fin p → ZMod 2) : x + y = 0 ↔ x = y := by
  have neg : -y = y := funext fun i ↦ (by decide : ∀ a : ZMod 2, -a = a) (y i)
  rw [add_eq_zero_iff_eq_neg,neg]

theorem link_chain :
    open GroupSFM GroupSFM.Machine in
    ∀ {n p k : ℕ} (M : Mat (n+p)) (N : Mat (p+k)) (x : Fin n → ZMod 2) (z : Fin k → ZMod 2),
      link (chain (n := n) (p := p) (k := k) M N) x z ↔ ∃ y, link M x y ∧ link N y z := by
  intro n p k M N x z
  unfold link chain
  rw [process]
  constructor
  · rintro ⟨u,mid,out⟩
    obtain ⟨a,b,rfl⟩ := splitWord (n := n+p) (p := p+k) u
    rw [mul_stack,binary_sum] at mid
    rw [outer_eq,pair_eq] at out
    exact ⟨_,(link_iff M x _).mpr ⟨a,out.1,rfl⟩,(link_iff N _ z).mpr ⟨b,mid.symm,out.2⟩⟩
  rintro ⟨y,xy,yz⟩
  obtain ⟨a,ax,ay⟩ := (link_iff M x y).mp xy
  obtain ⟨b,by',bz⟩ := (link_iff N y z).mp yz
  refine ⟨Fin.append a b,?_,?_⟩
  · rw [mul_stack,binary_sum,ay,by']
  rw [outer_eq,ax,bz]

theorem mem_back :
    open GroupSFM GroupSFM.Machine in
    ∀ {n p : ℕ} (M : Mat (n+p)) (B : Mat p) (x : Fin n → ZMod 2),
      x ∈ space (back (n := n) M B) ↔ ∃ y ∈ space B, link M x y := by
  intro n p M B x
  have empty {m : ℕ} (v : Fin m → ZMod 2) : Fin.append v (0 : Fin 0 → ZMod 2) = v := by
    funext i
    exact Fin.append_left v (0 : Fin 0 → ZMod 2) i
  have h := link_chain (n := n) (p := p) (k := 0) M B x 0
  simp only [link,empty] at h
  exact h.trans (exists_congr fun _ ↦ and_comm)

end GroupOptimization.DeltaModularIP.Shared.RecoverRegular

/-! # Binary programs for identity, composition and inverse image -/

namespace GroupOptimization.DeltaModularIP.Shared.RecoverRegular

open Matrix GroupSFM GroupSFM.Machine BinaryCode RelationMatrix
open scoped Classical

variable {Ω : Type} {E : Env Ω} {r s n p : Ω → ℕ}

private theorem stackCode {A : ∀ i, Rect (r i) (n i)} {B : ∀ i, Rect (s i) (n i)}
    (a : SP E (fun i ↦ matrix (A i))) (b : SP E (fun i ↦ matrix (B i))) :
    SP E (fun i ↦ matrix (stack (A i) (B i))) :=
  Run.concat (U := fun i ↦ Fin (n i) → ZMod 2) (encode := fun _ ↦ BinaryCode.vector)
    (x := fun i ↦ (A i).row) (y := fun i ↦ (B i).row) a b

private theorem besideCode {A : ∀ i, Rect (r i) (n i)} {B : ∀ i, Rect (r i) (p i)}
    (a : SP E (fun i ↦ matrix (A i))) (b : SP E (fun i ↦ matrix (B i))) :
    SP E (fun i ↦ matrix (beside (A i) (B i))) := by
  refine a.len.vec fun _ l j ↦ ?_
  exact Run.concat (U := fun _ ↦ ZMod 2) (encode := fun _ z ↦ .bit (decide (z ≠ 0)))
    (x := fun i : Steps r ↦ A i.1 i.2) (y := fun i ↦ B i.1 i.2)
    ((a.pull l).get (i := fun i ↦ i.2) j) ((b.pull l).get (i := fun i ↦ i.2) j)

private theorem zeroCode (dr : SP E (fun i ↦ .idx (r i))) (dn : SP E (fun i ↦ .idx (n i))) :
    SP E (fun i ↦ matrix (0 : Rect (r i) (n i))) :=
  dr.vec fun _ l _ ↦ (dn.pull l).vec fun F _ _ ↦ (Run.no F).congr fun _ ↦ by simp

private theorem sidesCode {A : ∀ i, Rect (r i) (n i + p i)}
    (dn : SP E (fun i ↦ .idx (n i))) (dp : SP E (fun i ↦ .idx (p i)))
    (a : SP E (fun i ↦ matrix (A i))) :
    SP E (fun i ↦ matrix (left (p i) (A i))) ∧ SP E (fun i ↦ matrix (right (n i) (A i))) := by
  constructor
  · refine a.len.vec fun _ l j ↦ ?_
    have row := (a.pull l).get (i := fun i ↦ i.2) j
    refine (dn.pull l).vec fun _ q k ↦ ?_
    exact (row.pull q).get (i := fun i ↦ i.2.castAdd (p i.1.1)) k
  refine a.len.vec fun _ l j ↦ ?_
  have row := (a.pull l).get (i := fun i ↦ i.2) j
  refine (dp.pull l).vec fun _ q k ↦ ?_
  exact (row.pull q).get (i := fun i ↦ i.2.natAdd (n i.1.1)) ((dn.pull (q.trans l)).add k)

theorem identityLinkCode :
    ∀ {Ω : Type} {E : Env Ω} {n : Ω → ℕ}, SP E (fun i ↦ .idx (n i)) →
      SP E (fun i ↦ matrix (identityLink (n i))) := by
  intro Ω E n dn
  have eye := identityCode dn
  exact tableCode (dn.add dn) (besideCode eye eye)

theorem chainCode :
    ∀ {Ω : Type} {E : Env Ω} {n p k : Ω → ℕ} {M : ∀ i, Mat (n i+p i)}
      {N : ∀ i, Mat (p i+k i)},
      SP E (fun i ↦ .idx (n i)) → SP E (fun i ↦ .idx (p i)) → SP E (fun i ↦ .idx (k i)) →
      SP E (fun i ↦ matrix (M i)) → SP E (fun i ↦ matrix (N i)) →
      SP E (fun i ↦ matrix (chain (n := n i) (p := p i) (k := k i) (M i) (N i))) := by
  intro Ω E n p k M N dn dp dk m a
  obtain ⟨first,mid⟩ := sidesCode dn dp m
  obtain ⟨mid',last⟩ := sidesCode dp dk a
  have test := stackCode mid mid'
  have rows := dualCode test.len (transposeCode test dp)
  have outer := stackCode (besideCode first (zeroCode m.len dk))
    (besideCode (zeroCode a.len dn) last)
  exact tableCode (dn.add dk) (product rows outer (dn.add dk))

theorem backCode :
    ∀ {Ω : Type} {E : Env Ω} {n p : Ω → ℕ} {M : ∀ i, Mat (n i+p i)}
      {B : ∀ i, Mat (p i)},
      SP E (fun i ↦ .idx (n i)) → SP E (fun i ↦ .idx (p i)) →
      SP E (fun i ↦ matrix (M i)) → SP E (fun i ↦ matrix (B i)) →
      SP E (fun i ↦ matrix (back (n := n i) (M i) (B i))) := by
  intro Ω E n p M B dn dp m b
  exact chainCode (k := fun _ ↦ 0) (M := M) (N := B) dn dp (Run.const E 0) m b

end GroupOptimization.DeltaModularIP.Shared.RecoverRegular

/-! # Binary incidence matrices and the cost of dualizing a comparison -/

namespace GroupOptimization.DeltaModularIP.Shared.RecoverRegular

open GroupSFM GroupSFM.Machine PathTest BinaryCode Binary Polyhedra
open scoped Classical

theorem incidence_ok :
    open Finset Matrix Module Function in
    open GroupConstrainedIP in
    ∀ {n p : ℕ} (a c : Fin n → Fin p),
      space (incidence a c) = Subdivision.tension (ZMod 2) a c ∧ Regular (space (incidence a c)) := by
  intro n p a c
  let G : Digraph p n := ⟨a,c⟩
  have eq : G.incidence.map (Int.castRingHom (ZMod 2)) = incidence a c := by
    ext i j
    simp [G,Digraph.incidence,incidence]
  have span : Binary.rowSpace G.incidence = space (incidence a c) := by
    rw [Binary.rowSpace,eq]
    rfl
  exact ⟨span.symm.trans (incidence_tension G),p,G.incidence,incidence_tu G,span⟩

theorem incidenceCode :
    open Finset Matrix Module Function in
    open GroupConstrainedIP in
    ∀ {Ω : Type} {E : Env Ω} {n p : Ω → ℕ} {a c : ∀ i, Fin (n i) → Fin (p i)},
      SP E (fun i ↦ graph (a i) (c i)) → SP E (fun i ↦ matrix (incidence (a i) (c i))) := by
  intro Ω E n p a c src
  refine src.fst.vec fun _ l v ↦ (src.snd.fst.len.pull l).vec fun _ q j ↦ ?_
  have tail := ((src.snd.fst.pull (q.trans l)).get (i := fun i ↦ i.2) j).eqFin (v.pull q)
  have head := ((src.snd.snd.pull (q.trans l)).get (i := fun i ↦ i.2) j).eqFin (v.pull q)
  refine ((head.conj tail.neg).disj (tail.conj head.neg)).iff fun i ↦ ?_
  change (c i.1.1 i.2 = i.1.2 ∧ ¬ a i.1.1 i.2 = i.1.2 ∨
    a i.1.1 i.2 = i.1.2 ∧ ¬ c i.1.1 i.2 = i.1.2) ↔
    incidence (a i.1.1) (c i.1.1) i.1.2 i.2 ≠ 0
  by_cases x : c i.1.1 i.2 = i.1.2 <;> by_cases y : a i.1.1 i.2 = i.1.2 <;>
    simp [incidence,x,y]

theorem dualCost :
    open Finset Matrix Module Function in
    open GroupConstrainedIP in
    ∀ {ι : Type} [Fintype ι] (U W : Submodule (ZMod 2) (ι → ZMod 2)),
      codimSum (dual U) (dual W) = codimSum U W := by
  intro ι _ U W
  have := finrank_add_finrank_dual U
  have := finrank_add_finrank_dual W
  have := finrank_dual_inf_dual U W
  have := codimSum_add_twice_finrank_inf U W
  have := codimSum_add_twice_finrank_inf (dual U) (dual W)
  omega

end GroupOptimization.DeltaModularIP.Shared.RecoverRegular

/-! # Least-order separations after an unsuccessful search -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.RecoverRegular

open GroupSFM GroupSFM.Machine GroupConstrainedIP BinaryCode Binary
open scoped Classical

variable {n : ℕ}

def small (U : Space n) (S : Finset (Fin n)) :=
  order U S ≤ 2 ∧ 2^(order U S) ≤ S.card ∧ 2^(order U S) ≤ Sᶜ.card

def least (U : Space n) (S : Finset (Fin n)) :=
  small U S ∧ ∀ T, small U T → order U S ≤ order U T

end GroupOptimization.DeltaModularIP.Shared.RecoverRegular

end

/-! # Computing a fixed-rank prediction and its closed shore -/

namespace GroupOptimization.DeltaModularIP.Shared.RecoverRegular

open Finset GroupSFM GroupSFM.Machine BinaryCode Stable
open scoped Classical

private theorem fixedMatrix {m : ℕ} {Ω : Type} (E : Env Ω) (F : Mat m) :
    SP E (fun _ ↦ matrix F) := by
  refine Run.fixedVector fun j ↦ Run.fixedVector fun k ↦ ?_
  cases decide (F j k ≠ 0)
  · exact Run.no E
  · exact Run.yes E

theorem predictCode :
    open Matrix Module Function in
    open GroupConstrainedIP PathTest Binary in
    ∀ {m : ℕ} {Ω : Type} {E : Env Ω} {n : Ω → ℕ} {B : ∀ i, Mat (n i)}
      {a c : ∀ i, Fin m → Fin (n i)} {F : Ω → Mat m},
      SP E (fun i ↦ matrix (B i)) → (∀ j, SP E (fun i ↦ .idx (a i j).val)) →
      (∀ j, SP E (fun i ↦ .idx (c i j).val)) →
      SP E (fun i ↦ .idx ((Fintype.equivFin (Mat m)) (F i)).val) →
      SP E (fun i ↦ matrix (predict (B i) (a i) (c i) (F i))) := by
  intro m Ω E n B a c F mat left right index
  have inner : SP E (fun i ↦ matrix (F i)) := by
    refine Run.finiteBranch (key := F) (body := fun M _ ↦ matrix M) ?_ (fixedMatrix E)
    intro M
    refine (index.eq (Run.const E ((Fintype.equivFin (Mat m)) M).val)).iff fun i ↦ ?_
    exact ⟨fun h ↦ (Fintype.equivFin (Mat m)).injective (Fin.ext h),
      fun h ↦ by rw [h]⟩
  have rows : SP E (fun i ↦ matrix ((B i).submatrix (a i) id)) :=
    Run.fixedVector fun j ↦ mat.get (i := fun i ↦ a i j) (left j)
  have cols : SP E (fun i ↦ matrix ((B i).submatrix id (c i))) := by
    refine mat.len.vec fun _ l j ↦ ?_
    have row := (mat.pull l).get (i := fun i ↦ i.2) j
    exact Run.fixedVector fun t ↦ row.get (i := fun i ↦ c i.1 t) ((right t).pull l)
  exact product (product cols inner (Run.const E m)) rows mat.len

theorem floodCode :
    open Matrix Module Function in
    open GroupConstrainedIP PathTest Binary in
    ∀ {Ω : Type} {E : Env Ω} {n : Ω → ℕ} {B : ∀ i, Mat (n i)} {C : ∀ i, Mat (n i)} {X : ∀ i, Finset (Fin (n i))},
      SP E (fun i ↦ matrix (B i)) → SP E (fun i ↦ matrix (C i)) → SP E (fun i ↦ .mask (X i)) →
      SP E (fun i ↦ .mask (flood (B i) (C i) (X i))) := by
  intro Ω E n B C X mat pred mask
  have edges : SP E (fun i ↦ (Numbering.fin (n i)).edges (faults (B i) (C i))) := by
    unfold Numbering.edges Numbering.table Numbering.fin
    refine mat.len.vec fun _ l j ↦ ?_
    have d := difference ((mat.pull l).get (i := fun i ↦ i.2) j)
      ((pred.pull l).get (i := fun i ↦ i.2) j)
    refine (mat.len.pull l).vec fun _ q k ↦ ?_
    refine ((d.pull q).get (i := fun i ↦ i.2) k).congr fun _ ↦ ?_
    exact congrArg Value.bit (decide_eq_decide.mpr (by simp [faults,sub_eq_zero]))
  refine mat.len.mask fun _ l j ↦ ?_
  refine ((mat.len.pull l).any (R := fun (i : Steps n) u ↦
    u ∈ X i.1 ∧ CanReach (faults (B i.1) (C i.1)) u i.2) ?_).iff fun _ ↦ by simp [flood]
  intro F q u
  have reach := Numbering.canReachCode (E := F)
    (L := fun i ↦ Numbering.fin (n i.1.1))
    (D := fun i ↦ faults (B i.1.1) (C i.1.1))
    (s := fun i ↦ i.2) (t := fun i ↦ i.1.2)
    (edges.pull (q.trans l)) u (j.pull q)
  exact ((mask.pull (q.trans l)).mem u).conj reach

end GroupOptimization.DeltaModularIP.Shared.RecoverRegular

/-! # An implication closure stays inside every side fitting the prediction -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.RecoverRegular

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP PathTest BinaryCode Binary
open scoped Classical

variable {n r p b k : ℕ} {A : Matrix (Fin r) (Fin n) (ZMod 2)}
    {U V W : Space n} {B C : Mat n} {S T : Finset (Fin n)}

theorem reach_flood {X : Finset (Fin n)} {i : Fin n} :
    i ∈ flood B C X ↔ ∃ j ∈ X, Stable.CanReach (faults B C) j i := by
  simp only [flood,mem_filter,mem_univ,true_and]

theorem flood_ok :
    ∀ {n : ℕ} (B C : Mat n) (X : Finset (Fin n)),
      X ⊆ flood B C X ∧
      (rect B (flood B C X) (flood B C X)ᶜ).rank ≤ C.rank ∧
      ∀ S : Finset (Fin n), X ⊆ S →
        (∀ i ∈ S, ∀ j ∈ Sᶜ, B i j = C i j) → flood B C X ⊆ S := by
  intro n B C X
  refine ⟨fun i hi ↦ reach_flood.mpr ⟨i,hi,.refl⟩,?_,?_⟩
  · let S := flood B C X
    have eq : rect B S Sᶜ = rect C S Sᶜ := by
      ext i j
      change B i.val j.val = C i.val j.val
      by_contra ne
      obtain ⟨u,hu,h⟩ := reach_flood.mp i.property
      have step : (i.val,j.val) ∈ faults B C := mem_filter.mpr ⟨mem_univ _,ne⟩
      exact (mem_compl.mp j.property) (reach_flood.mpr ⟨u,hu,h.tail step⟩)
    change (rect B S Sᶜ).rank ≤ _
    rw [eq]
    exact rank_submatrix_le _ _ _
  intro S sub eq i hi
  obtain ⟨j,hj,h⟩ := reach_flood.mp hi
  clear hi
  induction h with
  | refl => exact sub hj
  | tail _ edge ih =>
    by_contra out
    exact (mem_filter.mp edge).2 (eq _ ih _ (mem_compl.mpr out))

end GroupOptimization.DeltaModularIP.Shared.RecoverRegular

end

/-! # Iterating a relational binary algorithm on encoded states -/

namespace GroupOptimization.DeltaModularIP.Shared.RecoverRegular

open GroupConstrainedIP GroupConstrainedIP.Certificates GroupSFM.Machine
open TrimodularIP.Margin TrimodularIP.RepresentativeCode

theorem iterate {Ω : Type} {src : Ω → Value} {n : Ω → ℕ} {X : Ω → ℕ → Type}
    {enc : ∀ i k, X i k → Value} {init : ∀ i, X i 0}
    (count : Binary src (fun i ↦ .idx (n i))) (start : Binary src (fun i ↦ enc i 0 (init i)))
    (store : Time (fun i : States n X ↦ size (src i.1.1))
      (fun i ↦ size (enc i.1.1 i.1.2.val i.2)))
    (body : ∀ {Ξ : Type} {y : Ξ → Value} (p : Ξ → Ω) (k : Ξ → ℕ) (x : ∀ i, X (p i) (k i)),
      (∀ i, k i < n (p i)) → Binary y (fun i ↦ src (p i)) → Binary y (fun i ↦ .idx (k i)) →
      Binary y (fun i ↦ enc (p i) (k i) (x i)) →
      ∃ z : ∀ i, X (p i) (k i+1), Binary y (fun i ↦ enc (p i) (k i+1) (z i))) :
    ∃ z : ∀ i, X i (n i), Binary src (fun i ↦ enc i (n i) (z i)) := by
  refine Gain.binaryIterate (enc := enc) (init := init) count start store ?_
  have arg := Binary.arg (fun i : States n X ↦ src i.1.1)
    (fun i ↦ .pair (.idx i.1.2.val) (enc i.1.1 i.1.2.val i.2))
  exact body (fun i : States n X ↦ i.1.1) (fun i ↦ i.1.2.val) (fun i ↦ i.2)
    (fun i ↦ i.1.2.isLt) arg.fst arg.snd.fst arg.snd.snd

end GroupOptimization.DeltaModularIP.Shared.RecoverRegular
