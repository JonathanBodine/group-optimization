import GroupOptimization.DeltaModularIP.PreliminariesAndMainProofs.InterfaceTableRuleHelpers

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Matrix Module GroupSFM.Machine
open scoped Classical

variable {E K : Type} [Field K] [Fintype E] {n r s : ℕ}

open Shared

/-! ## Spaces along a tree -/

open Interface

private theorem interfaceTableRule_aux_complete (L : RationalSpace (Fin n)) (B : Box n)
    (Q : Matrix (Fin r) (Fin n) ℤ) (hQ : kernel Q = L) (S : Set (Fin n))
    (y : Fin n → ℤ) (hy : ∀ i ∉ S, y i = 0) :
    (fun i : S ↦ (y i : ℚ) - B.y₀.val i) ∈ proj L S ↔
    (overQ Q *ᵥ B.y₀.val - fun i ↦ ((Q *ᵥ y) i : ℚ)) ∈
      LinearMap.range (overQ (Q.submatrix id (Subtype.val : ↥(Sᶜ) → Fin n))).mulVecLin := by
  let v := fun i ↦ (y i : ℚ)
  have hv : (fun i : ↥(Sᶜ) ↦ v i) = 0 := by
    funext i
    simp [v, hy i i.property]
  rw [← interfaceTableRule_aux_cast]
  constructor
  · rintro ⟨z, hz, he⟩
    rw [← hQ] at hz
    change overQ Q *ᵥ z = 0 at hz
    let w := z + B.y₀.val - v
    have hw : (fun i : S ↦ w i) = 0 := by
      funext i
      change z i + B.y₀.val i - y i = 0
      have : z i = (y i : ℚ) - B.y₀.val i := congrFun he i
      rw [this, sub_add_cancel, sub_self]
    refine ⟨fun i ↦ w i, ?_⟩
    have h := interfaceTableRule_aux_split Q S w
    rw [hw, mulVec_zero, zero_add] at h
    rw [mulVecLin_apply, ← h]
    simp only [w, mulVec_sub, mulVec_add, hz, zero_add]
    rfl
  · rintro ⟨u, hu⟩
    rw [mulVecLin_apply] at hu
    obtain ⟨w, hw, hw'⟩ := interfaceTableRule_aux_extend S 0 u
    have h := interfaceTableRule_aux_split Q S w
    rw [funext hw, funext hw', mulVec_zero, zero_add, hu] at h
    refine ⟨w + v - B.y₀.val, ?_, ?_⟩
    · rw [← hQ]
      change overQ Q *ᵥ (w + v - B.y₀.val) = 0
      rw [mulVec_sub, mulVec_add, h, sub_add_cancel, sub_self]
    · funext i
      change w i + v i - B.y₀.val i = _
      rw [hw, Pi.zero_apply, zero_add]

private theorem interfaceTableRule_aux_best (Q : Matrix (Fin r) (Fin n) ℤ) (B : Box n)
    (P : Set (Fin n → ℤ)) (hp : P.Finite) : ∃ T, Best Q B P T := by
  let keys := key Q B '' P
  have pick (a : keys) : ∃ x ∈ P, key Q B x = a.val ∧
      ∀ y ∈ P, key Q B y = a.val → B.profit ⬝ᵥ y ≤ B.profit ⬝ᵥ x := by
    obtain ⟨z, hz, he⟩ := a.property
    let t := hp.toFinset.filter fun y ↦ key Q B y = a.val
    obtain ⟨x, hx, hm⟩ := Finset.exists_max_image t (fun y ↦ B.profit ⬝ᵥ y)
      ⟨z, Finset.mem_filter.mpr ⟨hp.mem_toFinset.mpr hz, he⟩⟩
    obtain ⟨hx, ha⟩ := Finset.mem_filter.mp hx
    exact ⟨x, hp.mem_toFinset.mp hx, ha, fun y hy h ↦ hm y
      (Finset.mem_filter.mpr ⟨hp.mem_toFinset.mpr hy, h⟩)⟩
  choose f hf he hm using pick
  let _ := (hp.image (key Q B)).fintype
  refine ⟨(Set.finite_range f).toFinset, ?_⟩
  rw [Best, Set.Finite.coe_toFinset]
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨a, rfl⟩
    exact hf a
  · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ hab
    rw [he, he] at hab
    exact congrArg f (Subtype.ext hab)
  · intro y hy
    let a : keys := ⟨key Q B y, y, hy, rfl⟩
    exact ⟨f a, (Set.finite_range f).mem_toFinset.mpr ⟨a, rfl⟩, he a, hm a y hy rfl⟩

private theorem interfaceTableRule_aux_sum {k : ℕ} (Q : Matrix (Fin r) (Fin n) ℤ)
    (B : Box n) (z : Fin k → Fin n → ℤ) :
    key Q B (∑ j, z j) = (∑ j, Q *ᵥ z j, ∑ j, label B.labels (z j)) := by
  unfold key label IP.evaluate
  rw [mulVec_sum]
  congr 1
  simp only [Finset.sum_apply, Finset.sum_smul]
  rw [Finset.sum_comm]

/-- Lemma 4.1 (Interface table rule). With the standing equations Q of Section 4.2,
choose a stored point from each of at most three parts and keep the choices that
pass the completion test. Storing a best concatenation per pair gives the interface
table for S, regardless of ties. -/
theorem interfaceTableRule_aux_math {k : ℕ} (L : RationalSpace (Fin n)) (B : Box n)
    (Q : Matrix (Fin r) (Fin n) ℤ) (hQ : kernel Q = L) (hr : r ≤ n)
    (S : Set (Fin n)) (parts : Fin k → Set (Fin n)) (hk : k ≤ 3)
    (hdisjoint : Pairwise fun i j ↦ Disjoint (parts i) (parts j)) (hcover : ⋃ j, parts j = S)
    (T : Fin k → Finset (Fin n → ℤ))
    (hT : ∀ j, Interface.Best Q B (Interface.Points B L (parts j)) (T j)) :
    let kept := Interface.Kept Q B S T
    (∃ table, Interface.Best Q B kept table) ∧
    ∀ table, Interface.Best Q B kept table →
      Interface.Best Q B (Interface.Points B L S) table := by
  clear hr hk
  intro kept
  have sub (j) : parts j ⊆ S := hcover ▸ Set.subset_iUnion parts j
  have readSum (z : Fin k → Fin n → ℤ)
      (hz : ∀ j i, i ∉ parts j → z j i = 0) (j) (i) (hi : i ∈ parts j) :
      (∑ a, z a) i = z j i := by
    rw [Finset.sum_apply, Finset.sum_eq_single j]
    · intro a _ ha
      exact hz a i (fun h ↦ Set.disjoint_left.mp (hdisjoint ha) h hi)
    · simp
  have stored (z : Fin k → Fin n → ℤ) (hz : ∀ j, z j ∈ T j) (j) :
      z j ∈ Points B L (parts j) := (hT j).1 (hz j)
  have finite : kept.Finite := by
    let f := fun w : ∀ j, ↥(T j) ↦ ∑ j, (w j).val
    apply (Set.finite_range f).subset
    rintro _ ⟨z, hz, _, rfl, _⟩
    exact ⟨fun j ↦ ⟨z j, hz j⟩, rfl⟩
  refine ⟨interfaceTableRule_aux_best Q B kept finite, ?_⟩
  intro table ht
  refine ⟨ht.1.trans ?_, ht.2.1, ?_⟩
  · rintro _ ⟨z, hz, hc, rfl, _⟩
    have hz0 := fun j ↦ (stored z hz j).1
    have h0 (i) (hi : i ∉ S) : (∑ j, z j) i = 0 := by
      rw [Finset.sum_apply]
      exact Finset.sum_eq_zero fun j _ ↦ hz0 j i (fun h ↦ hi (sub j h))
    refine ⟨h0, (interfaceTableRule_aux_complete L B Q hQ S _ h0).mpr ?_, ?_, ?_⟩
    · rw [mulVec_sum]
      exact hc
    · intro i hi
      rw [← hcover, Set.mem_iUnion] at hi
      obtain ⟨j, hj⟩ := hi
      rw [readSum z hz0 j i hj]
      exact (stored z hz j).2.2.1 i hj
    · intro i hi
      rw [← hcover, Set.mem_iUnion] at hi
      obtain ⟨j, hj⟩ := hi
      rw [readSum z hz0 j i hj]
      exact (stored z hz j).2.2.2 i hj
  · intro y hy
    let v := fun j ↦ (parts j).indicator y
    have hv (j) : v j ∈ Points B L (parts j) := by
      refine ⟨fun i hi ↦ Set.indicator_of_notMem hi _, ?_, ?_, ?_⟩
      · obtain ⟨x, hx, he⟩ := hy.2.1
        refine ⟨x, hx, ?_⟩
        funext i
        change x i = (v j i : ℚ) - B.y₀.val i
        rw [show v j i = y i from Set.indicator_of_mem i.property _]
        exact congrFun he ⟨i, sub j i.property⟩
      · intro i hi
        rw [show v j i = y i from Set.indicator_of_mem hi _]
        exact hy.2.2.1 i (sub j hi)
      · intro i hi
        rw [show v j i = y i from Set.indicator_of_mem hi _]
        exact hy.2.2.2 i (sub j hi)
    have vs : ∑ j, v j = y := by
      funext i
      by_cases hi : i ∈ S
      · rw [← hcover, Set.mem_iUnion] at hi
        obtain ⟨j, hj⟩ := hi
        rw [readSum v (fun j ↦ (hv j).1) j i hj]
        exact Set.indicator_of_mem hj _
      · rw [hy.1 i hi, Finset.sum_apply]
        exact Finset.sum_eq_zero fun j _ ↦ (hv j).1 i (fun h ↦ hi (sub j h))
    choose z hz he hp using fun j ↦ (hT j).2.2 _ (hv j)
    have same : key Q B (∑ j, z j) = key Q B y := by
      rw [← vs, interfaceTableRule_aux_sum, interfaceTableRule_aux_sum]
      congr 1
      · exact Finset.sum_congr rfl fun j _ ↦ congrArg Prod.fst (he j)
      · exact Finset.sum_congr rfl fun j _ ↦ congrArg Prod.snd (he j)
    have hk' : ∑ j, z j ∈ kept := by
      refine ⟨z, hz, ?_, rfl, interfaceTableRule_aux_sum Q B z⟩
      have eq : ∑ j, Q *ᵥ z j = Q *ᵥ y := by
        rw [← mulVec_sum]
        exact congrArg Prod.fst same
      rw [eq]
      exact (interfaceTableRule_aux_complete L B Q hQ S y hy.1).mp hy.2.1
    obtain ⟨x, hx, he', hp'⟩ := ht.2.2 _ hk'
    refine ⟨x, hx, he'.trans same, le_trans ?_ hp'⟩
    rw [← vs, dotProduct_sum, dotProduct_sum]
    exact Finset.sum_le_sum fun j _ ↦ hp j

/-! ### Programs with separate bounds for work and register widths

The outer loops can be long. A single linear solve or a comparison of two
records, on the other hand, has a small input even in a large table. -/

section

open GroupSFM GroupConstrainedIP.Certificates

variable {Ω Δ : Type*} {N B m n : Ω → ℕ} {s x y z : Ω → Value}

private theorem interfaceTableRule_aux_R.iff {P Q : Ω → Prop} [DecidablePred P] [DecidablePred Q]
    (h : interfaceTableRule_aux_R N B s (fun i ↦ .bit (decide (P i)))) (e : ∀ i, P i ↔ Q i) :
    interfaceTableRule_aux_R N B s (fun i ↦ .bit (decide (Q i))) :=
  h.congr fun i ↦ by simp [e]

end

section

open GroupSFM GroupConstrainedIP.Certificates

variable {Ω : Type*} {N B m n k r : Ω → ℕ} {s : Ω → Value}
  {Q : ∀ i, Matrix (Fin (r i)) (Fin (n i)) ℤ} {D : ∀ i, Box (n i)}

private theorem interfaceTableRule_aux_R.any {P : ∀ i, Fin (n i) → Prop} [∀ i, DecidablePred (P i)]
    (h : interfaceTableRule_aux_R N B s (fun i ↦ .idx (n i)))
    (body : ∀ u : Steps n → Value,
      interfaceTableRule_aux_R (fun i ↦ N i.1) (fun i ↦ B i.1) u (fun i ↦ s i.1) →
      interfaceTableRule_aux_R (fun i ↦ N i.1) (fun i ↦ B i.1) u (fun i ↦ .idx i.2.val) →
      interfaceTableRule_aux_R (fun i ↦ N i.1) (fun i ↦ B i.1) u (fun i ↦ .bit (decide (P i.1 i.2)))) :
    interfaceTableRule_aux_R N B s (fun i ↦ .bit (decide (∃ j, P i j))) := by
  let R := fun i a ↦ ∃ j : Fin (n i), j.val < a ∧ P i j
  have step (i) (j : Fin (n i)) : R i j.val ∨ P i j ↔ R i (j.val+1) := by
    constructor
    · rintro (⟨l,z,e⟩ | e)
      · exact ⟨l,by omega,e⟩
      · exact ⟨j,by omega,e⟩
    · rintro ⟨l,z,e⟩
      by_cases a : l = j
      · exact .inr (a ▸ e)
      · exact .inl ⟨l,by omega,e⟩
  have out : interfaceTableRule_aux_R N B s (fun i ↦ .bit (decide (R i (n i)))) := by
    refine h.loop (v:=fun i a ↦ .bit (decide (R i a))) ((h.lt h).iff fun i ↦ by simp [R])
      ⟨.const 1,.const 0⟩ ?_
    intro u l j prev
    refine (prev.pair (body u l j)).test .or fun i ↦ ?_
    simp [Prim.eval,← step]
  exact out.iff fun i ↦ by simp [R]

private theorem interfaceTableRule_aux_entryWords {y : ∀ i, Fin (n i) → ℤ} (hn : Time B n) (hr : Time B r)
    (hm : Time B (fun i ↦ (D i).labels.m)) :
    Time B (fun i ↦ (tableEntry (Q i) (D i) (y i)).words) :=
  WordCost.pair (WordCost.pair (WordCost.vec hr (.const 1)) (WordCost.index hm))
    (WordCost.vec hn (.const 1))

private theorem interfaceTableRule_aux_group {E : Env Ω} (h : SP E (fun i ↦ .fixedTable (D i).labels.e)) :
    SP E (fun i ↦ .group (D i).labels.e) := by
  let z := fun i ↦ ((D i).labels.e.symm 0).val
  let a := fun (i : Ω) (j : ℕ) ↦ Value.idx (if z i < j then z i else 0)
  have le (i) : z i < (D i).labels.m := ((D i).labels.e.symm 0).isLt
  have store : Storage E (fun i ↦ (D i).labels.m) a (fun _ _ _ ↦ True) := by
    refine ⟨(h.len.words.pull Sigma.fst).mono fun i ↦ ?_,.const 0⟩
    have := le i.1
    simp only [a,Value.words]
    split <;> omega
  refine Run.both (P:=fun _ _ ↦ True) ?_ h
  refine (h.len.fold (s:=a) ((Run.zero _).congr fun _ ↦ by simp [a]) store ?_).congr ?_
  · intro W l j prev
    have cell := ((h.pull l).get (i:=fun i ↦ i.2) j).get (i:=fun i ↦ i.2) j
    have eq := (cell.eq j).iff (B:=fun i ↦ z i.1 = i.2.val) fun i ↦ by
      simp only [z,← Fin.ext_iff,Equiv.symm_apply_eq]
      simp [eq_comm]
    refine (eq.ite j prev).congr fun i ↦ ?_
    simp only [a]
    split_ifs <;> congr 1 <;> omega
  · intro i
    simp [a,le,Value.element,z]

private theorem interfaceTableRule_aux_combine {E : Env Ω} {parts : ∀ i, Fin (k i) → Set (Fin (n i))}
    {z : ∀ i, Fin (k i) → Fin (n i) → ℤ}
    (mat : SP E (fun i ↦ .integerMatrix (Q i)))
    (profit : SP E (fun i ↦ .integerVector (D i).profit))
    (table : SP E (fun i ↦ .fixedTable (D i).labels.e))
    (data : SP E (fun i ↦ .vec (k i) fun j ↦ .pair (.mask (parts i j).toFinset)
      (tableEntry (Q i) (D i) (z i j)))) :
    SP E (fun i ↦ .pair (.mask (⋃ j, parts i j).toFinset)
      (tableEntry (Q i) (D i) (∑ j, z i j))) := by
  have mask : SP E (fun i ↦ .mask (⋃ j, parts i j).toFinset) := by
    refine profit.len.mask fun W f j ↦ ?_
    have p : SP W (fun i ↦ .bit (decide (∃ a, i.2 ∈ (parts i.1 a).toFinset))) := by
      refine (data.len.pull f).any fun _ g a ↦ ?_
      exact ((((data.pull f).pull g).get (i:=Sigma.snd) a).fst).mem (j.pull g)
    exact p.iff fun i ↦ by simp
  have lab : SP E (fun i ↦ .labels (D i).labels.e (fun j ↦ label (D i).labels (z i j))) := by
    refine data.len.vec fun _ f j ↦ ?_
    exact ((data.pull f).get (i:=Sigma.snd) j).snd.fst.snd
  have ls := (interfaceTableRule_aux_group (D:=D) table).labelSum lab data.len.univ
  have coords : SP E (fun i ↦ .integerVector (∑ j, z i j)) := by
    refine profit.len.vector fun W f j ↦ ?_
    have v : SP W (fun i ↦ .rat (∑ a, (z i.1 a i.2 : ℚ))) := by
      refine (data.len.pull f).sumQ fun _ g a ↦ ?_
      exact ((((data.pull f).pull g).get (i:=Sigma.snd) a).snd.snd).get (i:=fun i ↦ i.1.2) (j.pull g)
    exact v.congr fun i ↦ by simp [Finset.sum_apply]
  have sum : SP E (fun i ↦ .integerVector (∑ j, Q i *ᵥ z i j)) := by
    refine mat.len.vector fun W f j ↦ ?_
    have v : SP W (fun i ↦ .rat (∑ a, ((Q i.1 *ᵥ z i.1 a) i.2 : ℚ))) := by
      refine (data.len.pull f).sumQ fun _ g a ↦ ?_
      exact ((((data.pull f).pull g).get (i:=Sigma.snd) a).snd.fst.fst).get
        (i:=fun i ↦ i.1.2) (j.pull g)
    exact v.congr fun i ↦ by simp [Finset.sum_apply]
  refine (mask.both ((sum.both ls).both coords)).congr fun i ↦ ?_
  have e := interfaceTableRule_aux_sum (Q i) (D i) (z i)
  unfold tableEntry
  rw [show Q i *ᵥ (∑ j, z i j) = _ from congrArg Prod.fst e,
    show label (D i).labels (∑ j, z i j) = _ from congrArg Prod.snd e]
  rfl

end

private def interfaceTableRule_aux_pass {n r : ℕ} (Q : Matrix (Fin r) (Fin n) ℤ) (D : Box n)
    (S : Set (Fin n)) (ξ : Fin r → ℤ) :=
  (overQ Q *ᵥ D.y₀.val - fun j ↦ (ξ j : ℚ)) ∈
    LinearMap.range (overQ (Q.submatrix id (Subtype.val : ↥(Sᶜ) → Fin n))).mulVecLin

private def interfaceTableRule_aux_request {n r : ℕ} (Q : Matrix (Fin r) (Fin n) ℤ) (D : Box n)
    (S : Set (Fin n)) (ξ : Fin r → ℤ) :=
  Value.pair (.integerMatrix Q) (.pair (.mask S.toFinset)
    (.pair (.fractions D.y₀) (.integerVector ξ)))

private def interfaceTableRule_aux_outside {n r : ℕ} (Q : Matrix (Fin r) (Fin n) ℤ)
    (S : Set (Fin n)) : Matrix (Fin r) (Fin n) ℚ :=
  Matrix.of fun i j ↦ if j ∈ S then 0 else (Q i j : ℚ)

private theorem interfaceTableRule_aux_range {n r : ℕ} (Q : Matrix (Fin r) (Fin n) ℤ)
    (S : Set (Fin n)) (b : Fin r → ℚ) :
    (∃ x, interfaceTableRule_aux_outside Q S *ᵥ x = b) ↔
    b ∈ LinearMap.range (overQ (Q.submatrix id (Subtype.val : ↥(Sᶜ) → Fin n))).mulVecLin := by
  let M := Q.submatrix id (Subtype.val : ↥(Sᶜ) → Fin n)
  have eq (x : Fin n → ℚ) : overQ M *ᵥ Binary.restrictCoords ℚ Sᶜ x =
      interfaceTableRule_aux_outside Q S *ᵥ x := by
    funext i
    unfold mulVec dotProduct
    refine Fintype.sum_of_injective (Subtype.val : ↥(Sᶜ) → Fin n) Subtype.val_injective
      _ _ ?_ ?_
    · intro j hj
      have hs : j ∈ S := of_not_not fun h ↦ hj ⟨⟨j,h⟩,rfl⟩
      simp [interfaceTableRule_aux_outside,hs]
    · intro j
      exact congrArg (· * x j) (ite_eq_right (show (j : Fin n) ∉ S from j.property)).symm
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨_,eq x⟩
  · rintro ⟨z,rfl⟩
    obtain ⟨x,_,rfl⟩ := Binary.exists_zero_extension Sᶜ z
    exact ⟨x,(eq x).symm⟩

open GroupSFM in
private theorem interfaceTableRule_aux_test {Ω : Type*} {E : Env Ω} {n r : Ω → ℕ}
    {Q : ∀ i, Matrix (Fin (r i)) (Fin (n i)) ℤ} {D : ∀ i, Box (n i)}
    {S : ∀ i, Set (Fin (n i))} {ξ : ∀ i, Fin (r i) → ℤ}
    (src : SP E (fun i ↦ interfaceTableRule_aux_request (Q i) (D i) (S i) (ξ i))) :
    SP E (fun i ↦ .bit (decide (interfaceTableRule_aux_pass (Q i) (D i) (S i) (ξ i)))) := by
  have M : SP E (fun i ↦ .mat (overQ (Q i))) := src.fst
  have mask := src.snd.fst
  have b : SP E (fun i ↦ .rats fun j ↦ (ξ i j : ℚ)) := src.snd.snd.snd
  have outside : SP E (fun i ↦ .mat (interfaceTableRule_aux_outside (Q i) (S i))) := by
    refine M.len.vec fun _ f j ↦ (mask.len.pull f).vector fun W g a ↦ ?_
    have here := ((mask.pull f).pull g).mem a
    have value := (((M.pull f).line j).pull g).entry a
    refine (here.ite (Run.zeroQ W) value).congr fun i ↦ ?_
    by_cases h : i.2 ∈ S i.1.1 <;> simp [interfaceTableRule_aux_outside,h,overQ]
  have rhs : SP E (fun i ↦ .rats (overQ (Q i) *ᵥ (D i).y₀.val - fun j ↦ (ξ i j : ℚ))) := by
    refine M.len.vector fun _ f j ↦ ?_
    exact (((M.mulVec src.snd.snd.fst.fractionValues).pull f).entry j).subQ ((b.pull f).entry j)
  refine (outside.linearSolve mask.len rhs).fst.iff fun i ↦ ?_
  exact (Elimination.solve_iff _ _).trans (interfaceTableRule_aux_range _ _ _)

/-! ### Replacing a row or inserting a new key -/
section

variable {n r : ℕ} (Q : Matrix (Fin r) (Fin n) ℤ) (D : Box n)

private structure interfaceTableRule_aux_rows (n : ℕ) where
  len : ℕ
  val : Fin len → Fin n → ℤ

private def interfaceTableRule_aux_rows.set (v : interfaceTableRule_aux_rows n) := Finset.univ.image v.val

private def interfaceTableRule_aux_rows.code (v : interfaceTableRule_aux_rows n) := Value.vec v.len (fun j ↦ tableEntry Q D (v.val j))

private theorem interfaceTableRule_aux_rows.mem (v : interfaceTableRule_aux_rows n) (x) : x ∈ v.set ↔ ∃ j, v.val j = x := by
  simp [interfaceTableRule_aux_rows.set]

private def interfaceTableRule_aux_unique (v : interfaceTableRule_aux_rows n) := Function.Injective (key Q D ∘ v.val)

private theorem interfaceTableRule_aux_encode (v : interfaceTableRule_aux_rows n) (h : interfaceTableRule_aux_unique Q D v) :
    ∃ order, tableData Q D v.set order = interfaceTableRule_aux_rows.code Q D v := by
  have inj : Function.Injective v.val := fun _ _ e ↦ h (congrArg (key Q D) e)
  let e : Fin v.len ≃ ↥v.set := Equiv.ofBijective
    (fun j ↦ ⟨v.val j,(v.mem _).mpr ⟨j,rfl⟩⟩)
    ⟨fun _ _ he ↦ inj (congrArg Subtype.val he),fun x ↦ by
      obtain ⟨j,p⟩ := (v.mem x.val).mp x.property
      exact ⟨j,Subtype.ext p⟩⟩
  have he : v.set.card = v.len := by simpa using (Fintype.card_congr e).symm
  refine ⟨(finCongr he).trans e,?_⟩
  exact Value.vec_eq he fun i j p ↦ congrArg (fun j ↦ tableEntry Q D (v.val j)) (Fin.ext p)

private def interfaceTableRule_aux_same (x y : Fin n → ℤ) := key Q D x = key Q D y

private def interfaceTableRule_aux_better (x y : Fin n → ℤ) :=
  interfaceTableRule_aux_same Q D x y ∧ D.profit ⬝ᵥ x ≤ D.profit ⬝ᵥ y

private def interfaceTableRule_aux_change (x y : Fin n → ℤ) := if interfaceTableRule_aux_better Q D x y then y else x

private theorem interfaceTableRule_aux_keyChange (x y) : key Q D (interfaceTableRule_aux_change Q D x y) = key Q D x := by
  unfold interfaceTableRule_aux_change
  split
  · next h => exact h.1.symm
  · rfl

private def interfaceTableRule_aux_modify (v : interfaceTableRule_aux_rows n) (y : Fin n → ℤ) : interfaceTableRule_aux_rows n :=
  if ∃ j, interfaceTableRule_aux_same Q D (v.val j) y then ⟨v.len,fun j ↦ interfaceTableRule_aux_change Q D (v.val j) y⟩
  else ⟨v.len+1,Fin.cons y v.val⟩

private theorem interfaceTableRule_aux_modifySpec (v : interfaceTableRule_aux_rows n) (y : Fin n → ℤ) (h : interfaceTableRule_aux_unique Q D v) :
    let w := interfaceTableRule_aux_modify Q D v y
    interfaceTableRule_aux_unique Q D w ∧ w.len ≤ v.len+1 ∧ Best Q D (insert y (↑v.set : Set _)) w.set := by
  suffices h' : let w := interfaceTableRule_aux_modify Q D v y
      interfaceTableRule_aux_unique Q D w ∧ w.len ≤ v.len+1 ∧
      (∀ j, w.val j = y ∨ w.val j ∈ v.set) ∧
      (∀ x, x = y ∨ x ∈ v.set → ∃ j, key Q D (w.val j) = key Q D x ∧
        D.profit ⬝ᵥ x ≤ D.profit ⬝ᵥ w.val j) by
    intro w
    obtain ⟨u,t,sub,dom⟩ := h'
    refine ⟨u,t,?_,?_,?_⟩
    · intro x hx
      obtain ⟨j,rfl⟩ := (w.mem x).mp hx
      exact sub j
    · intro x hx z hz e
      obtain ⟨i,rfl⟩ := (w.mem x).mp hx
      obtain ⟨j,rfl⟩ := (w.mem z).mp hz
      exact congrArg w.val (u e)
    · intro x hx
      obtain ⟨j,k,l⟩ := dom x hx
      exact ⟨_,(w.mem _).mpr ⟨j,rfl⟩,k,l⟩
  unfold interfaceTableRule_aux_modify
  split
  · next e =>
    obtain ⟨j,hj⟩ := e
    dsimp only
    refine ⟨?_,Nat.le_succ _,?_,?_⟩
    · intro i l eq
      apply h
      simpa only [Function.comp_apply,interfaceTableRule_aux_keyChange] using eq
    · intro i
      unfold interfaceTableRule_aux_change
      split
      · exact .inl rfl
      · exact .inr ((v.mem _).mpr ⟨i,rfl⟩)
    · rintro x (rfl | hx)
      · refine ⟨j,(interfaceTableRule_aux_keyChange Q D _ _).trans hj,?_⟩
        unfold interfaceTableRule_aux_change
        split
        · exact le_rfl
        · next ne => exact le_of_not_ge fun he ↦ ne ⟨hj,he⟩
      · obtain ⟨i,rfl⟩ := (v.mem _).mp hx
        refine ⟨i,interfaceTableRule_aux_keyChange Q D _ _,?_⟩
        unfold interfaceTableRule_aux_change
        split
        · next e => exact e.2
        · exact le_rfl
  · next e =>
    dsimp only
    refine ⟨?_,le_rfl,?_,?_⟩
    · intro i j
      induction i using Fin.cases <;> induction j using Fin.cases <;>
        simp only [Function.comp_apply,Fin.cons_zero,Fin.cons_succ]
      · exact fun _ ↦ trivial
      · exact fun h ↦ False.elim (e ⟨_,h.symm⟩)
      · exact fun h ↦ False.elim (e ⟨_,h⟩)
      · exact fun eq ↦ congrArg Fin.succ (h eq)
    · intro j
      induction j using Fin.cases with
      | zero => exact .inl rfl
      | succ i => exact .inr ((v.mem _).mpr ⟨i,rfl⟩)
    · rintro x (rfl|hx)
      · exact ⟨0,rfl,le_rfl⟩
      · obtain ⟨i,rfl⟩ := (v.mem _).mp hx
        exact ⟨i.succ,rfl,le_rfl⟩

private theorem interfaceTableRule_aux_transfer (P : Set (Fin n → ℤ)) (v w : interfaceTableRule_aux_rows n) (y : Fin n → ℤ)
    (hv : Best Q D P v.set) (hw : Best Q D (insert y (↑v.set : Set _)) w.set) :
    Best Q D (insert y P) w.set := by
  refine ⟨hw.1.trans (Set.insert_subset_insert hv.1),hw.2.1,?_⟩
  rintro x (rfl | hx)
  · exact hw.2.2 _ (Set.mem_insert ..)
  obtain ⟨a,ha,hk,hp⟩ := hv.2.2 x hx
  obtain ⟨b,hb,hl,hq⟩ := hw.2.2 a (.inr ha)
  exact ⟨b,hb,hl.trans hk,hp.trans hq⟩

end

section

open GroupSFM GroupConstrainedIP.Certificates

variable {Ω : Type*} {N B m n k r : Ω → ℕ} {s x : Ω → Value}
  {Q : ∀ i, Matrix (Fin (r i)) (Fin (n i)) ℤ} {D : ∀ i, Box (n i)}

private theorem interfaceTableRule_aux_R.cons {v : ∀ i, Fin (m i) → Value}
    (u : interfaceTableRule_aux_R N B s (fun _ ↦ .idx 1)) (h : interfaceTableRule_aux_R N B s x)
    (a : interfaceTableRule_aux_R N B s (fun i ↦ .vec (m i) (v i))) :
    interfaceTableRule_aux_R N B s (fun i ↦ .vec (m i + 1) (Fin.cons (x i) (v i))) := by
  refine (a.len.add u).vec ?_
  intro w f j
  let I := Steps (fun i ↦ m i + 1)
  have z := j.lt (u.lift (π:=Sigma.fst) f)
  refine z.branch ?_ ?_
  · refine ((h.lift (π:=Sigma.fst) f).pull Subtype.val).congr ?_
    rintro ⟨⟨i,l⟩,e⟩
    have : l = 0 := Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ e))
    subst l
    rfl
  · let A := {i : I // ¬ i.2.val < 1}
    let π := fun i : A ↦ i.val
    let l := fun i : A ↦ (⟨i.val.2.val - 1,by have h : i.val.2.val < m i.val.1 + 1 := i.val.2.isLt;have := i.property;omega⟩ : Fin (m i.val.1))
    have g := (j.sub (u.lift (π:=Sigma.fst) f)).pull π
    refine (((a.lift (π:=Sigma.fst) f).pull π).get (j:=l) g).congr fun i ↦ ?_
    have e : i.val.2 = (l i).succ := Fin.ext (by simp only [l,Fin.val_succ];have := i.property;omega)
    exact (congrArg (Fin.cons (x i.val.1) (v i.val.1)) e).symm

private theorem interfaceTableRule_aux_compare {y z : ∀ i, Fin (n i) → ℤ}
    (hn : Time B n) (hr : Time B r) (hm : Time B (fun i ↦ (D i).labels.m))
    (u : interfaceTableRule_aux_R N B s (fun _ ↦ Seed.seed true))
    (p : interfaceTableRule_aux_R N B s (fun i ↦ .integerVector (D i).profit))
    (a : interfaceTableRule_aux_R N B s (fun i ↦ tableEntry (Q i) (D i) (y i)))
    (b : interfaceTableRule_aux_R N B s (fun i ↦ tableEntry (Q i) (D i) (z i))) :
    interfaceTableRule_aux_R N B s (fun i ↦ .pair (.bit (decide (interfaceTableRule_aux_same (Q i) (D i) (y i) (z i))))
      (.bit (decide (interfaceTableRule_aux_better (Q i) (D i) (y i) (z i))))) := by
  refine u.small (p.pair (a.pair b)) (WordCost.pair (WordCost.vec hn (.const 1))
    (WordCost.pair (interfaceTableRule_aux_entryWords hn hr hm) (interfaceTableRule_aux_entryWords hn hr hm))) ?_
  intro E data
  have l := data.snd.fst
  have g := data.snd.snd
  have v : SP E (fun i ↦ .rats fun j ↦ ((Q i *ᵥ y i) j : ℚ)) := l.fst.fst
  have w : SP E (fun i ↦ .rats fun j ↦ ((Q i *ᵥ z i) j : ℚ)) := g.fst.fst
  have eq : SP E (fun i ↦ .bit (decide (interfaceTableRule_aux_same (Q i) (D i) (y i) (z i)))) := by
    refine ((v.vectorEq w).conj (l.fst.snd.eqFin g.fst.snd)).iff ?_
    intro i
    simp [interfaceTableRule_aux_same,key,funext_iff]
  have pr : SP E (fun i ↦ .rats fun j ↦ ((D i).profit j : ℚ)) := data.fst
  have left : SP E (fun i ↦ .rats fun j ↦ (y i j : ℚ)) := l.snd
  have right : SP E (fun i ↦ .rats fun j ↦ (z i j : ℚ)) := g.snd
  have le : SP E (fun i ↦ .bit (decide ((D i).profit ⬝ᵥ y i ≤ (D i).profit ⬝ᵥ z i))) := by
    refine ((pr.dot left).leQ (pr.dot right)).iff fun i ↦ ?_
    simpa [dotProduct] using (Int.cast_le (R:=ℚ) (m:=(D i).profit ⬝ᵥ y i) (n:=(D i).profit ⬝ᵥ z i))
  exact eq.both ((eq.conj le).iff fun _ ↦ Iff.rfl)

private theorem interfaceTableRule_aux_insert {v : ∀ i, interfaceTableRule_aux_rows (n i)} {y : ∀ i, Fin (n i) → ℤ}
    (hn : Time B n) (hr : Time B r) (hm : Time B (fun i ↦ (D i).labels.m))
    (u : interfaceTableRule_aux_R N B s (fun _ ↦ Seed.seed true))
    (p : interfaceTableRule_aux_R N B s (fun i ↦ .integerVector (D i).profit))
    (a : interfaceTableRule_aux_R N B s (fun i ↦ interfaceTableRule_aux_rows.code (Q i) (D i) (v i)))
    (b : interfaceTableRule_aux_R N B s (fun i ↦ tableEntry (Q i) (D i) (y i))) :
    interfaceTableRule_aux_R N B s (fun i ↦ interfaceTableRule_aux_rows.code (Q i) (D i) (interfaceTableRule_aux_modify (Q i) (D i) (v i) (y i))) := by
  let P := fun i j ↦ interfaceTableRule_aux_same (Q i) (D i) ((v i).val j) (y i)
  have existsKey := a.len.any (P:=P) (by
    intro w f j
    have row := (a.lift (π:=Sigma.fst) f).get (j:=fun i : Steps (fun i ↦ (v i).len) ↦ i.2) j
    exact (interfaceTableRule_aux_compare (Q:=fun i ↦ Q i.1) (D:=fun i ↦ D i.1)
      (hn.pull Sigma.fst) (hr.pull Sigma.fst) (hm.pull Sigma.fst)
      (u.lift (π:=Sigma.fst) f) (p.lift (π:=Sigma.fst) f) row (b.lift (π:=Sigma.fst) f)).fst)
  have changed : interfaceTableRule_aux_R N B s (fun i ↦ .vec (v i).len fun j ↦ tableEntry (Q i) (D i)
      (interfaceTableRule_aux_change (Q i) (D i) ((v i).val j) (y i))) := by
    refine a.len.vec ?_
    intro w f j
    have row := (a.lift (π:=Sigma.fst) f).get (j:=fun i : Steps (fun i ↦ (v i).len) ↦ i.2) j
    have cand := b.lift (π:=Sigma.fst) f
    have cmp := interfaceTableRule_aux_compare (Q:=fun i ↦ Q i.1) (D:=fun i ↦ D i.1)
      (hn.pull Sigma.fst) (hr.pull Sigma.fst) (hm.pull Sigma.fst)
      (u.lift (π:=Sigma.fst) f) (p.lift (π:=Sigma.fst) f) row cand
    exact (cmp.snd.ite cand row).congr fun i ↦ by unfold interfaceTableRule_aux_change;split <;> rfl
  refine (existsKey.ite changed (u.fst.cons b a)).congr fun i ↦ ?_
  unfold P interfaceTableRule_aux_modify
  split
  · rfl
  · apply congrArg (Value.vec _)
    funext j
    induction j using Fin.cases <;> rfl

end

private structure interfaceTableRule_aux_job where
  n : ℕ
  r : ℕ
  k : ℕ
  Q : Matrix (Fin r) (Fin n) ℤ
  D : Box n
  parts : Fin k → Set (Fin n)
  T : Fin k → Finset (Fin n → ℤ)
  order : ∀ j, Fin (T j).card ≃ ↥(T j)
  small : k ≤ 3

namespace interfaceTableRule_aux_job

variable (J : interfaceTableRule_aux_job)

private def shore := ⋃ j, J.parts j

private def sizes (j : Fin J.k) := (J.T j).card

private def count := ∏ j, J.sizes j

private def choices : Fin J.count ≃ (∀ j, ↥(J.T j)) :=
  (interfaceTableRule_aux_digits J.sizes).trans (Equiv.piCongrRight J.order)

private def z (i : Fin J.count) (j : Fin J.k) := (J.choices i j).val

private def y (i : Fin J.count) := ∑ j, J.z i j

private def xi (i : Fin J.count) := ∑ j, J.Q *ᵥ J.z i j

private def keep (i : Fin J.count) := interfaceTableRule_aux_pass J.Q J.D J.shore (J.xi i)

private def entry (i : Fin J.count) := tableEntry J.Q J.D (J.y i)

private def request (i : Fin J.count) := interfaceTableRule_aux_request J.Q J.D J.shore (J.xi i)

private def dim := J.n + J.r + J.k + J.D.labels.m

private def work := J.dim + ∑ j, J.sizes j

private def children := Value.vec J.k fun j ↦
  .pair (.mask (J.parts j).toFinset) (tableData J.Q J.D (J.T j) (J.order j))

private def input := start (.pair (.integerMatrix J.Q) (.pair (.fractions J.D.y₀)
    (.pair (.integerVector J.D.profit) (.pair (.fixedTable J.D.labels.e) J.children))))

private def bits := J.dim + J.input.width

private def rows : ℕ → interfaceTableRule_aux_rows J.n
  | 0 => ⟨0,Fin.elim0⟩
  | k+1 => if h : k < J.count then
      if J.keep ⟨k,h⟩ then interfaceTableRule_aux_modify J.Q J.D (rows k) (J.y ⟨k,h⟩) else rows k
    else rows k

private def accepted (k : ℕ) : Set (Fin J.n → ℤ) :=
  {x | ∃ i : Fin J.count, i.val < k ∧ J.keep i ∧ x = J.y i}

private theorem acceptedFull : J.accepted J.count = Kept J.Q J.D J.shore J.T := by
  ext x
  constructor
  · rintro ⟨i,_,h,rfl⟩
    exact ⟨J.z i,fun j ↦ (J.choices i j).property,h,rfl,interfaceTableRule_aux_sum _ _ _⟩
  · rintro ⟨z,hz,h,rfl,_⟩
    obtain ⟨i,he⟩ := J.choices.surjective (fun j ↦ ⟨z j,hz j⟩)
    have eq : J.z i = z := funext fun j ↦ congrArg Subtype.val (congrFun he j)
    exact ⟨i,i.isLt,by unfold keep xi;rw [eq];exact h,by rw [y,eq]⟩

private theorem acceptedNext (i : Fin J.count) : J.accepted (i.val+1) =
    if J.keep i then insert (J.y i) (J.accepted i.val) else J.accepted i.val := by
  ext x
  have e : x ∈ J.accepted (i.val+1) ↔
      (J.keep i ∧ x = J.y i) ∨ x ∈ J.accepted i.val := by
    constructor
    · rintro ⟨j,h,q,rfl⟩
      by_cases g : j = i
      · subst j;exact .inl ⟨q,rfl⟩
      · exact .inr ⟨j,by omega,q,rfl⟩
    · rintro (⟨h,rfl⟩ | ⟨j,h,q,rfl⟩)
      · exact ⟨i,by omega,h,rfl⟩
      · exact ⟨j,by omega,q,rfl⟩
  by_cases h : J.keep i <;> simp [e,h]

private theorem next (i : Fin J.count) : J.rows (i.val+1) =
    if J.keep i then interfaceTableRule_aux_modify J.Q J.D (J.rows i.val) (J.y i) else J.rows i.val := by
  rw [rows,dite_eq_left i.isLt]

private theorem invariant (k : ℕ) (le : k ≤ J.count) :
    interfaceTableRule_aux_unique J.Q J.D (J.rows k) ∧ (J.rows k).len ≤ k ∧
      Best J.Q J.D (J.accepted k) (J.rows k).set := by
  induction k with
  | zero =>
    refine ⟨fun i ↦ Fin.elim0 i,le_rfl,?_⟩
    have e : (J.rows 0).set = ∅ := by
      ext x
      rw [interfaceTableRule_aux_rows.mem]; simp [rows]
    rw [e];simp [Best,accepted]
  | succ k ih =>
    let i : Fin J.count := ⟨k,le⟩
    obtain ⟨u,b,h⟩ := ih (by omega)
    rw [J.next i,J.acceptedNext i]
    split
    · obtain ⟨u',b',g⟩ := interfaceTableRule_aux_modifySpec _ _ _ (J.y i) u
      exact ⟨u',b'.trans (Nat.succ_le_succ b),interfaceTableRule_aux_transfer _ _ _ _ _ _ h g⟩
    · exact ⟨u,b.trans (Nat.le_succ _),h⟩

private theorem rowCode (k : ℕ) :
    ∃ e, tableData J.Q J.D (J.rows k).set e = interfaceTableRule_aux_rows.code J.Q J.D (J.rows k) := by
  by_cases h : k ≤ J.count
  · exact interfaceTableRule_aux_encode _ _ _ (J.invariant k h).1
  have eq (a : ℕ) (e : J.count ≤ a) : J.rows a = J.rows J.count := by
    induction a, e using Nat.le_induction with
    | base => rfl
    | succ a e ih => rw [rows,dite_eq_right (not_lt.mpr e),ih]
  rw [eq k (by omega)]
  exact interfaceTableRule_aux_encode _ _ _ (J.invariant _ le_rfl).1

private def state (k : ℕ) := interfaceTableRule_aux_rows.code J.Q J.D (J.rows k)

private def data (i : Fin J.count) := start (.pair (.integerVector J.D.profit)
  (.pair (J.state i.val) (J.entry i)))

private theorem prefixBound (k : ℕ) : interfaceTableRule_aux_prefix J.sizes k ≤ (J.work+1)^3 := by
  let s := Finset.univ.filter (fun j : Fin J.k ↦ j.val < k)
  have b : ∀ i, J.sizes i ≤ J.work := fun i ↦
    (Finset.single_le_sum (f:=J.sizes) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans
      (Nat.le_add_left _ _)
  have h : s.card ≤ 3 := (Finset.card_le_univ _).trans (by simpa using J.small)
  calc
    _ ≤ ∏ _i ∈ s, (J.work+1) := Finset.prod_le_prod fun i _ ↦ (b i).trans (Nat.le_succ _)
    _ ≤ _ := by rw [Finset.prod_const];exact Nat.pow_le_pow_right (by omega) h

end interfaceTableRule_aux_job

namespace interfaceTableRule_aux_job

open GroupSFM GroupConstrainedIP.Certificates

private abbrev step := Steps count

private abbrev N (i : step) := i.1.work

private abbrev B (i : step) := i.1.bits

private abbrev src (i : step) := Value.pair i.1.input (.idx i.2.val)

private abbrev pre (i : step) := Value.pair i.1.input (.pair (.idx i.2.val) (i.1.state i.2.val))

private theorem tn : Time work (fun i ↦ i.n) := Small.base.mono fun i ↦ by unfold work dim; omega

private theorem tr : Time work (fun i ↦ i.r) := Small.base.mono fun i ↦ by unfold work dim; omega

private theorem tk : Time work k := Small.base.mono fun i ↦ by unfold work dim; omega

private theorem tm : Time work (fun i ↦ i.D.labels.m) :=
  Small.base.mono fun i ↦ by unfold work dim; omega

private theorem bn : Time bits (fun i ↦ i.n) := Small.base.mono fun i ↦ by unfold bits dim; omega

private theorem br : Time bits (fun i ↦ i.r) := Small.base.mono fun i ↦ by unfold bits dim; omega

private theorem bk : Time bits k := Small.base.mono fun i ↦ by unfold bits dim; omega

private theorem bm : Time bits (fun i ↦ i.D.labels.m) :=
  Small.base.mono fun i ↦ by unfold bits dim; omega

private theorem total : Time work count :=
  (((show Time work work from Small.base).add (.const 1)).pow 3).mono fun i ↦
    by simpa only [count,interfaceTableRule_aux_full] using i.prefixBound i.k

private theorem tableWords {Ω : Type*} {b : Ω → ℕ} {G : ∀ i, Labelling.{0} (b i)}
    {l : Ω → ℕ} (t : Time l (fun i ↦ (G i).m)) :
    Time l (fun i ↦ (Value.fixedTable (G i).e).words) :=
  WordCost.vec t (WordCost.vec (t.pull Sigma.fst) (WordCost.index ((t.pull Sigma.fst).pull Sigma.fst)))

private theorem inputSize : interfaceTableRule_aux_S work bits input := by
  have ts : Time (fun i : Steps k ↦ i.1.work) (fun i ↦ i.1.sizes i.2) := by
    apply Small.base.mono
    exact fun i ↦ (Finset.single_le_sum (f:=i.1.sizes) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_univ i.2)).trans (Nat.le_add_left _ _)
  refine ⟨WordCost.pair (.const 4) (WordCost.pair
    (WordCost.vec tr (WordCost.vec (tn.pull Sigma.fst) (.const 1))) (WordCost.pair
      (WordCost.fractions tn) (WordCost.pair (WordCost.vec tn (.const 1))
        (WordCost.pair (tableWords (G:=fun i : interfaceTableRule_aux_job ↦ i.D.labels) tm)
          (WordCost.vec tk (WordCost.pair (WordCost.vec (tn.pull Sigma.fst) (.const 1))
            (WordCost.vec ts ?_))))))),Small.base.mono fun _ ↦ Nat.le_add_left _ _⟩
  exact WordCost.pair (WordCost.pair (WordCost.vec ((tr.pull Sigma.fst).pull Sigma.fst) (.const 1))
    (WordCost.index ((tm.pull Sigma.fst).pull Sigma.fst)))
    (WordCost.vec ((tn.pull Sigma.fst).pull Sigma.fst) (.const 1))

private theorem sizesCode : interfaceTableRule_aux_R work bits input
    (fun i ↦ .vec i.k (fun j ↦ .idx (i.sizes j))) := by
  have a := (interfaceTableRule_aux_arg inputSize).snd.snd.snd.snd.snd
  refine a.len.vec fun w f j ↦ ?_
  exact ((a.lift (π:=Sigma.fst) f).get (j:=fun i : Steps k ↦ i.2) j).snd.len

private theorem countCode : interfaceTableRule_aux_R work bits input (fun i ↦ .idx i.count) :=
  ((interfaceTableRule_aux_arg inputSize).fst.fst.product sizesCode sizesCode.len (fun _ ↦ le_rfl)
    (((show Time work work from Small.base).add (.const 1)).pow 3) prefixBound).congr fun i ↦
      congrArg Value.idx (interfaceTableRule_aux_full i.sizes)

private theorem initCode : interfaceTableRule_aux_R work bits input (fun i ↦ i.state 0) := by
  have a := (interfaceTableRule_aux_arg inputSize).fst.fst
  have z : interfaceTableRule_aux_R work bits input (fun _ ↦ .idx 0) := a.sub a
  apply z.vec
  intro u f j
  have e : IsEmpty (Steps (fun _ : interfaceTableRule_aux_job ↦ 0)) := ⟨fun i ↦ Fin.elim0 i.2⟩
  exact j.congr fun i ↦ (e.false i).elim

private theorem sourceSize : interfaceTableRule_aux_S N B src :=
  (inputSize.pull Sigma.fst).pair (interfaceTableRule_aux_S.steps total)

private theorem choiceCode : interfaceTableRule_aux_R N B src (fun i ↦ .vec i.1.k fun j ↦
    .pair (.mask (i.1.parts j).toFinset) (tableEntry i.1.Q i.1.D (i.1.z i.2 j))) := by
  have inp := interfaceTableRule_aux_arg sourceSize
  have sizes := inp.fst.comp (sizesCode.pull Sigma.fst)
  have children := inp.fst.snd.snd.snd.snd.snd
  refine sizes.len.vec ?_
  intro u f j
  let A := Steps (fun i : step ↦ i.1.k)
  let π := fun i : A ↦ i.1
  have row := (children.lift (π:=π) f).get (j:=fun i : A ↦ i.2) j
  have pick := interfaceTableRule_aux_R.digit (a:=fun i : A ↦ i.1.1.sizes) (v:=fun i ↦ i.1.2)
    (j:=fun i ↦ i.2) (inp.fst.fst.fst.lift (π:=π) f) (sizes.lift (π:=π) f)
    (inp.snd.lift (π:=π) f) j (total.pull fun i : A ↦ i.1.1)
  exact row.fst.pair (row.snd.get (j:=fun i : A ↦ interfaceTableRule_aux_digit i.1.1.sizes i.1.2 i.2) pick)

set_option maxHeartbeats 1000000 in
private theorem combined : interfaceTableRule_aux_R N B src (fun i ↦
    .pair (.mask i.1.shore.toFinset) (i.1.entry i.2)) := by
  have h := (interfaceTableRule_aux_arg sourceSize).fst
  have data := h.snd.fst.pair (h.snd.snd.snd.fst.pair (h.snd.snd.snd.snd.fst.pair choiceCode))
  have hn : Time B (fun i ↦ i.1.n) := bn.pull Sigma.fst
  have hr : Time B (fun i ↦ i.1.r) := br.pull Sigma.fst
  have hk : Time B (fun i ↦ i.1.k) := bk.pull Sigma.fst
  have hm : Time B (fun i ↦ i.1.D.labels.m) := bm.pull Sigma.fst
  refine h.fst.small data ?_ ?_
  · refine WordCost.pair (WordCost.vec hr (WordCost.vec (hn.pull Sigma.fst) (.const 1)))
      (WordCost.pair (WordCost.vec hn (.const 1))
        (WordCost.pair (tableWords (G:=fun i : step ↦ i.1.D.labels) hm)
          (WordCost.vec hk (WordCost.pair (WordCost.vec (hn.pull Sigma.fst) (.const 1)) ?_))))
    exact WordCost.pair (WordCost.pair (WordCost.vec (hr.pull Sigma.fst) (.const 1))
      (WordCost.index (hm.pull Sigma.fst))) (WordCost.vec (hn.pull Sigma.fst) (.const 1))
  · intro E a
    refine (interfaceTableRule_aux_combine (Ω:=step) (n:=fun i ↦ i.1.n) (r:=fun i ↦ i.1.r)
      (k:=fun i ↦ i.1.k) (Q:=fun i ↦ i.1.Q) (D:=fun i ↦ i.1.D) (parts:=fun i ↦ i.1.parts)
      (z:=fun i ↦ i.1.z i.2) a.fst a.snd.fst a.snd.snd.fst a.snd.snd.snd).congr ?_
    intro i
    refine congrArg₂ Value.pair (congrArg Value.mask ?_) rfl
    exact congrArg (@Set.toFinset _ i.1.shore) (Subsingleton.elim _ _)

private theorem makeRequest : interfaceTableRule_aux_R N B src (fun i ↦ start (i.1.request i.2)) := by
  have h := (interfaceTableRule_aux_arg sourceSize).fst
  refine h.fst.pair (h.snd.fst.pair (combined.fst.pair (h.snd.snd.fst.pair ?_)))
  exact combined.snd.fst.fst.congr fun i ↦ congrArg Value.integerVector
    (congrArg Prod.fst (interfaceTableRule_aux_sum i.1.Q i.1.D (i.1.z i.2)))

end interfaceTableRule_aux_job

namespace interfaceTableRule_aux_job

open GroupSFM GroupConstrainedIP.Certificates

private theorem stateSize : interfaceTableRule_aux_S N B (fun i ↦ i.1.state i.2.val) := by
  have h : Time N (fun i ↦ (i.1.rows i.2.val).len) :=
    (total.pull Sigma.fst).mono fun i ↦ (i.1.invariant _ i.2.isLt.le).2.1.trans i.2.isLt.le
  have fit := combined.snd.size
  have words := Small.sup (N:=work) (P:=fun _ _ ↦ True)
    (f:=fun i j ↦ (i.entry j).words) fit.1
  have width := Small.sup (N:=bits) (P:=fun _ _ ↦ True)
    (f:=fun i j ↦ (i.entry j).width) fit.2
  have fromChoice (i : step) (j : Fin (i.1.rows i.2.val).len) :
      ∃ k, (i.1.rows i.2.val).val j = i.1.y k := by
    obtain ⟨k,_,_,e⟩ := (i.1.invariant _ i.2.isLt.le).2.2.1
      (((i.1.rows i.2.val).mem _).mpr ⟨j,rfl⟩)
    exact ⟨k,e⟩
  refine ⟨WordCost.vec h ?_,(width.pull Sigma.fst).mono ?_⟩
  · refine (words.pull fun i : Steps (fun i : step ↦ (i.1.rows i.2.val).len) ↦ i.1.1).mono ?_
    intro i
    obtain ⟨k,e⟩ := fromChoice i.1 i.2
    dsimp only
    rw [e]
    exact Finset.le_sup (f:=fun j ↦ (i.1.1.entry j).words) (Finset.mem_univ k)
  · intro i
    unfold state interfaceTableRule_aux_rows.code
    rw [Value.width]
    refine Finset.sup_le fun j _ ↦ ?_
    obtain ⟨k,e⟩ := fromChoice i j
    rw [e]
    exact Finset.le_sup (f:=fun j ↦ (i.1.entry j).width) (Finset.mem_univ k)

private theorem prepareCode : interfaceTableRule_aux_R N B pre (fun i ↦ .pair (start (i.1.request i.2)) (i.1.data i.2)) := by
  have a := interfaceTableRule_aux_arg (sourceSize.fst.pair (sourceSize.snd.pair stateSize))
  have old := a.snd.snd
  have inp := a.fst.pair a.snd.fst
  exact (inp.comp makeRequest).pair (a.fst.fst.pair
    (a.fst.snd.snd.snd.fst.pair (old.pair (inp.comp combined.snd))))

private theorem testCode : interfaceTableRule_aux_R N B (fun i ↦ start (i.1.request i.2))
    (fun i ↦ .bit (decide (i.1.keep i.2))) := by
  have size := makeRequest.size.snd
  have hn : Time B (fun i ↦ i.1.n) := bn.pull Sigma.fst
  have hr : Time B (fun i ↦ i.1.r) := br.pull Sigma.fst
  have w : Time B (fun i ↦ (i.1.request i.2).words) :=
    WordCost.pair (WordCost.vec hr (WordCost.vec (hn.pull Sigma.fst) (.const 1)))
      (WordCost.pair (WordCost.vec hn (.const 1))
        (WordCost.pair (WordCost.fractions hn) (WordCost.vec hr (.const 1))))
  exact interfaceTableRule_aux_sim size.1 w size Small.base (interfaceTableRule_aux_test (Q:=fun i : step ↦ i.1.Q)
    (D:=fun i ↦ i.1.D) (S:=fun i ↦ i.1.shore) (ξ:=fun i ↦ i.1.xi i.2) (Run.arg _))

private theorem storeCode : interfaceTableRule_aux_R N B (fun i ↦ .pair (.bit (decide (i.1.keep i.2))) (i.1.data i.2))
    (fun i ↦ i.1.state (i.2.val+1)) := by
  have a := interfaceTableRule_aux_arg (testCode.size.pair prepareCode.size.snd)
  have z := a.snd.snd.snd
  have insert := interfaceTableRule_aux_insert (Ω:=step) (n:=fun i ↦ i.1.n) (r:=fun i ↦ i.1.r)
    (N:=N) (B:=B) (D:=fun i : step ↦ i.1.D) (Q:=fun i ↦ i.1.Q)
    (v:=fun i ↦ i.1.rows i.2.val) (y:=fun i ↦ i.1.y i.2)
    (bn.pull Sigma.fst) (br.pull Sigma.fst) (bm.pull Sigma.fst) a.snd.fst a.snd.snd.fst z.fst z.snd
  refine (a.fst.ite insert z.fst).congr fun i ↦ ?_
  unfold state
  rw [i.1.next i.2]
  split <;> rfl

private theorem run : ∃ (p : TableProgram) (d e : ℕ),
    ∀ i : interfaceTableRule_aux_job, TableRun i.Q i.D p d e i.shore i.parts i.T i.order := by
  have f := prepareCode.size
  have g := testCode.size
  obtain ⟨pc,ac,ec,fc⟩ := countCode
  obtain ⟨pi,ai,ei,fi⟩ := initCode
  obtain ⟨pp,ap,ep,fp⟩ := prepareCode
  obtain ⟨pt,at',et,ft⟩ := testCode
  obtain ⟨ps,as',es,fs⟩ := storeCode
  let p : TableProgram := ⟨pc,pi,pp,pt,ps⟩
  have h := ((interfaceTableRule_aux_Fit.step f f.fst).join ft).pair (interfaceTableRule_aux_Fit.step f f.snd) g f.snd
  let check := fun i : step ↦ ((Cost.step (.pair (start (i.1.request i.2)) (i.1.data i.2))
    (start (i.1.request i.2))).join (at' i)).pair
    (Cost.step (.pair (start (i.1.request i.2)) (i.1.data i.2)) (i.1.data i.2))
    (.bit (decide (i.1.keep i.2))) (i.1.data i.2)
  let stepCost (i : step) := (ap i).join ((check i).join (as' i))
  have all := fc.join (fi.join ((fp.join (h.join fs)).many total))
  obtain ⟨d,hd⟩ := all.2.1.bound
  obtain ⟨e,he⟩ := all.2.2.bound
  refine ⟨p,d,e,fun i ↦ ?_⟩
  choose order repr using i.rowCode
  refine ⟨i.choices,fun j ↦ (i.rows j).set,order,ac i,ai i,fun j ↦ stepCost ⟨i,j⟩,
    ec i,?_,?_,?_,all.1 i,hd i,he i,?_⟩
  · rw [repr]
    exact ei i
  · ext x
    rw [interfaceTableRule_aux_rows.mem]
    simp [rows]
  · intro j
    refine ⟨ap ⟨i,j⟩,check ⟨i,j⟩,as' ⟨i,j⟩,decide (i.keep j),?_,?_,?_,?_,rfl,?_⟩
    · rw [repr]
      exact ep ⟨i,j⟩
    · rw [repr]
      exact Program.Exec.pair
        (.comp (.code (.rational (.prim rfl))) (et ⟨i,j⟩)) (.code (.rational (.prim rfl)))
    · exact decide_eq_true_iff
    · rw [repr,repr]
      exact es ⟨i,j⟩
    · simp only [decide_eq_true_eq]
      rw [i.next j]
      split
      · exact (interfaceTableRule_aux_modifySpec _ _ _ _ (i.invariant j.val j.isLt.le).1).2.2
      · rfl
  · rw [← acceptedFull]
    exact (i.invariant _ le_rfl).2.2

end interfaceTableRule_aux_job

/-- Lemma 4.1 (Interface table rule). For at most three parts, any best table of kept
concatenations is an interface table of S. Finite best child tables suffice even with infinite
endpoints. One program handles every child ordering with one completion test per choice. -/
theorem interfaceTableRule :
    ∃ (p : Interface.TableProgram) (d e : ℕ), ∀ {n r k : ℕ} (L : RationalSpace (Fin n))
      (B : Box n) (Q : Matrix (Fin r) (Fin n) ℤ) (S : Set (Fin n))
      (parts : Fin k → Set (Fin n)) (T : Fin k → Finset (Fin n → ℤ)),
      kernel Q = L → r ≤ n → k ≤ 3 →
      (Pairwise fun i j ↦ Disjoint (parts i) (parts j)) → (⋃ j, parts j) = S →
      (∀ j, Interface.Best Q B (Interface.Points B L (parts j)) (T j)) →
      let kept := Interface.Kept Q B S T
      (∃ table, Interface.Best Q B kept table) ∧
      (∀ table, Interface.Best Q B kept table →
        Interface.Best Q B (Interface.Points B L S) table) ∧
      ∀ order, Interface.TableRun Q B p d e S parts T order := by
  obtain ⟨p,d,e,hp⟩ := interfaceTableRule_aux_job.run
  refine ⟨p,d,e,?_⟩
  intro n r k L B Q S parts T ker hr hk disj cover best
  have h := interfaceTableRule_aux_math L B Q ker hr S parts hk disj cover T best
  subst S
  exact ⟨h.1,h.2,fun order ↦ hp ⟨n,r,k,Q,B,parts,T,order,hk⟩⟩

end GroupOptimization.DeltaModularIP
end
