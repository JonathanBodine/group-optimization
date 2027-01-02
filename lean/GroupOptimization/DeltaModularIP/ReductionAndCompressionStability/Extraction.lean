import GroupOptimization.DeltaModularIP.ReductionAndCompressionStability.ExtractionHelpers
import GroupOptimization.DeltaModularIP.ReductionAndCompressionStability.PinsImposeMarks

noncomputable section

namespace GroupOptimization.DeltaModularIP.Reduction

open Module Function
open GroupOptimization.DeltaModularIP renaming pin → cleared
open scoped Classical

variable {E C F T : Type}

/-! ## Statements -/

open Shared

private theorem extraction_aux_one {x : ZMod 2} (h : x ≠ 0) : x = 1 :=
  (by decide : ∀ a : ZMod 2, a ≠ 0 → a = 1) x h

private def extraction_aux_hit {D : Device E} (N : NormalForm D) (e : E) (p : N.P) :=
  N.σ e (Pi.single p 1) ≠ 0

private theorem extraction_aux_eval [Fintype E] {D : Device E} {N : NormalForm D}
    {e : E} {x y : N.P → ZMod 2}
    (agree : ∀ p, extraction_aux_hit N e p → x p = y p) : N.σ e x = N.σ e y := by
  have expand (t : N.P → ZMod 2) : (∑ p, t p • Pi.single p (1 : ZMod 2)) = t := by
    funext p
    rw [Finset.sum_apply, Finset.sum_eq_single p]
    · simp
    · intro q _ ne
      simp [Pi.single_eq_of_ne ne.symm]
    · simp
  rw [← expand x, ← expand y, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro p _
  by_cases h : extraction_aux_hit N e p
  · rw [agree p h]
  have zero : N.σ e (Pi.single p 1) = 0 := not_ne_iff.mp h
  simp [zero]

/-- Private bits at distance at most n from a bit of color a, using neutral rows. -/
private def extraction_aux_reach {D : Device E} (N : NormalForm D) (a : InputForm) :
    ℕ → N.P → Prop
  | 0, p => ∃ e, N.α e = a ∧ extraction_aux_hit N e p
  | n + 1, p => extraction_aux_reach N a n p ∨
      ∃ d q, N.α d = 0 ∧ extraction_aux_hit N d q ∧ extraction_aux_reach N a n q ∧
        extraction_aux_hit N d p

/-- Along a shortest path the neutral linking equations leave one private bit. -/
private theorem extraction_aux_path [Fintype E] {D : Device E} (N : NormalForm D)
    (a : InputForm) (n : ℕ) (e : E) (p : N.P)
    (hp : extraction_aux_reach N a n p) (hit : extraction_aux_hit N e p)
    (short : ∀ m q, extraction_aux_reach N a m q → extraction_aux_hit N e q → n ≤ m) :
    ∃ (l : E) (Q : Set E) (t : N.P → ZMod 2), N.α l = a ∧ (∀ d ∈ Q, N.α d = 0) ∧
      (∀ d ∈ insert l Q, ∀ q, extraction_aux_hit N d q → extraction_aux_reach N a n q) ∧
      (∀ q, t q ≠ 0 → extraction_aux_reach N a n q) ∧ N.σ l t = 1 ∧ N.σ e t = 1 ∧
      (∀ d ∈ Q, N.σ d t = 0) ∧ ∀ u : N.P → ZMod 2, (∀ q, t q = 0 → u q = 0) →
        (∀ d ∈ Q, N.σ d u = 0) → u = N.σ l u • t := by
  induction n generalizing e p with
  | zero =>
    obtain ⟨l, h, hl⟩ := hp
    refine ⟨l, ∅, Pi.single p 1, h, by simp, ?_, ?_, extraction_aux_one hl,
      extraction_aux_one hit, by simp, ?_⟩
    · simp only [Set.mem_insert_iff, Set.mem_empty_iff_false, or_false, forall_eq]
      exact fun q hq ↦ ⟨l, h, hq⟩
    · intro q hq
      by_cases eq : q = p
      · exact eq.symm ▸ (show extraction_aux_reach N a 0 p from ⟨l, h, hl⟩)
      exact (hq (Pi.single_eq_of_ne eq _)).elim
    intro u off _
    have hu : u = u p • Pi.single p (1 : ZMod 2) := by
      funext q
      by_cases eq : q = p
      · simp [eq]
      simp [Pi.single_eq_of_ne eq, off q (Pi.single_eq_of_ne eq _)]
    have val : N.σ l u = u p := by
      conv => lhs; rw [hu, map_smul, extraction_aux_one hl, smul_eq_mul, mul_one]
    rw [val]
    exact hu
  | succ n ih =>
    have far : ¬ extraction_aux_reach N a n p := fun h ↦ Nat.not_succ_le_self n (short n p h hit)
    obtain ⟨d, q, hd, hq, reach, link⟩ := (show extraction_aux_reach N a n p ∨ _ from hp).resolve_left far
    obtain ⟨l, Q, t, hl, zero, bound, inside, left, right, pins, unique⟩ :=
      ih d q reach hq fun m r hr hr' ↦ Nat.le_of_succ_le_succ
        (short (m+1) p (.inr ⟨d, r, hd, hr', hr, link⟩) hit)
    let v : N.P → ZMod 2 := Pi.single p 1
    have vp : v p = 1 := Pi.single_eq_same _ _
    have old (i) (hi : i ∈ insert l Q) : N.σ i v = 0 :=
      by_contra fun ne ↦ far (bound i hi p ne)
    have last : N.σ e t = 0 := by
      refine (extraction_aux_eval (y := 0) fun r hr ↦ ?_).trans (map_zero _)
      exact by_contra fun ne ↦ Nat.not_succ_le_self n (short n r (inside r ne) hr)
    have dv : N.σ d v = 1 := extraction_aux_one link
    refine ⟨l, insert d Q, t + v, hl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rintro i (rfl | hi)
      · exact hd
      exact zero i hi
    · rintro i (rfl | rfl | hi) r hr
      · exact .inl (bound _ (.inl rfl) r hr)
      · exact .inr ⟨_, q, hd, hq, reach, hr⟩
      exact .inl (bound _ (.inr hi) r hr)
    · intro r hr
      by_cases eq : r = p
      · exact eq.symm ▸ hp
      exact .inl (inside r (by simpa [v, Pi.single_eq_of_ne eq] using hr))
    · rw [map_add, left, old _ (.inl rfl), add_zero]
    · rw [map_add, last, zero_add]; exact extraction_aux_one hit
    · rintro i (rfl | hi)
      · rw [map_add, right, dv, CharTwo.add_self_eq_zero]
      rw [map_add, pins i hi, old i (.inr hi), add_zero]
    intro u off pin
    let w := u - u p • v
    have val (i) (hi : i ∈ insert l Q) : N.σ i w = N.σ i u := by
      simp [w, old i hi]
    have eq : w = N.σ l u • t := by
      rw [← val l (.inl rfl)]
      apply unique
      · intro r hr
        by_cases same : r = p
        · simp [w, same, vp]
        have vz : v r = 0 := Pi.single_eq_of_ne same _
        simp [w, vz, off r (by simp [hr, vz])]
      exact fun i hi ↦ (val i (.inr hi)).trans (pin i (.inr hi))
    have eq' : u = N.σ l u • t + u p • v := sub_eq_iff_eq_add.mp eq
    have scalar : N.σ l u = u p := by
      have h := congrArg (N.σ d) eq'
      rw [pin d (.inl rfl), map_add, map_smul, map_smul, right, dv,
        smul_eq_mul, smul_eq_mul, mul_one, mul_one] at h
      exact add_right_cancel (h.symm.trans (CharTwo.add_self_eq_zero _).symm)
    rw [smul_add, scalar]
    rwa [scalar] at eq'

private theorem extraction_aux_star [Fintype E] {D : Device E} (N : NormalForm D)
    {a b : InputForm} (ha : a ≠ 0) (hb : b ≠ 0) (ne : a ≠ b)
    (mixed : ∃ n e p, N.α e = b ∧ extraction_aux_reach N a n p ∧ extraction_aux_hit N e p) :
    a + b ∈ D.marks ∧ ∃ Q : Set E, (∀ e ∈ Q, e ∈ N.P ∨ N.α e = 0) ∧
      (∀ z, (fiber D Q z).Nonempty) ∧ StarMinor D Q := by
  obtain ⟨e, p, he, hp, hit⟩ := Nat.find_spec mixed
  obtain ⟨l, Q, t, hl, zero, _, _, left, right, pins, unique⟩ :=
    extraction_aux_path N a _ e p hp hit fun m q hq h ↦
      Nat.find_min' mixed ⟨e, q, he, hq, h⟩
  obtain ⟨r, hr⟩ : ∃ r, t r ≠ 0 := by
    by_contra! h
    rw [show t = 0 from funext h, map_zero] at left
    exact zero_ne_one left
  let R := Q ∪ {i | ∃ q : N.P, q.val = i ∧ t q = 0}
  have neutral : ∀ i ∈ R, N.α i = 0 := by
    rintro i (hi | ⟨q, rfl, _⟩)
    · exact zero i hi
    exact N.inputZero q
  have van : ∀ i ∈ R, N.σ i t = 0 := by
    rintro i (hi | ⟨q, rfl, hq⟩)
    · exact pins i hi
    exact (N.inverse q _).trans hq
  have build (z : Input) (c : ZMod 2) : ∃ x ∈ fiber D R z,
      x l = a z + c ∧ x e = b z + c ∧ x r = c := by
    refine ⟨fun i ↦ N.α i z + N.σ i (c • t), ⟨(N.readings z _).mpr ⟨c • t, fun _ ↦ rfl⟩,
      fun i hi ↦ ?_⟩, ?_⟩
    · simp [neutral i hi, van i hi]
    simp [hl, he, left, right, N.inputZero, N.inverse, extraction_aux_one hr]
  have read (z) (x) (hx : x ∈ fiber D R z) : ∃ c, x l = a z + c ∧
      x e = b z + c ∧ x r = c := by
    obtain ⟨u, eq⟩ := (N.readings z x).mp hx.1
    have kill (i) (hi : i ∈ R) : N.σ i u = 0 := by
      simpa [eq, neutral i hi] using hx.2 i hi
    have hu := unique u (fun q hq ↦ (N.inverse q u).symm.trans
      (kill q (.inr ⟨q, rfl, hq⟩))) (fun i hi ↦ kill i (.inl hi))
    refine ⟨N.σ l u, ?_⟩
    rw [eq, eq, eq, hu, map_smul, map_smul, map_smul, hl, he, left, right, N.inputZero,
      N.inverse, extraction_aux_one hr]
    simp
  have sum : a + b ∈ D.marks := by
    refine ⟨fun h ↦ ne (add_right_cancel (h.trans (extraction_aux_add b).symm)),
      insert l (insert e R), fun z ↦ ?_⟩
    rw [LinearMap.add_apply]
    constructor
    · intro h
      obtain ⟨x, hx, x₁, x₂, _⟩ := build z (b z)
      refine ⟨x, hx.1, ?_⟩
      rintro i (rfl | rfl | hi)
      · exact x₁.trans h
      · exact x₂.trans (CharTwo.add_self_eq_zero _)
      exact hx.2 i hi
    rintro ⟨x, hx, pin⟩
    obtain ⟨c, h, k, _⟩ := read z x ⟨hx, fun i hi ↦ pin i (.inr (.inr hi))⟩
    have eq : a z = b z := add_right_cancel (h.symm.trans ((pin l (.inl rfl)).trans
      ((pin e (.inr (.inl rfl))).symm.trans k)))
    rw [eq, CharTwo.add_self_eq_zero]
  have lne : l ≠ e := fun h ↦ ne (hl.symm.trans ((congrArg N.α h).trans he))
  have lnr : l ≠ r.val := fun h ↦ ha (hl.symm.trans ((congrArg N.α h).trans (N.inputZero r)))
  have enr : e ≠ r.val := fun h ↦ hb (he.symm.trans ((congrArg N.α h).trans (N.inputZero r)))
  let s : Fin 3 ↪ E := ⟨![l, e, r.val], by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [lne, lne.symm, lnr, lnr.symm, enr, enr.symm]⟩
  refine ⟨sum, R, fun i hi ↦ .inr (neutral i hi), fun z ↦ ?_, a, b, s, ne, ?_, ?_, fun z ↦ ?_⟩
  · obtain ⟨x, hx, _⟩ := build z 0
    exact ⟨x, hx⟩
  · have mark := (pinsImposeMarks D N).2.1
    ext j
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro hj
      exact (extraction_aux_four ha hb ne j).resolve_left hj.1
    rintro (rfl | rfl | rfl)
    · exact hl ▸ mark l (hl.symm ▸ ha)
    · exact he ▸ mark e (he.symm ▸ hb)
    exact sum
  · apply Set.disjoint_left.mpr
    rintro _ hi ⟨i, rfl⟩
    fin_cases i
    · exact ha (hl.symm.trans (neutral l hi))
    · exact hb (he.symm.trans (neutral e hi))
    exact hr ((N.inverse r t).symm.trans (van r hi))
  apply Set.Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨c, h, k, w⟩ := read _ x hx
    exact ⟨c, funext fun i ↦ by fin_cases i; exact h.symm; exact k.symm; exact w.symm⟩
  rintro _ ⟨c, rfl⟩
  obtain ⟨x, hx, h, k, w⟩ := build z c
  exact ⟨x, hx, funext fun i ↦ by fin_cases i; exact h; exact k; exact w⟩

private theorem extraction_aux_factors [Fintype E] {D : Device E} (N : NormalForm D)
    {a b : InputForm} (ha : a ≠ 0) (_hb : b ≠ 0) (ne : a ≠ b)
    (parts : ∀ e, N.α e = 0 ∨ N.α e = a ∨ N.α e = b)
    (apart : ¬∃ n e p, N.α e = b ∧ extraction_aux_reach N a n p ∧ extraction_aux_hit N e p) :
    ∃ A : Set E, Factor N a A ∧ Factor N b Aᶜ ∧ ProductOfFactors D a b A := by
  let A := {e | N.α e = a ∨ ∃ n p, extraction_aux_reach N a n p ∧ extraction_aux_hit N e p}
  have mem (p : N.P) : p.val ∈ A ↔ ∃ n, extraction_aux_reach N a n p := by
    constructor
    · rintro (h | ⟨n, q, hq, hit⟩)
      · exact (ha (h.symm.trans (N.inputZero p))).elim
      have same : p = q := by
        by_contra h
        exact hit ((N.inverse p _).trans (Pi.single_eq_of_ne h _))
      exact ⟨n, same.symm ▸ hq⟩
    rintro ⟨n, h⟩
    exact .inr ⟨n, p, h, by simp [extraction_aux_hit, N.inverse]⟩
  have left : Factor N a A := by
    intro z z' t t' equal eq e he
    have na : N.α e ≠ b := by
      intro h
      rcases he with h' | ⟨n, p, reach, hit⟩
      · exact ne (h'.symm.trans h)
      exact apart ⟨n, e, p, h, reach, hit⟩
    have choice : N.α e = 0 ∨ N.α e = a := (or_assoc.symm.mp (parts e)).resolve_right na
    apply congrArg₂ (· + ·)
    · rcases choice with h | h <;> simp [h, equal]
    apply extraction_aux_eval
    intro p hit
    apply eq p
    apply (mem p).mpr
    rcases choice with h | h
    · obtain ⟨n, q, hq, link⟩ := Or.resolve_left he (fun k ↦ ha (k.symm.trans h))
      exact ⟨n+1, .inr ⟨e, q, h, link, hq, hit⟩⟩
    exact ⟨0, e, h, hit⟩
  have right : Factor N b Aᶜ := by
    intro z z' t t' equal eq e he
    apply congrArg₂ (· + ·)
    · rcases parts e with h | h | h
      · simp [h]
      · exact (he (.inl h)).elim
      simp [h, equal]
    apply extraction_aux_eval
    intro p hit
    apply eq p
    intro h
    obtain ⟨n, hp⟩ := (mem p).mp h
    exact he (.inr ⟨n, p, hp, hit⟩)
  refine ⟨A, left, right, fun z x ↦ ⟨fun h ↦ ⟨⟨z, x, h, rfl, Set.eqOn_refl _ _⟩,
    ⟨z, x, h, rfl, Set.eqOn_refl _ _⟩⟩, ?_⟩⟩
  rintro ⟨⟨u, y, hy, hu, fy⟩, ⟨v, w, hw, hv, fw⟩⟩
  obtain ⟨s, hs⟩ := (N.readings u y).mp hy
  obtain ⟨t, ht⟩ := (N.readings v w).mp hw
  let g : N.P → ZMod 2 := fun p ↦ if p.val ∈ A then s p else t p
  refine (N.readings z x).mpr ⟨g, fun e ↦ ?_⟩
  by_cases he : e ∈ A
  · exact (fy he).symm.trans ((hs e).trans (left u z s g hu
      (fun p h ↦ (ite_eq_left h).symm) e he))
  exact (fw he).symm.trans ((ht e).trans (right v z t g hv (fun p h ↦ (ite_eq_right h).symm) e he))

private theorem extraction_aux_no_sum {D : Device E} {a b : InputForm} {A : Set E}
    (ha : a ≠ 0) (hb : b ≠ 0) (product : ProductOfFactors D a b A) :
    a + b ∉ D.marks := by
  rintro ⟨nz, Q, cut⟩
  have some_one (f : InputForm) (hf : f ≠ 0) : ∃ z, f z = 1 := by
    by_contra! h
    exact hf (LinearMap.ext fun z ↦ by_contra fun ne ↦ h z (extraction_aux_one ne))
  obtain ⟨u, hu⟩ := some_one a ha
  obtain ⟨v, hv⟩ := some_one b hb
  obtain ⟨z, hz, kz⟩ : ∃ z, a z = 1 ∧ b z = 1 := by
    by_cases h : a v = 0
    · by_cases k : b u = 0
      · exact ⟨u + v, by simp [h, hu], by simp [k, hv]⟩
      exact ⟨u, hu, extraction_aux_one k⟩
    exact ⟨v, extraction_aux_one h, hv⟩
  obtain ⟨x, hx, pin⟩ := (cut z).mp (by rw [LinearMap.add_apply, hz, kz, CharTwo.add_self_eq_zero])
  apply nz
  apply LinearMap.ext
  intro w
  apply (cut w).mpr
  refine ⟨fun i ↦ if i ∈ A then a w * x i else b w * x i, (product w _).mpr ?_,
    fun i hi ↦ by simp [pin i hi]⟩
  exact ⟨⟨a w • z, a w • x, D.rel.smul_mem (a w) hx, by simp [hz],
    fun i hi ↦ (ite_eq_left hi).symm⟩, ⟨b w • z, b w • x, D.rel.smul_mem (b w) hx, by simp [kz],
    fun i hi ↦ (ite_eq_right hi).symm⟩⟩

private theorem extraction_aux_direct {D : Device E} (N : NormalForm D)
    (all : ∀ j : D.marks, ∃ e, N.α e = j.val) :
    (∀ z, (fiber D N.P z).Nonempty) ∧ DirectMinor D N.P := by
  choose f hf using all
  let g : D.marks ↪ E := ⟨f, fun j k h ↦ Subtype.ext
    ((hf j).symm.trans ((congrArg N.α h).trans (hf k)))⟩
  have read (z) : (fun i ↦ N.α i z) ∈ fiber D N.P z := by
    refine ⟨(N.readings _ _).mpr ⟨0, fun i ↦ by simp⟩, fun i hi ↦ ?_⟩
    change N.α i z = 0
    rw [show N.α i = 0 from N.inputZero ⟨i, hi⟩]; rfl
  refine ⟨fun z ↦ ⟨_, read z⟩, g, Set.disjoint_left.mpr ?_, fun z ↦ ?_⟩
  · rintro _ hi ⟨j, rfl⟩
    exact j.property.1 ((hf j).symm.trans (N.inputZero ⟨g j, hi⟩))
  apply Set.Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨t, eq⟩ := (N.readings z x).mp hx.1
    have ht : t = 0 := by
      funext p
      simpa [eq, N.inputZero, N.inverse] using hx.2 p p.property
    apply Set.mem_singleton_iff.mpr
    funext j
    change x (f j) = j.val z
    simp [eq, hf, ht]
  rintro _ rfl
  exact ⟨_, read z, funext fun j ↦ DFunLike.congr_fun (hf j) z⟩

private theorem extraction_aux_part [Fintype E] {D : Device E} (N : NormalForm D)
    {a j : InputForm} (hj : j ∈ D.marks) (ne : j ≠ a) :
    ∃ e, N.α e ≠ 0 ∧ N.α e ≠ a := by
  by_contra! h
  obtain ⟨Y, hY⟩ := (pinsImposeMarks D N).2.2.1 j hj
  have closed (X : Finset E) : ∑ e ∈ X, N.α e = 0 ∨ ∑ e ∈ X, N.α e = a := by
    induction X using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi]
      by_cases hz : N.α i = 0
      · simpa [hz] using ih
      rw [h i hz]
      rcases ih with ih | ih <;> simp [ih, extraction_aux_add]
  exact (closed Y).elim (fun eq ↦ hj.1 (hY.symm.trans eq)) (fun eq ↦ ne (hY.symm.trans eq))

/-- Claim B.N (Extraction). In Theorem 6.11(1) use the normal form of a
device. Pins of private bits and elements with zero input part leave every
input attainable and give a direct or star minor after deletions. With two
marks the device factors across a partition with disjoint private bits. -/
theorem extraction [Fintype E] (D : Device E) (N : NormalForm D) :
    (∃ Q : Set E, (∀ e ∈ Q, e ∈ N.P ∨ N.α e = 0) ∧ (∀ z, (fiber D Q z).Nonempty) ∧
      (DirectMinor D Q ∨ StarMinor D Q)) ∧
    ∀ a b : InputForm, a ≠ b → D.marks = {a, b} →
      ∃ A : Set E, Factor N a A ∧ Factor N b Aᶜ ∧ ProductOfFactors D a b A := by
  have mark := (pinsImposeMarks D N).2.1
  constructor
  · by_cases all : ∀ j : D.marks, ∃ e, N.α e = j.val
    · obtain ⟨full, direct⟩ := extraction_aux_direct N all
      exact ⟨N.P, fun _ hi ↦ .inl hi, full, .inl direct⟩
    push Not at all
    obtain ⟨j, miss⟩ := all
    obtain ⟨l, ha, _⟩ := extraction_aux_part N j.property j.property.1
    obtain ⟨r, hb, ne⟩ := extraction_aux_part N j.property (miss l).symm
    have four := extraction_aux_four ha hb ne.symm
    have sum : N.α l + N.α r ∈ D.marks := by
      have eq := (((four j.val).resolve_left j.property.1).resolve_left
        (miss l).symm).resolve_left (miss r).symm
      exact eq ▸ j.property
    have parts (e) : N.α e = 0 ∨ N.α e = N.α l ∨ N.α e = N.α r := by
      rcases four (N.α e) with h | h | h | h
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr h)
      have eq := (((four j.val).resolve_left j.property.1).resolve_left
        (miss l).symm).resolve_left (miss r).symm
      exact (miss e (h.trans eq.symm)).elim
    by_cases mixed : ∃ n e p, N.α e = N.α r ∧ extraction_aux_reach N (N.α l) n p ∧
        extraction_aux_hit N e p
    · obtain ⟨Q, neutral, full, star⟩ := (extraction_aux_star N ha hb ne.symm mixed).2
      exact ⟨Q, neutral, full, .inr star⟩
    obtain ⟨_, _, _, prod⟩ := extraction_aux_factors N ha hb ne.symm parts mixed
    exact (extraction_aux_no_sum ha hb prod sum).elim
  intro a b ne eq
  have ha : a ≠ 0 := (show a ∈ D.marks by simp [eq]).1
  have hb : b ≠ 0 := (show b ∈ D.marks by simp [eq]).1
  apply extraction_aux_factors N ha hb ne
  · intro e
    by_cases h : N.α e = 0
    · exact .inl h
    exact .inr (by simpa [eq] using mark e h)
  intro mixed
  have sum := (extraction_aux_star N ha hb ne mixed).1
  simp [eq, ha, hb] at sum

end GroupOptimization.DeltaModularIP.Reduction
end
