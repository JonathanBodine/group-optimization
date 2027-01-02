import GroupOptimization.DeltaModularIP.Shared.Gain.GroundTest
import GroupOptimization.DeltaModularIP.Shared.PortMinor.PortExport

/-! # Signed exports on three sites -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PortLinks

open Finset Matrix Module Function
open GroupOptimization.DeltaModularIP.Shared.Flow Gain.Reading
open scoped Classical

variable {t N : ℕ} {A : Matrix (Fin N) (Fin t) ℤ}

def links (A : Matrix (Fin N) (Fin t) ℤ) : Set (Dart (Fin t)) :=
  {e | ∃ r, Gain.Reading.row A r = e.val}

def place (S : Finset (Fin t)) (η z : Fin t → ℤ) :=
  OnSites S z ∧ (mass z = 2 → η ⬝ᵥ z = 0)

def Presents (A : Matrix (Fin N) (Fin t) ℤ) (z : Fin t → ℤ) :=
  z = 0 ∨ ∃ e, Gain.Reading.row A e = z

end GroupOptimization.DeltaModularIP.Shared.PortLinks

end

/-! # Putting a signed substitution in the private-block model -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PortLinks

open Finset Matrix Module Function
open GroupOptimization.DeltaModularIP.Shared.Flow Gain.Reading
open scoped Classical

open Circuits PortMinor

variable {I Y : Type} {E : I → Type} {p : I → ℕ} {t N : ℕ}

/-- Transfer to the numbered matrix API is independent of the block decomposition. -/
structure Local {J R L : Type} [Fintype L] (π : L → J)
    (M : Matrix R L ℤ) (P : Matrix (Fin t) L ℤ) (links : Set (Dart (Fin t))) where
  sites : J → Finset (Fin t)
  polarity : J → Fin t → ℤ
  tu : M.IsTotallyUnimodular
  split : ∀ z : L → ℤ, M *ᵥ z = 0 → ∀ b, M *ᵥ (fun j ↦ if π j = b then z j else 0) = 0
  arity : ∀ b, (sites b).card ≤ 3
  signs : ∀ b, Signs (polarity b)
  exports : ∀ z, Circuit (null M) z → ∀ b, (∀ j, z j ≠ 0 → π j = b) →
    place (sites b) (polarity b) (P *ᵥ z) ∧ Allowed links (P *ᵥ z)

def shows (P : Parts E p t) (C : Matrix (Fin t) Y ℚ) (A : Matrix (Fin N) (Fin t) ℤ)
    (σ : ((I × Fin 3) ⊕ Y) → Fin N) :=
  ∀ i j, compact P C i j = (A (σ j) i : ℚ)

def expand (P : Parts E p t) (A : Matrix (Fin N) (Fin t) ℤ) (σ : ((I × Fin 3) ⊕ Y) → Fin N) :
    Matrix (Fin t) (Labels E Y) ℤ :=
  Matrix.of fun r ↦ Sum.elim (fun j ↦
    A (σ (.inl (j.1,0))) r * (P j.1).a j.2 + A (σ (.inl (j.1,1))) r * (P j.1).b j.2)
    (fun y ↦ A (σ (.inr y)) r)

end GroupOptimization.DeltaModularIP.Shared.PortLinks

end

/-! # A common signing for the three exported rows -/

namespace GroupOptimization.DeltaModularIP.Shared.PortLinks

open Finset Matrix
open GroupOptimization.DeltaModularIP.Shared.Flow Gain.Reading

variable {t : ℕ}

private theorem activeSites (x y : Fin t → ℤ)
    (hx : mass x ≤ 2) (hy : mass y ≤ 2) (hz : mass (x+y) ≤ 2) :
    ∃ S : Finset (Fin t), S.card ≤ 3 ∧ OnSites S x ∧ OnSites S y := by
  let S := univ.filter fun i ↦ x i ≠ 0 ∨ y i ≠ 0
  have bound : (S.card : ℤ) * 2 ≤ mass x + mass y + mass (x+y) := by
    calc
      _ = ∑ _i ∈ S, (2 : ℤ) := by simp
      _ ≤ _ := by
        unfold mass S
        rw [sum_filter,← sum_add_distrib,← sum_add_distrib]
        refine sum_le_sum fun i _ ↦ ?_
        rw [Pi.add_apply]
        split <;> simp only [abs_eq_max_neg] <;> omega
  refine ⟨S,by omega,fun i hi ↦ ?_,fun i hi ↦ ?_⟩
  · exact by_contra fun ne ↦ hi (mem_filter.mpr ⟨mem_univ _,.inl ne⟩)
  exact by_contra fun ne ↦ hi (mem_filter.mpr ⟨mem_univ _,.inr ne⟩)

private theorem balanced (x y : Fin t → ℤ) (hx : ∀ i, |x i| ≤ 1)
    (hy : ∀ i, |y i| ≤ 1) (hz : ∀ i, |(x+y) i| ≤ 1) :
    ∃ η : Fin t → ℤ, Signs η ∧ Polyhedra.Ternary (η ⬝ᵥ x) ∧
      Polyhedra.Ternary (η ⬝ᵥ y) ∧ Polyhedra.Ternary (η ⬝ᵥ (x+y)) := by
  let A : Matrix (Fin 3) (Fin t) ℤ := Matrix.of ![x,y,-(x+y)]
  obtain ⟨cols,rows⟩ := Polyhedra.ghouilaHouri _ _ A
  have tu : A.IsTotallyUnimodular := by
    apply rows.mpr
    intro s
    refine ⟨s,Subset.rfl,fun i ↦ ?_⟩
    rw [sdiff_self,show (⊥ : Finset (Fin 3)) = ∅ from rfl,sum_empty,sub_zero,
      ← univ_inter s,← sum_ite_mem,Fin.sum_univ_three]
    have a := abs_le.mp (hx i)
    have b := abs_le.mp (hy i)
    have c := abs_le.mp (hz i)
    rw [Pi.add_apply] at c
    simp [A,Polyhedra.Ternary]
    split_ifs <;> omega
  obtain ⟨P,_,ok⟩ := cols.mp tu univ
  let η := fun i ↦ if i ∈ P then (1 : ℤ) else -1
  have dot (z : Fin t → ℤ) : η ⬝ᵥ z = (∑ i ∈ P, z i) - ∑ i ∈ univ \ P, z i := by
    rw [sum_sdiff_eq_sub (subset_univ P),dotProduct]
    calc
      _ = ∑ i, ((if i ∈ P then z i else 0) - (z i - if i ∈ P then z i else 0)) := by
        apply sum_congr rfl
        intro i _
        by_cases hi : i ∈ P <;> simp [η,hi]
      _ = _ := by rw [sum_sub_distrib,sum_sub_distrib,sum_ite_mem,univ_inter]
  have bound (j) : Polyhedra.Ternary (η ⬝ᵥ A j) := by rw [dot]; exact ok j
  refine ⟨η,fun i ↦ ?_,bound 0,bound 1,?_⟩
  · by_cases hi : i ∈ P <;> simp [η,hi]
  have h : Polyhedra.Ternary (η ⬝ᵥ -(x+y)) := bound 2
  rw [dotProduct_neg] at h
  unfold Polyhedra.Ternary at *
  omega

private theorem cancel {z η : Fin t → ℤ} (sign : Signs η)
    (small : Polyhedra.Ternary (η ⬝ᵥ z)) (two : mass z = 2) : η ⬝ᵥ z = 0 := by
  have even : 2 ∣ mass z - η ⬝ᵥ z := by
    rw [mass,dotProduct,← sum_sub_distrib]
    refine dvd_sum fun i _ ↦ ?_
    have h : η i = 1 ∨ η i = -1 := abs_eq_abs.mp (by simpa using sign i)
    rcases h with h|h <;> rw [h,abs_eq_max_neg] <;> simp <;> omega
  unfold Polyhedra.Ternary at small
  omega

theorem polarizeOf (tern : (
    open Module Function in
    open scoped Classical in
    ∀ {t : ℕ} {x : Fin t → ℤ}, Simple x → mass x ≤ 2 ∧ ∀ i, |x i| ≤ 1)) :
    open Module Function in
    open scoped Classical in
    ∀ {t : ℕ} (x y : Fin t → ℤ), Simple x → Simple y → Simple (x+y) →
      ∃ (S : Finset (Fin t)) (η : Fin t → ℤ),
        S.card ≤ 3 ∧ Signs η ∧ place S η x ∧ place S η y ∧ place S η (x+y) := by
  intro t x y sx sy sz
  obtain ⟨S,card,ox,oy⟩ := activeSites x y (tern sx).1 (tern sy).1 (tern sz).1
  obtain ⟨η,sign,u,v,w⟩ := balanced x y (tern sx).2 (tern sy).2 (tern sz).2
  exact ⟨S,η,card,sign,⟨ox,cancel sign u⟩,⟨oy,cancel sign v⟩,
    ⟨fun i hi ↦ by simp [ox i hi,oy i hi],cancel sign w⟩⟩

end GroupOptimization.DeltaModularIP.Shared.PortLinks

/-! # Projecting disjoint bad sets of the dart lift to physical sites -/

namespace GroupOptimization.DeltaModularIP.Shared.PortLinks

open Finset Matrix GroupOptimization.DeltaModularIP.Shared.Flow Gain.Reading

variable {N t : ℕ} {A : Matrix (Fin N) (Fin t) ℤ}

private theorem dart_ban {e : Dart (Fin t)} (h : e ∈ links A)
    {x y : State (Fin t)} (go : e.Goes x y) : (physical A).ban x (mate y) := by
  obtain ⟨r,hr⟩ := h
  have neg : -atom e.head = unit (mate e.head) := by
    funext i
    cases hb : e.head.2 <;> simp [atom,sgn,unit,mate,Stable.Box.act,hb,apply_ite Neg.neg]
  have ban : (physical A).ban e.tail (mate e.head) := by
    refine ⟨e.diff,r,?_⟩
    rw [hr,Dart.val,sub_eq_add_neg,neg]
    funext i
    simp [atom,sgn,unit,Stable.Box.act]
  rcases go with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ban
  rw [show mate (mate e.tail) = e.tail from (lift (links A)).inv _]
  exact (physical A).symm ban

private def sites (S : Finset (State (Fin t))) : Finset (Fin t) :=
  univ.filter fun i ↦ (i,true) ∈ S

private theorem unbalanced {S : Finset (State (Fin t))}
    (stable : (lift (links A)).Stable S) (bad : (lift (links A)).Bad S) :
    ¬ Stable.Clause.Balanced (physical A) (sites S) := by
  rintro ⟨c,ok⟩
  have mem {v : State (Fin t)} (h : v ∈ S) : v.1 ∈ sites S := by
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rcases v with ⟨i,_|_⟩
    · exact stable _ h
    exact h
  let truth := fun v : State (Fin t) ↦ c v.1 == v.2
  have edge {x y : State (Fin t)} (hx : x ∈ S) (hy : y ∈ S)
      {e : Dart (Fin t)} (he : e ∈ links A) (go : e.Goes x y) :
      truth x = truth y := by
    have law : ∀ a b d : Bool, a ≠ (b == !d) → a = (b == d) := by decide
    exact law _ _ _ (ok x (mate y) (mem hx) (mem (stable _ hy)) (dart_ban he go))
  have same {r u v} (p : (lift (links A)).Walk S r u v) : truth u = truth v := by
    induction p with
    | here => rfl
    | step hu adj tail ih =>
      obtain ⟨e,he,go|go⟩ := adj
      · exact (edge hu tail.left he go).trans ih
      exact (edge tail.left hu he go).symm.trans ih
  obtain ⟨_,⟨i,b⟩,_,_,_,p⟩ := bad
  have eq := same p
  change (c i == b) = (c i == !b) at eq
  cases b <;> cases h : c i <;> simp [h] at eq

theorem packing :
    open Module Function in
    open scoped Classical in
    ∀ {N t q : ℕ} (A : Matrix (Fin N) (Fin t) ℤ),
      Stable.Clause.Packing (physical A) q → (lift (links A)).Pack univ q := by
  intro N t q A bound family good dis
  let e := (family.equivFinOfCardEq rfl).symm
  apply bound (fun i ↦ sites (e i).val)
  · intro i j ne
    have diff : (e i).val ≠ (e j).val := fun h ↦ ne (e.injective (Subtype.ext h))
    have apart := dis _ (e i).property _ (e j).property diff
    exact disjoint_left.mpr fun _ hi hj ↦
      disjoint_left.mp apart (mem_filter.mp hi).2 (mem_filter.mp hj).2
  intro i
  have h := good _ (e i).property
  exact unbalanced h.2.1 h.2.2

end GroupOptimization.DeltaModularIP.Shared.PortLinks

/-! # Numbering the rows and labels of a private system -/

namespace GroupOptimization.DeltaModularIP.Shared.PortLinks

open Finset Matrix Function Circuits GroupOptimization.DeltaModularIP.Shared.Flow
open scoped Classical

variable {R L : Type} [Fintype L] {h n : ℕ}

private theorem kernel (M : Matrix R L ℤ) (e : Fin h ≃ R) (d : Fin n ≃ L) (x : Fin n → ℤ) :
    M.submatrix e d *ᵥ x = 0 ↔ M *ᵥ (x ∘ d.symm) = 0 := by
  rw [submatrix_mulVec_equiv]
  constructor
  · intro hz
    funext i
    obtain ⟨k,rfl⟩ := e.surjective i
    exact congrFun hz k
  intro hz
  rw [hz]
  rfl

/-- A competing real kernel vector can be pulled back to the numbered
labels. The gcd on the original labels divides every numbered entry. -/
private theorem unnumber {M : Matrix R L ℤ} {e : Fin h ≃ R} {d : Fin n ≃ L}
    {z : Fin n → ℤ} (c : Circuit (null (M.submatrix e d)) z) :
    Circuit (null M) (z ∘ d.symm) := by
  refine ⟨⟨?_,mem_null.mpr ((kernel M e d z).mp (mem_null.mp c.elementary.mem)),?_⟩,?_⟩
  · intro zero
    apply c.elementary.ne
    apply realVec_eq_zero.mpr
    funext i
    simpa using congrFun (realVec_eq_zero.mp zero) (d i)
  · intro y hy ne sub
    rw [support_realVec] at sub ⊢
    have mem : y ∘ d ∈ null (M.submatrix e d) := by
      change (realMat M).submatrix e d *ᵥ (y ∘ d) = 0
      change realMat M *ᵥ y = 0 at hy
      rw [submatrix_mulVec_equiv,comp_assoc,Equiv.self_comp_symm,comp_id,hy]
      rfl
    have nz : y ∘ d ≠ 0 := by
      intro zero
      apply ne
      funext j
      obtain ⟨i,rfl⟩ := d.surjective j
      exact congrFun zero i
    have incl : support (y ∘ d) ⊆ support (realVec z) := by
      rw [support_realVec]
      intro i hi
      simpa [mem_support] using sub (show d i ∈ support y from hi)
    have same := c.elementary.minimal _ mem nz incl
    rw [support_realVec] at same
    refine Set.Subset.antisymm sub fun j hj ↦ ?_
    obtain ⟨i,rfl⟩ := d.surjective j
    exact same.symm.subset (show i ∈ support z by simpa [mem_support] using hj)
  apply Nat.eq_one_of_dvd_one
  rw [← c.primitive]
  apply Finset.dvd_gcd
  intro i _
  simpa using gcd_dvd (s := univ) (f := fun j ↦ ((z ∘ d.symm) j).natAbs) (mem_univ (d i))

theorem number :
    open Module in
    open Gain.Reading in
    open PortMinor in
    ∀ {J R L : Type} [Fintype L] {t h n : ℕ} (π : L → J)
      (M : Matrix R L ℤ) (P : Matrix (Fin t) L ℤ) (links : Set (Dart (Fin t))),
      Local π M P links → ∀ (e : Fin h ≃ R) (d : Fin n ≃ L),
      ∃ D : Wings J (M.submatrix e d) (P.submatrix id d), D.links = links := by
  intro J R L _ t h n π M P links data e d
  refine ⟨⟨π ∘ d,data.sites,data.polarity,links,data.tu.submatrix e d,
    ?_,data.arity,data.signs,?_⟩,rfl⟩
  · intro x hx b
    apply (kernel M e d _).mpr
    have split := data.split _ ((kernel M e d x).mp hx) b
    simpa [portion,comp_def] using split
  intro b z circ part
  have owned : ∀ j, (z ∘ d.symm) j ≠ 0 → π j = b := by
    intro j hj
    by_contra miss
    exact hj (part (d.symm j) (by simpa using miss))
  obtain ⟨⟨sites,balance⟩,allowed⟩ := data.exports _ (unnumber circ) b owned
  rw [submatrix_mulVec_equiv,comp_id]
  exact ⟨sites,allowed,balance⟩

end GroupOptimization.DeltaModularIP.Shared.PortLinks

/-! # A numbered private-block representation of an expanded display -/

namespace GroupOptimization.DeltaModularIP.Shared.PortLinks

open Matrix PortMinor

private theorem expanded_space {I Y : Type} {E : I → Type} {p : I → ℕ} {t n h : ℕ}
    (P : Parts E p t) (C : Matrix (Fin t) Y ℚ) (B : Matrix (Fin t) (Labels E Y) ℤ)
    (read : B.map (Int.castRingHom ℚ) = readingMat P C)
    (e : Fin h ≃ Rows p) (d : Fin n ≃ Labels E Y) :
    Display.space ((expanded P C).submatrix id d) =
      Cap.rowSpace ((privateMat P Y).submatrix e d) ⊔ Cap.rowSpace (B.submatrix id d) := by
  have bottom (r : Fin h) :
      (((privateMat P Y).submatrix e d).map (Int.castRingHom ℚ)).row r =
      ((expanded P C).submatrix id d).row (.inr (e r)) := by
    funext j
    change ((privateMat P Y (e r) (d j) : ℤ) : ℚ) = expanded P C (.inr (e r)) (d j)
    cases d j with
    | inl k =>
      by_cases h : (e r).1 = k.1 <;> simp [privateMat,expanded,privateRows,h]
    | inr k => simp [privateMat,expanded]
  have top (r : Fin t) : ((B.submatrix id d).map (Int.castRingHom ℚ)).row r =
      ((expanded P C).submatrix id d).row (.inl r) := by
    funext j
    change B.map (Int.castRingHom ℚ) r (d j) = expanded P C (.inl r) (d j)
    rw [read]
    cases d j <;> rfl
  rw [Display.space,Cap.rowSpace,Cap.rowSpace,← Submodule.span_union]
  congr 1
  ext x
  constructor
  · rintro ⟨r|r,rfl⟩
    · exact Or.inr ⟨r,top r⟩
    obtain ⟨s,rfl⟩ := e.surjective r
    exact Or.inl ⟨s,bottom s⟩
  rintro (⟨r,rfl⟩|⟨r,rfl⟩)
  · exact ⟨_,(bottom r).symm⟩
  exact ⟨_,(top r).symm⟩

theorem representOf (placeAll : (
    open Finset Module Function in
    open GroupOptimization.DeltaModularIP.Shared.Flow Gain.Reading in
    open scoped Classical in
    open Circuits in
    ∀ {I Y : Type} [Fintype Y] [Fintype I] [DecidableEq I] {E : I → Type} [∀ i, Fintype (E i)]
      {p : I → ℕ} {t N : ℕ} (P : Parts E p t) (C : Matrix (Fin t) Y ℚ)
      (A : Matrix (Fin N) (Fin t) ℤ) (σ : ((I × Fin 3) ⊕ Y) → Fin N),
      shows P C A σ → (∀ i, (P i).Good) → (∀ e, Simple (A e)) →
      (expand P A σ).map (Int.castRingHom ℚ) = readingMat P C ∧
        Nonempty (Local own (privateMat P Y) (expand P A σ) (links A)))) (numbered : (
    open Finset Module Function in
    open GroupOptimization.DeltaModularIP.Shared.Flow Gain.Reading in
    open scoped Classical in
    open Circuits in
    ∀ {J R L : Type} [Fintype L] {t h n : ℕ} (π : L → J)
      (M : Matrix R L ℤ) (P : Matrix (Fin t) L ℤ) (links : Set (Dart (Fin t))),
      Local π M P links → ∀ (e : Fin h ≃ R) (d : Fin n ≃ L),
      ∃ D : Wings J (M.submatrix e d) (P.submatrix id d), D.links = links)) :
    open Finset Module Function in
    open GroupOptimization.DeltaModularIP.Shared.Flow Gain.Reading in
    open scoped Classical in
    open Circuits in
    ∀ {I Y : Type} [Fintype Y] [Fintype I] [DecidableEq I] {E : I → Type} [∀ i, Fintype (E i)]
      {p : I → ℕ} {t N : ℕ} (P : Parts E p t) (C : Matrix (Fin t) Y ℚ)
      (A : Matrix (Fin N) (Fin t) ℤ) (σ : ((I × Fin 3) ⊕ Y) → Fin N) {q n : ℕ} (d : Fin n ≃ Labels E Y),
      shows P C A σ → (∀ i, (P i).Good) → (∀ e, Simple (A e)) →
      Stable.Clause.Packing (physical A) q →
      WingFamily q n (Display.space ((expanded P C).submatrix id d)) := by
  intro I Y _ _ _ E _ p t N P C A σ q n d shows good simple bound
  obtain ⟨read,⟨data⟩⟩ := placeAll P C A σ shows good simple
  let e := (Fintype.equivFin (Rows p)).symm
  obtain ⟨D,eq⟩ := numbered own (privateMat P Y) (expand P A σ) (links A) data e d
  refine ⟨_,_,I ⊕ Y,inferInstance,_,_,D,?_,expanded_space P C _ read e d⟩
  rw [eq]
  exact packing A bound

end GroupOptimization.DeltaModularIP.Shared.PortLinks
