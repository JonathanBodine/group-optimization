import Challenges.GroupConstrainedIP.Tables
import GroupOptimization.DeltaModularIP.Shared.PortChart.PortNormalize
import GroupOptimization.GroupConstrainedIP.Lemmas.ModifiedTransfers
import GroupOptimization.GroupConstrainedIP.Lemmas.RealizedTransfers

/-! # Priced traces at one three-terminal private block -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.FlowPrivate

open Matrix PortMap Gain GroupSFM GroupSFM.Machine GroupConstrainedIP
open ResiduePatterns
open scoped Classical

variable {n r p m : ℕ} {G : Type} [AddCommGroup G]

/-- The three signed terminal contributions of a physical word. -/
def trace (D : Board (Fin n) r) (x : Fin n → ℤ) : Triple :=
  ![D.a ⬝ᵥ x, D.b ⬝ᵥ x - D.a ⬝ᵥ x, -(D.b ⬝ᵥ x)]

structure Menu (G : Type) where
  size : ℕ
  q : Fin size → Triple
  h : Fin size → G
  c : Fin size → ℤ
  valid : ∀ j, q j ∈ W
  distinct : Function.Injective fun j ↦ (q j, h j)

namespace Menu

variable (T : Menu G)

def entry (i : Fin T.size) : Ports.Entry G := ⟨T.q i,T.h i,T.c i⟩

def table (pos : 0 < T.size) : Ports.Table G :=
  ⟨T.size,T.entry,pos,T.valid,T.distinct⟩

def offers (q : Triple) (h : G) (c : ℤ) :=
  ∃ i, T.q i = q ∧ T.h i = h ∧ T.c i = c

def input (e : Fin m ≃ G) : Value :=
  .vec T.size fun j ↦ .pair (.integerVector (T.q j))
    (.pair (.groupIndex e (T.h j)) (.rat (T.c j)))

def output (e : Fin m ≃ G) (x : Fin T.size → Fin n → ℤ) : Value :=
  .pair (T.input e) (.vec T.size fun j ↦ .integerVector (x j))

/-- For any subcollection of a single conformal step list, the actual minimum
is no more than the initial cost plus the corresponding step costs. -/
def Exchange : Prop :=
  ∀ i j : Fin T.size, ∃ (d : ℕ) (v : Fin d → Triple) (a : Fin d → G) (w : Fin d → ℤ),
    (∑ l, v l) = T.q j - T.q i ∧ (∑ l, a l) = T.h j - T.h i ∧
    (∑ l, w l) = T.c j - T.c i ∧
    (∀ l, v l ∈ UnitTransferOrZero ∧ Polyhedra.ConformalTo (v l) (T.q j - T.q i)) ∧
    ∀ S : Finset (Fin d), ∃ z, T.offers (T.q i + ∑ l ∈ S, v l)
      (T.h i + ∑ l ∈ S, a l) z ∧ z ≤ T.c i + ∑ l ∈ S, w l

end Menu

structure Correct (D : Board (Fin n) r) (b : Fin r → ℤ) (I : Gain.Box n)
    (γ : Fin n → G) (c : Fin n → ℤ) (T : Menu G) (x : Fin T.size → Fin n → ℤ) : Prop where
  row : ∀ j, I.Contains (x j) ∧ D.T *ᵥ x j = b ∧
    trace D (x j) = T.q j ∧ Gain.label γ (x j) = T.h j ∧ c ⬝ᵥ x j = T.c j
  best : ∀ y, I.Contains y → D.T *ᵥ y = b →
    ∃ j, T.q j = trace D y ∧ T.h j = Gain.label γ y ∧ T.c j ≤ c ⬝ᵥ y
  bounded : ∀ j i, |T.q j i| ≤ (2:ℤ) * n

end GroupOptimization.DeltaModularIP.Shared.FlowPrivate

end

/-! # Passing from integral changes to the splitting lists of Paper II -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.FlowPrivate

open Matrix PortMap Gain GroupSFM GroupSFM.Machine GroupConstrainedIP
open ResiduePatterns
open scoped Classical

namespace Menu

open Finset
variable {G : Type} [AddCommGroup G] {T : Menu G}

theorem Exchange.splitting (h : T.Exchange) (pos : 0 < T.size) :
    (T.table pos).Splitting := by
  rintro q a c r b p ⟨i,eq⟩ ⟨j,eq'⟩
  change T.entry i = _ at eq
  change T.entry j = _ at eq'
  rw [← eq,← eq']
  obtain ⟨d,v,k,w,hv,hk,hw,units,sub⟩ := h i j
  refine ⟨⟨d,v,k⟩,hv,hk,units,?_⟩
  intro s _ block
  choose cost rows best using fun t ↦ sub (univ.filter fun l ↦ block l = t)
  refine ⟨fun t ↦ cost t,fun t ↦ ?_,?_⟩
  · obtain ⟨u,hu,ha,he⟩ := rows t
    refine ⟨u,?_⟩
    change T.entry u = _
    simp only [entry,hu,ha,he]
  have le : ∑ t, (cost t - T.c i) ≤ T.c j - T.c i := by
    rw [← hw,← sum_fiberwise univ block w]
    exact sum_le_sum (fun t _ ↦ sub_le_iff_le_add'.mpr (best t))
  simp only [entry]
  exact_mod_cast le

end Menu

end GroupOptimization.DeltaModularIP.Shared.FlowPrivate

end

/-! # Total unimodularity after adjoining all three terminal trace rows -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.FlowPrivate

open Matrix PortMap Gain GroupSFM GroupSFM.Machine GroupConstrainedIP
open ResiduePatterns
open scoped Classical

open Finset PortSign Polyhedra

variable {n r : ℕ}

private def balance {J : Type} (A : Matrix (Fin r) J ℤ) : Prop :=
  ∀ b : Fin r → ℤ, (∀ i, b i = 0 ∨ b i = 1) →
    ∃ s : Fin r → ℤ, (∀ i, |s i| = b i) ∧ ∀ j, |∑ i, s i * A i j| ≤ 1

private theorem balance_iff {J : Type} [Fintype J] (A : Matrix (Fin r) J ℤ) :
    A.IsTotallyUnimodular ↔ balance A := by
  classical
  let e := (Fintype.equivFin J).symm
  let M := A.submatrix id e
  have eq : A.IsTotallyUnimodular ↔ M.IsTotallyUnimodular := by
    refine ⟨fun h ↦ h.submatrix _ _,fun h ↦ ?_⟩
    rw [show A = M.submatrix id e.symm by ext; simp [M]]
    exact h.submatrix _ _
  rw [eq]
  change TotallyUnimodular M ↔ _
  rw [(ghouilaHouri _ _ M).2]
  have splitSum (P S : Finset (Fin r)) (j : J) (s : Fin r → ℤ)
      (signs : ∀ i, s i = (if i ∈ P then 1 else 0) - (if i ∈ S \ P then 1 else 0)) :
      (∑ i, s i * A i j) = (∑ i ∈ P, A i j) - ∑ i ∈ S \ P, A i j := by
    simp only [signs,sub_mul,ite_mul,one_mul,zero_mul,sum_sub_distrib,sum_ite_mem,univ_inter]
  constructor
  · intro gh b bits
    let S := univ.filter (fun i ↦ b i = 1)
    obtain ⟨P,sub,ok⟩ := gh S
    let s := fun i ↦ (if i ∈ P then (1:ℤ) else 0) - (if i ∈ S \ P then 1 else 0)
    refine ⟨s,fun i ↦ ?_,fun j ↦ ?_⟩
    · by_cases h : i ∈ P
      · have v := (mem_filter.mp (sub h)).2
        simp [s,h,v]
      · rcases bits i with w|w <;> simp [s,S,h,w]
    · rw [splitSum P S j s (fun _ ↦ rfl)]
      have h := ok (e.symm j)
      simp only [transpose_apply,M,submatrix_apply,id_eq,Equiv.apply_symm_apply,Polyhedra.Ternary] at h
      rw [abs_le]; omega
  intro h S
  obtain ⟨s,b,ok⟩ := h (fun i ↦ if i ∈ S then 1 else 0) (fun i ↦ by split <;> simp)
  let P := S.filter fun i ↦ s i = 1
  refine ⟨P,filter_subset _ _,fun j ↦ ?_⟩
  have hs (i) : s i = (if i ∈ P then 1 else 0) - (if i ∈ S \ P then 1 else 0) := by
    have v := b i
    by_cases w : i ∈ S <;> simp [P,w,abs_eq_max_neg] at v ⊢ <;> (try split_ifs) <;> omega
  have hv := ok (e j)
  rw [splitSum P S _ s hs,abs_le] at hv
  simp only [transpose_apply,M,submatrix_apply,id_eq,Polyhedra.Ternary]
  omega

private theorem cons_sum {J : Type} (T : Matrix (Fin r) J ℤ) (a : J → ℤ)
    (s : Fin (r+1) → ℤ) (j) :
    ∑ i, s i * append T a i j = s 0 * a j + ∑ i, s i.succ * T i j := by
  rw [Fin.sum_univ_succ]
  rfl

private def prepend (z : ℤ) (w : Fin r → ℤ) : Fin (r+1) → ℤ := Fin.cons z w

private theorem signs {T : Matrix (Fin r) (Fin n) ℤ} {a b : Fin n → ℤ}
    {t : ℕ} {u v : Fin t → ℚ} (g : PortMinor.Given T a b u v)
    (d : Fin r → ℤ) (bits : ∀ i, d i = 0 ∨ d i = 1)
    (α β : ℤ) (x : |α| ≤ 1) (y : |β| ≤ 1) (z : |α+β| ≤ 1) :
    ∃ s : Fin r → ℤ, (∀ i, |s i| = d i) ∧
      ∀ j, |α * a j + β * b j + ∑ i, s i * T i j| ≤ 1 := by
  cases g with
  | none tu _ =>
    obtain ⟨s,h,b⟩ := (balance_iff T).mp tu d bits
    exact ⟨s,h,fun j ↦ by simpa using b j⟩
  | edge a u tu _ =>
    have w : ∀ i, (prepend |α| d) i = 0 ∨ (prepend |α| d) i = 1 := by
      intro i
      cases i using Fin.cases with
      | zero => change |α| = 0 ∨ |α| = 1; have := abs_nonneg α; have := abs_nonneg β; omega
      | succ i => exact bits i
    obtain ⟨s,h,ok⟩ := (balance_iff _).mp tu _ w
    have h0 : |s 0| = |α| := h 0
    by_cases e : s 0 = α
    · refine ⟨fun i ↦ s i.succ,fun i ↦ h i.succ,fun j ↦ ?_⟩
      simpa [cons_sum,e] using ok j
    · have e' : s 0 = -α := (abs_eq_abs.mp h0).resolve_left e
      refine ⟨fun i ↦ -s i.succ,fun i ↦ by rw [abs_neg]; exact h i.succ,fun j ↦ ?_⟩
      have k := ok j
      rw [cons_sum,e',neg_mul] at k
      simp only [Pi.zero_apply,mul_zero,add_zero,neg_mul,sum_neg_distrib]
      rw [abs_le] at k ⊢
      omega
  | pair a b u v tu _ =>
    let p := prepend |α| (prepend |β| d)
    have w : ∀ i, p i = 0 ∨ p i = 1 := by
      intro i
      cases i using Fin.cases with
      | zero => change |α| = 0 ∨ |α| = 1; have := abs_nonneg α; have := abs_nonneg β; omega
      | succ i =>
        cases i using Fin.cases with
        | zero => change |β| = 0 ∨ |β| = 1; have := abs_nonneg α; have := abs_nonneg β; omega
        | succ i => exact bits i
    obtain ⟨s,h,ok⟩ := (balance_iff _).mp tu _ w
    have h0 : |s 0| = |α| := h 0
    have h1 : |s (Fin.succ 0)| = |β| := h (Fin.succ 0)
    have h2 : |s 0 + s (Fin.succ 0)| ≤ 1 := by
      have b := ok (.inr 2)
      simp [layout,portColumns,Fin.sum_univ_succ] at b
      exact b
    have main (j) : |s 0 * a j + s (Fin.succ 0) * b j +
        ∑ i, s i.succ.succ * T i j| ≤ 1 := by
      simpa only [layout,fromCols_apply_inl,twin,cons_sum,← add_assoc] using ok (.inl j)
    have either : (s 0 = α ∧ s (Fin.succ 0) = β) ∨ (s 0 = -α ∧ s (Fin.succ 0) = -β) := by
      simp only [abs_le,abs_eq_abs] at h0 h1 h2 x y z
      omega
    rcases either with ⟨e,f⟩|⟨e,f⟩
    · exact ⟨fun i ↦ s i.succ.succ,fun i ↦ h i.succ.succ,fun j ↦ by simpa only [e,f] using main j⟩
    · refine ⟨fun i ↦ -s i.succ.succ,fun i ↦ by rw [abs_neg]; exact h i.succ.succ,fun j ↦ ?_⟩
      have k := main j
      rw [e,f,neg_mul,neg_mul] at k
      simp only [neg_mul,sum_neg_distrib]
      rw [abs_le] at k ⊢
      omega

def rows (D : Board (Fin n) r) :=
  append (append (append D.T (-D.b)) (D.b - D.a)) D.a

theorem rows_tu {D : Board (Fin n) r} (valid : D.Valid) :
    (rows D).IsTotallyUnimodular := by
  apply (balance_iff _).mpr
  intro d bits
  let i := (0 : Fin (r+3))
  let j := (Fin.succ 0 : Fin (r+3))
  let k := (Fin.succ (Fin.succ 0) : Fin (r+3))
  have a := bits i
  have b := bits j
  have c := bits k
  obtain ⟨s,h,good⟩ := signs (valid.model (0 : Fin 0 → ℚ) 0 (fun _ ↦ rfl) (fun _ ↦ rfl))
    (fun l ↦ d l.succ.succ.succ) (fun l ↦ bits _) (d i - d j) (d j - d k)
    (by rw [abs_le]; omega) (by rw [abs_le]; omega) (by rw [abs_le]; omega)
  refine ⟨prepend (d i) (prepend (d j) (prepend (d k) s)),?_,fun x ↦ ?_⟩
  · intro l
    cases l using Fin.cases with
    | zero => exact abs_of_nonneg (show 0 ≤ d i by omega)
    | succ l =>
      cases l using Fin.cases with
      | zero => exact abs_of_nonneg (show 0 ≤ d j by omega)
      | succ l =>
        cases l using Fin.cases with
        | zero => exact abs_of_nonneg (show 0 ≤ d k by omega)
        | succ l => exact h l
  · rw [rows,cons_sum,cons_sum,cons_sum]
    change |d i * D.a x + (d j * (D.b x - D.a x) + (d k * -D.b x +
      ∑ l, s l * D.T l x))| ≤ 1
    convert good x using 2
    ring

end GroupOptimization.DeltaModularIP.Shared.FlowPrivate

end

/-! # Conformal changes of physical words, their traces, and their costs -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.FlowPrivate

open Matrix PortMap Gain GroupSFM GroupSFM.Machine GroupConstrainedIP
open ResiduePatterns
open scoped Classical

open Ports Finset PortSign

variable {n r : ℕ} {D : Board (Fin n) r} {G : Type} [AddCommGroup G]

def reading (D : Board (Fin n) r) : (Fin n → ℤ) →+ Triple where
  toFun := trace D
  map_zero' := by ext i; fin_cases i <;> simp [trace]
  map_add' x y := by ext i; fin_cases i <;> simp [trace,dotProduct_add] <;> abel

def val (γ : Fin n → G) : (Fin n → ℤ) →+ G where
  toFun := Gain.label γ
  map_zero' := by simp [Gain.label]
  map_add' x y := by simp [Gain.label,add_smul,sum_add_distrib]

def price (c : Fin n → ℤ) : (Fin n → ℤ) →+ ℤ where
  toFun := (c ⬝ᵥ ·)
  map_zero' := dotProduct_zero _
  map_add' := dotProduct_add c

theorem lattice (D : Board (Fin n) r) (x) : trace D x ∈ W := by
  simp [trace,W]

private def id3 (r : ℕ) : Fin 3 → Fin (r+3) := ![0,Fin.succ 0,Fin.succ (Fin.succ 0)]

private theorem read (x : Fin n → ℤ) (i : Fin 3) :
    (rows D *ᵥ x) (id3 r i) = reading D x i := by
  fin_cases i
  · rfl
  · exact sub_dotProduct D.b D.a x
  · exact neg_dotProduct _ _

private theorem decompose (valid : D.Valid) {x : Fin n → ℤ} (zero : D.T *ᵥ x = 0) :
    ∃ (d : ℕ) (f : Fin d → Fin n → ℤ), (∑ i, f i) = x ∧
    ∀ i, D.T *ᵥ f i = 0 ∧ Within (f i) x ∧
      reading D (f i) ∈ UnitTransferOrZero ∧ Polyhedra.ConformalTo (reading D (f i)) (reading D x) := by
  let M := rows D
  let z := Sum.elim x (-(M *ᵥ x))
  have eq : (M.fromCols 1) *ᵥ z = 0 := by
    rw [fromCols_mulVec,one_mulVec]
    exact add_neg_cancel _
  obtain ⟨L,sum,ok⟩ := liftSteps (rows_tu valid).fromCols_one z eq
  let f := fun i j ↦ L.get i (.inl j)
  refine ⟨L.length,f,?_,fun i ↦ ?_⟩
  · have e : ∑ i, L.get i = z := by rw [← Fin.sum_ofFn,List.ofFn_get,sum]
    ext j
    simpa only [Finset.sum_apply,f,z,Sum.elim_inl] using congrFun e (.inl j)
  obtain ⟨h,small,sgn⟩ := ok _ (L.get_mem i)
  rw [fromCols_mulVec,one_mulVec] at h
  have id (l) : L.get i (.inr l) = -(M *ᵥ f i) l :=
    congrFun (eq_neg_of_add_eq_zero_right h) l
  have atKey (l) : L.get i (.inr (id3 r l)) = -reading D (f i) l := by
    rw [id,show M = rows D from rfl,read]
  refine ⟨?_,fun j ↦ sgn (.inl j),⟨lattice _ _,fun l ↦ ?_⟩,fun l ↦ ?_⟩
  · ext j
    have t := sgn (.inr j.succ.succ.succ)
    rw [id] at t
    change min 0 (-(D.T *ᵥ x) j) ≤ -(D.T *ᵥ f i) j ∧
      -(D.T *ᵥ f i) j ≤ max 0 (-(D.T *ᵥ x) j) at t
    rw [zero] at t
    simp at t
    simp; omega
  · simpa only [atKey,abs_neg] using small (.inr (id3 r l))
  have t := sgn (.inr (id3 r l))
  have a : z (.inr (id3 r l)) = -reading D x l := congrArg Neg.neg (read x l)
  rw [atKey,a] at t
  exact ⟨by omega,mul_nonneg_iff.mpr (by omega)⟩

theorem stepExchange :
    ∀ {n r : ℕ} {G : Type} [AddCommGroup G] {D : Board (Fin n) r}
      {b : Fin r → ℤ} {I : Gain.Box n} {γ : Fin n → G} {c : Fin n → ℤ}
      {T : Menu G} {x : Fin T.size → Fin n → ℤ},
      D.Valid → Correct D b I γ c T x → T.Exchange := by
  intro n r G _ D b I γ c T x valid ok i j
  obtain ⟨li,ei,ti,gi,ci⟩ := ok.row i
  obtain ⟨lj,ej,tj,gj,cj⟩ := ok.row j
  obtain ⟨d,f,total,prop⟩ := decompose valid (x := x j - x i) (by rw [mulVec_sub,ej,ei,sub_self])
  change reading D (x i) = _ at ti
  change reading D (x j) = _ at tj
  change val γ (x i) = _ at gi
  change val γ (x j) = _ at gj
  change price c (x i) = _ at ci
  change price c (x j) = _ at cj
  refine ⟨d,fun l ↦ reading D (f l),fun l ↦ val γ (f l),fun l ↦ price c (f l),?_,?_,?_,?_,?_⟩
  · rw [← map_sum,total,map_sub,tj,ti]
  · rw [← map_sum,total,map_sub,gj,gi]
  · rw [← map_sum,total,map_sub,cj,ci]
  · intro l
    rw [← tj,← ti,← map_sub]
    exact (prop l).2.2
  intro S
  let u := ∑ l ∈ S, f l
  have good : I.Contains (x i + u) := by
    have bound := conformal_subsum (c := f) (fun l _ ↦ (prop l).2.1) (subset_univ S)
    rw [total] at bound
    intro k
    have e := bound k
    have a := li k
    have b := lj k
    simp only [Pi.sub_apply] at e
    rw [Pi.add_apply]
    unfold u
    omega
  have eq : D.T *ᵥ (x i + u) = b := by
    rw [mulVec_add,ei]
    unfold u
    rw [mulVec_sum]
    simp [(fun l ↦ (prop l).1)]
  obtain ⟨l,ql,hl,cl⟩ := ok.best _ good eq
  change T.q l = reading D _ at ql
  change T.h l = val γ _ at hl
  change T.c l ≤ price c _ at cl
  simp only [map_add,ti,gi,ci,u,map_sum] at ql hl cl
  exact ⟨T.c l,⟨l,ql,hl,rfl⟩,cl⟩

end GroupOptimization.DeltaModularIP.Shared.FlowPrivate

end
