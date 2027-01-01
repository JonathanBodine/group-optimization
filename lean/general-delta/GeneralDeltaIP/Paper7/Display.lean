import GeneralDeltaChallenges.Paper7Selection
import GeneralDeltaIP.HeightDisplay.Results
import GeneralDeltaIP.HeightCopies.Results

/-! # Presenting a coherent row space without a rank assumption on raw ports

Only the circuit exports are needed from the coherent blocks. We use the
private comparisons and signed coordinate maps of `Terrain.HeightsFrame`
without the stronger presentation-specific rank condition.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S7.Sheet

open Gain Terrain Terrain.HeightsFrame Terminals Circuits Matrix Function Finset
open scoped Classical
open private unbalanced from GeneralDeltaIP.HeightDisplay.Graph
open private endpoint atSite active from GeneralDeltaIP.HeightDisplay.Tests
open private pull_none from GeneralDeltaIP.HeightCopies.Results

section
variable {n q : ℕ} (F : Terminals.Frame n)

theorem sheetPack (h : Coherent F q) : (mirror F).Pack univ q := by
  intro A good apart
  let e := A.equivFin.symm
  apply h.bound (fun j ↦ project F (e j))
  · intro i j ne
    have dis := apart _ (e i).property _ (e j).property (fun eq ↦ ne
      (e.injective (Subtype.ext eq)))
    exact disjoint_left.mpr fun v hi hj ↦ disjoint_left.mp dis
      (mem_filter.mp hi).2 (mem_filter.mp hj).2
  intro i
  exact unbalanced F (good _ (e i).property).2.1 (good _ (e i).property).2.2

variable {F}

theorem sheetFull (h : Coherent F q) : LinearIndependent ℚ (overQ (stack F.P F.M)).row := by
  have swap : (overQ (stack F.P F.M)).row ∘ finSumFinEquiv =
      ((overQ F.P).fromRows (overQ F.M)).row := by
    funext i j
    change ((stack F.P F.M).submatrix finSumFinEquiv id |>.map (Int.castRingHom ℚ)) i j = _
    rw [StackedBound.reindex]
    cases i <;> rfl
  rw [← linearIndependent_equiv finSumFinEquiv,swap]
  exact h.independent

private theorem localBlock (h : Coherent F q) {z} (circ : Circuits.Circuit (Circuits.null F.M) z) :
    ∃ i, ∀ j ∉ F.S i, z j = 0 := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp (realVec_eq_zero.not.mp circ.elementary.ne)
  obtain ⟨i,hi,_⟩ := h.partition j
  let w := fun k ↦ if k ∈ F.S i then z k else 0
  have nz : w ≠ 0 := fun e ↦ hj (by simpa [w,hi] using congrFun e j)
  have ker : F.M *ᵥ w = 0 := by
    funext r
    obtain ⟨d,hd⟩ := h.privateRows r
    by_cases e : d = i
    · subst d
      refine Eq.trans ?_ (congrFun (mem_null.mp circ.elementary.mem) r)
      change ∑ k, F.M r k * w k = ∑ k, F.M r k * z k
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases s : k ∈ F.S i
      · simp [w,s]
      simp [hd k s]
    change ∑ k, F.M r k * w k = 0
    apply Finset.sum_eq_zero
    intro k _
    by_cases s : k ∈ F.S i
    · have miss : k ∉ F.S d := fun t ↦ e ((h.partition k).unique t s)
      simp [hd k miss]
    simp [w,s]
  have sub : support (realVec w) ⊆ support (realVec z) := by
    rw [support_realVec,support_realVec]
    intro k hk e
    exact hk (by simp [w,e])
  have same := circ.elementary.minimal _ (mem_null.mpr ker) (realVec_eq_zero.not.mpr nz) sub
  rw [support_realVec,support_realVec] at same
  refine ⟨i,fun k hk ↦ ?_⟩
  by_contra ne
  exact (show w k ≠ 0 from same.symm.subset ne) (ite_eq_right hk)

theorem sheetHasTest (h : Coherent F q) {z} (circ : Circuits.Circuit (Circuits.null F.M) z) :
    ∃ j : Test F, j.z = z := by
  obtain ⟨i,sub⟩ := localBlock h circ
  obtain ⟨x,hx,y,hy,eq⟩ := h.exports i z circ sub
  obtain ⟨a,ha,va⟩ := endpoint hx
  obtain ⟨b,hb,vb⟩ := endpoint hy
  refine ⟨⟨z,circ,i,sub,a,b,ha,hb,fun p odd ↦ ?_⟩,rfl⟩
  have expand : realGain (x - y) = realGain x - realGain y := by
    ext j
    simp [realGain]
  rw [eq,expand,sub_dotProduct,va p odd,vb p odd]

def sheetAtlas (h : Coherent F q) : Atlas n where
  I := Fin n
  J := Test F
  V := Vertex F
  G := mirror F
  owner i := (h.partition i).choose
  block := Test.block
  left := Test.a
  right := Test.b
  z := Test.z
  sites := sites F

theorem sheetLocalTests (h : Coherent F q) : (sheetAtlas h).Local where
  unit j := (TrimodularIP.Sites.UnitSpace.of_null h.tu).unit j.z j.circ
  support j i ne := (h.partition i).unique (h.partition i).choose_spec.1
    (by_contra fun e ↦ ne (j.supp i e))
  ends j := ⟨atSite j.left,atSite j.right⟩
  link j a b := by
    obtain ⟨v,hv,left⟩ := active j.left a
    obtain ⟨w,hw,right⟩ := active j.right b
    change j.a = j.b ∨ adj F j.a j.b
    rw [left,right]
    exact .inr ⟨j.block,hv,hw,iff_of_true rfl rfl⟩
  clique := clique F

end

section
variable {n q : ℕ} {F : Terminals.Frame n} (h : Coherent F q)


theorem sheetValue (p : Vertex F → ℝ) (odd : (sheetAtlas h).Odd p) (j : Test F) :
    (sheetAtlas h).value j p = realGain j.z ⬝ᵥ shift F p := by
  change p j.a - p j.b = realGain j.z ⬝ᵥ (realMatrix F.P)ᵀ *ᵥ coord F p
  rw [dotProduct_mulVec,vecMul_transpose,real_image]
  exact (j.read p odd).symm

theorem sheetPasses {l u : Fin n → ℝ} {p : Vertex F → ℝ}
    (box : ∀ i, l i ≤ u i) (odd : (sheetAtlas h).Odd p) (pass : (sheetAtlas h).Passes l u p) :
    ∃ v, Inside l u (shift F p + (realMatrix F.M)ᵀ *ᵥ v) := by
  apply circuitIntervals F.M _ l u box
  intro z hz
  obtain ⟨j,rfl⟩ := sheetHasTest h hz
  obtain ⟨x,hx,eq⟩ := pass j
  exact ⟨x,hx,eq.trans (sheetValue h p odd j)⟩

theorem sheetRealizes {p : Vertex F → ℝ} (odd : (sheetAtlas h).Odd p) (v : Fin F.f → ℝ) :
    (sheetAtlas h).Realizes (shift F p + (realMatrix F.M)ᵀ *ᵥ v) p := by
  refine ⟨odd,fun j ↦ ?_⟩
  have eq : realMatrix F.M *ᵥ realGain j.z = 0 := j.circ.elementary.mem
  change realGain j.z ⬝ᵥ (shift F p + (realMatrix F.M)ᵀ *ᵥ v) = _
  rw [sheetValue h p odd j,dotProduct_add,dotProduct_mulVec,vecMul_transpose,eq,zero_dotProduct,add_zero]

theorem sheetVector {x : Fin n → ℝ} {p : Vertex F → ℝ} (hx : (sheetAtlas h).Realizes x p) :
    ∃ v : Fin F.f → ℝ, (realMatrix (stack F.P F.M))ᵀ *ᵥ (Fin.append (coord F p) v) = x := by
  have pass : (sheetAtlas h).Passes x x p := fun j ↦ ⟨x,fun _ ↦ ⟨le_rfl,le_rfl⟩,hx.2 j⟩
  obtain ⟨v,hv⟩ := sheetPasses h (fun _ ↦ le_rfl) hx.1 pass
  refine ⟨v, ?_⟩
  rw [join]
  exact funext fun i ↦ le_antisymm (hv i).2 (hv i).1

theorem sheetUnique {x : Fin n → ℝ} {p p' : Vertex F → ℝ}
    (hp : (sheetAtlas h).Realizes x p) (hp' : (sheetAtlas h).Realizes x p') : p = p' := by
  obtain ⟨v,hv⟩ := sheetVector h hp
  obtain ⟨w,hw⟩ := sheetVector h hp'
  have inj : Function.Injective (realMatrix (stack F.P F.M))ᵀ.mulVec :=
    mulVec_injective_iff.mpr (realFull (sheetFull h))
  have eq := inj (hv.trans hw.symm)
  have same (i) : p (some (i,false)) = p' (some (i,false)) :=
    (Fin.append_left _ v i).symm.trans ((congrFun eq (i.castAdd _)).trans (Fin.append_left _ w i))
  funext j
  rcases j with _ | ⟨i,_ | _⟩
  · exact (zero (F := F) hp.1).trans (zero (F := F) hp'.1).symm
  · exact same i
  exact (hp.1 (some (i,false))).trans ((congrArg Neg.neg (same i)).trans
    (hp'.1 (some (i,false))).symm)

theorem sheetLattice (l u : Fin n → ℤ) (p : Vertex F → ℝ) (box : ∀ i, l i ≤ u i)
    (odd : (sheetAtlas h).Odd p) (int : (sheetAtlas h).Integral p)
    (pass : (sheetAtlas h).Passes (realGain l) (realGain u) p) :
    ∃ x : Fin n → ℤ, (∀ i, l i ≤ x i ∧ x i ≤ u i) ∧ (sheetAtlas h).Realizes (realGain x) p := by
  obtain ⟨v,hv⟩ := sheetPasses h (fun i ↦ Int.cast_le.mpr (box i)) odd pass
  choose a ha using fun i ↦ int (some (i,false))
  let b := F.Pᵀ *ᵥ a
  have hb : shift F p = realGain b := by
    have ec : coord F p = realGain a := funext ha
    rw [shift,ec]
    exact real_image F.Pᵀ a
  have bx : Inside (realGain (l - b)) (realGain (u - b)) ((realMatrix F.M)ᵀ *ᵥ v) := by
    rw [hb] at hv
    intro i
    have bd := hv i
    simp only [realGain, Pi.sub_apply,Int.cast_sub,Pi.add_apply] at bd ⊢
    constructor <;> linarith
  have rank : LinearIndependent ℚ (overQ F.M).row :=
    h.independent.comp Sum.inr Sum.inr_injective
  obtain ⟨y,hy,w,hw⟩ := roundImage rank h.tu v _ _ bx
  refine ⟨b + y,fun i ↦ ?_,?_⟩
  · have bd := hy i
    simp only [Pi.sub_apply,Pi.add_apply] at bd ⊢
    omega
  have res := sheetRealizes h odd w
  rw [hb,hw] at res
  rwa [show realGain (b+y) = realGain b + realGain y by ext; simp [realGain]]

theorem sheetValid : (sheetAtlas h).Valid where
  toLocal := sheetLocalTests h
  unique _ _ _ hp hq := sheetUnique h hp hq
  lift _ _ _ box odd pass := by
    obtain ⟨v,hv⟩ := sheetPasses h box odd pass
    exact ⟨_,hv,sheetRealizes h odd v⟩
  lattice := sheetLattice h

theorem sheetExistsRealized (x : Fin n → ℝ) :
    (∃ v, (realMatrix (stack F.P F.M))ᵀ *ᵥ v = x) ↔ ∃ p, (sheetAtlas h).Realizes x p := by
  constructor
  · rintro ⟨v,rfl⟩
    let a := v ∘ Fin.castAdd F.f
    let p : Vertex F → ℝ := fun u ↦ match u with
      | none => 0
      | some (i,b) => if b then -a i else a i
    have odd : (sheetAtlas h).Odd p := by
      rintro (_ | ⟨i,_ | _⟩) <;> simp [p,sheetAtlas,mirror,rev]
    rw [split]
    exact ⟨p,sheetRealizes h odd (v ∘ Fin.natAdd F.t)⟩
  rintro ⟨p,hp⟩
  obtain ⟨v,hv⟩ := sheetVector h hp
  exact ⟨_,hv⟩

end

theorem display {n q : ℕ} {F : Terminals.Frame n} (h : Coherent F q) :
    views q none n (Binary.dual F.space) := by
  obtain ⟨k,U,eq,ker⟩ := dualMatrix (sheetFull h)
  refine ⟨k,U,sheetAtlas h,?_,sheetValid h,fun x _ ↦ (ker x).trans (sheetExistsRealized h x),sheetPack F h,
    fun _ he ↦ by cases he⟩
  rw [eq,Complement.stack_space,sup_comm]
  rfl


theorem copied_view {n q m k : ℕ} {F : Terminals.Frame m} (h : Coherent F q)
    {T : Matrix (Fin k) (Fin m) ℤ} (ht : Cap.rowSpace T = Binary.dual F.space)
    {π : Fin n → Fin m} {τ : Fin n → ℤ} (unit : ∀ i, |τ i| = 1) :
    Fits (views q none) (copied T π τ) :=
  pull_none (U := T) (by rw [Fits,ht]; exact display h) π τ unit

end GroupOptimization.GeneralDeltaIP.Paper.S7.Sheet
