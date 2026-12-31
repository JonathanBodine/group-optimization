import GeneralDeltaIP.HeightDisplay.Linear
import GeneralDeltaIP.HeightDisplay.Tests
import GeneralDeltaIP.CircuitIntervals.Results

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Terrain

open Gain Terminals Matrix Circuits

namespace HeightsFrame

variable {n q : ℕ} {F : Frame n} (h : F.Valid q)

def shift (F : Frame n) (p : Vertex F → ℝ) := (realMatrix F.P)ᵀ *ᵥ coord F p

theorem value (p : Vertex F → ℝ) (odd : (atlas h).Odd p) (j : Test F) :
    (atlas h).value j p = realGain j.z ⬝ᵥ shift F p := by
  change p j.a - p j.b = realGain j.z ⬝ᵥ (realMatrix F.P)ᵀ *ᵥ coord F p
  rw [dotProduct_mulVec,vecMul_transpose,real_image]
  exact (j.read p odd).symm

theorem passes {l u : Fin n → ℝ} {p : Vertex F → ℝ}
    (box : ∀ i, l i ≤ u i) (odd : (atlas h).Odd p) (pass : (atlas h).Passes l u p) :
    ∃ v, Inside l u (shift F p + (realMatrix F.M)ᵀ *ᵥ v) := by
  apply circuitIntervals F.M _ l u box
  intro z hz
  obtain ⟨j,rfl⟩ := hasTest h hz
  obtain ⟨x,hx,eq⟩ := pass j
  exact ⟨x,hx,eq.trans (value h p odd j)⟩

theorem realizes {p : Vertex F → ℝ} (odd : (atlas h).Odd p) (v : Fin F.f → ℝ) :
    (atlas h).Realizes (shift F p + (realMatrix F.M)ᵀ *ᵥ v) p := by
  refine ⟨odd,fun j ↦ ?_⟩
  have eq : realMatrix F.M *ᵥ realGain j.z = 0 := j.circ.elementary.mem
  change realGain j.z ⬝ᵥ (shift F p + (realMatrix F.M)ᵀ *ᵥ v) = _
  rw [value h p odd j,dotProduct_add,dotProduct_mulVec,vecMul_transpose,eq,zero_dotProduct,add_zero]

theorem vector {x : Fin n → ℝ} {p : Vertex F → ℝ} (hx : (atlas h).Realizes x p) :
    ∃ v : Fin F.f → ℝ, (realMatrix (stack F.P F.M))ᵀ *ᵥ (Fin.append (coord F p) v) = x := by
  have pass : (atlas h).Passes x x p := fun j ↦ ⟨x,fun _ ↦ ⟨le_rfl,le_rfl⟩,hx.2 j⟩
  obtain ⟨v,hv⟩ := passes h (fun _ ↦ le_rfl) hx.1 pass
  refine ⟨v, ?_⟩
  rw [join]
  exact funext fun i ↦ le_antisymm (hv i).2 (hv i).1

theorem unique {x : Fin n → ℝ} {p p' : Vertex F → ℝ}
    (hp : (atlas h).Realizes x p) (hp' : (atlas h).Realizes x p') : p = p' := by
  obtain ⟨v,hv⟩ := vector h hp
  obtain ⟨w,hw⟩ := vector h hp'
  have inj : Function.Injective (realMatrix (stack F.P F.M))ᵀ.mulVec :=
    mulVec_injective_iff.mpr (realFull (full h))
  have eq := inj (hv.trans hw.symm)
  have same (i) : p (some (i,false)) = p' (some (i,false)) :=
    (Fin.append_left _ v i).symm.trans ((congrFun eq (i.castAdd _)).trans (Fin.append_left _ w i))
  funext j
  rcases j with _ | ⟨i,_ | _⟩
  · exact (zero (F := F) hp.1).trans (zero (F := F) hp'.1).symm
  · exact same i
  exact (hp.1 (some (i,false))).trans ((congrArg Neg.neg (same i)).trans
    (hp'.1 (some (i,false))).symm)

theorem lattice (l u : Fin n → ℤ) (p : Vertex F → ℝ) (box : ∀ i, l i ≤ u i)
    (odd : (atlas h).Odd p) (int : (atlas h).Integral p)
    (pass : (atlas h).Passes (realGain l) (realGain u) p) :
    ∃ x : Fin n → ℤ, (∀ i, l i ≤ x i ∧ x i ≤ u i) ∧ (atlas h).Realizes (realGain x) p := by
  obtain ⟨v,hv⟩ := passes h (fun i ↦ Int.cast_le.mpr (box i)) odd pass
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
  have res := realizes h odd w
  rw [hb,hw] at res
  rwa [show realGain (b+y) = realGain b + realGain y by ext; simp [realGain]]

theorem valid : (atlas h).Valid where
  toLocal := localTests h
  unique _ _ _ hp hq := unique h hp hq
  lift _ _ _ box odd pass := by
    obtain ⟨v,hv⟩ := passes h box odd pass
    exact ⟨_,hv,realizes h odd v⟩
  lattice := lattice h

theorem existsRealized (x : Fin n → ℝ) :
    (∃ v, (realMatrix (stack F.P F.M))ᵀ *ᵥ v = x) ↔ ∃ p, (atlas h).Realizes x p := by
  constructor
  · rintro ⟨v,rfl⟩
    let a := v ∘ Fin.castAdd F.f
    let p : Vertex F → ℝ := fun u ↦ match u with
      | none => 0
      | some (i,b) => if b then -a i else a i
    have odd : (atlas h).Odd p := by
      rintro (_ | ⟨i,_ | _⟩) <;> simp [p,atlas,mirror,rev]
    rw [split]
    exact ⟨p,realizes h odd (v ∘ Fin.natAdd F.t)⟩
  rintro ⟨p,hp⟩
  obtain ⟨v,hv⟩ := vector h hp
  exact ⟨_,hv⟩

end HeightsFrame

open HeightsFrame

theorem display : Display := by
  intro q n F h
  obtain ⟨k,U,eq,ker⟩ := dualMatrix (full h)
  refine ⟨k,U,atlas h,?_,valid h,fun x _ ↦ (ker x).trans (existsRealized h x),pack F h,
    fun _ he ↦ by cases he⟩
  rw [eq,Complement.stack_space,sup_comm]
  rfl

end GroupOptimization.GeneralDeltaIP.Terrain
