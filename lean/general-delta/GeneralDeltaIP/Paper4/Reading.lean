import GeneralDeltaChallenges.Paper4Center
import GeneralDeltaIP.PortTagged.Results
import GeneralDeltaIP.PortSignCode.Results
import GeneralDeltaIP.ShoreSubblock.Restrict

/-! # Canonical linear readings on the quotient of a wing -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S4.Center

open PortChart Binary BinaryCode
open Pruning (Tree)
open DisplayTree (Model)
open scoped Classical

open Matrix Module

structure Tables (e : ℕ) where
  Q : RecoverRegular.Mat e
  P : RecoverRegular.Mat e

namespace Tables

variable {e n : ℕ} (F : Tables e)

def d := (keys (extra F.Q F.P)).card

def base := makeTable F.Q F.P

def wing : Wing e := ⟨F.d,_,signTable F.base⟩

def Certified := tagged (space F.Q) (space F.P)

structure Presents {X : Finset (Fin n)} (G : Tables X.card) (W : DisplayTree.Space n) : Prop where
  cert : G.Certified
  section_eq : space G.Q = DisplayTree.segment W X true
  project_eq : space G.P = DisplayTree.segment W X false

theorem width (h : F.Certified) : F.d ≤ 2 := by
  obtain ⟨le,dim⟩ := taggedRank _ _ h
  have eq := (extra_ok _ _ le).2.2.2
  exact Nat.le_of_add_le_add_right ((eq.trans_le dim).trans_eq (Nat.add_comm _ _))

theorem signs (h : F.Certified) : F.wing.chart.signed ∧ F.wing.chart.reduce = F.base := by
  obtain ⟨valid,_,sup⟩ := canonical _ _ h
  exact signTableOK _ valid sup

def coordinate (i : ℕ) : (Fin e → Bin) →ₗ[Bin] Bin where
  toFun x := if h : i < F.d then
      BinaryCode.residual (table F.Q) x (order (extra F.Q F.P) ⟨i,h⟩) else 0
  map_add' x y := by
    by_cases h : i < F.d
    · simp [h,BinaryCode.residual,add_vecMul]
      abel
    simp [h]
  map_smul' c x := by
    by_cases h : i < F.d
    · simp [h,BinaryCode.residual,smul_vecMul,mul_sub]
    simp [h]

def reading : (Fin e → Bin) →ₗ[Bin] Triple :=
  LinearMap.pi ![F.coordinate 0,F.coordinate 1,
    if F.d = 2 then F.coordinate 0 + F.coordinate 1 else 0]

def pair (s t : Bin) := s • F.base.a + t • F.base.b

def word (s t : Bin) : Triple :=
  ![if 0 < F.d then s else 0,if 1 < F.d then t else 0,if F.d = 2 then s+t else 0]

theorem permitted (s t : Bin) : allowed F.d (F.word s t) := by
  unfold allowed word
  split_ifs <;> simp_all <;> omega

theorem read_zero (i : ℕ) {x : Fin e → Bin} (hx : x ∈ space F.Q) : F.coordinate i x = 0 := by
  rw [← (sweep _).2] at hx
  have h := (fixed _ (sweep _).1 x).mp hx
  simp [coordinate,h]

theorem zero {x : Fin e → Bin} (hx : x ∈ space F.Q) : F.reading x = 0 := by
  ext i
  fin_cases i <;> simp [reading,read_zero F _ hx]
  split_ifs <;> simp [read_zero F _ hx]

private theorem residual_pair (cert : F.Certified) (s t : Bin) :
    BinaryCode.residual (table F.Q) (F.pair s t) = F.pair s t := by
  have le := (taggedRank _ _ cert).1
  have zero := (extra_ok _ _ le).2.2.1
  have axis_mem (i : ℕ) :
      axis (basis (extra F.Q F.P)) i ∈ space (extra F.Q F.P) := by
    rw [← (basisResult _).1]
    unfold axis
    split
    · exact Submodule.subset_span ⟨_,rfl⟩
    exact Submodule.zero_mem _
  have mem := (space (extra F.Q F.P)).add_mem
    ((space (extra F.Q F.P)).smul_mem s (axis_mem 0))
    ((space (extra F.Q F.P)).smul_mem t (axis_mem 1))
  have tab : F.pair s t ᵥ* table F.Q ∈ space F.Q := by
    rw [← (sweep _).2,mem_space_iff]
    exact ⟨_,rfl⟩
  have off : F.pair s t ᵥ* table F.Q = 0 := by
    refine congrArg Subtype.val ((SignTable.order_bijective F.Q).1
      (a₁ := ⟨_,tab⟩) (a₂ := 0) (funext fun i ↦ ?_))
    have hit : order F.Q i ∈ pivots (table F.Q) := (keys F.Q).orderEmbOfFin_mem rfl i
    exact ((sweep _).1.read_pivot _ hit).trans (zero _ mem i)
  rw [BinaryCode.residual,off,sub_zero]

private theorem coord_pair (cert : F.Certified) (s t : Bin) (i : ℕ) :
    F.coordinate i (F.pair s t) =
      if i < F.d then (if i = 0 then s else if i = 1 then t else 0) else 0 := by
  have value (a : ℕ) (hi : i < F.d) :
      axis (basis (extra F.Q F.P)) a (order (extra F.Q F.P) ⟨i,hi⟩) =
      if i = a then 1 else 0 := by
    by_cases ha : a < F.d
    · have h := congrArg (fun M ↦ M ⟨a,ha⟩ ⟨i,hi⟩) (basisResult (extra F.Q F.P)).2.1
      simpa [axis,show a < (keys (extra F.Q F.P)).card from ha,
        Matrix.one_apply,Fin.ext_iff,eq_comm] using h
    have ne : i ≠ a := by omega
    simp [axis,show ¬ a < (keys (extra F.Q F.P)).card from ha,ne]
  change (if h : i < F.d then BinaryCode.residual (table F.Q) (F.pair s t)
    (order (extra F.Q F.P) ⟨i,h⟩) else 0) = _
  by_cases hi : i < F.d
  · rw [dite_eq_left hi,ite_eq_left hi,residual_pair F cert]
    change s * axis (basis (extra F.Q F.P)) 0 _ + t * axis (basis (extra F.Q F.P)) 1 _ = _
    rw [value _ hi,value _ hi]
    split_ifs <;> simp_all
  simp [hi]

theorem read_pair (cert : F.Certified) (s t : Bin) :
    F.reading (F.pair s t) = F.word s t := by
  ext i
  fin_cases i <;> simp [reading,word,coord_pair F cert]
  split_ifs <;> simp_all [coord_pair F cert]

theorem read_eq (cert : F.Certified) {x : Fin e → Bin} {s t : Bin}
    (h : x - F.pair s t ∈ space F.Q) : F.reading x = F.word s t := by
  have zero' := F.zero h
  rw [map_sub,sub_eq_zero,read_pair F cert] at zero'
  exact zero'

theorem project_iff (cert : F.Certified) (x : Fin e → Bin) :
    x ∈ space F.P ↔ ∃ s t, x - F.pair s t ∈ space F.Q := by
  have span : F.base.spans (space F.Q) (space F.P) := (canonical _ _ cert).2.1
  rw [← span.2,mem_mat,span.1]
  rfl

theorem normalize (s t : Bin) :
    F.pair (F.word s t 0) (F.word s t 1) = F.pair s t := by
  have a : ¬ 0 < F.d → F.base.a = 0 := fun h ↦ by
    simp [base,makeTable,axis,show ¬ 0 < (keys (extra F.Q F.P)).card from h]
  have b : ¬ 1 < F.d → F.base.b = 0 := fun h ↦ by
    simp [base,makeTable,axis,show ¬ 1 < (keys (extra F.Q F.P)).card from h]
  unfold pair word
  split_ifs <;> simp_all

theorem permitted_iff (t : Triple) : allowed F.d t ↔ t = F.word (t 0) (t 1) := by
  constructor
  · rintro ⟨a,b,c⟩
    ext i
    fin_cases i <;> simp [word]
    · exact a
    · exact b
    exact c
  exact fun h ↦ h.symm ▸ F.permitted _ _

end Tables

end GroupOptimization.GeneralDeltaIP.Paper.S4.Center
