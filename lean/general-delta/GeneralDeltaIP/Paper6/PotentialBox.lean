import GeneralDeltaIP.Paper6.PotentialCenter
import GeneralDeltaIP.Paper6.PotentialNarrow

/-! # Signed-pair potential lists for arbitrary register-sized bounds and profits -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Potential

open Finset Matrix Stable Stable.Box
open Stable.Clause (Literal)
open GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

open Certificates TrimodularIP.Program

abbrev Points (n : ℕ) := List (Fin n → ℤ)

def picked {n : ℕ} (z : Fin n → ℤ) (a : Result n) := if a.ok then [z+a.x] else []

def collect {n : ℕ} (z : Fin n → ℤ) (X : Candidates n) := (X.map (picked z)).flatten

def Hits (g d B : ℕ) {n : ℕ} (C : Stable.Box.System (Fin n)) (w : Fin n → ℤ)
    (X : Points n) : Prop :=
  (∀ y ∈ X, holds C y) ∧
  ∀ {H : Type} [AddCommGroup H] [Fintype H] (f : (Fin n → ℤ) → H),
    Fintype.card H ≤ g → Local d f →
    ∀ {I : Type} [Fintype I] (R : I → Reading n), Short C R B → Compatible R f →
    ∀ x, holds C x → ∃ y ∈ X, f y = f x ∧ w ⬝ᵥ x ≤ w ⬝ᵥ y

theorem hit {n g d B : ℕ} {C : Stable.Box.System (Fin n)} {w t : Fin n → ℤ} {X}
    (ht : (∃ x, holds C x) → Center C w t)
    (ans : Captures g d (narrow (B+g+1) C (Stable.Box.floor t)) w X) :
    Hits g d B C w (collect (Stable.Box.floor t) X) := by
  constructor
  · intro y hy
    obtain ⟨Y,hY,hy⟩ := List.mem_flatten.mp hy
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hY
    by_cases ok : a.ok
    · have e := (narrow_iff _).mp (ans.1 a ha ok)
      rw [show y = _ from List.mem_singleton.mp (by simpa only [picked,ite_eq_left ok] using hy : y ∈ [Stable.Box.floor t + a.x])]
      exact e.1
    simp [picked,ok] at hy
  intro H add fin f size loc I fi R short comp x hx
  obtain ⟨a,m,ok,eq,le⟩ := localized size short comp loc hx (ht ⟨x,hx⟩) ans
  exact ⟨_,List.mem_flatten.mpr ⟨_,List.mem_map.mpr ⟨a,m,rfl⟩,by simp [picked,ok]⟩,eq,le⟩

def reduce {n r : ℕ} {C : Stable.Box.System (Fin n)} (pack : Clause.Packing (signs C) r)
    (w z : Fin n → ℤ) (k : ℕ) : SmallJob r where
  n := n
  C := narrow k C z
  w := w
  pack := packing pack _ _
  small := by
    constructor
    · intro i
      simp only [narrow,abs_le]
      have b := clampBounds k (C.upper i - atLit z i)
      omega
    intro i j
    simp only [narrow,abs_le]
    have b := clampBounds (2*k) (C.bound i j - (atLit z i + atLit z j))
    split <;> omega

variable {Ω : Type} {E : Env Ω} {n B : Ω → ℕ}
  {w z : ∀ i, Fin (n i) → ℤ} {C : ∀ i, Stable.Box.System (Fin (n i))}

theorem single {T : Ω → Type} {e : ∀ i, T i → Value} {x : ∀ i, T i}
    (h : SP E (fun i ↦ e i (x i))) : SP E (fun i ↦ .list (e i) [x i]) := by
  refine Run.fixedVector (n := 1) fun j ↦ ?_
  fin_cases j
  exact h

theorem empty {T : Ω → Type} (e : ∀ i, T i → Value) :
    SP E (fun i ↦ .list (e i) []) := by
  exact Run.fixedVector (n := 0) fun j ↦ Fin.elim0 j

theorem pickCode {a : ∀ i, Result (n i)}
    (hz : SP E (fun i ↦ .integerVector (z i))) (h : SP E (fun i ↦ (a i).encode)) :
    SP E (fun i ↦ .list .integerVector (picked (z i) (a i))) := by
  have add : SP E (fun i ↦ .integerVector (z i + (a i).x)) := hz.addHeights h.snd
  have one := single (e := fun i ↦ @Value.integerVector (n i)) (x := fun i ↦ z i+(a i).x) add
  exact (h.fst.ite one (empty (fun i ↦ @Value.integerVector (n i)))).congr fun i ↦ by
    by_cases ha : (a i).ok <;> simp [picked,ha]

theorem collectCode {X : ∀ i, Candidates (n i)}
    (hz : SP E (fun i ↦ .integerVector (z i))) (h : SP E (fun i ↦ encode (X i))) :
    SP E (fun i ↦ .list .integerVector (collect (z i) (X i))) := by
  have l : SP E (fun i ↦ .list (.list .integerVector) ((X i).map (picked (z i)))) := by
    refine Run.listMap (x := X) (e := fun i ↦ @Result.encode (n i))
      (f := fun i ↦ picked (z i)) (d := fun i ↦ Value.list (@Value.integerVector (n i))) h ?_
    intro F l a
    exact pickCode (E := F) (a := fun i ↦ (X i.1).get i.2) (hz.pull l) a
  exact l.flattenList

theorem lists (g d r : ℕ) (pack : ∀ i, Clause.Packing (signs (C i)) r)
    (seed : Act E (fun _ ↦ Seed.seed true)) (arg : Act E (fun i ↦ raw (C i)))
    (cost : Act E (fun i ↦ .integerVector (w i))) (bound : Act E (fun i ↦ .idx (B i))) :
    ∃ X : ∀ i, Points (n i), Act E (fun i ↦ .list .integerVector (X i)) ∧
      ∀ i, Hits g d (B i) (C i) (w i) (X i) := by
  obtain ⟨t,z,ht⟩ := center seed arg cost
  let R := fun i ↦ B i + g + 1
  let J := fun i ↦ reduce (pack i) (w i) (Stable.Box.floor (t i)) (R i)
  have radius : Act E (fun i ↦ .idx (R i)) :=
    mapAct seed bound fun D a ↦ (a.add (Run.const D g)).add (.one D)
  have mat := mapAct seed (radius.pair (arg.pair z)) fun D a ↦
    narrowCode (k := R) (C := C) (z := fun i ↦ Stable.Box.floor (t i)) a.fst a.snd.fst a.snd.snd
  have input : Act E (fun i ↦ (J i).src) := seed.pair (mat.pair cost)
  obtain ⟨q,a,b,run⟩ := SmallJob.solve g d r
  obtain ⟨out,code,reply⟩ := subroutine input ((indexBound cost.len).add (indexBound radius))
    fun i ↦ run (J i)
  choose X eq ans using reply
  have result := mapAct seed (z.pair (actCongr code eq)) fun _ a ↦
    collectCode (X := X) (z := fun i ↦ Stable.Box.floor (t i)) a.fst a.snd
  exact ⟨_,result,fun i ↦ hit (B := B i) (ht i) (ans i)⟩

end GroupOptimization.GeneralDeltaIP.Paper.S6.Potential
