import GeneralDeltaIP.AstraApprox.Frames

/-! # Computing the signs from the first lift alone -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Approx

open Matrix Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

open PortSign PortMinor Binary Function Module
open Paper.S4

variable {E : Type} [Fintype E] {K R : Submodule ℚ (E → ℚ)}
  {v x y z d : E → ℚ} {f g : Form E} {m : ℕ} {T : Matrix (Fin m) E ℤ} {a b : E → ℤ}


open GroupConstrainedIP.Certificates TrimodularIP.Program
open private cap_pair from GeneralDeltaIP.Paper4.Ports

omit [Fintype E] in
theorem self_flip (X : Set E) (v : E → ℚ) : PortSign.flip X (PortSign.flip X v) = v := by
  ext i; by_cases e : i ∈ X <;> simp [PortSign.flip,e]

theorem every_mask (g : Given T a b (0 : Fin 0 → ℚ) 0) (con : Connected T)
    {Q P : Submodule ℚ (E → ℚ)} (sub : Q ≤ P)
    {X Y : Set E} (x : Matches X (Cap.rowSpace T) Q)
    (y : Matches Y (Cap.rowSpace (twin T a b)) P) :
    Matches X (Cap.rowSpace (twin T a b)) P := by
  let d := PortSign.flip Y (PortSign.flip X (1 : E → ℚ))
  have scale (z : E → ℚ) : d * z = PortSign.flip Y (PortSign.flip X z) := by
    ext i
    by_cases f : i ∈ X <;> by_cases t : i ∈ Y <;> simp [d,PortSign.flip,f,t]
  have twice (z : E → ℚ) : d * (d * z) = z := by
    ext i
    by_cases f : i ∈ X <;> by_cases t : i ∈ Y <;> simp [d,PortSign.flip,f,t]
  have h : ∀ v ∈ Cap.rowSpace T, d * v ∈ Cap.rowSpace (twin T a b) := by
    intro v hv
    rw [scale,y,self_flip]
    exact sub ((x _).mp hv)
  have r := diagonalInvariant g con d h
  intro v
  rw [← self_flip Y (PortSign.flip X v),← scale,← y]
  exact ⟨r v,fun hv ↦ twice v ▸ r _ hv⟩

structure Pair where
  n : ℕ
  m : ℕ
  r : ℕ
  T : Mat ℤ m n
  Q : Mat ℤ r n
  ok : ∃ X, Matches X (Cap.rowSpace T) (Cap.rowSpace Q)

namespace Pair

def dim (i : Pair) := i.n + i.m + i.r
def src (i : Pair) := signData i.T i.Q

theorem words : Time dim (fun i ↦ i.src.words) := by
  have n : Time dim Pair.n := Small.base.mono fun i ↦ by unfold dim; omega
  have m : Time dim Pair.m := Small.base.mono fun i ↦ by unfold dim; omega
  have r : Time dim Pair.r := Small.base.mono fun i ↦ by unfold dim; omega
  have row := (n.add n).add (.const 1)
  have mat := fun {p} (h : Time dim p) ↦ ((h.mul row).add h).add (.const 1)
  have pair := fun {p q} (h : Time dim p) (k : Time dim q) ↦ (h.add k).add (.const 1)
  simp only [src,signData,Value.integerMatrix,Value.words,Value.integerVector,
    Value.rats_words,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
  exact pair (.const (Value.pair (.idx 1) (.rat 1)).words) (pair (n.add (.const 1))
    (pair (mat m) (mat r)))

end Pair

theorem nestedSigning : NestedSigning := by
  constructor
  · intro E _ m T a b g con Q P c d sub u v
    obtain ⟨Y,_,t⟩ := common g con c d sub u v
    exact ⟨singleMatch _ _ (cap_pair g).1 c u,fun _ hx ↦ every_mask g con sub hx t⟩
  let H := make Pair.dim Pair.src Pair.words
  have arg : Act H Pair.src := Act.arg _ rfl
  have proc : Computes H fun i y ↦ ∃ X,
      Matches X (Cap.rowSpace i.T) (Cap.rowSpace i.Q) ∧ y = .mask X.toFinset := by
    refine Gain.Reading.Core.chooseAct arg.fst arg.snd fun _ data ↦ ?_
    obtain ⟨X,out,s⟩ := locate (A := Pair.T) (B := Pair.Q) (C := Pair.T) (D := Pair.Q)
      data.fst data.snd.fst data.snd.snd data.snd.fst data.snd.snd
      (fun i ↦ i.ok.imp (fun _ h ↦ ⟨h,h⟩))
    exact ⟨_,out,fun i ↦ ⟨_,(s i).1,rfl⟩⟩
  obtain ⟨_,code,ok⟩ := proc
  obtain ⟨q,d,e,run⟩ := Act.finish (N := Pair.dim) (src := Pair.src)
    (h := Pair.words) (accept := fun i y ↦ ∃ X,
      Matches X (Cap.rowSpace i.T) (Cap.rowSpace i.Q) ∧ y = .mask X.toFinset) code ok
  exact ⟨q,d,e,fun T Q c h v ↦ run ⟨_,_,_,T,Q,singleMatch _ _ c h v⟩⟩

end GroupOptimization.GeneralDeltaIP.Astra.Approx
