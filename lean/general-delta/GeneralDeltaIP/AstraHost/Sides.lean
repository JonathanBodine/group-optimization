import GeneralDeltaChallenges.AstraHostAbsorb
import GeneralDeltaIP.AstraHost.Start

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Host

open Matrix Module GroupSFM GroupSFM.Machine GroupConstrainedIP
open Polyhedra IP GroupConstrainedIP.Certificates TrimodularIP.Margin TrimodularIP.Program
open scoped Classical

/-! # Choosing the surviving sites

Keep a site precisely when the private X projection kills all its marks.
If this fails, at least two members of any marked triangle must be on X.
The same coordinate test works for zero and singleton lists. -/

variable {m p q d n : ℕ}

theorem as_col {J : Type} {A : Matrix (Fin d) J ℤ} (i : J) :
    RepresentsDir A (A.col i) := .inr ⟨_,.refl _⟩

theorem RepresentsDir.lift {I J : Type} {A : Matrix (Fin d) I ℤ} {B : Matrix (Fin p) J ℤ}
    {v : Fin d → ℤ} (h : RepresentsDir A v) (L : Mat ℤ p d)
    (g : ∀ i, RepresentsDir B (L *ᵥ A.col i)) : RepresentsDir B (L *ᵥ v) := by
  rcases h with rfl|⟨i,e⟩
  · exact .inl (mulVec_zero _)
  exact (g i).of_dir (e.map L)

theorem RepresentsDir.zero {I : Type} {A : Matrix (Fin d) I ℤ} {v : Fin d → ℤ}
    (h : RepresentsDir A v) {L : Mat ℤ p d} (g : L * A = 0) : L *ᵥ v = 0 := by
  rcases h with rfl|⟨i,e⟩
  · exact mulVec_zero _
  have z := e.map L
  rw [← col_mul_eq_mulVec_col,g] at z
  rcases z with e|e <;> simpa using e

theorem one_side {T : Mat ℤ d 3} {P : Mat ℤ p d} {Q : Mat ℤ q d}
    (h : Shape T) (u : ∀ i, P *ᵥ T.col i = 0 ∨ Q *ᵥ T.col i = 0) :
    P * T = 0 ∨ Q * T = 0 := by
  have build {a : ℕ} {L : Mat ℤ a d} (h₀ : L *ᵥ T.col 0 = 0)
      (h₁ : L *ᵥ T.col 1 = 0) (h₂ : L *ᵥ T.col 2 = 0) : L * T = 0 := by
    ext i j
    fin_cases j
    · exact congrFun h₀ i
    · exact congrFun h₁ i
    exact congrFun h₂ i
  rcases h with ⟨b,c⟩|⟨_,_,_,s,hs,e⟩
  · rcases u 0 with h|h
    · exact .inl (build h (by rw [b,mulVec_zero]) (by rw [c,mulVec_zero]))
    exact .inr (build h (by rw [b,mulVec_zero]) (by rw [c,mulVec_zero]))
  have combine {a : ℕ} {L : Mat ℤ a d}
      (t : (L *ᵥ T.col 0 = 0 ∧ L *ᵥ T.col 1 = 0) ∨
        (L *ᵥ T.col 0 = 0 ∧ L *ᵥ T.col 2 = 0) ∨
        (L *ᵥ T.col 1 = 0 ∧ L *ᵥ T.col 2 = 0)) : L * T = 0 := by
    rcases t with ⟨h,g⟩|⟨h,g⟩|⟨h,g⟩
    · exact build h g (by rw [e,mulVec_add,mulVec_smul,h,g,smul_zero,add_zero])
    · refine build h ?_ g
      rw [e,mulVec_add,mulVec_smul,h,zero_add] at g
      exact (smul_eq_zero.mp g).resolve_left hs.ne_zero
    refine build ?_ h g
    rw [e,mulVec_add,mulVec_smul,h,smul_zero,add_zero] at g
    exact g
  have a := u 0
  have b := u 1
  have c := u 2
  by_cases y : P *ᵥ T.col 0 = 0 ∧ P *ᵥ T.col 1 = 0 ∨
      P *ᵥ T.col 0 = 0 ∧ P *ᵥ T.col 2 = 0 ∨ P *ᵥ T.col 1 = 0 ∧ P *ᵥ T.col 2 = 0
  · exact .inl (combine y)
  exact .inr (combine (by tauto))

theorem cut_col {Y : Finset (Fin n)} {A : Mat ℤ d n} {i : Fin n} (h : i ∈ Y) :
    ∃ j, A.col i = (A.submatrix id (Y.orderEmbOfFin rfl)).col j := by
  obtain ⟨j,e⟩ := show i ∈ Set.range (Y.orderEmbOfFin rfl) by simpa
  exact ⟨j,congrArg A.col e.symm⟩

namespace Shore

variable (S : Shore m)

def O := S.data.R - slots S.data.s * S.data.proj

theorem o_zero : S.O * S.part S.Yᶜ = 0 := by
  rw [O,Matrix.sub_mul,Matrix.mul_assoc (slots _),S.residuals,S.residuals',sub_self]

theorem marked_side {v : Fin S.d → ℤ} (h : RepresentsDir S.H v) :
    S.data.Q *ᵥ v = 0 ∨ S.O *ᵥ v = 0 := by
  rcases h with rfl|⟨j,e⟩
  · exact .inl (mulVec_zero _)
  by_cases y : j ∈ S.Y
  · obtain ⟨l,g⟩ := cut_col (A := S.H) y
    exact .inl (RepresentsDir.zero (.inr ⟨l,g ▸ e⟩) S.lost_zero)
  obtain ⟨l,g⟩ := cut_col (A := S.H) (Finset.mem_compl.mpr y)
  exact .inr (RepresentsDir.zero (.inr ⟨l,g ▸ e⟩) S.o_zero)

theorem readY {n : ℕ} {A : Mat ℤ S.d n} (h : S.data.Q * A = 0) :
    S.data.L * (S.data.R * A) = A := by
  rw [← Matrix.mul_assoc,eq_sub_of_add_eq' S.total,Matrix.sub_mul,Matrix.one_mul,
    Matrix.mul_assoc,h,Matrix.mul_zero,sub_zero]

theorem readYv {v : Fin S.d → ℤ} (h : S.data.Q *ᵥ v = 0) :
    S.data.L *ᵥ S.data.R *ᵥ v = v := by
  rw [mulVec_mulVec,eq_sub_of_add_eq' S.total,sub_mulVec,one_mulVec,
    ← mulVec_mulVec,h,mulVec_zero,sub_zero]

theorem boundary {j : Fin S.n} (x : S.O *ᵥ S.H.col j = 0) (y : S.data.Q *ᵥ S.H.col j = 0) :
    ∃ i, Dir (S.H.col j) (S.data.T.col i) := by
  apply S.direction
  rw [← S.common]
  have e : S.data.w *ᵥ S.data.proj *ᵥ S.H.col j = S.H.col j := by
    rw [O,sub_mulVec,sub_eq_zero] at x
    rw [Data.w,← slots_mul,← mulVec_mulVec,mulVec_mulVec (S.H.col j),← x,S.readYv y]
  refine ⟨fun l ↦ ((S.data.proj *ᵥ S.H.col j) l : ℚ),?_⟩
  ext i
  simpa [overQ,mulVec,dotProduct] using congrArg (fun v ↦ (v i : ℚ)) e

theorem rep_part {v : Fin S.d → ℤ} (h : RepresentsDir S.H v) (Z : Finset (Fin S.n))
    (g : ∀ j ∉ Z, Dir v (S.H.col j) → ∃ i, Dir (S.H.col j) (S.data.T.col i)) :
    RepresentsDir ((S.part Z).fromCols S.data.T) v := by
  rcases h with rfl|⟨j,e⟩
  · exact .inl rfl
  by_cases z : j ∈ Z
  · obtain ⟨i,a⟩ := cut_col (A := S.H) z
    exact .inr ⟨.inl i,e.trans (.inl a)⟩
  obtain ⟨i,a⟩ := g j z e
  exact .inr ⟨.inr i,e.trans a⟩

abbrev readX := rjoin S.data.Q S.data.proj
abbrev xp := S.readX * ((S.part S.Yᶜ).fromCols S.data.T)

theorem xp_tu : S.xp.IsTotallyUnimodular := by
  let f : Fin (S.a + S.k) → Fin S.k ⊕ Fin S.a := Sum.swap ∘ finSumFinEquiv.symm
  have e : S.readX = S.data.mapX.submatrix f id := by
    rw [readX,rjoin_eq,Data.mapX]
    ext i j
    change (fromRows S.data.Q S.data.proj) (finSumFinEquiv.symm i) j =
      (fromRows S.data.proj S.data.Q) (finSumFinEquiv.symm i).swap j
    cases finSumFinEquiv.symm i <;> rfl
  unfold xp
  rw [e]
  exact S.xtu.submatrix f id

theorem repX {v : Fin S.d → ℤ} (h : RepresentsDir S.H v) (a : S.O *ᵥ v = 0) :
    RepresentsDir S.xp (S.readX *ᵥ v) := by
  refine (S.rep_part h S.Yᶜ ?_).map S.readX
  intro j g e
  obtain ⟨l,b⟩ := cut_col (A := S.H) (Finset.notMem_compl.mp g)
  refine S.boundary ?_ (RepresentsDir.zero (.inr ⟨l,.inl b⟩) S.lost_zero)
  rcases e with rfl|rfl <;> simpa [mulVec_neg] using a

theorem repY {v : Fin S.d → ℤ} (h : RepresentsDir S.H v) (a : S.data.Q *ᵥ v = 0) :
    RepresentsDir S.data.yPlus (S.data.R *ᵥ v) := by
  refine (S.rep_part h S.Y ?_).map S.data.R
  intro j g e
  obtain ⟨l,b⟩ := cut_col (A := S.H) (Finset.mem_compl.mpr g)
  refine S.boundary (RepresentsDir.zero (.inr ⟨l,.inl b⟩) S.o_zero) ?_
  rcases e with rfl|rfl <;> simpa [mulVec_neg] using a

end Shore

end GroupOptimization.GeneralDeltaIP.Astra.Host
