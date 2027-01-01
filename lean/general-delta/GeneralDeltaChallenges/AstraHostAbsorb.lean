import GeneralDeltaChallenges.AstraHostConfig

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Host

open Matrix Module GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

/-! # Lemma F.6. Absorbing one shore

The transfer condition is stated for every pair, before restricting
any of the previously added columns. Both the old and new coordinates
are encoded, including the matrix that identifies the retained space. -/

structure Stage where
  m : ℕ
  C : Config m
  valid : C.Valid
  k : ℕ
  Y : Finset (Fin C.n)
  small : k ≤ 2
  earlier : Earlier (overQ C.H) k
  cut : Sep (overQ C.H) k Y
  kept : C.holds Y

namespace Stage

variable (S : Stage)

abbrev shore : Shore S.m := ⟨S.C.toBoard,S.k,S.Y,S.small,S.earlier,S.cut⟩

def src := Value.pair (.pair (.idx 1) (.rat 1)) (.pair S.C.code (.pair (.idx S.k) (.mask S.Y)))

def good (D : Data S.shore) (C' : Config S.m) :=
  D.Valid ∧ C'.Valid ∧ C'.ternary ∧ C'.d = S.C.d - rk (overQ S.C.H) S.Yᶜ + S.k ∧
    C'.d < S.C.d ∧ C'.d + C'.p = S.C.d + S.C.p ∧ C'.t ≤ S.C.t + 1 ∧ C'.n ≤ S.C.n + 2 ∧
    (∃ h : C'.d = D.b,
      C'.W.submatrix (Fin.cast h.symm) id = D.R * S.C.W ∧
      (∀ j, RepresentsDir D.yPlus ((C'.H.submatrix (Fin.cast h.symm) id).col j)) ∧
      ∀ j, RepresentsDir (C'.H.submatrix (Fin.cast h.symm) id) (D.yPlus.col j)) ∧
    ∃ h : S.C.e + S.Yᶜ.card = C'.e, ∀ x ξ, (∑ i, ξ i = 0) →
      (C'.rel (pad S.Yᶜ.card x ∘ Fin.cast h.symm) ξ ↔ S.C.rel x ξ)

end Stage

def Absorb : Prop :=
  BitRun Stage.src fun S y ↦ ∃ (D : Data S.shore) (C' : Config S.m),
    S.good D C' ∧ y = .pair D.code C'.code

end GroupOptimization.GeneralDeltaIP.Astra.Host
