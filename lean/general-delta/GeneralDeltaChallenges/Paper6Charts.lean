import GeneralDeltaChallenges.PortReader

/-! # Theorem 6.3(1)–(2), the local trace charts

The equivalence e lists the identity columns first, without changing
the physical labels. The trace of a kernel vector is the list of
successive increments of the partial sums 0, Ax, 0. For r = 1 this
retains the implied negative coordinate too. The row chart records the
r successive site differences and their negative sum. Basis here
means unique coefficients in every commutative ring, in particular
over the rationals and over the integers.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Charts

open Matrix Polyhedra Binary PortMinor PortSign

variable {n p k r : ℕ} (T : Mat ℤ p n) (A : Mat ℤ r n)
  (e : Fin p ⊕ Fin k ≃ Fin n)

/-- Full row rank and active channels of precisely the indicated rank. -/
inductive Local (T : Mat ℤ p n) : {r : ℕ} → Mat ℤ r n → Prop
  | none (tu : T.IsTotallyUnimodular) (full : LinearIndependent ℚ (rat T).row) :
      Local T (0 : Mat ℤ 0 n)
  | one (a : Fin n → ℤ) (tu : (PortSign.append T a).IsTotallyUnimodular)
      (full : LinearIndependent ℚ (rat (PortSign.append T a)).row) :
      Local T (Matrix.of ![a])
  | two (a b : Fin n → ℤ) (tu : (layout T a b).IsTotallyUnimodular)
      (full : LinearIndependent ℚ (rat (twin T a b)).row) :
      Local T (Matrix.of ![a,b])

structure Ready : Prop where
  pivot : T.submatrix id (e ∘ Sum.inl) = 1
  clear : A.submatrix id (e ∘ Sum.inl) = 0
  localData : Local T A
  connected : linked (dual (Cap.rowSpace T))

def increments : Mat ℤ (r+1) n :=
  Matrix.of fun j i ↦
    (if h : j.val < r then A ⟨j.val,h⟩ i else 0) -
    (if h : j.val = 0 then 0 else A ⟨j.val-1,by omega⟩ i)

def marks (r : ℕ) : Mat ℤ r (r+1) :=
  Matrix.of fun i j ↦ if j = i.castSucc then 1 else if j = Fin.last r then -1 else 0

def kernel : Matrix (Fin k) ((Fin p ⊕ Fin k) ⊕ Fin (r+1)) ℤ :=
  ((-(T.submatrix id (e ∘ Sum.inr))ᵀ).fromCols 1).fromCols
    ((increments A).submatrix id (e ∘ Sum.inr))ᵀ

def rows : Matrix (Fin p ⊕ Fin r) (Fin n ⊕ Fin (r+1)) ℤ :=
  fromBlocks T 0 A (marks r)

/-- Coefficients of a row combination, including the implied closing edge. -/
def RowGraph {R : Type} [CommRing R] (x : Fin n → R) (q : Fin (r+1) → R) :=
  ∃ (u : Fin p → R) (w : Fin r → R),
    x = u ᵥ* T.map (Int.castRingHom R) + w ᵥ* A.map (Int.castRingHom R) ∧
    q = w ᵥ* (marks r).map (Int.castRingHom R)

def KernelGraph {R : Type} [CommRing R] (x : Fin n → R) (q : Fin (r+1) → R) :=
  T.map (Int.castRingHom R) *ᵥ x = 0 ∧ q = (increments A).map (Int.castRingHom R) *ᵥ x

def Both : Prop := ∀ {n p k r : ℕ} (T : Mat ℤ p n) (A : Mat ℤ r n)
    (e : Fin p ⊕ Fin k ≃ Fin n), Ready T A e →
    (kernel T A e).IsTotallyUnimodular ∧ (rows T A).IsTotallyUnimodular ∧
    ∀ {R : Type} [CommRing R] (x : Fin n → R) (q : Fin (r+1) → R),
      (KernelGraph T A x q ↔ ∃! z, z ᵥ* (kernel T A e).map (Int.castRingHom R) =
        Sum.elim (x ∘ e) q) ∧
      (RowGraph T A x q ↔ ∃! z, z ᵥ* (rows T A).map (Int.castRingHom R) = Sum.elim x q)

end GroupOptimization.GeneralDeltaIP.Paper.S6.Charts
