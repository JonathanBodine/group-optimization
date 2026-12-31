import GeneralDeltaChallenges.RecoverRegular

/-! # Composition of binary linear relations on variable ground sets -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.RecoverRegular

open Matrix GroupSFM GroupSFM.Machine BinaryCode

variable {n p k : ℕ}

def link (M : Mat (n+p)) (x : Fin n → ZMod 2) (y : Fin p → ZMod 2) :=
  Fin.append x y ∈ space M

namespace RelationMatrix

abbrev Rect (r s : ℕ) := Matrix (Fin r) (Fin s) (ZMod 2)

def beside (A : Rect n p) (B : Rect n k) : Rect n (p+k) :=
  Matrix.of fun i ↦ Fin.append (A i) (B i)

def stack (A : Rect n k) (B : Rect p k) : Rect (n+p) k :=
  Matrix.of (Fin.append A.row B.row)

def left (p : ℕ) (A : Rect n (k+p)) : Rect n k :=
  A.submatrix id (Fin.castAdd p)

def right (k : ℕ) (A : Rect n (k+p)) : Rect n p :=
  A.submatrix id (Fin.natAdd k)

end RelationMatrix

open RelationMatrix

def identityLink (n : ℕ) : Mat (n+n) := table (beside (1 : Mat n) (1 : Mat n))

/-- The middle columns test equality of the two readings. The outer columns
record the input and output of a pair of compatible row combinations. -/
def chain (M : Mat (n+p)) (N : Mat (p+k)) : Mat (n+k) :=
  let middle := stack (right n M) (left k N)
  let outer := stack (beside (left p M) (0 : Rect (n+p) k))
    (beside (0 : Rect (p+k) n) (right p N))
  table (checks middleᵀ * outer)

def back (M : Mat (n+p)) (B : Mat p) : Mat n := chain (n := n) (p := p) (k := 0) M B

def LinkIdentity : Prop :=
  ∀ {n : ℕ} (x y : Fin n → ZMod 2), link (identityLink n) x y ↔ x = y

def LinkChain : Prop :=
  ∀ {n p k : ℕ} (M : Mat (n+p)) (N : Mat (p+k)) (x : Fin n → ZMod 2) (z : Fin k → ZMod 2),
    link (chain (n := n) (p := p) (k := k) M N) x z ↔ ∃ y, link M x y ∧ link N y z

def MemBack : Prop :=
  ∀ {n p : ℕ} (M : Mat (n+p)) (B : Mat p) (x : Fin n → ZMod 2),
    x ∈ space (back (n := n) M B) ↔ ∃ y ∈ space B, link M x y

def IdentityLinkCode : Prop :=
  ∀ {Ω : Type} {E : Env Ω} {n : Ω → ℕ}, SP E (fun i ↦ .idx (n i)) →
    SP E (fun i ↦ matrix (identityLink (n i)))

def ChainCode : Prop :=
  ∀ {Ω : Type} {E : Env Ω} {n p k : Ω → ℕ} {M : ∀ i, Mat (n i+p i)}
    {N : ∀ i, Mat (p i+k i)},
    SP E (fun i ↦ .idx (n i)) → SP E (fun i ↦ .idx (p i)) → SP E (fun i ↦ .idx (k i)) →
    SP E (fun i ↦ matrix (M i)) → SP E (fun i ↦ matrix (N i)) →
    SP E (fun i ↦ matrix (chain (n := n i) (p := p i) (k := k i) (M i) (N i)))

def BackCode : Prop :=
  ∀ {Ω : Type} {E : Env Ω} {n p : Ω → ℕ} {M : ∀ i, Mat (n i+p i)}
    {B : ∀ i, Mat (p i)},
    SP E (fun i ↦ .idx (n i)) → SP E (fun i ↦ .idx (p i)) →
    SP E (fun i ↦ matrix (M i)) → SP E (fun i ↦ matrix (B i)) →
    SP E (fun i ↦ matrix (back (n := n i) (M i) (B i)))

end GroupOptimization.GeneralDeltaIP.RecoverRegular
