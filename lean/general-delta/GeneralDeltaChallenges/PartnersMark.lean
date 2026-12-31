import GeneralDeltaChallenges.PartnersMany

/-! # Samples marked with a site, a bit and a link -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Partners

open Finset Function Filter
open scoped Classical

open Relations Border Timed Sample Roles PairDual Signal Mates GroupOptimization.GeneralDeltaIP.Alignment
open GroupOptimization.GeneralDeltaIP.Cross

variable {I J K X Y R C S T V W : Type} {a b k m n r s t h d l : ℕ}

structure Mark (h k : ℕ) where
  world : Frame h k
  i : ℤ
  bit : Bool
  j : ℤ
  rowOk : 0 ≤ i ∧ i ≤ world.n
  colOk : 0 ≤ j ∧ j < world.n

def apart (x y : Mark h k) :=
  x.world = y.world ∧ (x.bit = y.bit → x.i ≠ y.i ∧ x.j ≠ y.j)

def Marked : Prop :=
  ∀ {h k : ℕ} (p : Mark h k × Mark h k → Prop),
    many (fun z ↦ apart z.1 z.2 ∧ p z) →
    ∃ (A : Study (Mark h k) h k) (i c : Role A) (b : Bool),
      A.world = Mark.world ∧ i.idx = Mark.i ∧ c.idx = Mark.j ∧
      (∀ᶠ x : Mark h k in A.G.one, Mark.bit x = b) ∧ ∀ᶠ z in A.G.pair, p z

end GroupOptimization.GeneralDeltaIP.Partners
