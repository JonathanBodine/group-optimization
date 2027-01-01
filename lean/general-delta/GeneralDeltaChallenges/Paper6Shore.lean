import GeneralDeltaChallenges.FlowCertificate
import GeneralDeltaChallenges.FlowTariff
import GeneralDeltaChallenges.GridDigits
import GeneralDeltaChallenges.Penalty
import Mathlib.Data.Int.Interval

/-! # Lemma 6.8(1), binary signed-pair minimization and a dual cut certificate

One positive common scale clears the certificate. The coefficients
are stored by the standard threshold representation, with at most n
distinct shores per distinguished edge. The free vertex prices, cut
multiplicities and nonnegative slack determine the full dual equation
in the residual orientation at the returned optimum. A shore is
unbalanced precisely when it admits no consistent signing.

The LP call count refers to the algorithm at the interface of the
ternary LP theorem. We specify its trace separately from the inlined
machine. There is one ternary LP per residual step on the doubled
instance and at most one more on the original instance. -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Shore

open Finset Matrix GeneralDeltaIP.Flow Flow.Cone Flow.Cone.Tariff FiniteLP
open GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

variable {n m : ℕ}

def turn (f : Fin m → Dart (Fin n)) (x : Fin m → ℤ) (i : Fin m) :=
  if x i = 0 then f i else (⟨(f i).head,(f i).tail,(f i).diff.symm⟩ : Dart (Fin n))

def cost (c x : Fin m → ℤ) (i : Fin m) := if x i = 0 then c i else -c i

def q (f : Fin m → Dart (Fin n)) (S : Finset (Fin n)) (e j : Fin m) : ℤ :=
  (if crosses S (f j) then 1 else 0) - if j = e then 2 else 0

structure Dual (n m : ℕ) where
  scale : ℕ
  π : Fin n → ℤ
  level : Fin m → Fin n → ℤ
  height : Fin m → ℤ

namespace Dual

variable (D : Dual n m) (f : Fin m → Dart (Fin n))

def encode : Value :=
  .pair (.pair (.rat D.scale) (.integerVector D.π))
    (.pair (.integerVector D.height) (.vec m fun i ↦ .integerVector (D.level i)))

def rangeOf (e : Fin m) :=
  let l := D.level e (high (f e))
  Ioc l (l + D.height e)

def shore (e : Fin m) (a : ℤ) : Finset (Fin n) :=
  univ.filter fun v ↦ a ≤ D.level e v

def support (e : Fin m) := (D.rangeOf f e).image (D.shore e)

def α (e : Fin m) (S : Finset (Fin n)) : ℤ :=
  ((D.rangeOf f e).filter fun a ↦ D.shore e a = S).card

def cuts (j : Fin m) : ℤ :=
  ∑ e, ∑ S ∈ D.support f e, D.α f e S * q f S e j

def r (c : Fin m → ℤ) (j : Fin m) : ℤ := D.scale * c j - D.π ⬝ᵥ Values f j - D.cuts f j

structure Valid (c : Fin m → ℤ) : Prop where
  pos : 0 < D.scale
  size : ∀ e, (D.support f e).card ≤ n
  certified : ∀ e S, 0 ≤ D.α f e S ∧ (0 < D.α f e S ↔ S ∈ D.support f e)
  shores : ∀ e S, S ∈ D.support f e → crosses S (f e) ∧ ¬balanced f S ∧ ¬balanced f Sᶜ
  slack : 0 ≤ D.r f c
  equation : ∀ j, D.scale * c j = D.π ⬝ᵥ Values f j + D.r f c j + D.cuts f j

def Final (c : Fin m → ℤ) : Prop :=
  D.Valid f c ∧ (model f c false).Small 1 ∧
    ∃ Z, (model f c false).Cert Z ∧ D = ⟨Z.p,price Z.x,Tariff.level Z.x,fun i ↦ -charge Z.x i i⟩

end Dual

structure Job where
  n : ℕ
  m : ℕ
  f : Fin m → Dart (Fin n)
  d : Fin n → ℤ
  c : Fin m → ℤ

namespace Job

variable (J : Job)

def size := J.n + J.m

def src : Value :=
  .pair (.pair (.idx 1) (.rat 1))
    (.pair (graphCode J.f) (.pair (.integerVector J.d) (.integerVector J.c)))

/-- The first and second copies carry the original edge signs. A bundle
of links at each vertex handles demands. The link penalty is larger than
the objective diameter. -/
structure Double where
  N : ℕ
  V : ℕ
  ε : Fin N ≃ (Fin J.m ⊕ Fin J.m ⊕ (Fin J.n × Fin J.m))
  ν : Fin V ≃ (Fin J.n ⊕ Fin J.n)
  f : Fin N → Dart (Fin V)
  w : Fin J.m → ℤ
  c : Fin N → ℤ
  same : ∀ x y, bits x → bits y → (w ⬝ᵥ x ≤ w ⬝ᵥ y ↔ J.c ⬝ᵥ x ≤ J.c ⬝ᵥ y)
  data : ∀ i v, Values f i v =
    match ε i, ν v with
    | .inl e, .inl j | .inr (.inl e), .inr j => Values J.f e j
    | .inr (.inr (a,_)), .inl j | .inr (.inr (a,_)), .inr j =>
      if j = a then (if J.d a < 0 then 1 else -1) else 0
    | _, _ => 0
  weights : ∀ i, c i =
    match ε i with
    | .inl e => w e
    | .inr (.inl _) => 0
    | .inr (.inr (a,k)) =>
      let fee := 2 * Gain.norm w + 1
      if (k.val : ℤ) < |J.d a| then -fee else fee

def Trace (x : Fin J.m → ℤ) : Prop :=
  ∃ (D : J.Double) (t : ℕ) (z : ℕ → Fin D.N → ℤ), t + 1 ≤ 1024*(J.m+1)^5 ∧ z 0 = 0 ∧
    x = (fun i ↦ z t (D.ε.symm (.inl i))) ∧
    ∀ j, j < t →
      let P := model (turn D.f (z j)) (Stable.Box.tilt D.N (cost D.c (z j))) true
      P.Small 1 ∧ ∃ Z, P.Cert Z ∧
        ∀ i, let u : ℤ := if rate Z.x < 0 ∧ 0 < usage Z.y i then 1 else 0
             z (j+1) i = if z j i = 0 then u else 1-u

def reply (out : Value) :=
  ∃ (yes : Prop) (x : Fin J.m → ℤ) (payload : Value),
    out = .pair (.bit (decide yes)) (.pair (.integerVector x) payload) ∧
    Optimal J.f J.d J.c x yes ∧ J.Trace x ∧
    (yes → ∃ D : Dual J.n J.m, payload = D.encode ∧ D.Final (turn J.f x) (cost J.c x))

end Job

def Minimization : Prop :=
  ∃ (p : ICode) (a b : ℕ), ∀ J : Job, Runs p a b J.size J.src J.reply

end GroupOptimization.GeneralDeltaIP.Paper.S6.Shore
