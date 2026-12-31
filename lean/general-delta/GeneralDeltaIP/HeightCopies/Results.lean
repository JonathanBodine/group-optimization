import GeneralDeltaIP.HeightCopies.View
import GeneralDeltaIP.SignedIntervals.Results

/-! # Pulling height comparisons back along signed coordinate maps

The signed total of each fiber is one old coordinate. An empty fiber
gives the singleton interval at zero. Local and simultaneous feasibility
therefore transport across arbitrary column maps, even for integer boxes.
-/

namespace GroupOptimization.GeneralDeltaIP.Terrain

open Finset Matrix Gain

variable {m n k : ℕ}

namespace Atlas

variable (D : Atlas m) (π : Fin n → Fin m) (s : Fin n → ℤ)

private def pull : Atlas n where
  I := D.I
  J := D.J
  V := D.V
  finite := D.finite
  G := D.G
  owner := D.owner ∘ π
  block := D.block
  left := D.left
  right := D.right
  z j i := D.z j (π i) * s i
  sites := D.sites

private theorem dot (z : Fin m → ℤ) (x : Fin n → ℝ) :
    realGain (fun i ↦ z (π i) * s i) ⬝ᵥ x = realGain z ⬝ᵥ totals π s x := by
  simp only [realGain,dotProduct,totals,Int.cast_mul,← sum_filter]
  rw [← sum_fiberwise univ π]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [mul_sum]
  exact sum_congr rfl fun i hi ↦ by rw [(mem_filter.mp hi).2,mul_assoc]

private theorem realizes (x : Fin n → ℝ) (p : D.V → ℝ) :
    (D.pull π s).Realizes x p ↔ D.Realizes (totals π s x) p := by
  refine and_congr Iff.rfl (forall_congr' fun j ↦ ?_)
  exact iff_of_eq (congrArg (· = D.value j p) (dot π s (D.z j) x))

private theorem passes (unit : ∀ i, |s i| = 1) {l u : Fin n → ℝ}
    {p : D.V → ℝ} (ord : ∀ i, l i ≤ u i) (test : (D.pull π s).Passes l u p) :
    D.Passes (loSum π s l u) (hiSum π s l u) p := by
  intro j
  obtain ⟨x,hx,eq⟩ := test j
  exact ⟨totals π s x,(signedIntervals π s l u unit ord _).mpr ⟨x,hx,rfl⟩,
    (dot π s (D.z j) x).symm.trans eq⟩

private theorem ordered {K : Type} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (unit : ∀ i, |s i| = 1) {l u : Fin n → K} (ord : ∀ i, l i ≤ u i) (j) :
    loSum π s l u j ≤ hiSum π s l u j := by
  have h := (signedIntervals π s l u unit ord (totals π s l)).mpr
    ⟨l,fun i ↦ ⟨le_rfl,ord i⟩,rfl⟩ j
  exact h.1.trans h.2

private theorem valid (unit : ∀ i, |s i| = 1) (ok : D.Valid) : (D.pull π s).Valid := by
  refine ⟨⟨?_,?_,ok.ends,ok.link,ok.clique⟩,?_,?_,?_⟩
  · intro j i
    change |D.z j (π i) * s i| ≤ 1
    rw [abs_mul,unit,mul_one]
    exact ok.unit _ _
  · intro j i hi
    exact ok.support j (π i) (left_ne_zero_of_mul hi)
  · intro x p q hp hq
    exact ok.unique _ _ _ ((D.realizes π s x p).mp hp) ((D.realizes π s x q).mp hq)
  · intro l u p ord odd test
    obtain ⟨y,hy,real⟩ := ok.lift _ _ p (ordered π s unit ord) odd
      (D.passes π s unit ord test)
    obtain ⟨x,hx,rfl⟩ := (signedIntervals π s l u unit ord y).mp hy
    exact ⟨x,hx,(D.realizes π s x p).mpr real⟩
  intro l u p ord odd ints test
  have pass := D.passes π s unit (l := realGain l) (u := realGain u)
    (fun i ↦ Int.cast_le.mpr (ord i)) test
  rw [← show realGain (loSum π s l u) = loSum π s (realGain l) (realGain u) from
      funext (loSum_cast π s l u),
    ← show realGain (hiSum π s l u) = hiSum π s (realGain l) (realGain u) from
      funext (hiSum_cast π s l u)] at pass
  obtain ⟨y,hy,real⟩ := ok.lattice _ _ p (ordered π s unit ord) odd ints pass
  obtain ⟨x,hx,rfl⟩ := (signedIntervals π s l u unit ord y).mp hy
  refine ⟨x,hx,(D.realizes π s _ p).mpr ?_⟩
  rwa [← show realGain (totals π s x) = totals π s (realGain x) from funext (totals_cast π s x)]

private theorem presents {U : Matrix (Fin k) (Fin m) ℤ} (pres : D.Presents U univ) :
    (D.pull π s).Presents (signedCols (U.submatrix id π) s) univ := by
  intro x _
  have eq : realMatrix (signedCols (U.submatrix id π) s) *ᵥ x =
      realMatrix U *ᵥ totals π s x := funext fun i ↦ dot π s (U.row i) x
  rw [eq,pres _ (fun i hi ↦ (hi (mem_univ _)).elim)]
  exact exists_congr fun p ↦ (D.realizes π s x p).symm

end Atlas

private theorem pull_none {m k q : ℕ} {U : Matrix (Fin k) (Fin m) ℤ}
    (fit : Fits (views q none) U) (π : Fin n → Fin m) (s : Fin n → ℤ)
    (unit : ∀ i, |s i| = 1) : Fits (views q none) (signedCols (U.submatrix id π) s) := by
  obtain ⟨D,ok,pres,pack,_⟩ := view_of_fit fit
  exact ⟨_,_,D.pull π s,rfl,D.valid π s unit ok,D.presents π s pres,pack,by simp⟩

theorem copies : Copies := by
  intro q m k n U fit s unit π _
  exact pull_none fit π (s ∘ π) (fun i ↦ unit _)

theorem restriction : Restriction := by
  intro q m k U fit F
  have h := pull_none fit (F.orderEmbOfFin rfl) 1 (by simp)
  rwa [show signedCols (U.submatrix id (F.orderEmbOfFin rfl)) 1 = restrictCols F U by
    ext; simp [signedCols,restrictCols]] at h

theorem sign : Sign := by
  intro q H n k U fit s unit
  obtain ⟨D,ok,pres,pack,bound⟩ := view_of_fit fit
  refine ⟨_,_,D.pull id s,rfl,D.valid id s unit ok,D.presents id s pres,pack,?_⟩
  intro h eq x p _ box real
  refine bound h eq _ p (fun i hi ↦ (hi (mem_univ _)).elim) ?_ ((D.realizes id s x p).mp real)
  intro i
  have hs : |(s i : ℝ)| = 1 := by exact_mod_cast unit i
  simpa [totals,abs_mul,hs] using box i

end GroupOptimization.GeneralDeltaIP.Terrain
