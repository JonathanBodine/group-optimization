import GeneralDeltaIP.AstraStars.Splice

/-! # The certified display program

Refinement of GroupConstrainedIP.SignedDecomposition retaining the
certificate of the exceptional case through the same computation. -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Stars.Classify

open DisplayTree GroupConstrainedIP GroupSFM.Machine Polyhedra StarRefinement Assembly Signed Circuits Matrix
open scoped Classical

open private
  signedDecomposition_aux_run
  signedDecomposition_aux_call
  signedDecomposition_aux_structureProof
  signedDecomposition_aux_orderedTree
  signedDecomposition_aux_order
  signedDecomposition_aux_compute
  signedDecomposition_aux_orderProgram
  from GroupOptimization.GroupConstrainedIP.SignedDecomposition

variable {n b k p e : ℕ} {S : SignedTree n b k}

private structure Task where
  r : ℕ
  n : ℕ
  A : Matrix (Fin r) (Fin n) ℤ
  pos : 1 ≤ n
  tu : A.IsTotallyUnimodular

private def dim (i : Task) := i.r + i.n
private def data (i : Task) := Value.pair (.idx i.n) (.integerMatrix i.A)
private def src (i : Task) := Value.pair (Seed.seed true) (data i)

private theorem fits : Seed.Integral.Fits dim (fun _ _ ↦ True) src := by
  have hr : Time dim Task.r := Small.base.mono fun _ ↦ Nat.le_add_right ..
  have hn : Time dim Task.n := Small.base.mono fun _ ↦ Nat.le_add_left ..
  have mat := ((hr.mul ((hn.add hn).add (.const 1))).add hr).add (.const 1)
  constructor
  · change Time dim (fun i ↦ (Value.pair (Seed.seed true)
      (.pair (.idx i.n) (.mat (overQ i.A)))).words)
    simp only [Value.words, Value.mat_words]
    exact ((Small.const (Seed.seed true).words).add
      (((hn.add (.const 1)).add mat).add (.const 1))).add (.const 1)
  refine (Small.const (Seed.seed true).width).max ((Small.const 4).mono fun i ↦
    max_le (Nat.zero_le _) (Value.mat_width (A := overQ i.A) fun u v ↦ ?_))
  obtain ⟨a,e⟩ := i.tu.apply u v
  change RationalTape.ratSize (i.A u v : ℚ) ≤ 4
  rw [← e]
  cases a <;> decide

def Build : Prop :=
  ∃ (q : ICode) (d e C : ℕ), ∀ (r n : ℕ) (A : Matrix (Fin r) (Fin n) ℤ),
    1 ≤ n → A.IsTotallyUnimodular →
    Runs q d e (r+n) (.pair (.pair (.idx 1) (.rat 1)) (.pair (.idx n) (.integerMatrix A)))
      fun v ↦ ∃ (b k : ℕ) (S : SignedTree n b k),
        b ≤ C*n ∧ (∑ u, S.cols u) ≤ C*n ∧ (preciseTree S ∧ singletonLive S) ∧ Model A S ∧ v = S.encode

/-- Stop after ordering the displays, before the final signing of the original labels. -/
theorem build : Build := by
  have seed : signedDecomposition_aux_run dim src (fun _ ↦ Seed.seed true) := ⟨_,fits.first⟩
  have arg : signedDecomposition_aux_run dim src data := ⟨_,fits.second⟩
  have cols : signedDecomposition_aux_run dim src (fun i ↦ .idx i.n) :=
    ⟨_,fits.second.comp fits.second.out.first⟩
  obtain ⟨q,d,e,C,h⟩ := binaryDecomposition
  obtain ⟨out,hr,spec⟩ := signedDecomposition_aux_call arg (Small.base (N := dim))
    (fun i ↦ h _ _ i.A i.pos i.tu)
  choose b k S eq hb hs history bin pieces hp using spec
  rw [funext eq] at hr
  obtain ⟨L,execute⟩ := realize
    (classifyProof (simpleTestProof (criteriaProof signedDecomposition_aux_structureProof)))
  obtain ⟨c,l,T,ht,hT⟩ := execute S seed cols hr bin pieces
  have ord := fun i ↦ signedDecomposition_aux_orderedTree (hT i).2.2.2.2.1 (hT i).2.2.2.1
  have run : signedDecomposition_aux_run dim src
      (fun i ↦ (signedDecomposition_aux_order (T i)).encode) :=
    signedDecomposition_aux_compute seed ht fun _ a ↦ signedDecomposition_aux_orderProgram a
  obtain ⟨prog,t,exec,time,bits⟩ := run
  obtain ⟨a,ha⟩ := time.bound
  obtain ⟨w,hw⟩ := Time.bound bits
  refine ⟨prog,a,w,L*C,?_⟩
  intro r n A pos tu
  let i : Task := ⟨r,n,A,pos,tu⟩
  refine ⟨t i,_,exec i,(Seed.Integral.noCalls (exec i)).1,?_,?_,
    c i,l i,signedDecomposition_aux_order (T i),?_,?_,⟨ordered (hT i).2.2.1.1,
      live_ordered ((hT i).2.2.1.2 (initial (history i)))⟩,?_,rfl⟩
  · rw [one_mul]
    exact ha i
  · rw [one_mul]
    exact (hw i).trans (Nat.pow_le_pow_left (by unfold dim; dsimp [i]; omega) w)
  · rw [Nat.mul_assoc]
    exact (hT i).1.trans (Nat.mul_le_mul_left L (hb i))
  · rw [Nat.mul_assoc]
    exact (hT i).2.1.trans (Nat.mul_le_mul_left L (hs i))
  exact ⟨(ord i).1,(ord i).2.1,fun z ↦
    ((ord i).2.2 z).trans (((hT i).2.2.2.2.2 z).trans (hp i z))⟩

end GroupOptimization.GeneralDeltaIP.Astra.Stars.Classify
