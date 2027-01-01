import GeneralDeltaIP.AstraPricing.PolicyCode

/-! # Bounding input words independently of numerical coefficients -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Pricing

open Matrix Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

open Finset Certificates TrimodularIP.Program TrimodularIP.Margin

namespace Job

variable {k : ℕ} {Ω : Type} {E : Env Ω} {J : Ω → Job k} {m : Ω → ℕ}
  {X : ∀ i, (J i).Point} {L : ∀ i, List (J i).Point} {A : Ω → Quote k}

structure State (k : ℕ) where
  j : Job k
  m : ℕ
  L : List j.Point
  x : j.Point

def State.size (s : State k) := s.j.n + s.L.length + s.m
def State.src (s : State k) : Value := .pair (Seed.seed true) (s.j.input s.m s.L s.x)

theorem dataWords (J : Job k) : J.data.words =
    J.n + 1 + (k * (J.n + J.n + 1) + k + 1 + (k + k + 1) + 1 +
      (J.n + J.n + 1 + (J.n + J.n + 1 + (J.n + J.n + 1) + 1) + 1) + 1) + 1 := by
  simp only [data,Value.integerMatrix,Value.integerVector,Value.words,Value.rats_words,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]

theorem storeWords (J : Job k) (L : List J.Point) :
    (J.store L).words = L.length * (J.n + J.n + 1) + L.length + 1 := by
  simp only [store,Value.integerVector,Value.words,Value.rats_words,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]

private theorem pairSize {S : Ω → ℕ} {x y : Ω → Value}
    (a : Time S (fun i ↦ (x i).words)) (b : Time S (fun i ↦ (y i).words)) :
    Time S (fun i ↦ (Value.pair (x i) (y i)).words) := by
  simpa only [Value.words] using (a.add b).add (.const 1)

theorem length (k : ℕ) : Time (@State.size k) (fun s ↦ s.src.words) := by
  let S := @State.size k
  have n : Time S (fun s ↦ s.j.n) := Small.base.mono (fun s ↦ by unfold S State.size; omega)
  have m : Time S (fun s ↦ s.m) := Small.base.mono (fun s ↦ by unfold S State.size; omega)
  have l : Time S (fun s ↦ s.L.length) := Small.base.mono (fun s ↦ by unfold S State.size; omega)
  have b : Time S (fun _ ↦ k) := .const _
  have r := (n.add n).add (.const 1)
  have d : Time S (fun s ↦ s.j.data.words) := by
    simp only [dataWords]
    have t := (((b.mul r).add b).add (.const 1)).add ((b.add b).add (.const 1))
    have p := (r.add ((r.add r).add (.const 1))).add (.const 1)
    exact ((n.add (.const 1)).add (((t.add (.const 1)).add p).add (.const 1))).add (.const 1)
  have g : Time S (fun s ↦ (s.j.store s.L).words) := by
    simp only [storeWords]
    exact ((l.mul r).add l).add (.const 1)
  have v : Time S (fun s ↦ (Value.integerVector s.x).words) := by
    simpa only [Value.integerVector,Value.rats_words] using r
  have i : Time S (fun s ↦ (Value.idx s.m).words) := by
    simpa only [Value.words] using m.add (.const 1)
  have y : Time S (fun _ ↦ (Seed.seed true).words) := .const _
  exact pairSize y (pairSize d (pairSize i (pairSize g v)))

end Job

end GroupOptimization.GeneralDeltaIP.Astra.Pricing
