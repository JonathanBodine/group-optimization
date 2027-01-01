import GeneralDeltaIP.Paper3.WallFromLocal
import GeneralDeltaIP.Paper3.WallUniform

/-! # The subsequence in Theorem 3.21 -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

open Binary Relations DeviceClique
open scoped Classical

theorem WideRound.lower {E M : Type} [Fintype E] {U : Space E} {V : Space M}
    {b m n : ℕ} (h : WideRound U V b n) (le : m ≤ n) : WideRound U V b m := by
  obtain ⟨C,fin,t,Z,cost,comp,width⟩ := h
  exact ⟨C,fin,t,Z,cost,comp,fun i ↦ le.trans_lt (width i)⟩

theorem Chosen.lower {E : Type} [Fintype E] {U : Space E} {flip disk : Bool}
    {b m n : ℕ} (h : Chosen U flip disk b n) (le : m ≤ n) : Chosen U flip disk b m := by
  obtain ⟨I,J,fi,fj,T,W,k,S,first,last,big,good,inn,out⟩ := h
  exact ⟨I,J,fi,fj,T,W,k,S,first.lower le,last.lower le,le.trans big,good,
    le.trans_lt inn,le.trans_lt out⟩

namespace WallReduction

theorem constantChoice (P : Bool → ℕ → ℕ → Prop)
    (lower : ∀ b i m n, m ≤ n → P b i n → P b i m)
    (total : ∀ m N, ∃ i ≥ N, ∃ b, P b i m) :
    ∃ b, ∀ m N, ∃ i ≥ N, P b i m := by
  by_cases h : ∀ m N, ∃ i ≥ N, P true i m
  · exact ⟨true,h⟩
  push Not at h
  obtain ⟨m₀,N₀,off⟩ := h
  refine ⟨false,?_⟩
  intro m N
  obtain ⟨i,hi,b,ok⟩ := total (max m m₀) (max N N₀)
  cases b
  · exact ⟨i,(le_max_left _ _).trans hi,lower _ _ _ _ (le_max_left _ _) ok⟩
  exact (off i ((le_max_right _ _).trans hi) (lower _ _ _ _ (le_max_right _ _) ok)).elim

theorem sequence : SequenceReduction := by
  intro p a b E fin U side lack patch grow
  obtain ⟨B,works⟩ := uniform p a b
  have many (m N : ℕ) : ∃ i ≥ N, ∃ flip disk, Chosen (U i) flip disk B m := by
    obtain ⟨n₀,choose⟩ := works m
    obtain ⟨i,hi⟩ := grow n₀
    let j := max N i
    exact ⟨j,le_max_left _ _,choose _ (hi j (le_max_right _ _)) _ (lack j) (patch j)⟩
  obtain ⟨flip,same⟩ := constantChoice (fun f i m ↦ ∃ d, Chosen (U i) f d B m)
    (fun _ _ _ _ le ⟨d,h⟩ ↦ ⟨d,h.lower le⟩) many
  obtain ⟨disk,both⟩ := constantChoice (fun d i m ↦ Chosen (U i) flip d B m)
    (fun _ _ _ _ le h ↦ h.lower le) same
  choose pick bound good using both
  let s : ℕ → ℕ := Nat.rec (pick 0 0) (fun m i ↦ pick (m+1) (i+1))
  refine ⟨s,flip,disk,B,strictMono_nat_of_lt_succ (fun i ↦ bound (i+1) (s i+1)),?_⟩
  rintro (_|m)
  · exact good 0 0
  exact good (m+1) (s m+1)

end WallReduction

theorem fromLocalizedPatch : FromLocalizedPatch :=
  ⟨WallReduction.uniform,WallReduction.sequence⟩

end GroupOptimization.GeneralDeltaIP.Paper.S3
