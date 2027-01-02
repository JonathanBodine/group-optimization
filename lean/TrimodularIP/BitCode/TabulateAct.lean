import TrimodularIP.Program

/-! # Tabulating a relational routine with dimension-only time charges -/

noncomputable section
namespace GroupOptimization.TrimodularIP.Program

open GroupConstrainedIP.Certificates GroupSFM.Machine

/-- Tabulate the replies of one common program. The index is bounded by
the cost of the computed count. The source width enters only the width
estimate. Paper II's tabulation lemma charges all the individual runs. -/
theorem tabulateAct {Ω : Type} {E : Env Ω} {x : Ω → Value} {n : Ω → ℕ}
    {p : ∀ i, Fin (n i) → Value → Prop}
    (arg : Act E x) (count : Act E (fun i ↦ .idx (n i)))
    (body : ∀ D : Env (Steps n), Act D (fun i ↦ x i.1) →
      Act D (fun i ↦ .idx i.2.val) → Computes D (fun i ↦ p i.1 i.2)) :
    ∃ y : ∀ i, Fin (n i) → Value, Act E (fun i ↦ .vec (n i) (y i)) ∧
      ∀ i j, p i j (y i j) := by
  let src := fun i : Steps n ↦ Value.pair (E.src i.1) (.idx i.2.val)
  have hi : Time (fun i : Steps n ↦ E.N i.1) (fun i ↦ (Value.idx i.2.val).words) :=
    ((indexBound count).pull Sigma.fst).mono fun i ↦ i.2.isLt
  let D : Env (Steps n) := ⟨fun _ ↦ silent,fun i ↦ E.N i.1,src,fun i ↦ E.pre i.1,
    ((E.words.pull Sigma.fst).add hi).add (.const 1),(E.width.pull Sigma.fst).max (.const 0)⟩
  have h : Act D src := Act.arg _ rfl
  have hx : Act D (fun i ↦ x i.1) := by
    obtain ⟨_,first⟩ := h.fst
    obtain ⟨q,t,e,tt,wt⟩ := arg
    exact ⟨_,first.comp (q := q)
      ⟨fun i ↦ t i.1, fun i ↦ e i.1, tt.pull Sigma.fst, wt.pull Sigma.fst⟩⟩
  obtain ⟨y,⟨q,b⟩,ok⟩ := body D hx h.snd
  obtain ⟨a,ha⟩ := count
  have hc : Seed.Euclidean.Runs E.N E.pre E.src a (fun i ↦ .idx (n i)) := ha
  refine ⟨fun i j ↦ y ⟨i,j⟩, ⟨.tab a q, ?_⟩, fun i j ↦ ok ⟨i,j⟩⟩
  exact hc.tab (f := fun i j ↦ y ⟨i,j⟩) ⟨E.words,E.width⟩ (fun _ ↦ b)

end GroupOptimization.TrimodularIP.Program
