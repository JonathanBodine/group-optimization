import GeneralDeltaIP.Paper2.PrimeAdvance
import GeneralDeltaIP.Paper2.Metric

/-! # The binary-time pivot loop and Proposition 2.3 -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S2.PrimeChart

open GroupSFM GroupSFM.Machine GroupConstrainedIP OddPivot Matrix Finset
open TrimodularIP.Margin

structure Task where
  r : ℕ
  n : ℕ
  H : Matrix (Fin r) (Fin n) ℤ
  p : ℕ
  full : LinearIndependent ℚ (overQ H).row
  prime : p.Prime

def src (i : Task) := input i.H i.p
def steps (i : Task) := fuel i.H + 1
def pivot (i : Task) := walk i.p i.H (Normal.cols i.full)

theorem valid_at (i : Task) (t : ℕ) : valid i.H (pivot i t) :=
  (progress i.prime (H := i.H) (I := Normal.cols i.full) (Normal.unit i.full).ne_zero t).1

theorem data : Binary src src :=
  Binary.arg (fun _ : Task ↦ Seed.seed true) (fun i ↦ .pair (.idx i.n)
    (.pair (.idx (Value.integerMatrix i.H).width) (.pair (.integerMatrix i.H) (.rat (i.p : ℚ)))))

theorem seed : Binary src (fun _ ↦ Seed.seed true) := data.fst

theorem initial : Binary src (fun i ↦ indices (pivot i 0)) := by
  refine Binary.map seed data fun E arg ↦ ?_
  have h : SP E (fun i ↦ .mat (overQ i.H)) := arg.snd.snd.snd.fst
  have tr := h.transposed arg.snd.fst
  exact tr.greedyOrder tr.len.empty (fun i ↦ Normal.rank i.full)

theorem storage : Time (fun i : Steps steps ↦ size (src i.1))
    (fun i ↦ size (indices (pivot i.1 i.2.val))) := by
  have a : Time (fun i : Steps steps ↦ size (src i.1)) (fun i ↦ i.1.r) :=
    Small.base.mono fun i ↦ by
      simp only [size,src,input,Value.words,Value.integerMatrix]
      omega
  have b : Time (fun i : Steps steps ↦ size (src i.1)) (fun i ↦ i.1.n) :=
    Small.base.mono fun i ↦ by
      simp only [size,src,input,Value.words]
      omega
  refine (((a.mul b).add a).add (.const 1)).mono fun i ↦ ?_
  have h : ∑ j, ((pivot i.1 i.2.val j).val + 1) ≤ i.1.r * i.1.n := by
    simpa using (Finset.sum_le_sum (s := Finset.univ)
      (f := fun j ↦ (pivot i.1 i.2.val j).val + 1)
      (g := fun _ ↦ i.1.n) (fun j _ ↦ (pivot i.1 i.2.val j).isLt))
  have hz : (Finset.univ : Finset (Fin i.1.r)).sup (fun _ ↦ 0 : Fin i.1.r → ℕ) = 0 :=
    Nat.eq_zero_of_le_zero (Finset.sup_le fun _ _ ↦ le_rfl)
  simp only [size, indices, Value.words, Value.width, hz, add_zero]
  omega

theorem run : Binary src (fun i ↦ indices (pivot i (steps i))) := by
  have count : Binary src (fun i ↦ .idx (steps i)) :=
    Binary.map seed data (fun _ h ↦ count_code (r := Task.r) (n := Task.n) (H := Task.H) (p := Task.p) h)
  refine Binary.loop (v := fun i t ↦ indices (pivot i t)) count initial storage ?_
  have h := Binary.arg (fun i : Steps steps ↦ src i.1)
    (fun i ↦ .pair (.idx i.2.val) (indices (pivot i.1 i.2.val)))
  refine Binary.integer h.fst.fst h fun F hs v ↦ ?_
  exact advance_code (E := F) (r := fun i ↦ i.1.r) (n := fun i ↦ i.1.n)
    (H := fun i ↦ i.1.H) (p := fun i ↦ i.1.p)
    (I := fun i ↦ pivot i.1 i.2.val) hs v.fst v.snd.snd
    (fun i ↦ i.1.prime) (fun i ↦ valid_at i.1 i.2.val)

theorem program : Program := by
  have charts : Binary src (fun i ↦ matrix (chart i.H (pivot i (steps i)))) := by
    refine Binary.map seed (data.pair run) fun _ h ↦ ?_
    exact chartCode h.snd h.fst.snd.fst h.fst.snd.snd.snd.fst (fun i ↦ valid_at i _)
  obtain ⟨q,d,e,hq⟩ := (run.pair charts).finish
  refine ⟨q,d,e,?_⟩
  intro r n H p full hp
  let i : Task := ⟨r,n,H,p,full,hp⟩
  obtain ⟨t,z,he,hc,ht,hb,rfl⟩ := hq i
  exact ⟨t,_,he,hc,ht,hb,finish hp (H := H) (I := Normal.cols full) (Normal.unit full).ne_zero⟩

end GroupOptimization.GeneralDeltaIP.Paper.S2.PrimeChart

namespace GroupOptimization.GeneralDeltaIP.Paper.S2

theorem dualityAndCharts : DualityAndCharts := ⟨metricAndValuation, PrimeChart.program⟩

end GroupOptimization.GeneralDeltaIP.Paper.S2
