import TrimodularIP.SearchCode.Integral
import TrimodularIP.SearchCode.Walk

/-!
# Distance replies with explicit rational encodings

For the two nested applications a projected point must feed a procedure
operating on pairs of integer registers. Use the certified vertex LP
implementation on the integral distance matrix. It supplies these pairs
even though the underlying arithmetic machine has no extraction primitive.
-/

noncomputable section
namespace GroupOptimization.TrimodularIP.Margin

open Matrix Polyhedra IP GroupSFM.Machine GroupConstrainedIP GroupConstrainedIP.Certificates

namespace Shadow
variable {k : ℕ} (P : Shadow k)

structure Detail where
  x : Fractions (P.n+1)
  y : Fractions (P.m + (k+k))

namespace Detail
variable {P : Shadow k} (r : P.Detail)

def point : Fractions k :=
  ⟨fun i ↦ r.x.num (P.coord i).succ,fun i ↦ r.x.den (P.coord i).succ,
    fun i ↦ r.x.pos (P.coord i).succ⟩

def cut : Query k := initial (finalPart r.y.val) - finalPart (finalPart r.y.val)

def close := r.x.val 0 ≤ eps k

def valid (y : Query k) :=
  Projection.ValidFor P.points y (if r.x.val 0 ≤ eps k then .near r.point.val else .far r.cut)

theorem near {y : Query k} (h : r.valid y) (hc : r.close) :
    liftQ r.point.val ∈ P.points ∧ ∀ i, |r.point.val i - y i| ≤ eps k := by
  unfold valid at h
  unfold close at hc
  rw [ite_eq_left hc] at h
  exact h

theorem far {y : Query k} (h : r.valid y) (hc : ¬r.close) :
    unitCut r.cut ∧ ∀ w ∈ P.points, (eps k : ℝ) < product r.cut w y := by
  unfold valid at h
  unfold close at hc
  rw [ite_eq_right hc] at h
  exact h

def raw := Value.pair (.pair (.bit true) (.bit true)) (.pair (.fractions r.x) (.fractions r.y))

def encode := Value.pair (.bit (decide (r.x.val 0 ≤ eps k)))
  (.pair (.fractions r.point) (.rats r.cut))

end Detail

theorem detailed_reply (hk : 0 < k) (hne : P.points.Nonempty)
    (y : Query k) {M : Mat ℤ (P.m + (k+k)) (P.n+1)} (hM : P.distA = overQ M)
    {out : Value} (h : LPReply M (P.distB y) P.distC out) :
    ∃ r : P.Detail, out = r.raw ∧ r.valid y := by
  rcases h with ⟨d,_,hd,he,hb⟩ | ⟨x,d,_,_,hr,ht⟩ | ⟨x,d,ho,hx,hd,he,hc,_⟩
  · obtain ⟨_,hx⟩ := P.dist_feasible hne y
    rw [hM] at hx
    exact (infeasible hd he hb hx).elim
  · rw [← hM] at hr
    exact (P.no_ray hk hr ht).elim
  refine ⟨⟨x,d⟩,ho,?_⟩
  rw [← hM] at hx he
  exact P.valid_projection hk hne y ⟨1,d.val,x.val,_,0⟩ (.inr (.inl ⟨rfl,hx,hd,he,rfl,hc.symm⟩))

end Shadow

theorem Binary.arith {Ω : Type} {x y : Ω → Value}
    (src : Binary x x) (seed : Binary x (fun _ ↦ Seed.seed true))
    (h : SP (binaryEnv x) y) : Binary x y := by
  obtain ⟨_,run⟩ := Seed.Integral.simulated (h.integer fun _ ↦ rfl)
  obtain ⟨_,input⟩ := seed.pair src
  exact ⟨_,input.comp run⟩

namespace Code

variable {Ω : Type} {E : Env Ω} {k : Ω → ℕ} {P : ∀ i, Shadow (k i)}
    {y : ∀ i, Query (k i)} {s : LPSolver}

theorem detailCode {r : ∀ i, (P i).Detail} (h : SP E (fun i ↦ (P i).encode))
    (hr : SP E (fun i ↦ (r i).raw)) (hp : ∀ i, 0 < k i) :
    SP E (fun i ↦ (r i).encode) := by
  have x := hr.snd.fst
  have t := x.fractionValues.entry (j := fun _ ↦ 0) (.zero E)
  have test := t.leQ (epsCode h.snd.snd.snd.len hp)
  have a := displayedCode h x.fst.tailQ
  have b := displayedCode h x.snd.tailQ
  have c := cutCode h.snd.fst.len h.snd.snd.snd.len hr.snd.snd.fractionValues
  exact test.both ((a.both b).both c)

theorem detailProgram (ok : LPCorrect s) (prog : LPProgram.{0} s)
    (h : SP E (fun i ↦ (P i).encode)) (hy : SP E (fun i ↦ .rats (y i)))
    (hint : ∀ i, (P i).Integral) (hp : ∀ i, 0 < k i) (hne : ∀ i, (P i).points.Nonempty)
    (hg : ∀ i, OnGrid (y i)) :
    ∃ r : ∀ i, (P i).Detail, SP E (fun i ↦ (r i).encode) ∧ ∀ i, (r i).valid (y i) := by
  choose M hM using fun i ↦ (P i).dist_matrix (hint i)
  choose b hb db using fun i ↦ (P i).dist_rhs (hint i) (hp i) (hg i)
  choose c hc dc using fun i ↦ (P i).dist_cost
  have a := integralMatrixCode (distACode h) hM
  have hm := (Run.const E 64).mul (fourth hy.len)
  have v := fractionsCode (distBCode h hy) hm.castQ hb db
  have cc : SP E (fun i ↦ .rats (P i).distC) := (Run.oneQ E).negQ.consQ (zeroVector h.fst)
  have w := fractionsCode cc (Run.one E).castQ hc dc
  have call := resultProgram prog a v w
  have valid (i) : LPReply (M i) ((P i).distB (y i)) (P i).distC
      (result s (M i) (b i) (c i)) := by
    rw [← hb i,← hc i]
    exact correct ok ..
  choose r he hr using fun i ↦ (P i).detailed_reply (hp i) (hne i) (y i) (hM i) (valid i)
  exact ⟨r,detailCode h (call.congr he) hp,hr⟩

end Code
end GroupOptimization.TrimodularIP.Margin
