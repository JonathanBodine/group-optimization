import TrimodularIP.SearchCode.Distance
import TrimodularIP.SearchCode.Grid
import GroupOptimization.GroupConstrainedIP.Lemmas.Certificates.Call

/-!
# LP calls and projections on the Paper II machine

The input gives the column count separately, even for a zero-row system.
Projection coordinates are an explicit array of indices. No witness or
dual information is included in the input.
-/

noncomputable section
namespace GroupOptimization.TrimodularIP.Margin

open Matrix GroupSFM.Machine GroupConstrainedIP.Certificates

def Shadow.encode {k : ℕ} (P : Shadow k) : Value :=
  .pair (.idx P.n) (.pair (.mat P.A) (.pair (.rats P.b) (.vec k fun i ↦ .idx (P.coord i).val)))

def Projection.encode {k : ℕ} : Projection k → Value
  | .near u => .pair (.bit true) (.rats u)
  | .far a => .pair (.bit false) (.rats a)

namespace Code
open Shadow

universe w
variable {Ω : Type w} {E : Env Ω} {m n k : Ω → ℕ} {P : ∀ u, Shadow (k u)}
    {y : ∀ u, Query (k u)} {s : LPSolver}

theorem zeroVector (h : SP E (fun u ↦ .idx (n u))) :
    SP E (fun u ↦ .rats (0 : Query (n u))) :=
  h.vector fun D _ _ ↦ Run.zeroQ D

theorem appendQ {a : ∀ u, Query (m u)} {b : ∀ u, Query (n u)}
    (ha : SP E (fun u ↦ .rats (a u))) (hb : SP E (fun u ↦ .rats (b u))) :
    SP E (fun u ↦ .rats (Fin.append (a u) (b u))) :=
  Run.concat (U := fun _ ↦ ℚ) (encode := fun _ ↦ Value.rat) (x := a) (y := b) ha hb

theorem stackQ {a : ∀ u, Fin (m u) → Query (k u)} {b : ∀ u, Fin (n u) → Query (k u)}
    (ha : SP E (fun u ↦ .mat (Matrix.of (a u)))) (hb : SP E (fun u ↦ .mat (Matrix.of (b u)))) :
    SP E (fun u ↦ .mat (Matrix.of (Fin.append (a u) (b u)))) :=
  Run.concat (U := fun u ↦ Query (k u)) (encode := fun _ ↦ Value.rats) (x := a) (y := b) ha hb

theorem singleQ {c : Ω → ℚ} {i : ∀ u, Fin (n u)}
    (hn : SP E (fun u ↦ .idx (n u))) (hi : SP E (fun u ↦ .idx (i u).val))
    (hc : SP E (fun u ↦ .rat (c u))) :
    SP E (fun u ↦ .rats (Pi.single (i u) (c u))) := by
  refine hn.vector fun D l hj ↦ ?_
  exact ((hj.eqFin (hi.pull l)).iteQ (hc.pull l) (.zeroQ D)).congr fun u ↦ by
    by_cases he : u.2 = i u.1 <;> simp [he]

theorem testCode (prog : LPProgram.{w} s) (h : SP E (fun u ↦ (P u).encode)) :
    SP E (fun u ↦ .bit (decide (((P u).test s).tag = 0))) :=
  (call_program (M := fun u ↦ (P u).A) prog h.snd.fst h.snd.snd.fst
    (zeroVector h.fst)).fst.eq (.zero E)

theorem distACode (h : SP E (fun u ↦ (P u).encode)) :
    SP E (fun u ↦ .mat (P u).distA) := by
  unfold distA
  refine stackQ ?_ (stackQ ?_ ?_)
  · exact h.snd.fst.len.vec fun D l hi ↦ (Run.zeroQ D).consQ ((h.snd.fst.pull l).line hi)
  · refine h.snd.snd.snd.len.vec fun D l hi ↦ (Run.oneQ D).negQ.consQ ?_
    exact singleQ (i := fun u : Steps k ↦ (P u.1).coord u.2) (h.fst.pull l)
      ((h.snd.snd.snd.pull l).get (i := fun u ↦ u.2) hi) (Run.oneQ D)
  · refine h.snd.snd.snd.len.vec fun D l hi ↦ (Run.oneQ D).negQ.consQ ?_
    exact singleQ (i := fun u : Steps k ↦ (P u.1).coord u.2) (h.fst.pull l)
      ((h.snd.snd.snd.pull l).get (i := fun u ↦ u.2) hi) (Run.oneQ D).negQ

theorem distBCode (h : SP E (fun u ↦ (P u).encode)) (hy : SP E (fun u ↦ .rats (y u))) :
    SP E (fun u ↦ .rats ((P u).distB (y u))) :=
  appendQ h.snd.snd.fst (appendQ hy (hy.len.vector fun _ l hi ↦ ((hy.pull l).entry hi).negQ))

theorem distanceCode (prog : LPProgram.{w} s) (h : SP E (fun u ↦ (P u).encode))
    (hy : SP E (fun u ↦ .rats (y u))) :
    SP E (fun u ↦ ((P u).distance s (y u)).encode) :=
  call_program prog (distACode h) (distBCode h hy)
    ((Run.oneQ E).negQ.consQ (zeroVector h.fst))

theorem displayedCode {x : ∀ u, Query (P u).n} (h : SP E (fun u ↦ (P u).encode))
    (hx : SP E (fun u ↦ .rats (x u))) :
    SP E (fun u ↦ .rats ((P u).displayed (x u))) :=
  h.snd.snd.snd.len.vector fun _ l hi ↦ (hx.pull l).entry
    (j := fun u : Steps k ↦ (P u.1).coord u.2) ((h.snd.snd.snd.pull l).get (i := fun u ↦ u.2) hi)

theorem cutCode {d : ∀ u, Query (m u + (k u+k u))} (hm : SP E (fun u ↦ .idx (m u)))
    (hk : SP E (fun u ↦ .idx (k u))) (hd : SP E (fun u ↦ .rats (d u))) :
    SP E (fun u ↦ .rats (initial (finalPart (d u)) - finalPart (finalPart (d u)) : Query (k u))) := by
  refine hk.vector fun D l hi ↦ ?_
  exact ((hd.pull l).entry (j := fun u : Steps k ↦ Fin.natAdd (m u.1) (Fin.castAdd (k u.1) u.2))
    ((hm.pull l).add hi)).subQ
    ((hd.pull l).entry (j := fun u : Steps k ↦ Fin.natAdd (m u.1) (Fin.natAdd (k u.1) u.2))
      ((hm.pull l).add ((hk.pull l).add hi)))

theorem projectCode (prog : LPProgram.{w} s) (h : SP E (fun u ↦ (P u).encode))
    (hy : SP E (fun u ↦ .rats (y u))) (pos : ∀ u, 0 < k u) :
    SP E (fun u ↦ ((P u).project s (y u)).encode) := by
  refine (distanceCode prog h hy).share fun D l a _ ↦ ?_
  have x := a.snd.snd.fst
  have t := x.entry (j := fun _ ↦ 0) (.zero D)
  have test := t.leQ (epsCode (hy.len.pull l) pos)
  have near := (Run.yes D).both (displayedCode (h.pull l) x.tailQ)
  have far := (Run.no D).both (cutCode (h.snd.fst.len.pull l) (hy.len.pull l) a.snd.fst)
  refine (test.ite near far).congr fun u ↦ ?_
  simp only [Shadow.project,id_eq]
  split_ifs <;> rfl

end Code
end GroupOptimization.TrimodularIP.Margin
