import GeneralDeltaIP.FlowSound.Token
import GeneralDeltaIP.FlowOverlay.Results

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Tables.Instance

open Finset Matrix GainGraphs GroupSFM GroupSFM.Machine FlowPrivate Terminals ResiduePatterns
open scoped Classical
open TrimodularIP.Margin GroupConstrainedIP Certificates

namespace Sound

variable {G : Type} [AddCommGroup G] {g n r D P M B N : ℕ} {J : Instance G}


def remain (J : Instance G) (d : J.Word) (q : J.Node) (v : Fin J.n) :=
  -(if pending q.1 v then J.effect d v else 0) - delta J q.1 q.2.1 v

variable {d : J.Word} {t : J.Trial} {z : J.Word} {τ : ℚ} {H : AddSubgroup G}

structure Step (d : J.Word) (q u : J.Node) (x : J.Word) : Prop where
  shrinks : u.1 ⊂ q.1
  support : ∀ i, x i ≠ J.x i → d i = J.x i ∧ J.payNow q.1 u.1 i
  key : ∀ v, J.effect x v = remain J d q v - remain J d u v
  gain : J.net x = u.2.2 - q.2.2

theorem step (ok : Valid J.A J.T r) (le : t.Y ⊂ t.X)
    (sep : J.separate d t.p) (fits : t.Fits d z)
    (live : ∀ i, z i ≠ J.x i → i ∈ t.live d H τ) :
    Step d t.src t.dst (t.label z) := by
  have dis : J.separate (J.token t.X t.Y t.p) z := by
    apply separate.symm
    intro i h
    have hbase := (mem_filter.mp (live i h)).2.2.2.1
    simp [token,hbase]
  refine ⟨le,?_,?_,?_⟩
  · intro i h
    change d i = J.x i ∧ J.payNow t.X t.Y i
    by_cases ne : z i ≠ J.x i
    · obtain ⟨_,hd,_,pay⟩ := (mem_filter.mp (live i ne)).2
      exact ⟨hd,pay⟩
    have eq := not_not.mp ne
    have pay : J.payNow t.X t.Y i := by
      by_contra not
      exact h (by simp [Trial.label,overlay,token,not,eq])
    exact ⟨sep.symm i (by intro hx;exact h (by simp [Trial.label,overlay,token,hx,eq])),pay⟩
  · intro v
    have key : J.effect z v = t.demand d v := congrFun fits.1 v
    rw [Trial.label,dis.effect,Pi.add_apply,token_effect ok le.1,key]
    change (if newAt (J := J) t.X t.Y v then J.effect t.p v else 0) + _ - _ +
      (if newAt (J := J) t.X t.Y v then -(J.effect d v + J.effect t.p v) else 0) = _
    simp only [remain,Trial.src,Trial.dst,newAt]
    by_cases h : pending t.Y v
    · simp [h,pending_of (J := J) le.1 h]
    by_cases a : pending t.X v <;> simp [h,a] <;> omega
  have gain : J.net z = t.b - t.a - J.net (J.token t.X t.Y t.p) := fits.2
  rw [Trial.label,dis.net,gain,add_sub_cancel]
  rfl

end Sound

end GroupOptimization.GeneralDeltaIP.Flow.Tables.Instance
