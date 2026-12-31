import GeneralDeltaChallenges.PathOptionsCode
import GeneralDeltaIP.PathSize.Results
import GeneralDeltaIP.SignFinish.Results

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PathSlots

open GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates
open TrimodularIP.Margin TrimodularIP.Program
open scoped Classical

private structure Request (k : ℕ) where
  s : ℕ
  r : ℕ
  n : ℕ
  m : ℕ
  g : Fin m → Fin k
  T : Task s r n m
  pos : 0 < m

variable {k : ℕ}

private def Request.dim (u : Request k) := u.s + u.r + u.n + u.m
private def Request.src (u : Request k) := input u.g u.T

private theorem dataTime (b : Bool) : Time (@Request.dim k) (fun i ↦ size (data i.T b)) := by
  have rows : Time (@Request.dim k) Request.r := Small.base.mono fun _ ↦ by unfold Request.dim; omega
  have cols : Time (@Request.dim k) Request.n := Small.base.mono fun _ ↦ by unfold Request.dim; omega
  have count : Time (@Request.dim k) Request.s := Small.base.mono fun _ ↦ by unfold Request.dim; omega
  have marks : Time (@Request.dim k) Request.m := Small.base.mono fun _ ↦ Nat.le_add_left ..
  have words : Time (@Request.dim k) (fun i ↦ (data i.T b).words) := by
    have mat := ((rows.mul ((cols.add cols).add (.const 1))).add rows).add (.const 1)
    have pos := ((marks.mul ((rows.add rows).add (.const 1))).add marks).add (.const 1)
    simp only [data,trial,BinaryCode.matrix,BinaryCode.vector,Value.words,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_one]
    have cell := ((Small.const 1).add ((mat.add pos).add (.const 1))).add (.const 1)
    exact ((count.mul cell).add count).add (.const 1)
  refine words.add ((Small.const 0).mono fun i ↦ Finset.sup_le fun j _ ↦ ?_)
  exact max_le le_rfl (max_le (Finset.sup_le fun _ _ ↦ Finset.sup_le fun _ _ ↦ le_rfl)
    (Finset.sup_le fun _ _ ↦ Finset.sup_le fun _ _ ↦ le_rfl))

private theorem sourceTime : Time (@Request.dim k) (fun i ↦ size i.src) := by
  have rows : Time (@Request.dim k) Request.r := Small.base.mono fun _ ↦ by unfold Request.dim; omega
  have cols : Time (@Request.dim k) Request.n := Small.base.mono fun _ ↦ by unfold Request.dim; omega
  have marks : Time (@Request.dim k) Request.m := Small.base.mono fun _ ↦ Nat.le_add_left ..
  exact PathSize.pair (.const (size (.pair (.idx 1) (.rat 1))))
    (PathSize.pair (PathSize.pair (PathSize.idx rows) (PathSize.idx cols))
      (PathSize.pair (PathSize.pts (c := Request.g) marks (.const k))
        (PathSize.pair (dataTime false) (dataTime true))))

theorem finishRequest
    (program : ∀ {Ω : Type} {src : Ω → Value} {s r n m : Ω → ℕ}
      {g : ∀ i, Fin (m i) → Fin k} {T : ∀ i, Task (s i) (r i) (n i) (m i)},
      (∀ i, 0 < m i) → Binary src (fun i ↦ input (g i) (T i)) →
        Procedure src (fun i ↦ reply (g i) (T i))) : Solve k := by
  have arg : Binary (@Request.src k) Request.src := Act.arg _ rfl
  obtain ⟨y,exec,ok⟩ := Procedure.iff_binary.mp
    (program (g := Request.g) (T := Request.T) Request.pos arg)
  have words : Time (@Request.dim k) (fun u ↦ u.src.words) :=
    sourceTime.mono fun _ ↦ Nat.le_add_right ..
  have active : Act (make Request.dim Request.src words) y := exec.rescale sourceTime
  obtain ⟨q,a,b,run⟩ := Act.finish active ok
  exact ⟨q,a,b,fun {_ _ _ _} g T pos ↦ run ⟨_,_,_,_,g,T,pos⟩⟩

end GroupOptimization.GeneralDeltaIP.PathSlots
