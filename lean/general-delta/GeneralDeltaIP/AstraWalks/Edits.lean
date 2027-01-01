import GeneralDeltaIP.AstraWalks.MarkCode
import GeneralDeltaIP.AstraWalks.Width
import GeneralDeltaIP.FlowPrivate.TU

/-! # The two signed graph editing programs and their guarantees -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Trails
open GeneralDeltaIP.Flow Finset
open scoped Classical

variable {V I U E : Type} {f : I → Dart V} {g : E → Dart U} {a b q : ℕ}



open GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates
open private FlowPrivate.balance_iff from GeneralDeltaIP.FlowPrivate.TU

theorem directedTU : DirectedTU := by
  intro n m f σ S h
  apply (FlowPrivate.balance_iff _).mpr
  intro b bits
  let s v := b v * sgn (σ v)
  refine ⟨s,fun i ↦ ?_,fun j ↦ ?_⟩
  · rcases bits i with u|u <;> cases v : σ i <;> simp [s,u,v,sgn]
  have eval (x : State (Fin n)) :
      ∑ i, s i * atom x i = b x.1 * (sgn x.2 * sgn (σ x.1)) := by
    simp [atom,s,mul_comm]
    ring
  let a := (f j).tail
  let c := (f j).head
  change |∑ i, s i * (atom a i - atom c i)| ≤ 1
  simp only [mul_sub,sum_sub_distrib,eval]
  have e : sgn a.2 * sgn (σ a.1) = sgn c.2 * sgn (σ c.1) :=
    Balance.signed_equal σ (h _ j.2)
  rw [e,← sub_mul,abs_mul]
  rcases bits a.1 with p|p <;> rcases bits c.1 with l|l <;>
    cases r : c.2 <;> cases t : σ c.1 <;> simp [p,l,sgn]

namespace Search.Code

def size (J : Job) := (2+J.n+J.m)^(opt J+1)

theorem words : Time size (fun i ↦ i.src.words) := by
  have t : Time size size := Small.base
  have u : Time size (fun J ↦ 2+J.n+J.m) :=
    t.mono fun _ ↦ Nat.le_self_pow (by omega) _
  refine ((((u.mul u).mul (.const 2)).add (u.mul (.const 12))).add (.const 20)).mono fun i ↦ ?_
  have le (f : Fin i.m → Fin i.n) : ∑ j, (f j).val ≤ i.m * i.n := by
    simpa using sum_le_sum (s := univ) (fun j _ ↦ (f j).isLt.le)
  simp only [Job.src,Job.data,stateCode,Value.words,sum_add_distrib,sum_const,card_univ,
    Fintype.card_fin,smul_eq_mul]
  nlinarith [le (fun j ↦ (i.graph j).tail.1),le (fun j ↦ (i.graph j).head.1)]

theorem program :
    ∃ (p : ICode) (d e : ℕ), ∀ J : Job,
      Runs p d e (size J) J.src (fun y ↦ y = J.encodeEdits (order J) (clear J) (changes J)) := by
  let E := make size Job.src words
  have t : Time E.N size := Small.base
  have h : Time E.N (fun J ↦ (J.m+1)^opt J) := by
    refine t.mono fun J ↦ ?_
    unfold size
    exact (Nat.pow_le_pow_left (show J.m+1 ≤ 2+J.n+J.m by omega) _).trans
      (Nat.pow_le_pow_right (by omega) (Nat.le_succ _))
  have arg : SP E Job.src := Run.arg E
  have out := assemble (J := id) arg.snd h
  have data : Act E Job.src := Act.arg _ rfl
  obtain ⟨_,s⟩ := data
  obtain ⟨_,a⟩ := Seed.Integral.simulated (out.integer (fun _ ↦ rfl))
  exact Act.finish (N := size) (src := Job.src) (h := words)
    (accept := fun J y ↦ y = J.encodeEdits (order J) (clear J) (changes J))
    ⟨_,(s.out.first.pair s).comp a⟩ (fun _ ↦ rfl)

end Search.Code

open Search Search.Code

theorem fastEdits : FastEdits := by
  obtain ⟨p,d,e,c⟩ := program
  refine ⟨p,d,e,fun J ↦ ?_⟩
  have good := order_width (found J.graph)
  obtain ⟨⟨_,g⟩,a⟩ := survives (place_lt (found J.graph)) J.graph
  refine ⟨opt J,order J,clear J,changes J,c J,good,
    fun _ _ h ↦ scan_le (begin_live h) _,a,switch_ok g,?_⟩
  intro b q k words cycles l
  obtain ⟨_,w⟩ := cutwidth J.graph b q k words cycles l
  have r := removed_le good words cycles
  exact ⟨scan_le (begin_live w) _,r,(drop_le good _).trans (Nat.mul_le_mul_left _ r)⟩

theorem cheapEdits : CheapEdits := by
  obtain ⟨σ,c,h⟩ := Balance.polynomialBalance
  obtain ⟨_,_,_,p⟩ := fastEdits
  refine ⟨σ,c,fun J ↦ ⟨(h J).1,?_⟩⟩
  intro a q b words cycles l
  obtain ⟨w,_,D,η,_,_,_,_,ok,g⟩ := p J
  obtain ⟨le,_,m⟩ := g a q b words cycles l
  refine (h J).2 _ (dropEdges J.graph D) (m.trans ?_) ⟨η,ok⟩
  unfold edgeLimit vertexLimit
  gcongr

theorem signedEditing : SignedEditing :=
  ⟨directedTU,cutwidth,fastEdits,Balance.polynomialBalance,cheapEdits⟩

end GroupOptimization.GeneralDeltaIP.AstraWalks.Trails

