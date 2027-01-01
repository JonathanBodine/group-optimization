import GeneralDeltaIP.Paper6.StableSearch
import GeneralDeltaIP.Pricing.WeightsCode
import GeneralDeltaIP.ValueRec.Results

/-! # Weight reduction and simultaneous lists, Lemma 6.6

Frank–Tardos reduction from Paper III preserves every comparison of two
vertex subsets. We use the same reduced weights for every group and every
choice of bit tables. The resulting register-width estimate converts the
binary running time of the search to strongly polynomial time. -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6

open Finset Stable Stable.Polynomial GroupSFM GroupSFM.Machine GroupConstrainedIP
open Certificates TrimodularIP.Program TrimodularIP.Margin
open TrimodularIP.PriceReduction RationalTape IP
open scoped Classical

namespace Shelf

private def mask {n : ℕ} (S : Finset (Fin n)) (i : Fin n) : ℤ := if i ∈ S then 1 else 0

theorem compare {n : ℕ} (w : Fin n → ℤ) (S T : Finset (Fin n)) :
    (∑ i ∈ S, Pricing.weights w i) ≤ ∑ i ∈ T, Pricing.weights w i ↔
      (∑ i ∈ S, w i) ≤ ∑ i ∈ T, w i := by
  have row (v : Fin n → ℤ) (A : Finset (Fin n)) : v ⬝ᵥ mask A = ∑ i ∈ A, v i := by
    simp [dotProduct,mask,mul_ite]
  have h : (∑ j, |(mask T - mask S) j|) < ((n+1 : ℕ) : ℤ) := by
    refine lt_of_le_of_lt (sum_le_sum (g := fun _ ↦ (1 : ℤ)) ?_) (by simp)
    intro j _
    simp only [Pi.sub_apply,mask]
    split <;> split <;> norm_num
  have he := (Pricing.weights_spec w).2 _ h
  rw [dotProduct_sub,dotProduct_sub,row,row,row,row,sub_nonneg,sub_nonneg] at he
  exact he

structure Job (r : ℕ) where
  n : ℕ
  G : Stable.Graph (Fin n)
  A : Finset (Fin n)
  w : Fin n → ℤ
  pack : Pack G A r

namespace Job

variable {r : ℕ}

def src (i : Job r) := Stable.input i.G i.A i.w

def short (i : Job r) := {i with w := Pricing.weights i.w}

theorem words : Time (@n r) (fun i ↦ i.src.words) := by
  have t : Time (@n r) n := Small.base
  have a := (t.add t).add (.const 1)
  have b := ((t.mul a).add t).add (.const 1)
  refine (((b.add a).add a).add (.const 10)).mono fun i ↦ ?_
  simp only [src,Stable.input,Numbering.graph,Numbering.bits,Numbering.weights,
    Numbering.table,Numbering.fin,Value.words,Value.integerVector,Value.rats_words,
    sum_const,card_univ,Fintype.card_fin,smul_eq_mul,Nat.mul_one]
  omega

theorem budget : Time (@n r) (fun i ↦ size i.short.src) := by
  have t : Time (@n r) n := Small.base
  have weights : Time (@n r) (fun i ↦ (Value.integerVector (Pricing.weights i.w)).width) := by
    refine ((radixTime t (t.add (.const 1))).add (.const 3)).mono fun i ↦ ?_
    refine Value.rats_width fun j ↦ ?_
    have h := (Pricing.weights_spec i.w).1 j
    simp only [ratSize,Rat.num_intCast,Rat.den_intCast,show Nat.size 1 = 1 by decide]
    omega
  have same : Time (@n r) (fun i ↦ i.short.src.words) := words.pull short
  refine (same.add (weights.max (.const 3))).mono fun i ↦ Nat.add_le_add_left ?_ _
  simp only [src,Stable.input,short,Numbering.graph,Numbering.bits,Numbering.weights,
    Numbering.table,Numbering.fin,Value.width]
  simp [max_comm]
  change (Value.integerVector (Pricing.weights i.w)).width ≤ 3 ∨
    3 ≤ (Value.integerVector (Pricing.weights i.w)).width ∧
    (Value.integerVector (Pricing.weights i.w)).width ≤ (Value.integerVector (Pricing.weights i.w)).width
  exact (le_total _ _).imp_right fun h ↦ ⟨h,le_rfl⟩

theorem compress {E : Env (Job r)} (arg : Act E src) :
    Act E (fun i ↦ i.short.src) := by
  let f : ∀ i : Job r, Fractions i.n := fun i ↦ ⟨i.w,fun _ ↦ 1,fun _ ↦ Nat.one_pos⟩
  have hw : Act E (fun i ↦ .fractions (f i)) := by
    refine mapAct arg.fst arg.snd.snd.snd fun _ x ↦ x.both (Q := fun _ _ ↦ True) ?_
    exact x.len.vec fun F _ _ ↦ (Run.oneQ F).congr fun _ ↦ by simp [f]
  obtain ⟨p,d,e,run⟩ := Pricing.weightsRuns
  obtain ⟨_,out,ok⟩ := subroutine hw (indexBound hw.fst.len) fun i ↦ run (f i)
  exact arg.fst.pair (arg.snd.fst.pair (arg.snd.snd.fst.pair (actCongr out ok).fst))

theorem strong {P : Job r → Value → Prop} (code : Procedure src P)
    (same : ∀ i v, P i.short v → P i v) :
    ∃ (q : ICode) (a b : ℕ), ∀ i, Runs q a b i.n i.src (P i) := by
  let E := make (@n r) src words
  have arg : Act E src := Act.arg _ rfl
  obtain ⟨p,d,e,run⟩ := code
  obtain ⟨_,out,ok⟩ := subroutine (compress arg) budget fun i ↦ run i.short
  exact Act.finish (N := n) (src := src) (h := words) (accept := P) out
    (fun i ↦ same i _ (ok i))

end Job

variable {n g d : ℕ} {G : Stable.Graph (Fin n)} {A : Finset (Fin n)}
    {w : Fin n → ℤ} {X : Sets n}

theorem guarantee (hit : Includes g d G A w (fun _ ↦ True) X)
    (valid : ∀ S ∈ X, S ⊆ A ∧ Stable.Independent G S) : StableList g d G A w X := by
  refine ⟨valid,?_⟩
  intro H add fin size b R f arity dep α Y sub ind target
  let l := fun S ↦ ∑ i, f i S
  have deg : PolyHit.Degree d l :=
    PolyHit.Degree.sum (f := f) fun i _ ↦ PolyHit.localDegree (R i) _ (arity i) (dep i)
  let B := A.powerset.filter fun S ↦ Stable.Independent G S ∧ l S = α
  have mem (T) : T ∈ B ↔ T ⊆ A ∧ Stable.Independent G T ∧ l T = α := by
    simp only [B,mem_filter,mem_powerset]
  have hy := (mem Y).mpr ⟨sub,ind,target⟩
  obtain ⟨S,hs,best⟩ := exists_max_image B (fun T ↦ ∑ i ∈ T, tilt w i) ⟨Y,hy⟩
  obtain ⟨isSub,isInd,eq⟩ := (mem S).mp hs
  have win : wins G A (tilt w) l S :=
    ⟨isSub,isInd,fun T ht hi he ↦ best T ((mem T).mpr ⟨ht,hi,he.trans eq⟩)⟩
  exact ⟨S,hit l S size deg win trivial,eq,le_of_not_gt fun gt ↦
    (best Y hy).not_gt ((perturbWeights w S Y).2 gt)⟩

private theorem lists (g d r : ℕ) : Procedure (@Job.src r)
    (fun i v ↦ ∃ X, v = listBits X ∧ StableList g d i.G i.A i.w X) := by
  have arg : Binary (@Job.src r) Job.src := Binary.arg _ _
  obtain ⟨X,hX,data⟩ := search g d r (n := Job.n) (G := Job.G) (A := Job.A) (w := Job.w)
    arg Job.pack
  obtain ⟨Y,hit,valid,out⟩ := legalize (G := Job.G) (A := Job.A) (w := Job.w) arg hX data
  exact out.result fun i ↦ ⟨Y i,rfl,guarantee (hit i) (valid i)⟩

end Shelf

theorem stableLists : StableLists := by
  intro g d r
  have code := Shelf.Job.strong (Shelf.lists g d r)
  have lift (i : Shelf.Job r) (v : Value) :
      (∃ X, v = listBits X ∧ StableList g d i.G i.A (Pricing.weights i.w) X) →
      (∃ X, v = listBits X ∧ StableList g d i.G i.A i.w X) := by
    rintro ⟨X,eq,h⟩
    refine ⟨X,eq,h.1,?_⟩
    intro H add fin sz b R f arity dep α Y sub ind target
    obtain ⟨Z,hz,tag,le⟩ := h.2 sz R f arity dep α Y sub ind target
    exact ⟨Z,hz,tag,(Shelf.compare i.w Y Z).mp le⟩
  obtain ⟨q,u,e,run⟩ := code lift
  exact ⟨q,u,e,fun {n} G A w pack ↦ run ⟨n,G,A,w,pack⟩⟩

theorem strongStable : StrongStable := by
  intro r
  let P := fun (i : Shelf.Job r) (v : Value) ↦
    ∃ Y, Optimum i.G i.A i.w Y ∧ v = (Numbering.fin i.n).bits Y
  have code : Procedure (@Shelf.Job.src r) P := by
    obtain ⟨q,d,e,run⟩ := Stable.ordinary r
    exact ⟨q,d,e,fun i ↦ run i.G i.A i.w i.pack⟩
  have lift (i : Shelf.Job r) (v : Value) : P i.short v → P i v := by
    rintro ⟨Y,⟨sub,ind,best⟩,eq⟩
    obtain ⟨Z,sz,iz,hz⟩ := attained i.G i.A i.w
    refine ⟨Y,⟨sub,ind,le_antisymm (le_alpha sub ind) ?_⟩,eq⟩
    rw [← hz]
    exact (Shelf.compare i.w Z Y).mp ((le_alpha sz iz).trans_eq best.symm)
  obtain ⟨q,u,e,run⟩ := Shelf.Job.strong code lift
  refine ⟨q,u,e,fun {n} G A w pack ↦ ?_⟩
  obtain ⟨t,v,exec,calls,time,bits,Y,opt,eq⟩ := run ⟨n,G,A,w,pack⟩
  exact ⟨t,v,exec,calls,time,bits,Y,eq,opt⟩

end GroupOptimization.GeneralDeltaIP.Paper.S6
