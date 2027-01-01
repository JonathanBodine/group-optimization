import GeneralDeltaIP.AstraStable.Winner
import GroupOptimization.GroupConstrainedIP.Lemmas.Certificates.StrictStart

/-! # Theorem 15.3. Optimization using the simultaneous list -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.StableSets

open scoped Classical

open Finset PolyHit

open GroupSFM GroupSFM.Machine GroupConstrainedIP Stable Paper.S6

namespace Target

open GroupConstrainedIP.Certificates TrimodularIP.Program

variable {Ω : Type} {E : Env Ω} {N B : Ω → ℕ} {D : ∀ i, Target (N i) (B i)}
    {X : ∀ i, Finset (Fin (N i))} {W : ∀ i, Fin (N i) → ℤ}
    {L : ∀ i, List (Finset (Fin (N i)))}

variable {G : ∀ i, Stable.Graph (Fin (N i))} {g d k : ℕ}

theorem bound (h : ∀ i, (D i).L.m ≤ g) (pack : ∀ i, Pack (G i) univ k) :
    Time (fun i ↦ N i + B i)
      (fun i ↦ (Value.pair (Stable.input (G i) univ (W i)) (D i).data).words) := by
  let s := fun i ↦ N i + B i
  have n : Time s N := Small.base.mono fun _ ↦ Nat.le_add_right _ _
  have b : Time s B := Small.base.mono fun _ ↦ Nat.le_add_left _ _
  have a : Time s (fun i ↦ (D i).L.m) := (Small.const g).mono h
  have r := (n.add n).add (.const 1)
  have p := ((b.mul ((r.add r).add (.const 1))).add b).add (.const 1)
  have group := (((a.mul (((a.mul a).add a).add (.const 1))).add a).add (.const 1)).add
    (((((b.mul a).add b).add (.const 1)).add a).add (.const 1))
  let I := fun i ↦ (⟨N i,G i,univ,W i,pack i⟩ : Shelf.Job k)
  have q : Time s (fun i ↦ (Stable.input (G i) univ (W i)).words) := by
    obtain ⟨u,t⟩ := Shelf.Job.words (r := k)
    exact ((n.add (.const 2)).pow u).mono fun i ↦ by simpa [I,Shelf.Job.src] using t (I i) 0 trivial
  refine (((q.add group).add p).add (.const 3)).mono fun i ↦ ?_
  have a := labelWords (D i).L
  simp only [data,Value.words,Numbering.bits,Numbering.table,Numbering.fin,sum_const,
    card_univ,Fintype.card_fin,smul_eq_mul,Nat.mul_one]
  omega

theorem run (a : Act E (fun i ↦ .pair (Stable.input (G i) univ (W i)) (D i).data))
    (h : ∀ i, (D i).L.m ≤ g) (pack : ∀ i, Pack (G i) univ k) (p : ∀ i j, ((D i).R j).card ≤ d) :
    Computes E (fun i ↦ (D i).good (G i) (W i)) := by
  obtain ⟨q,u,e,r⟩ := stableLists g d k
  have n : Time E.N N := indexBound a.fst.snd.snd.snd.len
  obtain ⟨v,b,ll⟩ := subroutine a.fst n (P := fun i y ↦
    ∃ X, y = listBits X ∧ StableList g d (G i) univ (W i) X) fun i ↦ r _ _ _ (pack i)
  choose Z eq ok using ll
  have x := actCongr b eq
  refine ⟨fun i ↦ (D i).answer (W i) (Z i),?_,fun i ↦ answer_good _ _ _ (h i) (p i) (ok i)⟩
  refine computeAct a.fst.fst (a.pair x) fun F hs z ↦ ?_
  have flags : ISP F (fun i ↦ (D i).matchesList (Z i)) := by
    refine (z.snd.len.integer hs).vec fun K l j ↦ ?_
    exact testCode (E := K) (D := fun i ↦ D i.1) (X := fun i ↦ (Z i.1).get i.2)
      (l.silent hs) (z.fst.snd.pull l) ((z.snd.pull l).get (i := fun i ↦ i.2) j)
  refine flags.share hs fun _ l t ↦ ?_
  have win := choicesCode (D := D) (L := Z) (W := W) (z.snd.pull l) t (z.fst.fst.snd.snd.snd.pull l)
  exact (answerCode (D := D) (W := W) (L := Z) (z.snd.pull l) win).integer (l.silent hs)

end Target

open GroupConstrainedIP.Certificates

theorem lists : Lists := by
  refine ⟨stableLists,fun g d k ↦ ?_⟩
  by_contra hn
  push Not at hn
  let Ω := ICode × ℕ × ℕ
  choose n b G w D pack h p bad using fun i : Ω ↦ hn i.1 i.2.1 i.2.2
  let N := fun i ↦ n i + b i
  let src := fun i ↦ Value.pair (Stable.input (G i) univ (w i)) (D i).data
  have l := Target.bound (G := G) (W := w) (D := D) h pack
  let E := make N src l
  have a : Act E src := Act.arg _ rfl
  obtain ⟨y,v,c⟩ := Target.run (G := G) (D := D) (W := w) a h pack p
  obtain ⟨q,d,e,r⟩ := Act.finish (N := N) (src := src) (h := l)
    (accept := fun i ↦ (D i).good (G i) (w i)) v c
  exact bad (q,d,e) (r (q,d,e))

end GroupOptimization.GeneralDeltaIP.Astra.StableSets
