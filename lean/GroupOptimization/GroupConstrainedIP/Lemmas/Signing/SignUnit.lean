import GroupOptimization.GroupConstrainedIP.Lemmas.Signing.SignCompute

noncomputable section
namespace GroupOptimization.GroupConstrainedIP.Resign

open Polyhedra Matrix IP GroupSFM GroupSFM.Machine
open scoped Classical
variable {n p r s : ℕ} {A : Mat ℤ p n} {B : Mat ℤ r n} {K : Fin s → Fin n}
open Certificates
variable {Ω : Type*} {E : Env Ω} {N : Ω → ℕ}

theorem zeros (h : Act E (fun u ↦ .idx (N u))) :
    Act E (fun u ↦ .vec (N u) fun _ ↦ .bit false) := by
  obtain ⟨q,run⟩ := h
  have hn : Time E.N N := run.out.1.mono fun _ ↦ Nat.le_succ _
  have indexWords : Time (fun i : Steps N ↦ E.N i.1) (fun i ↦ (Value.idx i.2.val).words) :=
    (hn.pull Sigma.fst).mono fun i ↦ i.2.isLt
  let F : Env (Steps N) :=
    ⟨fun i ↦ E.oracle i.1, fun i ↦ E.N i.1, fun i ↦ .pair (E.src i.1) (.idx i.2.val),
      fun i ↦ E.pre i.1, ((E.words.pull Sigma.fst).add indexWords).add (.const 1),
      (E.width.pull Sigma.fst).max (.const 0)⟩
  have hi : Act F (fun i ↦ .pair (E.src i.1) (.idx i.2.val)) := Act.arg F rfl
  obtain ⟨p,b,hb,bt,bw⟩ := hi.snd.bool false
  obtain ⟨a,ha,atime,aw⟩ := run
  have hs := Small.sum (f := fun u i ↦ (b ⟨u,i⟩).time) bt hn
  have hw : Small E.N E.pre (fun u ↦ (Cost.many fun i ↦ b ⟨u,i⟩).bits) :=
    Small.sup (f := fun u i ↦ (b ⟨u,i⟩).bits) bw
  exact ⟨.tab q p,fun u ↦ (a u).join (.many fun i ↦ b ⟨u,i⟩),
    fun u ↦ .tab (ha u) (fun i ↦ hb ⟨u,i⟩),
    (atime.add (hs.add ((hn.add (.const 1)).pow 2))).add (.const 1),aw.max hw⟩

namespace Task

variable (I : Task)

def present := ∃ i j, I.A i j ≠ 0

def flips (i : Fin I.n) := if I.present then I.neg i else false

def answer : Value := .vec I.n fun i ↦ .bit (I.flips i)

theorem blank (h : ¬ I.present) : I.answer = .vec I.n fun _ ↦ .bit false := by
  simp [answer,flips,h]

theorem valid :
    let M := I.A * diagonal (sign ∘ I.flips)
    (∀ x, M *ᵥ x = 0 ↔ I.B *ᵥ x = 0) ∧
      ∀ x, Circuits.realMat M *ᵥ x = 0 ↔ Circuits.realMat I.B *ᵥ x = 0 := by
  by_cases h : I.present
  · rw [show I.flips = I.neg by funext i; simp [flips,h]]
    exact I.correct
  have ma : I.A = 0 := Matrix.ext fun i j ↦ by
    by_contra hx
    exact h ⟨i,j,hx⟩
  have mb : I.B = 0 := by
    ext i j
    have he := (I.same (Pi.single j 1)).mp (by simp [modTwo,ma])
    have hz : (I.B i j : Binary) = 0 := by simpa [modTwo] using congrFun he i
    obtain ⟨z,hh⟩ := I.b.apply i j
    have iff : (I.B i j : Binary) = 0 ↔ I.B i j = 0 := by
      rw [← hh]
      cases z <;> decide
    exact iff.mp hz
  simp [ma,mb,Circuits.realMat]

variable {J : Ω → Task}

theorem equalTests {P : Prop} {a b : Decidable P} : Value.bit (@decide P a) =
    Value.bit (@decide P b) := by rw [Subsingleton.elim a b]

theorem test (ha : Seed.SP E (fun u ↦ (J u).src)) :
    Seed.SP E (fun u ↦ .bit (decide (J u).present)) := by
  have mat := ha.snd.fst
  have ok := mat.len.any (R := fun u i ↦ ∃ j, (J u).A i j ≠ 0) fun F l hi ↦ by
    have row := (mat.pull l).get (i := fun i ↦ i.2) hi
    refine (row.len.any (R := fun i j ↦ (J i.1).A i.2 j ≠ 0) ?_).congr fun _ ↦ equalTests
    intro G r hj
    have v := (row.pull r).get (i := fun i ↦ i.2) hj
    exact (v.eqQ (v.subQ v)).neg.iff fun _ ↦ by simp
  exact ok.congr fun _ ↦ equalTests

theorem prepare (ha : Seed.SP E (fun u ↦ (J u).src)) (h : ∀ u, (J u).present) :
    Seed.SP E (fun u ↦ .pair (Seed.seed true) (J u).src) := by
  have mat := ha.snd.fst
  let R := fun u i ↦ ∃ j, (J u).A i j ≠ 0
  have rows : ∀ u, ∃ i, R u i := h
  have index := mat.len.selectIndex (R := R) rows fun F l hi ↦ by
    have row := (mat.pull l).get (i := fun i ↦ i.2) hi
    refine (row.len.any (R := fun i j ↦ (J i.1).A i.2 j ≠ 0) ?_).congr fun _ ↦ equalTests
    intro G r hj
    have v := (row.pull r).get (i := fun i ↦ i.2) hj
    exact (v.eqQ (v.subQ v)).neg.iff fun _ ↦ by simp
  let i := fun u ↦ Machine.pick (rows u)
  have row := mat.get (i := i) index
  have hs (u) : ∃ j, (J u).A (i u) j ≠ 0 := Machine.pick_spec (rows u)
  have col := row.len.selectIndex (R := fun u j ↦ (J u).A (i u) j ≠ 0) hs fun F l hj ↦ by
    have v := (row.pull l).get (i := fun i ↦ i.2) hj
    exact (v.eqQ (v.subQ v)).neg.iff fun _ ↦ by simp
  have v := row.get (i := fun u ↦ Machine.pick (hs u)) col
  have hn (u) : ((J u).A (i u) (Machine.pick (hs u)) : ℚ) ≠ 0 :=
    Int.cast_ne_zero.mpr (Machine.pick_spec (hs u))
  have one : Seed.SP E (fun _ ↦ .rat 1) := (v.divQ v hn).congr fun u ↦ by rw [div_self (hn u)]
  exact ((Seed.Run.one E).both one).both ha

end Task
end GroupOptimization.GroupConstrainedIP.Resign
