import GroupOptimization.GroupConstrainedIP.Lemmas.Lattice.ClassTable
import Challenges.GroupConstrainedIP.Minimizer

noncomputable section
namespace GroupOptimization.GroupConstrainedIP

open Polyhedra Matrix IP IP.Lattice GroupSFM GroupSFM.Machine

structure Classes where
  D : ℕ
  n : ℕ
  L : Labelling.{0} n
  B : Mat ℤ n n
  nonsingular : B.det ≠ 0
  small : B.det.natAbs ≤ D

namespace Classes

variable (I : Classes)

def size := I.n + I.L.m + I.D

def src : Value := .pair (.pair I.L.input (.integerMatrix I.B)) (.idx I.D)

def inv := Inverse.ofDet I.nonsingular

def target := I.inv.target I.L.γ I.L.r

def quotient := I.inv.labelling I.L.γ (I.target.getD 0)

def output : Value :=
  if I.target.isSome then withResult I.quotient.input else noResult

theorem order :
    I.quotient.m = I.B.det.natAbs * Set.ncard (Set.range (evaluate I.L.γ)) := by
  rw [Set.ncard]
  exact I.inv.number_count I.L.γ

theorem correct :
    (I.output = noResult ∧ ¬ ∃ x, evaluate I.L.γ x = I.L.r) ∨
    ∃ H : Labelling.{0} I.n, I.output = withResult H.input ∧
      H.m = I.B.det.natAbs * Set.ncard (Set.range (evaluate I.L.γ)) ∧
      Function.Surjective (evaluate H.γ) ∧
      (∀ z, evaluate H.γ z = 0 ↔ ∃ x, I.B *ᵥ x = z ∧ evaluate I.L.γ x = 0) ∧
      ∀ z, evaluate H.γ z = H.r ↔ ∃ x, I.B *ᵥ x = z ∧ evaluate I.L.γ x = I.L.r := by
  have hc := I.inv.target_correct I.L.γ I.L.r
  cases he : I.target with
  | none =>
    rw [show I.inv.target I.L.γ I.L.r = none from he] at hc
    exact .inl ⟨by simp [output,he],fun ⟨x,hx⟩ ↦ hc x hx⟩
  | some ρ =>
    rw [show I.inv.target I.L.γ I.L.r = some ρ from he] at hc
    refine .inr ⟨I.quotient,by simp [output,he],I.order,?_,?_,?_⟩
    · intro v
      obtain ⟨z,hz⟩ := read_surjective I.B I.L.γ (I.inv.meaning I.L.γ v)
      refine ⟨z,?_⟩
      change labelHom (I.inv.labels I.L.γ) z = _
      rw [Inverse.evaluate_labels]
      apply I.inv.injective I.L.γ
      rw [Inverse.meaning_encode]
      exact hz
    · intro z
      exact (I.inv.labels_zero I.L.γ z).trans (exists_congr fun _ ↦ and_comm)
    · intro z
      change labelHom (I.inv.labels I.L.γ) z = I.target.getD 0 ↔ _
      rw [he,Option.getD_some]
      exact (hc z).trans (exists_congr fun _ ↦ and_comm)

theorem words : Time size (fun I ↦ I.src.words) := by
  have hn : Time size (fun I ↦ I.n) := Small.base.mono fun I ↦ by unfold size; omega
  have hm : Time size (fun I ↦ I.L.m) := Small.base.mono fun I ↦ by unfold size; omega
  have mat := ((hn.mul ((hn.add hn).add (.const 1))).add hn).add (.const 1)
  have pair := fun {x y : Classes → ℕ} (a : Time size x) (b : Time size y) ↦
    (a.add b).add (.const 1)
  have cells := ((hm.mul hm).add hm).add (.const 1)
  have grid := ((hm.mul cells).add hm).add (.const 1)
  have labels := ((hn.mul hm).add hn).add (.const 1)
  have lab := pair grid (pair labels hm)
  have bound : Time size (fun I ↦ I.D) := Small.base.mono fun I ↦ by unfold size; omega
  refine (pair (pair lab mat) (bound.add (.const 1))).mono fun I ↦ ?_
  have cell (g : I.L.G) : (Value.groupIndex I.L.e g).words ≤ I.L.m := (I.L.e.symm g).isLt
  have labelling : I.L.input.words ≤ I.L.m * (I.L.m * I.L.m + I.L.m + 1) + I.L.m + 1 +
      (I.n * I.L.m + I.n + 1 + I.L.m + 1) + 1 := by
    have array {n : ℕ} (f : Fin n → I.L.G) :
        (Value.labels I.L.e f).words ≤ n * I.L.m + n + 1 := by
      rw [Value.labels,Value.words]
      gcongr
      simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ cell (f i))
    rw [Labelling.input,Value.words,Value.words]
    refine Nat.add_le_add_right (Nat.add_le_add ?_
      (Nat.add_le_add_right (Nat.add_le_add (array _) (cell _)) _)) _
    rw [Value.fixedTable,Value.words]
    gcongr
    simpa only [Value.labels, Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] using
      Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ array (fun j ↦ I.L.e i + I.L.e j))
  have ma : (Value.integerMatrix I.B).words = I.n * (I.n + I.n + 1) + I.n + 1 :=
    Value.mat_words (overQ I.B)
  rw [src,Value.words,Value.words,Value.words,ma]
  omega

def env : Env Classes :=
  ⟨fun _ ↦ silent,size,src,fun I B ↦ I.src.width ≤ B,words,Small.budget fun _ _ h ↦ h⟩

theorem program : ISP env output := by
  let E := env
  have h : SP E src := Run.arg E
  have hb : SP E (fun u ↦ .mat (overQ u.B)) := h.fst.snd
  have hd := hb.integerInverse fun u ↦ u.inv
  have hn := hd.fst.boundedIndex h.snd fun u ↦ u.small
  have ht := h.fst.fst.latticeData h.fst.snd hd (fun _ ↦ rfl) hn
  refine ht.share (fun _ ↦ rfl) fun F l hv ↦ ?_
  refine ((hv.fst.holds.ite hv ((Run.no F).both (Run.no F))).integer (fun i ↦ l.silent (fun _ ↦ rfl) i)).congr ?_
  intro u
  change (if u.target.isSome then Value.pair (.bit u.target.isSome) u.quotient.input
    else .pair (.bit false) (.bit false)) = _
  unfold output
  cases u.target.isSome <;> rfl

end Classes
end GroupOptimization.GroupConstrainedIP
