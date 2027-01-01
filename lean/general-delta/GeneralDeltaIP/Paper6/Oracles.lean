import GeneralDeltaIP.Paper6.SliceCode
import GeneralDeltaIP.Paper6.SignedSum

/-! # Theorem 6.1

We use the already formalized global algorithm separately on each
coordinate class after proving its required cap bound. This alternative
proof of part (2) avoids a dependency on the arity reduction and on
the flow and potential implementations later in the paper. -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6

open Matrix Polyhedra IP GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates
open TrimodularIP.Program
open scoped Classical

private theorem localWords {Ω : Type*} {I : Ω → S1.Box} {N : Ω → ℕ} {D g : ℕ}
    (n : Time N (fun i ↦ (I i).N)) (h : ∀ i, LocalCap (I i) D g) :
    Time N (fun i ↦ (I i).input.words) := by
  let aux : Ω → Center.Data := fun i ↦ ⟨(I i).N, (I i).N, (I i).L,
    ⟨0, (I i).c, (I i).lower, (I i).upper⟩, (I i).a⟩
  have m : Time N (fun i ↦ (aux i).size) :=
    ((n.add n).add (.const g)).mono fun i ↦ Nat.add_le_add le_rfl (h i).2.1
  obtain ⟨k,t⟩ := centerInputWords
  have time : Time N (fun i ↦ (aux i).input.words) :=
    ((m.add (.const 2)).pow k).mono fun i ↦ by simpa using t (aux i) 0 trivial
  refine (time.add (.const 12)).mono fun i ↦ ?_
  have r : (I i).r ≤ (I i).N := by
    have e := (Slice.raw (h i)).1
    change (overQ (I i).A).rank = (I i).r at e
    exact e.symm.trans_le ((rank_le_card_height _).trans_eq (Fintype.card_fin _))
  simp only [aux, S1.Box.input, Center.Data.input, Value.integerMatrix, Value.integerVector,
    Value.words, Value.rats_words, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, Nat.mul_add, Nat.mul_one]
  have := Nat.mul_le_mul_left (I i).N r
  omega

theorem localCapSolver : LocalCapSolver := by
  intro D g hd hg
  let X := {J : S1.Box // LocalCap J D g}
  let I : X → S1.Box := Subtype.val
  let N := fun i ↦ (I i).N
  let src := fun i ↦ (I i).input
  have v : ∀ i, LocalCap (I i) D g := fun i ↦ i.property
  have w : Time N (fun i ↦ (src i).words) := localWords (I := I) Small.base v
  let F := make N src w
  have arg : Act F src := Act.arg _ rfl
  let J := fun i ↦ Slice.parts (v i)
  have data : Act F (fun i ↦ (J i).input) :=
    mapAct arg.fst arg fun _ u ↦ Slice.partsCode v u
  obtain ⟨_,code,ok⟩ := SumBox.execute (I := J) (S1.boxSolver D g hd hg) data
    fun i ↦ Slice.ready (v i)
  obtain ⟨q,d,e,r⟩ := Act.finish (N := N) (src := src) (h := w)
    (accept := fun i out ↦ ∃ z, out = .ipAnswer z ∧ (J i).Correct z) code ok
  refine ⟨q,d,e,fun K h ↦ ?_⟩
  let i : X := ⟨K,h⟩
  obtain ⟨t,y,a,calls,time,bits,z,eq,hz⟩ := r i
  exact ⟨t,y,a,calls,time,bits,z,eq,(Slice.correct h z).mp hz⟩

theorem signedLocal {I : S1.Box} {s g : ℕ} (h : SignedComponents I s g) :
    LocalCap I (2^s) g := by
  refine ⟨h.1,h.2.1,fun i ↦ ?_⟩
  obtain ⟨S,hi,hs,n,p,e,B,⟨W⟩,eq⟩ := h.2.2 i
  refine ⟨S,hi,hs,?_⟩
  rw [← Cap.rho_le_iff, ← Replication.rho_copies e.surjective,Cap.rho_le_iff]
  rcases eq with row | ker
  · rw [row]; exact (signedCap B W).1
  rw [ker]; exact (signedCap B W).2

theorem signedOracle : SignedOracle := by
  intro s g hg
  obtain ⟨q,d,e,run⟩ := localCapSolver (2^s) g (Nat.one_le_pow _ _ (by decide)) hg
  exact ⟨q,d,e,fun I h ↦ run I (signedLocal h)⟩

theorem localizationAndOracles : LocalizationAndOracles := ⟨localization,signedOracle⟩

end GroupOptimization.GeneralDeltaIP.Paper.S6
