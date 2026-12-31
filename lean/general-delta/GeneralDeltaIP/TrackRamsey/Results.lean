import GeneralDeltaChallenges.TrackRamsey
import GeneralDeltaIP.CliqueExtract.Results
import GeneralDeltaIP.BorderTranspose.Results

/-! # Uniform blocks in a subsequence of ordered samples -/

namespace GroupOptimization.GeneralDeltaIP.Track

open Function Relations Border
open scoped Classical

private def first (t : ℕ) : Fin t ↪o Fin (t+1) :=
  OrderEmbedding.ofStrictMono Fin.castSucc (fun _ _ h ↦ Fin.castSucc_lt_castSucc_iff.mpr h)

theorem thin : Thin := by
  intro t k
  refine ⟨Elementary.pairs (Fintype.card (Fin (k+1))) (t+1),?_⟩
  intro m large I _ bound col
  let code (i : I) : Fin (k+1) :=
    ⟨(Fintype.equivFin I i).val,by have := (Fintype.equivFin I i).isLt; omega⟩
  have inj : Injective code := fun _ _ eq ↦
    (Fintype.equivFin I).injective (Fin.ext (congrArg (@Fin.val (k+1)) eq))
  obtain ⟨e,c,mono⟩ := Clique.Extraction.select (n := t) (fun i j ↦ code (col i j)) large
  refine ⟨(first t).trans e,fun i j u v ij uv ↦ inj ?_⟩
  exact (mono _ _ ((first t).strictMono ij)).trans (mono _ _ ((first t).strictMono uv)).symm

private theorem tableSize {I S : Type} [Fintype I] [Fintype S] {h : ℕ}
    (small : Fintype.card S ≤ h) : Fintype.card (I → Bits S) ≤ (2^h)^Fintype.card I := by
  simp only [Bits,Fintype.card_fun,ZMod.card]
  exact Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide) small) _

theorem uniform : Uniform := by
  intro I J _ _ h k t _
  let M := I → Bits J
  let bound := k * ((2^h)^Fintype.card I * ((2^h)^Fintype.card J * Fintype.card (M × M × M)))
  obtain ⟨n,select⟩ := thin (t+1) bound
  refine ⟨n,?_⟩
  intro R C S T L _ _ _ m hs ht few large A p q col
  let Palette := L × (I → Bits S) × (J → Bits T) × M × M × M
  have count : Fintype.card Palette ≤ bound := by
    unfold Palette bound
    rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_prod]
    exact Nat.mul_le_mul few (Nat.mul_le_mul (tableSize hs)
      (Nat.mul_le_mul (tableSize ht) le_rfl))
  let block (i j : Fin m) : M := fun a b ↦ A.entry (p i a) (q j b)
  let color (i j : Fin m) : Palette :=
    (col i j,A.out ∘ p i,A.feed ∘ q i,block i i,block i j,block j i)
  obtain ⟨d,same⟩ := select large count color
  let e := (first t).trans d
  let ref := color (d 0) (d (Fin.last t))
  let B : Band I J S T :=
    ⟨⟨ref.2.2.2.1,ref.2.1,ref.2.2.1⟩,ref.2.2.2.2.1,ref.2.2.2.2.2⟩
  have pair (i j : Fin (t+1)) (lt : i < j) : color (d i) (d j) = ref :=
    same i j 0 (Fin.last t) lt (show 0 < t by omega)
  have diag (i : Fin t) : color (e i) (d (Fin.last t)) = ref :=
    pair _ _ (Fin.castSucc_lt_last i)
  have cross (i j : Fin t) (lt : i < j) : color (e i) (e j) = ref :=
    pair _ _ ((first t).strictMono lt)
  refine ⟨e,B,?_,fun i j u v ij uv ↦
    congrArg Prod.fst ((cross i j ij).trans (cross u v uv).symm)⟩
  unfold recurring pick tile
  congr 1
  · funext ⟨i,a⟩ ⟨j,b⟩
    change block (e i) (e j) a b = if i < j then B.upper a b else
      if j < i then B.lower a b else B.middle.entry a b
    rcases lt_trichotomy i j with lt | rfl | gt
    · rw [ite_eq_left lt]
      exact congrArg (fun c ↦ c.2.2.2.2.1 a b) (cross i j lt)
    · rw [ite_eq_right (lt_irrefl i),ite_eq_right (lt_irrefl i)]
      exact congrArg (fun c ↦ c.2.2.2.1 a b) (diag i)
    rw [ite_eq_right gt.not_gt,ite_eq_left gt]
    exact congrArg (fun c ↦ c.2.2.2.2.2 a b) (cross j i gt)
  · funext ⟨i,a⟩
    exact congrArg (fun c ↦ c.2.1 a) (diag i)
  funext ⟨i,b⟩
  exact congrArg (fun c ↦ c.2.2.1 b) (diag i)

theorem uniformValid : UniformValid := by
  intro R C S T I J n A B p q good ip iq eq
  rw [← eq]
  intro K L _ _ u v iu iv
  exact pickValid A _ _ good ip iq u v iu iv

end GroupOptimization.GeneralDeltaIP.Track
