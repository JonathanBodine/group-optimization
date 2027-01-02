import GroupOptimization.DeltaModularIP.StableSetsAndBoxOptimization.StableSets.PackingCertificateHelpers

noncomputable section

namespace GroupOptimization.DeltaModularIP.StableBox

open Matrix Module GroupSFM.Machine ResiduePatterns
open Polyhedra (intVec ratVec)
open Circuits (realMat)
open scoped Classical Pointwise

variable {n m t k g ν : ℕ} {E G : Type}

variable {H : SimpleGraph (Fin n)} {K : Type} [Ring K]

open oddCyclePackingLP_aux_Proof

namespace stableSetsWithPackingCertificate_aux_data

open Finset
open Shared GroupConstrainedIP Certificates TrimodularIP.Program TrimodularIP.Margin
open GroupSFM RationalTape

theorem stableSetsWithPackingCertificate_aux_ind {S : Finset (Fin n)} :
    Stable.Independent (graph H) S ↔ H.IsIndepSet ↑S :=
  ⟨fun h _ hi _ hj _ ↦ h hi hj, fun h _ hi _ hj e ↦ h hi hj (H.ne_of_adj e) e⟩

/-- Compress only the objective of the stable set search. All subset comparisons,
including ties, survive since a difference of indicators has norm at most n. -/
theorem stableSetsWithPackingCertificate_aux_order (w : Fin n → ℤ)
    (X Y : Finset (Fin n)) :
    weight (Pricing.weights w) X ≤ weight (Pricing.weights w) Y ↔ weight w X ≤ weight w Y := by
  let b (S : Finset (Fin n)) (i : Fin n) : ℤ := if i ∈ S then 1 else 0
  have eq (v : Fin n → ℤ) (S) : v ⬝ᵥ b S = weight v S := by
    simp [dotProduct,b,weight]
  have small : ∑ i, |(b Y - b X) i| < ((n + 1 : ℕ) : ℤ) := by
    calc
      _ ≤ ∑ _ : Fin n, (1 : ℤ) := sum_le_sum fun i _ ↦ by
        simp only [Pi.sub_apply,b]
        split_ifs <;> decide
      _ < _ := by simp
  have h := (Pricing.weights_spec w).2 _ small
  rwa [dotProduct_sub,dotProduct_sub,eq,eq,eq,eq,sub_nonneg,sub_nonneg] at h

section

variable {Ω : Type} {D : Env Ω} {N : Ω → ℕ}
  {B : ∀ i, SimpleGraph (Fin (N i))} {p : ∀ i, Fin (N i) → ℤ}
  {src out : Ω → Value}

theorem stableSetsWithPackingCertificate_aux_rescale
    (arg : Act D src) (size : Time D.N fun i ↦ TrimodularIP.Margin.size (src i))
    (code : TrimodularIP.Margin.Binary src out) : Act D out := by
  obtain ⟨_,h⟩ := arg
  obtain ⟨_,k⟩ := code.rescale (P := D.pre) size
  exact ⟨_,h.comp k⟩

theorem stableSetsWithPackingCertificate_aux_words {s : Ω → ℕ}
    (hn : Time s N) : Time s fun i ↦ (graphInput (B i) (p i)).words := by
  simp only [graphInput,Value.words,Value.integerVector,Value.rats_words,
    sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one]
  have v := (hn.add hn).add (.const 1)
  exact ((((hn.mul v).add hn).add (.const 1)).add v).add (.const 1)

theorem stableSetsWithPackingCertificate_aux_compress
    (seed : Act D (fun _ ↦ Seed.seed true)) (arg : Act D (fun i ↦ graphInput (B i) (p i))) :
    let x := fun i ↦ Stable.input (graph (B i)) univ (Pricing.weights (p i))
    Act D x ∧ Time D.N (fun i ↦ TrimodularIP.Margin.size (x i)) := by
  intro x
  let u : ∀ i, IP.Fractions (N i) := fun i ↦ ⟨p i,fun _ ↦ 1,fun _ ↦ Nat.one_pos⟩
  have hn := indexBound arg.snd.len
  have frac : Act D (fun i ↦ .fractions (u i)) := by
    refine arg.snd.pair (mapAct seed arg.snd fun _ h ↦ ?_)
    exact h.len.vec fun F _ _ ↦ (Run.oneQ F).congr fun _ ↦ by simp [u]
  obtain ⟨q,d,e,run⟩ := Pricing.weightsRuns
  obtain ⟨_,data,eq⟩ := subroutine frac hn fun i ↦ run (u i)
  have weights : Act D (fun i ↦ .integerVector (Pricing.weights (p i))) :=
    (actCongr data eq).fst
  have all : Act D (fun i ↦ (Stable.Numbering.fin (N i)).bits univ) := by
    simp_rw [Stable.bits_mask]
    exact mapAct seed arg.snd fun _ h ↦ h.len.univ
  have adj : Act D (fun i ↦ (Stable.Numbering.fin (N i)).graph (graph (B i))) := by
    refine actCongr arg.fst fun i ↦ ?_
    congr 1
  have ready : Act D x := seed.pair (adj.pair (all.pair weights))
  refine ⟨ready,(wordBound ready).add ?_⟩
  have bound := TrimodularIP.PriceReduction.radixTime hn (hn.add (.const 1))
  refine (bound.add (.const 3)).mono fun i ↦ ?_
  have hw : (Value.integerVector (Pricing.weights (p i))).width ≤
      OAI.Optimization.LinearProgramming.Lattice.radixWidth (N i) (N i + 1) * N i + 3 := by
    refine Value.rats_width fun j ↦ ?_
    have := (Pricing.weights_spec (p i)).1 j
    simp only [ratSize,Rat.num_intCast,Rat.den_intCast,show Nat.size 1 = 1 by decide]
    omega
  simp only [x,Stable.input,Stable.Numbering.graph,Stable.Numbering.bits,
    Stable.Numbering.table,Value.width,zero_max]
  exact max_le (by change ratSize 1 ≤ _; rw [show ratSize 1 = 3 by decide]; omega)
    (max_le (Finset.sup_le fun _ _ ↦ Finset.sup_le fun _ _ ↦ Nat.zero_le _)
      (max_le (Finset.sup_le fun _ _ ↦ Nat.zero_le _) hw))

end

private theorem stableSetsWithPackingCertificate_aux_suffix {A : Type} (enc : A → Value)
    {X Y : List (List A)} (h : Y.Sublist X) :
    let v := Value.list (Value.list enc) X
    (Value.list enc Y.flatten).words ≤ v.words * v.words * v.words + v.words * v.words + 1 ∧
    (Value.list enc Y.flatten).width ≤ v.width := by
  intro v
  have len {B : Type} (f : B → Value) (L : List B) : L.length ≤ (Value.list f L).words := by
    simp only [Value.list,Value.words]
    omega
  have short (L : List A) (m : L ∈ Y) : L.length ≤ v.words :=
    (len enc L).trans (Value.list_mem (enc := Value.list enc) (h.subset m)).1
  have each (a : A) (ha : a ∈ Y.flatten) :
      (enc a).words ≤ v.words ∧ (enc a).width ≤ v.width := by
    obtain ⟨L,hL,inL⟩ := List.mem_flatten.mp ha
    have inner := Value.list_mem (enc := enc) inL
    have outer := Value.list_mem (enc := Value.list enc) (h.subset hL)
    exact ⟨inner.1.trans outer.1,inner.2.trans outer.2⟩
  have total : Y.flatten.length ≤ Y.length * v.words := by
    clear h each
    induction Y with
    | nil => simp
    | cons L Y ih =>
      rw [List.flatten_cons,List.length_append,List.length_cons,add_mul,one_mul,add_comm]
      exact Nat.add_le_add (ih (fun M hm ↦ short M (List.mem_cons_of_mem _ hm))) (short L List.mem_cons_self)
  have card := total.trans (Nat.mul_le_mul_right _ (h.length_le.trans (len (Value.list enc) X)))
  exact ⟨(Value.list_words (fun a ha ↦ (each a ha).1)).trans
    (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right _ card) card) le_rfl),
    Value.list_width (fun a ha ↦ (each a ha).2)⟩

theorem stableSetsWithPackingCertificate_aux_flatten {Ω : Type} {E : Env Ω}
    {A : Ω → Type} {enc : ∀ i, A i → Value} {X : ∀ i, List (List (A i))}
    (arr : SP E (fun i ↦ .list (.list (enc i)) (X i))) :
    SP E (fun i ↦ .list (enc i) (X i).flatten) := by
  refine arr.share fun D _ rows reg ↦ ?_
  have bound := fun i : Scan X ↦ stableSetsWithPackingCertificate_aux_suffix (enc i.1)
    (List.drop_sublist ((X i.1).length - i.2.val) (X i.1))
  let g := fun i (Y : List (List (A i))) ↦ Value.list (enc i) Y.flatten
  refine rows.scan (g := g) (Run.nil D enc) ⟨?_,?_⟩ ?_
  · have sq := rows.words.mul rows.words
    exact ((((sq.mul rows.words).add sq).add (.const 1)).pull Sigma.fst).mono fun i ↦ (bound i).1
  · exact ((reg.pull Sigma.fst).restrict fun _ _ t ↦ t.1).mono fun i ↦ (bound i).2
  intro F l a xs first tail
  exact first.append tail

theorem stableSetsWithPackingCertificate_aux_rows {A : Type} (enc : A → Value)
    (v : Fin m → A) : Value.vec m (fun j ↦ enc (v j)) = .list enc (List.ofFn v) := by
  apply Value.vec_eq List.length_ofFn.symm
  intro i j eq
  simp only [List.get_eq_getElem,List.getElem_ofFn]
  exact congrArg (fun k ↦ enc (v k)) (Fin.ext eq)

def stableSetsWithPackingCertificate_aux_join {A : Type} (v : Fin m → List A) := (List.ofFn v).flatten

theorem stableSetsWithPackingCertificate_aux_mem {A : Type} (v : Fin m → List A) (a : A) :
    a ∈ stableSetsWithPackingCertificate_aux_join v ↔ ∃ i, a ∈ v i := by
  simp [stableSetsWithPackingCertificate_aux_join,List.mem_flatten]

theorem stableSetsWithPackingCertificate_aux_joinCode {Ω : Type} {E : Env Ω}
    {A : Ω → Type} {enc : ∀ i, A i → Value} {N : Ω → ℕ} {v : ∀ i, Fin (N i) → List (A i)}
    (count : SP E (fun i ↦ .idx (N i)))
    (body : ∀ D : Env (Steps N), Lift D E Sigma.fst →
      SP D (fun i ↦ .idx i.2.val) → SP D (fun i ↦ .list (enc i.1) (v i.1 i.2))) :
    SP E (fun i ↦ .list (enc i) (stableSetsWithPackingCertificate_aux_join (v i))) := by
  apply stableSetsWithPackingCertificate_aux_flatten (X := fun i ↦ List.ofFn (v i))
  exact (count.vec (x := fun i j ↦ .list (enc i) (v i j)) body).congr
    fun i ↦ stableSetsWithPackingCertificate_aux_rows _ _

end stableSetsWithPackingCertificate_aux_data
end GroupOptimization.DeltaModularIP.StableBox
end
