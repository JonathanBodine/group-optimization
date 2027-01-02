import GroupOptimization.DeltaModularIP.PreliminariesAndMainProofs.InterfaceHelpers
import GroupOptimization.DeltaModularIP.SignedSumTrees.SignedFactorizationHelpers

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Matrix GroupSFM.Machine GroupConstrainedIP
open scoped Classical
open SignedSumTrees

section FactorProof

open Set
open SignedSums (factorLabels RepresentsAll FullRowRankTU LabelledSum BinaryGluing KernelGluing)
open scoped symmDiff
open private binaryMatrix embedded_cycles binary_eq_of_ne_zero_iff commonLabels shared_labels
  fresh_mem_support old_mem_support labelledSupport shoreVector support_symmDiff support_traces
  from GroupOptimization.TU.SignedFactorization

open private rank_le_card from GroupOptimization.TU.TriangleUnsplitting

variable {k n s : ℕ} {X : Finset (Fin n)} {M : Matroid (Fin n)}
  {A : Matrix (Fin k) (Fin n) ℤ}

private theorem signedFactorization_aux_full {J : Type} [Fintype J] (B : Matrix (Fin k) J ℤ) :
    FullTU B ↔ FullRowRankTU B := by
  change TU B ∧ LinearIndependent ℚ (overQ B).row ↔ TU B ∧ (overQ B).rank = k
  rw [linearIndependent_iff_card_eq_finrank_span,rank_eq_finrank_span_row,Fintype.card_fin,eq_comm (a := k)]
  rfl

private theorem signedFactorization_aux_kernel {J : Type} [Fintype J] (B : Matrix (Fin k) J ℤ)
    (v : J → ZMod 2) : v ∈ dual (row₂ B) ↔ binaryMatrix B *ᵥ v = 0 := by
  change (∀ y ∈ Submodule.span (ZMod 2) (range (binaryMatrix B).row), y ⬝ᵥ v = 0) ↔ _
  constructor
  · exact fun h ↦ funext fun i ↦ h _ (Submodule.subset_span ⟨i,rfl⟩)
  intro h y hy
  induction hy using Submodule.span_induction with
  | mem y hy => obtain ⟨i,rfl⟩ := hy; exact congrFun h i
  | zero => simp
  | add a b _ _ ha hb => rw [add_dotProduct,ha,hb,zero_add]
  | smul a y _ h => rw [smul_dotProduct,h,smul_zero]

private theorem signedFactorization_aux_end {I J : Type} (N : Matroid I) (f : I ↪ J) (S : Set I)
    (hs : S ⊆ N.E) (he : SeparatorEnd (N.mapEmbedding f) (f '' S)) :
    SeparatorEnd N S := by
  rcases he with h | ⟨e,h,_,h₁,h₂⟩ | ⟨h₁,h₂,h₃⟩
  · exact .inl (image_eq_empty.mp h)
  · obtain ⟨i,hi,rfl⟩ := (show e ∈ f '' S from h.symm ▸ mem_singleton _)
    refine .inr (.inl ⟨i,?_,hs hi,fun hl ↦ h₁ (Matroid.mapEmbedding_isLoop_iff.mpr hl),?_⟩)
    · exact f.injective.image_injective (by rw [image_singleton,h])
    intro hc
    apply h₂
    apply Matroid.isColoop_iff_forall_mem_isBase.mpr
    intro B hB
    exact hc.mem_of_isBase (Matroid.mapEmbedding_isBase_iff.mp hB).1
  · refine .inr (.inr ⟨(ncard_image_of_injective S f.injective).symm.trans h₁,?_,?_⟩)
    · rw [Matroid.isCircuit_iff_forall_ssubset, Matroid.dep_iff]
      refine ⟨⟨fun h ↦ h₂.not_indep (h.mapEmbedding f),hs⟩,?_⟩
      intro T ht
      have him : f '' T ⊂ f '' S := ⟨image_mono ht.1,fun h ↦ ht.2 fun x hx ↦
        f.injective.mem_set_image.mp (h (mem_image_of_mem _ hx))⟩
      have := (Matroid.mapEmbedding_indep_iff.mp
        ((Matroid.isCircuit_iff_forall_ssubset.mp h₂).2 him)).1
      rwa [preimage_image_eq T f.injective] at this
    · have co : (N.mapEmbedding f).Coindep (f '' S) :=
        Matroid.coindep_iff_forall_subset_not_isCocircuit.mpr ⟨h₃,h₂.subset_ground⟩
      obtain ⟨B,hB,hb⟩ := co.exists_isBase_subset_compl
      suffices N.Coindep S from (Matroid.coindep_iff_forall_subset_not_isCocircuit.mp this).1
      have b := (Matroid.mapEmbedding_isBase_iff.mp hB).1
      exact Matroid.coindep_iff_exists'.mpr ⟨⟨_,b,fun i hi ↦
        ⟨b.subset_ground hi, fun h ↦ (hb hi).2 (mem_image_of_mem _ h)⟩⟩,hs⟩

private theorem signedFactorization_aux_binary {l : ℕ} {L : SignedSums.Factor X s}
    {R : SignedSums.Factor Xᶜ s} (hA : FullTU A) (hM : ColumnMatroid A M)
    (hL : FullRowRankTU L.matrix) (hR : FullRowRankTU R.matrix)
    (h : LabelledSum l M L R) : BinaryGluing A L R := by
  obtain ⟨ML,MR,hl,hr,_,_,_,_,_,cy⟩ := h
  let fl := factorLabels (s := s) X
  let fr := factorLabels (s := s) Xᶜ
  let fm : Fin n ↪ Fin n ⊕ Fin s := Function.Embedding.inl
  have ha₂ := (BinaryMatroids.tuReduction _ A hA.1 M).mp hM.2
  have hl₂ := (BinaryMatroids.tuReduction _ L.matrix hL.1 ML).mp hl.2
  have hr₂ := (BinaryMatroids.tuReduction _ R.matrix hR.1 MR).mp hr.2
  have hshared : (ML.mapEmbedding fl).E ∩ (MR.mapEmbedding fr).E = commonLabels n s := by
    simpa [hl.1,hr.1,fl,fr] using shared_labels (s := s) X
  intro z
  specialize cy (fm '' Function.support z)
  rw [embedded_cycles _ hM.1 ha₂ fm,hshared] at cy
  have uniq {w : Fin n → ZMod 2} (he : fm '' Function.support z = fm '' Function.support w) :
      z = w := funext fun i ↦ binary_eq_of_ne_zero_iff
    (Set.ext_iff.mp (fm.injective.image_injective he) i)
  constructor
  · intro hz
    obtain ⟨CL,CR,hCL,hCR,ht,he⟩ := cy.mp ⟨z,hz,rfl⟩
    obtain ⟨a,ha,rfl⟩ := (embedded_cycles _ hl.1 hl₂ fl _).mp hCL
    obtain ⟨b,hb,rfl⟩ := (embedded_cycles _ hr.1 hr₂ fr _).mp hCR
    change labelledSupport X a ∩ commonLabels n s = labelledSupport Xᶜ b ∩ commonLabels n s at ht
    let t (j : Fin s) := a (.inr j)
    have htr (j : Fin s) : a (.inr j) = b (.inr j) := by
      apply binary_eq_of_ne_zero_iff
      simpa [fresh_mem_support,commonLabels] using Set.ext_iff.mp ht (.inr j)
    let w (i : Fin n) := if h : i ∈ X then a (.inl ⟨i,h⟩) else b (.inl ⟨i,Finset.mem_compl.mpr h⟩)
    have hwa : shoreVector X w t = a := by
      ext (i | j)
      · simp [shoreVector,w]
      · rfl
    have hwb : shoreVector Xᶜ w t = b := by
      ext (i | j)
      · simp [shoreVector,w,Finset.mem_compl.mp i.property]
      · exact htr j
    have eq : z = w := uniq (he.trans (hwa ▸ hwb ▸ support_symmDiff X w t))
    rw [eq]
    exact ⟨t,by rw [hwa]; exact ha,by rw [hwb]; exact hb⟩
  · rintro ⟨t,ha,hb⟩
    obtain ⟨w,hw,he⟩ := cy.mpr
      ⟨labelledSupport X (shoreVector X z t),labelledSupport Xᶜ (shoreVector Xᶜ z t),
        (embedded_cycles _ hl.1 hl₂ fl _).mpr ⟨_,ha,rfl⟩,
        (embedded_cycles _ hr.1 hr₂ fr _).mpr ⟨_,hb,rfl⟩,
        support_traces X z t,(support_symmDiff X z t).symm⟩
    exact uniq he ▸ hw

private def signedFactorization_aux_row (s : ℕ) (v : List ℚ) :=
  Value.pair (.list .rat (v.take (v.length-s))) (.list .rat (v.drop (v.length-s)))

open private asRows factorRows grids_two grids_three blocks twoGrids threeGrids
  fast_twoGrids fast_threeGrids fast_blocks qval from GroupOptimization.TU.SignedFactorization

private def signedFactorization_aux_factor (L : SignedSums.Factor X s) : Factor X s :=
  ⟨L.rows,L.matrix⟩

private theorem signedFactorization_aux_encode (L : SignedSums.Factor X s) :
    Value.list (signedFactorization_aux_row s) (factorRows L) =
      (signedFactorization_aux_factor L).encode := by
  unfold factorRows
  apply Value.vec_eq List.length_ofFn
  intro i j h
  simp only [List.get_eq_getElem, List.getElem_ofFn,h,signedFactorization_aux_row,
    List.length_append,List.length_ofFn,Nat.add_sub_cancel]
  rw [List.take_left' (by simp),List.drop_left' (by simp)]
  congr 1 <;> apply Value.vec_eq List.length_ofFn <;> intro u v e <;>
    simp only [List.get_eq_getElem,List.getElem_ofFn,e] <;> rfl

private theorem signedFactorization_aux_valid {L : SignedSums.Factor X s}
    {N : Matroid (↥X ⊕ Fin s)} (h : FullRowRankTU L.matrix) (hm : RepresentsAll L.matrix N)
    (he : SeparatorEnd (N.mapEmbedding (factorLabels X)) (commonLabels n s))
    (hp : s = 3 → L.matrix *ᵥ Sum.elim (fun _ ↦ 0) (fun _ ↦ 1) = 0) :
    (signedFactorization_aux_factor L).Valid := by
  refine ⟨(signedFactorization_aux_full _).mpr h,⟨N,hm,
    signedFactorization_aux_end N (factorLabels X) _ (hm.1 ▸ subset_univ _) ?_⟩,hp⟩
  rw [← range_comp]
  exact he

private abbrev signedFactorization_aux_grid := List (List (Bool × Bool))

private def signedFactorization_aux_result (s : ℕ)
    (p : signedFactorization_aux_grid × signedFactorization_aux_grid) : Value :=
  .pair (.list (signedFactorization_aux_row s) (asRows p.1))
    (.list (signedFactorization_aux_row s) (asRows p.2))

set_option maxHeartbeats 800000 in
private theorem signedFactorization_aux_accept {l : ℕ}
    {p : signedFactorization_aux_grid × signedFactorization_aux_grid}
    {L : SignedSums.Factor X s} {R : SignedSums.Factor Xᶜ s} {matchZ}
    (hA : FullTU A) (hM : ColumnMatroid A M) (hsize : l = 2 ∨ l = 3)
    (hl : asRows p.1 = factorRows L) (hr : asRows p.2 = factorRows R)
    (hL : FullRowRankTU L.matrix) (hR : FullRowRankTU R.matrix)
    (h : LabelledSum l M L R) (hg : KernelGluing A L R matchZ)
    (h₁ : s = 3 → L.matrix *ᵥ Sum.elim (fun _ ↦ 0) (fun _ ↦ 1) = 0)
    (h₂ : s = 3 → R.matrix *ᵥ Sum.elim (fun _ ↦ 0) (fun _ ↦ 1) = 0) :
    Factorization A X s matchZ (signedFactorization_aux_result s p) := by
  have hb := signedFactorization_aux_binary hA hM hL hR h
  obtain ⟨ML,MR,hm,hn,_,_,proper,_⟩ := h
  let F := ML.mapEmbedding (factorLabels X)
  let G := MR.mapEmbedding (factorLabels Xᶜ)
  have he : F.E ∩ G.E = commonLabels n s := by
    simpa [F,G,hm.1,hn.1] using shared_labels (s := s) X
  have ends : SeparatorEnd F (F.E ∩ G.E) ∧ SeparatorEnd G (F.E ∩ G.E) := by
    rcases hsize with rfl | rfl
    · obtain ⟨_,_,e,h,hf,hf',hg,hg'⟩ := proper
      have mem : e ∈ F.E ∩ G.E := h.symm ▸ mem_singleton _
      exact ⟨.inr (.inl ⟨e,h,mem.1,hf,hf'⟩),.inr (.inl ⟨e,h,mem.2,hg,hg'⟩)⟩
    · obtain ⟨_,_,hc,hf,hg,h⟩ := proper
      exact ⟨.inr (.inr ⟨hc,hf,fun C hc ↦ (h C hc).1⟩),
        .inr (.inr ⟨hc,hg,fun C hc ↦ (h C hc).2⟩)⟩
  rw [he] at ends
  refine ⟨signedFactorization_aux_factor L,signedFactorization_aux_factor R,?_,
    signedFactorization_aux_valid hL hm ends.1 h₁,signedFactorization_aux_valid hR hn ends.2 h₂,?_,hg⟩
  · rw [signedFactorization_aux_result,hl,hr,signedFactorization_aux_encode,signedFactorization_aux_encode]
  intro z
  simp only [signedFactorization_aux_kernel]
  exact hb z

private theorem signedFactorization_aux_two (hA : FullTU A) (hm : ColumnMatroid A M)
    (h : RankOneCut M X) :
    Factorization A X 1 (fun a b ↦ a 0 + b 0 = 0)
      (signedFactorization_aux_result 1 (twoGrids (blocks (SignedSums.IO.packet A X)))) := by
  obtain ⟨hx,he,hl,hr⟩ := h
  have hs : SignedSums.TwoSeparation M X :=
    ⟨⟨⟨hx,hl.trans (rank_le_card _ _),hr.trans (rank_le_card _ _),
      he.trans_lt (by decide)⟩,congrArg Nat.succ he⟩,hl,hr⟩
  obtain ⟨_,_,h₁,h₂,hL,hR,hs',hg⟩ := grids_two ((signedFactorization_aux_full A).mp hA) hm hs
  exact signedFactorization_aux_accept hA hm (.inl rfl) h₁ h₂ hL hR hs' hg
    (by intro e; contradiction) (by intro e; contradiction)

private theorem signedFactorization_aux_three {𝒟} (hA : FullTU A) (hm : ColumnMatroid A M)
    (hd : Separators M 𝒟) (h : RankTwoCut M 𝒟 X) :
    Factorization A X 3 (fun a b ↦ cycd a + cycd b = 0)
      (signedFactorization_aux_result 3 (threeGrids (blocks (SignedSums.IO.packet A X)))) := by
  obtain ⟨_,_,h₁,h₂,hL,hR,hs',l,r,hg⟩ := grids_three ((signedFactorization_aux_full A).mp hA)
    hm hd (referencePairSign_aux_cut hd h)
  exact signedFactorization_aux_accept hA hm (.inr rfl) h₁ h₂ hL hR hs' hg
    (fun _ ↦ l.2.1) (fun _ ↦ r.2.1)

/- Computation on the sign bits. On discrete inputs no successful primitive
can use a rational register. Expand every instruction before counting. -/

open Seed.Euclidean (rational_sized)

variable {Ω : Type} {N : Ω → ℕ} {x y z : Ω → Value} {a b : Ω → ℕ}

section BitProgram

open GroupSFM.Machine.Tape Turing.MultiTapeTM
open private graphRealization_aux_ofFn graphRealization_aux_flatten from
  GroupOptimization.GroupConstrainedIP.Lemmas.SignedDecomposition

open private packet_mask map_range source_entry dataBits rowWord tableWord maskBit prefixWord
  from GroupOptimization.TU.SignedFactorization

variable {E : Env Ω}

private def signedFactorization_aux_cell (z : Bool × Bool) : Value := .pair (.bit z.1) (.bit z.2)

private theorem signedFactorization_aux_mask (A : Matrix (Fin k) (Fin n) ℤ) (X : Finset (Fin n)) :
    Value.mask X = bits (SignedSums.IO.packet A X).2.2.1 := by
  change Value.mask X = bits ((List.range n).map (maskBit (SignedSums.input A X)))
  rw [map_range]
  refine Value.vec_eq (by simp) fun i j e ↦ ?_
  have h := packet_mask A X i
  change ((List.range n).map (maskBit (SignedSums.input A X))).getD i false = _ at h
  simp only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem
    (by simp : i.val < ((List.range n).map (maskBit (SignedSums.input A X))).length),
    Option.getD_some,List.getElem_map,List.getElem_range] at h
  simp [← e,h]

end BitProgram

/- The input conversion and the final lookup use only projections, tabulation
and fixed-register instructions. -/
private def signedFactorization_aux_small (N : Ω → ℕ) (x : Ω → Value) :=
  Time N (fun u ↦ (x u).words) ∧ ∀ u, (x u).width ≤ 3

variable {m : Ω → ℕ} {v : ∀ u, Fin (m u) → Value}

private structure signedFactorization_aux_instance where
  k : ℕ
  n : ℕ
  A : Matrix (Fin k) (Fin n) ℤ
  X : Finset (Fin n)
  full : FullTU A
  pos : 0 < k
  cols : 0 < n

private def signedFactorization_aux_dim (d : signedFactorization_aux_instance) := d.k + d.n

private def signedFactorization_aux_input (d : signedFactorization_aux_instance) :=
  start (.pair (.integerMatrix d.A) (.mask d.X))

open private ternary_of_tu from GroupOptimization.TU.SignedFactorization

private theorem signedFactorization_aux_inputSize :
    signedFactorization_aux_small signedFactorization_aux_dim signedFactorization_aux_input := by
  constructor
  · refine ((Small.const 12).mul ((Small.base.add (.const 1)).pow 2)).mono fun d ↦ ?_
    simp [signedFactorization_aux_dim,signedFactorization_aux_input,start,Value.integerMatrix,
      Value.integerVector,Value.rats,Value.mask,Value.words]
    nlinarith
  intro d
  have h : (Value.rat 1).width ≤ 3 := by decide
  refine max_le (max_le (Nat.zero_le _) h) (max_le ?_ ?_)
  · change (Finset.univ.sup fun i ↦ (Value.integerVector (d.A i)).width) ≤ _
    refine Finset.sup_le fun i _ ↦ ?_
    change (Finset.univ.sup fun j ↦ (Value.rat (d.A i j)).width) ≤ _
    refine Finset.sup_le fun j _ ↦ ?_
    rcases ternary_of_tu d.full.1 i j with e | e | e <;> rw [e] <;> decide
  · simp [Value.mask,Value.width]

open Turing.MultiTapeTM (ComputableTidilyInPolyTime)

private abbrev signedFactorization_aux_algorithm :=
  SignedSums.IO.Packet → signedFactorization_aux_grid × signedFactorization_aux_grid

private def signedFactorization_aux_output (f : signedFactorization_aux_algorithm)
    (d : signedFactorization_aux_instance) := f (SignedSums.IO.packet d.A d.X)

private theorem signedFactorization_aux_pos (hm : ColumnMatroid A M) (hx : 2 ≤ r M X) :
    0 < k ∧ 0 < n := by
  have hm' : BinaryMatroids.rank M M.E ≤ k := by
    rw [BinaryMatroids.rank_columns hm.2 Subset.rfl,hm.1,image_univ,← rank_eq_finrank_span_cols]
    simpa using (overQ A).rank_le_card_height
  have left := hx.trans ((BinaryMatroids.rank_mono M (show (X : Set (Fin n)) ⊆ M.E from
    hm.1 ▸ subset_univ _)).trans hm')
  have right := hx.trans ((rank_le_card M (X : Set (Fin n))).trans (ncard_le_ncard (subset_univ _)))
  simp at right
  omega

section FactorOperations

/- For the full operation bound of Lemma B.17, use the discrete tableau directly.
Each entry is a pair of sign bits. The finite pivot, minor and Cramer expressions
are evaluated by branching on these bits. The only rational conversions are at the
input and output. Sharing a computed array keeps all later lookups constant cost. -/

/-- A word-polynomial run with an additional bound on all primitive operations.
A zero work parameter means constant cost, including the projections of the environment. -/
private abbrev signedFactorization_aux_C (G : interface_aux_env Ω) (v : Ω → Value)
    (s : Ω → ℕ := fun _ ↦ 0) := interface_aux_C G v s

local notation "Ctx" => interface_aux_env
local notation "Move" => interface_aux_lift
local notation "Units" => interface_aux_units
local notation "dimOf" => interface_aux_env.N
local notation "widthOf" => interface_aux_env.B

variable {Δ : Type} {G : Ctx Ω} {W : Ctx Δ} {s t : Ω → ℕ}

namespace signedFactorization_aux_C

private theorem congr (h : signedFactorization_aux_C G x s) (he : ∀ i, x i = y i) : signedFactorization_aux_C G y s :=
  interface_aux_C.congr h he

private theorem cost (h : signedFactorization_aux_C G x s) (he : ∀ i, s i ≤ t i) : signedFactorization_aux_C G x t :=
  interface_aux_C.cost h he

private theorem major (h : signedFactorization_aux_C G x s) (c : ℕ)
    (he : ∀ i, s i + 1 ≤ c * (t i + 1)) : signedFactorization_aux_C G x t :=
  interface_aux_C.major h c he

private theorem free (h : signedFactorization_aux_C G x) (d : Ω → ℕ) : signedFactorization_aux_C G x d :=
  interface_aux_C.free h d

private theorem pair (h : signedFactorization_aux_C G x s) (k : signedFactorization_aux_C G y s) :
    signedFactorization_aux_C G (fun i ↦ .pair (x i) (y i)) s := interface_aux_C.pair h k

private theorem fst (h : signedFactorization_aux_C G (fun i ↦ .pair (x i) (y i)) s) : signedFactorization_aux_C G x s :=
  interface_aux_C.fst h

private theorem snd (h : signedFactorization_aux_C G (fun i ↦ .pair (x i) (y i)) s) : signedFactorization_aux_C G y s :=
  interface_aux_C.snd h

private theorem pull {π : Δ → Ω} (h : signedFactorization_aux_C G x s) (l : Move W G π) :
    signedFactorization_aux_C W (fun i ↦ x (π i)) (fun i ↦ s (π i)) := interface_aux_C.pull h l

private theorem share (h : signedFactorization_aux_C G x s)
    (body : ∀ D : Ctx Ω, Move D G id → signedFactorization_aux_C D x → signedFactorization_aux_C D y s) :
    signedFactorization_aux_C G y s := interface_aux_C.share h body

variable {n m : Ω → ℕ} {v : ∀ i, Fin (n i) → Value} {f g : Ω → Bool}

private theorem len (h : signedFactorization_aux_C G (fun i ↦ .vec (n i) (v i)) s) :
    signedFactorization_aux_C G (fun i ↦ .idx (n i)) s := interface_aux_C.len h

private theorem get {j : ∀ i, Fin (n i)} (h : signedFactorization_aux_C G (fun i ↦ .vec (n i) (v i)) s)
    (k : signedFactorization_aux_C G (fun i ↦ .idx (j i).val) s) : signedFactorization_aux_C G (fun i ↦ v i (j i)) s :=
  interface_aux_C.get (j := j) h k

private theorem add (h : signedFactorization_aux_C G (fun i ↦ .idx (n i)) s) (k : signedFactorization_aux_C G (fun i ↦ .idx (m i)) s) :
    signedFactorization_aux_C G (fun i ↦ .idx (n i + m i)) s := interface_aux_C.add h k

private theorem sub (h : signedFactorization_aux_C G (fun i ↦ .idx (n i)) s) (k : signedFactorization_aux_C G (fun i ↦ .idx (m i)) s) :
    signedFactorization_aux_C G (fun i ↦ .idx (n i - m i)) s := interface_aux_C.sub h k

private theorem lt (h : signedFactorization_aux_C G (fun i ↦ .idx (n i)) s) (k : signedFactorization_aux_C G (fun i ↦ .idx (m i)) s) :
    signedFactorization_aux_C G (fun i ↦ .bit (decide (n i < m i))) s := interface_aux_C.lt h k

private theorem leQ {u v : Ω → ℚ} (h : signedFactorization_aux_C G (fun i ↦ .rat (u i)) s)
    (k : signedFactorization_aux_C G (fun i ↦ .rat (v i)) s) :
    signedFactorization_aux_C G (fun i ↦ .bit (decide (u i ≤ v i))) s := interface_aux_C.leQ h k

private theorem and (h : signedFactorization_aux_C G (fun i ↦ .bit (f i)) s) (k : signedFactorization_aux_C G (fun i ↦ .bit (g i)) s) :
    signedFactorization_aux_C G (fun i ↦ .bit (f i && g i)) s := interface_aux_C.and h k

private theorem not (h : signedFactorization_aux_C G (fun i ↦ .bit (f i)) s) :
    signedFactorization_aux_C G (fun i ↦ .bit (!f i)) s := interface_aux_C.not h

private theorem choose (h : signedFactorization_aux_C G (fun i ↦ .bit (f i)) s) (k : signedFactorization_aux_C G x s) (l : signedFactorization_aux_C G y s) :
    signedFactorization_aux_C G (fun i ↦ if f i then x i else y i) s := interface_aux_C.choose h k l

private theorem count (h : signedFactorization_aux_C G (fun i ↦ .idx (n i)) s) : Time (dimOf G) n :=
  interface_aux_C.count h

private theorem nat (h : signedFactorization_aux_C G (fun _ ↦ Units)) (k : ℕ) :
    signedFactorization_aux_C G (fun _ ↦ .idx k) := interface_aux_C.nat h k

private theorem bit (h : signedFactorization_aux_C G (fun _ ↦ Units)) (b : Bool) :
    signedFactorization_aux_C G (fun _ ↦ .bit b) := interface_aux_C.bit h b

private theorem zero (h : signedFactorization_aux_C G (fun _ ↦ Units)) :
    signedFactorization_aux_C G (fun _ ↦ .rat 0) := interface_aux_C.zero h

private theorem minus (h : signedFactorization_aux_C G (fun _ ↦ Units)) :
    signedFactorization_aux_C G (fun _ ↦ .rat (-1)) := interface_aux_C.minus h

private theorem tab {d : Steps n → ℕ} (h : signedFactorization_aux_C G (fun i ↦ .idx (n i)))
    (bound : ∀ i, ∑ j : Fin (n i), (d ⟨i,j⟩ + 1) ≤ s i + 1)
    (body : ∀ D : Ctx (Steps n), Move D G Sigma.fst →
      signedFactorization_aux_C D (fun i ↦ .idx i.2.val) → signedFactorization_aux_C D (fun i ↦ v i.1 i.2) d) :
    signedFactorization_aux_C G (fun i ↦ .vec (n i) (v i)) s := interface_aux_C.tab h bound body

private theorem loop {d : Steps n → ℕ} {a : Ω → ℕ → Value}
    (h : signedFactorization_aux_C G (fun i ↦ .idx (n i))) (init : signedFactorization_aux_C G (fun i ↦ a i 0))
    (store : Time (fun i : Steps n ↦ dimOf G i.1) (fun i ↦ (a i.1 i.2.val).words))
    (width : ∀ i : Steps n, (a i.1 i.2.val).width ≤ widthOf G i.1)
    (bound : ∀ i, ∑ j : Fin (n i), (d ⟨i,j⟩ + 1) ≤ s i + 1)
    (body : ∀ D : Ctx (Steps n), Move D G Sigma.fst →
      signedFactorization_aux_C D (fun i ↦ .idx i.2.val) → signedFactorization_aux_C D (fun i ↦ a i.1 i.2.val) →
      signedFactorization_aux_C D (fun i ↦ a i.1 (i.2.val+1)) d) :
    signedFactorization_aux_C G (fun i ↦ a i (n i)) s := interface_aux_C.loop h init store width bound body

private theorem eq (h : signedFactorization_aux_C G (fun i ↦ .idx (n i)) s) (k : signedFactorization_aux_C G (fun i ↦ .idx (m i)) s) :
    signedFactorization_aux_C G (fun i ↦ .bit (decide (n i = m i))) s :=
  ((h.lt k).not.and (k.lt h).not).congr fun i ↦ by
    congr 1
    apply Bool.eq_iff_iff.mpr
    simp; omega

private theorem vec (h : signedFactorization_aux_C G (fun i ↦ .idx (n i)))
    (body : ∀ D : Ctx (Steps n), Move D G Sigma.fst →
      signedFactorization_aux_C D (fun i ↦ .idx i.2.val) → signedFactorization_aux_C D (fun i ↦ v i.1 i.2)) :
    signedFactorization_aux_C G (fun i ↦ .vec (n i) (v i)) n :=
  h.tab (d := fun _ ↦ 0) (by simp) body

private def domain (G : Ctx Ω) (P : Ω → Prop) : Ctx (Subtype P) :=
  interface_aux_env.mk (fun i ↦ dimOf G i.val) (fun i ↦ widthOf G i.val)
    (fun i ↦ interface_aux_env.src G i.val)
    (fun i ↦ interface_aux_env.enough G i.val)
    ((interface_aux_env.words G).pull Subtype.val)
    (fun i ↦ interface_aux_env.width G i.val)
    (fun i ↦ interface_aux_env.shape G i.val)

private theorem onDomain (G : Ctx Ω) (P : Ω → Prop) : Move (domain G P) G Subtype.val :=
  interface_aux_lift.mk rfl rfl (interface_aux_arg (domain G P))

private theorem branch {P : Ω → Prop} [DecidablePred P]
    (h : signedFactorization_aux_C G (fun i ↦ .bit (decide (P i))) s)
    (yes : ∀ D : Ctx (Subtype P), Move D G Subtype.val →
      signedFactorization_aux_C D (fun i ↦ x i.val) (fun i ↦ s i.val))
    (no : ∀ D : Ctx {i // ¬ P i}, Move D G Subtype.val →
      signedFactorization_aux_C D (fun i ↦ x i.val) (fun i ↦ s i.val)) :
    signedFactorization_aux_C G x s := by
  obtain ⟨p,a,c,t,hp⟩ := h
  obtain ⟨q,b,d,u,hq⟩ := yes _ (onDomain G P)
  obtain ⟨r,e,g,w,hr⟩ := no _ (onDomain G fun i ↦ ¬ P i)
  let y := fun i ↦ if h : P i then b ⟨i,h⟩ else e ⟨i,h⟩
  have ht : Time (dimOf G) (fun i ↦ (y i).time) := by
    obtain ⟨j,uj⟩ := u
    obtain ⟨k,wk⟩ := w
    refine ⟨max j k,fun i B _ ↦ ?_⟩
    dsimp only [y]
    split
    · rename_i hi
      exact (uj ⟨i,hi⟩ B trivial).trans (Nat.pow_le_pow_right (by dsimp [domain]; omega) (le_max_left ..))
    · rename_i hi
      exact (wk ⟨i,hi⟩ B trivial).trans (Nat.pow_le_pow_right (by dsimp [domain]; omega) (le_max_right ..))
  refine ⟨.branch p q r,fun i ↦ (a i).join (y i),c+(d+g),(t.add ht).add (.const 1),fun i ↦ ?_⟩
  obtain ⟨ex,z,bx,m,rp,lp⟩ := hp i
  by_cases hi : P i
  · simp only [decide_eq_true hi,y,dite_eq_left hi] at ex rp ⊢
    obtain ⟨ex',z',bx',k,rq,lq⟩ := hq ⟨i,hi⟩
    refine ⟨.branchT ex ex',by simp [Cost.join,z,z'],max_le bx bx',_,.branch rp rq,?_⟩
    rw [add_mul, add_mul]
    exact Nat.add_le_add lp (lq.trans (Nat.le_add_right _ _))
  · simp only [decide_eq_false hi,y,dite_eq_right hi] at ex rp ⊢
    obtain ⟨ex',z',bx',k,rr,lr⟩ := hr ⟨i,hi⟩
    refine ⟨.branchF ex ex',by simp [Cost.join,z,z'],max_le bx bx',_,.branch rp rr,?_⟩
    rw [add_mul, add_mul]
    exact Nat.add_le_add lp (lr.trans (Nat.le_add_left _ _))

variable {α β : Type} {xs ys : Ω → List α} {enc : α → Value} {out : β → Value}

private theorem atD {d : α} (h : signedFactorization_aux_C G (fun i ↦ .list enc (xs i)))
    (j : signedFactorization_aux_C G (fun i ↦ .idx (m i))) (hd : signedFactorization_aux_C G (fun _ ↦ enc d)) :
    signedFactorization_aux_C G (fun i ↦ enc ((xs i).getD (m i) d)) := by
  refine (j.lt h.len).branch ?_ ?_
  · intro D l
    exact ((h.pull l).get (j := fun i ↦ ⟨_,i.property⟩) (j.pull l)).congr fun i ↦ by
      simp [List.getD_eq_getElem?_getD,i.property]
  · intro D l
    exact (hd.pull l).congr fun i ↦ by
      simp [List.getD_eq_getElem?_getD, Nat.le_of_not_gt i.property]

private theorem nil (unit : signedFactorization_aux_C G (fun _ ↦ Units)) (e : α → Value) :
    signedFactorization_aux_C G (fun _ ↦ .list e []) :=
  (unit.nat 0).vec (v := fun _ j ↦ e (([] : List α).get j)) fun _ l _ ↦
    (unit.pull l).congr fun i ↦ Fin.elim0 i.2

private theorem singleton {a : Ω → α} (unit : signedFactorization_aux_C G (fun _ ↦ Units))
    (h : signedFactorization_aux_C G (fun i ↦ enc (a i))) : signedFactorization_aux_C G (fun i ↦ .list enc [a i]) := by
  refine ((unit.nat 1).vec (v := fun i j ↦ enc (([a i] : List α).get j)) ?_).major 2 (by simp)
  intro D l _
  exact (h.pull l).congr fun i ↦ by rw [Fin.eq_zero i.2]; rfl

private theorem append (h : signedFactorization_aux_C G (fun i ↦ .list enc (xs i)))
    (k : signedFactorization_aux_C G (fun i ↦ .list enc (ys i))) :
    signedFactorization_aux_C G (fun i ↦ .list enc (xs i ++ ys i)) (fun i ↦ (xs i).length + (ys i).length) := by
  let m := fun i ↦ (xs i ++ ys i).length
  have hm : signedFactorization_aux_C G (fun i ↦ .idx (m i)) := (h.len.add k.len).congr fun i ↦ by simp [m]
  refine (hm.vec (v := fun i j ↦ enc ((xs i ++ ys i).get j)) ?_).cost fun i ↦ by simp
  intro D l j
  refine (j.lt (h.len.pull l)).branch ?_ ?_
  · intro F r
    exact ((h.pull (interface_aux_lift.trans r l)).get (j := fun i ↦ ⟨i.val.2.val,i.property⟩)
      (j.pull r)).congr fun i ↦ by simp only [List.get_eq_getElem,List.getElem_append_left i.property]
  · intro F r
    let j' := fun i : {j : Steps m // ¬ j.2.val < (xs j.1).length} ↦
      (⟨i.val.2.val - (xs i.val.1).length,by
        have a := i.val.2.isLt
        have b := i.property
        simp only [m,List.length_append] at a
        omega⟩ : Fin (ys i.val.1).length)
    exact ((k.pull (interface_aux_lift.trans r l)).get (j := j')
      ((j.sub (h.len.pull l)).pull r)).congr fun i ↦ by
        simp only [j',List.get_eq_getElem,List.getElem_append_right (not_lt.mp i.property)]

private theorem map {f : Ω → α → β} {d : Steps (fun i ↦ (xs i).length) → ℕ}
    (h : signedFactorization_aux_C G (fun i ↦ .list enc (xs i)))
    (bound : ∀ i, ∑ j : Fin (xs i).length, (d ⟨i,j⟩ + 1) ≤ s i + 1)
    (body : ∀ D : Ctx (Steps fun i ↦ (xs i).length), Move D G Sigma.fst →
      signedFactorization_aux_C D (fun i ↦ enc ((xs i.1).get i.2)) →
      signedFactorization_aux_C D (fun i ↦ out (f i.1 ((xs i.1).get i.2))) d) :
    signedFactorization_aux_C G (fun i ↦ .list out ((xs i).map (f i))) s := by
  refine (h.len.tab (v := fun i j ↦ out (f i ((xs i).get j))) bound ?_).congr
    fun i ↦ (Value.list_map _ _ _).symm
  intro D l j
  exact body D l ((h.pull l).get (j := fun i ↦ i.2) j)

private theorem rangeTab {F : Ω → ℕ → α} (h : signedFactorization_aux_C G (fun i ↦ .idx (n i)))
    (d : Ω → ℕ)
    (body : ∀ D : Ctx (Steps n), Move D G Sigma.fst →
      signedFactorization_aux_C D (fun i ↦ .idx i.2.val) →
      signedFactorization_aux_C D (fun i ↦ enc (F i.1 i.2)) (fun i ↦ d i.1)) :
    signedFactorization_aux_C G (fun i ↦ .list enc ((List.range (n i)).map (F i)))
      (fun i ↦ n i * (d i + 1)) := by
  refine (h.tab (v := fun i j ↦ enc (F i j)) (d := fun i ↦ d i.1) (s := fun i ↦ n i * (d i + 1))
    (by simp) body).congr fun i ↦ ?_
  rw [Value.list_map]
  exact Value.vec_eq List.length_range.symm fun j k e ↦ by simp [e]

private theorem rangeMap {F : Ω → ℕ → α} (h : signedFactorization_aux_C G (fun i ↦ .idx (n i)))
    (body : ∀ D : Ctx (Steps n), Move D G Sigma.fst →
      signedFactorization_aux_C D (fun i ↦ .idx i.2.val) → signedFactorization_aux_C D (fun i ↦ enc (F i.1 i.2))) :
    signedFactorization_aux_C G (fun i ↦ .list enc ((List.range (n i)).map (F i))) n :=
  (h.rangeTab (F := F) (enc := enc) (fun _ ↦ 0) body).cost (by simp)

private theorem roll {a : Ω → ℕ → Value} {w : Ω → ℕ}
    (h : signedFactorization_aux_C G (fun i ↦ .idx (n i))) (d : Ω → ℕ)
    (base : signedFactorization_aux_C G (fun i ↦ a i 0)) (hw : Time (dimOf G) w)
    (storage : ∀ i j, j < n i → (a i j).words ≤ w i ∧ (a i j).width ≤ widthOf G i)
    (body : ∀ D : Ctx (Steps n), Move D G Sigma.fst →
      signedFactorization_aux_C D (fun i ↦ .idx i.2.val) → signedFactorization_aux_C D (fun i ↦ a i.1 i.2.val) →
      signedFactorization_aux_C D (fun i ↦ a i.1 (i.2.val+1)) (fun i ↦ d i.1)) :
    signedFactorization_aux_C G (fun i ↦ a i (n i)) (fun i ↦ n i * (d i + 1)) :=
  h.loop (a := a) (d := fun i ↦ d i.1) base
    ((hw.pull Sigma.fst).mono fun i ↦ (storage _ _ i.2.isLt).1)
    (fun i ↦ (storage _ _ i.2.isLt).2) (by simp) body

private theorem sweep {L : Ω → List ℕ → Value} {w : Ω → ℕ}
    (u : signedFactorization_aux_C G (fun _ ↦ Units)) (h : signedFactorization_aux_C G (fun i ↦ .idx (n i))) (d : Ω → ℕ)
    (base : signedFactorization_aux_C G (fun i ↦ L i [])) (hw : Time (dimOf G) w)
    (storage : ∀ i ys, List.Sublist ys (List.range (n i)) →
      (L i ys).words ≤ w i ∧ (L i ys).width ≤ widthOf G i)
    (body : ∀ (D : Ctx (Steps n)), Move D G Sigma.fst →
      ∀ (j : Steps n → ℕ) (ys : Steps n → List ℕ), (∀ i, (ys i).length ≤ n i.1) →
      signedFactorization_aux_C D (fun i ↦ .idx (j i)) → signedFactorization_aux_C D (fun i ↦ L i.1 (ys i)) →
      signedFactorization_aux_C D (fun i ↦ L i.1 (j i :: ys i)) (fun i ↦ d i.1)) :
    signedFactorization_aux_C G (fun i ↦ L i (List.range (n i))) (fun i ↦ n i * (d i + 1)) := by
  let a := fun i j ↦ L i ((List.range (n i)).drop (n i-j))
  refine (h.roll (a := a) d (base.congr fun i ↦ by dsimp [a]; rw [List.drop_eq_nil_of_le (by simp)]) hw
    (fun i j _ ↦ storage i _ (List.drop_sublist ..)) ?_).congr fun i ↦ by simp [a]
  intro D l k st
  let j := fun i : Steps n ↦ n i.1 - (i.2.val + 1)
  let ys := fun i : Steps n ↦ (List.range (n i.1)).drop (n i.1-i.2.val)
  refine (body D l j ys (by simp [ys]) ((h.pull l).sub (k.add ((u.pull l).nat 1))) st).congr fun i ↦ ?_
  have hj : j i < (List.range (n i.1)).length := by
    simp only [j,List.length_range]
    have := i.2.isLt
    omega
  have e := List.drop_eq_getElem_cons hj
  rw [List.getElem_range,show j i + 1 = n i.1-i.2.val by dsimp [j]; omega] at e
  exact congrArg (L i.1) e.symm

variable {p : Ω → ℕ → Bool}

private theorem firstR (u : signedFactorization_aux_C G (fun _ ↦ Units)) (h : signedFactorization_aux_C G (fun i ↦ .idx (n i)))
    (z : signedFactorization_aux_C G (fun i ↦ .idx (m i))) (d : Ω → ℕ)
    (body : ∀ D : Ctx (Steps n), Move D G Sigma.fst →
      ∀ j : Steps n → ℕ, signedFactorization_aux_C D (fun i ↦ .idx (j i)) →
      signedFactorization_aux_C D (fun i ↦ .bit (p i.1 (j i))) (fun i ↦ d i.1)) :
    signedFactorization_aux_C G (fun i ↦ .idx (((List.range (n i)).filter (p i)).headD (m i)))
      (fun i ↦ n i * (d i + 1)) := by
  refine u.sweep (L := fun i ys ↦ .idx ((ys.filter (p i)).headD (m i))) h d z
    ((h.count.add z.count).add (.const 1)) ?_ ?_
  · intro i ys sub
    refine ⟨?_,Nat.zero_le _⟩
    have mem := (List.filter_sublist (p := p i) (l := ys)).trans sub
    cases he : ys.filter (p i) with
    | nil => simp [Value.words]
    | cons x l =>
      rw [he] at mem
      have := List.mem_range.mp (mem.subset List.mem_cons_self)
      simp only [Value.words,List.headD_cons]; omega
  intro D l j ys _ hj st
  exact ((body D l j hj).choose (hj.free _) (st.free _)).congr fun i ↦ by
    cases he : p i.1 (j i) <;> simp [he]

private theorem anyR (u : signedFactorization_aux_C G (fun _ ↦ Units)) (h : signedFactorization_aux_C G (fun i ↦ .idx (n i)))
    (d : Ω → ℕ)
    (body : ∀ D : Ctx (Steps n), Move D G Sigma.fst →
      ∀ j : Steps n → ℕ, signedFactorization_aux_C D (fun i ↦ .idx (j i)) →
      signedFactorization_aux_C D (fun i ↦ .bit (p i.1 (j i))) (fun i ↦ d i.1)) :
    signedFactorization_aux_C G (fun i ↦ .bit ((List.range (n i)).any (p i))) (fun i ↦ n i * (d i + 1)) := by
  refine u.sweep (L := fun i ys ↦ .bit (ys.any (p i))) h d (u.bit false)
    (.const 1) (fun _ _ _ ↦ ⟨le_rfl,Nat.zero_le _⟩) ?_
  intro D l j ys _ hj st
  exact ((body D l j hj).choose (((u.pull l).bit true).free _) (st.free _)).congr fun i ↦ by
    cases he : p i.1 (j i) <;> simp [he]

private theorem filterR (u : signedFactorization_aux_C G (fun _ ↦ Units)) (h : signedFactorization_aux_C G (fun i ↦ .idx (n i)))
    (body : ∀ D : Ctx (Steps n), Move D G Sigma.fst →
      ∀ j : Steps n → ℕ, signedFactorization_aux_C D (fun i ↦ .idx (j i)) → signedFactorization_aux_C D (fun i ↦ .bit (p i.1 (j i)))) :
    signedFactorization_aux_C G (fun i ↦ .list .idx ((List.range (n i)).filter (p i)))
      (fun i ↦ n i * (n i + 2)) := by
  refine u.sweep (L := fun i ys ↦ .list .idx (ys.filter (p i))) h (fun i ↦ n i + 1)
    (u.nil _) (((h.count.mul h.count).add h.count).add (.const 1)) ?_ ?_
  · intro i ys sub
    have hs := (List.filter_sublist (p := p i) (l := ys)).trans sub
    have hl := hs.length_le
    rw [List.length_range] at hl
    exact ⟨(Value.list_words (enc := Value.idx) (xs := ys.filter (p i)) (w := n i) (fun _ a ↦ List.mem_range.mp (hs.subset a))).trans
      (by gcongr),Value.list_width fun _ _ ↦ Nat.zero_le _⟩
  intro D l j ys hy hj st
  have a := ((u.pull l).singleton (enc := Value.idx) hj).append st
  refine (((body D l j hj).free _).choose (a.cost ?_) (st.free _)).congr ?_
  · intro i; simp only [List.length_singleton]
    have := (List.length_filter_le (p i.1) (ys i)).trans (hy i)
    omega
  · intro i; cases he : p i.1 (j i) <;> simp [he]

open private Algorithm.Cell Algorithm.Grid Algorithm.State R Algorithm.M shore Algorithm.val pack grid Algorithm.cell readCell Algorithm.init firstIndex nonzero
  Algorithm.candidate pivotCell stepTable Algorithm.step shoreCols bothCols Algorithm.normalized rowIds restrictGrid Algorithm.Blocks
  Algorithm.top Algorithm.bot nx ny dgrid cgrid egrid splitGrid packet_cell Algorithm.select Algorithm.pairs oneRef makeRows mulCell
  Algorithm.Ref refs minorValue testMinor hasMinor twoRef cramerCell coordinate Algorithm.coord isSign takeSign
  edgeOK bitAt levelsBase nextBit levelsNext Algorithm.levels candidates accepted atDepth Algorithm.depth selected
  orientCell Algorithm.orientation thirdCell fresh3 triCell
  from GroupOptimization.TU.SignedFactorization

local notation "ce" => signedFactorization_aux_cell
local notation "gec" => Value.list (Value.list ce)

private theorem bitCases {F : Ω → Bool → Value} (h : signedFactorization_aux_C G (fun i ↦ .bit (f i)))
    (body : ∀ b, signedFactorization_aux_C G (fun i ↦ F i b)) :
    signedFactorization_aux_C G (fun i ↦ F i (f i)) :=
  (h.choose (body true) (body false)).congr fun i ↦ by cases f i <;> rfl

variable {a b c : Ω → Algorithm.Cell}

private theorem constCell (u : signedFactorization_aux_C G (fun _ ↦ Units)) (z : Algorithm.Cell) :
    signedFactorization_aux_C G (fun _ ↦ ce z) :=
  (u.bit z.1).pair (u.bit z.2)

private theorem cellCases {F : Ω → Algorithm.Cell → Value} (h : signedFactorization_aux_C G (fun i ↦ ce (a i)))
    (body : ∀ b, signedFactorization_aux_C G (fun i ↦ F i b)) :
    signedFactorization_aux_C G (fun i ↦ F i (a i)) := by
  unfold signedFactorization_aux_cell at h
  exact h.fst.bitCases (F := fun i b ↦ F i (b,(a i).2)) fun b ↦
    h.snd.bitCases (F := fun i c ↦ F i (b,c)) fun c ↦ body (b,c)

private theorem unary {F : Algorithm.Cell → Bool} (u : signedFactorization_aux_C G (fun _ ↦ Units))
    (h : signedFactorization_aux_C G (fun i ↦ ce (a i))) :
    signedFactorization_aux_C G (fun i ↦ .bit (F (a i))) :=
  h.cellCases (F := fun _ x ↦ .bit (F x)) fun _ ↦ u.bit _

private theorem binary (u : signedFactorization_aux_C G (fun _ ↦ Units)) (F : Algorithm.Cell → Algorithm.Cell → Algorithm.Cell)
    (h : signedFactorization_aux_C G (fun i ↦ ce (a i))) (k : signedFactorization_aux_C G (fun i ↦ ce (b i))) :
    signedFactorization_aux_C G (fun i ↦ ce (F (a i) (b i))) :=
  h.cellCases (F := fun i x ↦ ce (F x (b i))) fun x ↦
  k.cellCases (F := fun _ y ↦ ce (F x y)) fun _ ↦ u.constCell _

private theorem four {d : Ω → Algorithm.Cell} {F : Algorithm.Cell → Algorithm.Cell → Algorithm.Cell → Algorithm.Cell → Value}
    (ha : signedFactorization_aux_C G (fun i ↦ ce (a i))) (hb : signedFactorization_aux_C G (fun i ↦ ce (b i)))
    (hc : signedFactorization_aux_C G (fun i ↦ ce (c i))) (hd : signedFactorization_aux_C G (fun i ↦ ce (d i)))
    (body : ∀ w x y z, signedFactorization_aux_C G (fun _ ↦ F w x y z)) :
    signedFactorization_aux_C G (fun i ↦ F (a i) (b i) (c i) (d i)) :=
  ha.cellCases (F := fun i w ↦ F w (b i) (c i) (d i)) fun w ↦
  hb.cellCases (F := fun i x ↦ F w x (c i) (d i)) fun x ↦
  hc.cellCases (F := fun i y ↦ F w x y (d i)) fun y ↦
  hd.cellCases (F := fun _ z ↦ F w x y z) fun z ↦ body w x y z

private theorem gridCell {A : Ω → Algorithm.Grid} (u : signedFactorization_aux_C G (fun _ ↦ Units))
    (h : signedFactorization_aux_C G (fun i ↦ gec (A i))) (j : signedFactorization_aux_C G (fun i ↦ .idx (n i)))
    (k : signedFactorization_aux_C G (fun i ↦ .idx (m i))) :
    signedFactorization_aux_C G (fun i ↦ ce (Algorithm.cell (A i) (n i) (m i))) :=
  (h.atD (d := []) j (u.nil ce)).atD k (u.constCell (false,false))

private theorem minIdx (h : signedFactorization_aux_C G (fun i ↦ .idx (n i)))
    (k : signedFactorization_aux_C G (fun i ↦ .idx (m i))) :
    signedFactorization_aux_C G (fun i ↦ .idx (min (n i) (m i))) :=
  ((h.lt k).choose h k).congr fun i ↦ by
    simp only [decide_eq_true_eq]
    split
    · rename_i hk; rw [min_eq_left hk.le]
    · rename_i hk; rw [min_eq_right (not_lt.mp hk)]

private def stateCode (z : Algorithm.State) := Value.pair (.list .idx z.1) (gec z.2)

local notation "pk" => SignedSums.IO.Packet

private abbrev columns (x : pk) := Algorithm.M x

variable {P : Ω → pk} {S : Ω → Algorithm.State} {j k : Ω → ℕ}

private theorem pivotEntry {d : Ω → Algorithm.Cell}
    (u : signedFactorization_aux_C G (fun _ ↦ Units)) (e : signedFactorization_aux_C G (fun i ↦ .bit (f i)))
    (w : signedFactorization_aux_C G (fun i ↦ ce (a i))) (x : signedFactorization_aux_C G (fun i ↦ ce (b i)))
    (y : signedFactorization_aux_C G (fun i ↦ ce (c i))) (z : signedFactorization_aux_C G (fun i ↦ ce (d i))) :
    signedFactorization_aux_C G (fun i ↦ ce (pivotCell (f i) (a i) (b i) (c i) (d i))) :=
  e.bitCases (F := fun i h ↦ ce (pivotCell h (a i) (b i) (c i) (d i))) fun h ↦
    four (F := fun p q r t ↦ ce (pivotCell h p q r t)) w x y z fun _ _ _ _ ↦ u.constCell _

set_option maxHeartbeats 1800000 in
private theorem pivot (u : signedFactorization_aux_C G (fun _ ↦ Units))
    (h : signedFactorization_aux_C G (fun i ↦ stateCode (S i))) (hj : signedFactorization_aux_C G (fun i ↦ .idx (j i)))
    (hk : signedFactorization_aux_C G (fun i ↦ .idx (k i))) (hr : signedFactorization_aux_C G (fun i ↦ .idx (R (P i))))
    (hm : signedFactorization_aux_C G (fun i ↦ .idx (columns (P i)))) :
    signedFactorization_aux_C G (fun i ↦ stateCode (stepTable (P i) (S i) (j i) (k i)))
      (fun i ↦ R (P i) * (columns (P i) + 1)) := by
  unfold stateCode at h
  let lab := fun i r ↦ if r = k i then min (j i + 1) (columns (P i)) else
    min ((S i).1.getD r 0) (columns (P i))
  let g := fun i ↦ (S i).2
  let F := fun i r c ↦ pivotCell (decide (r = k i)) (Algorithm.cell (g i) (k i) (j i))
      (Algorithm.cell (g i) r c) (Algorithm.cell (g i) (k i) c) (Algorithm.cell (g i) r (j i))
  have labels : signedFactorization_aux_C G (fun i ↦ .list .idx ((List.range (R (P i))).map (lab i)))
      (fun i ↦ R (P i) * (columns (P i) + 1)) := by
    refine (hr.rangeMap (F := lab) (enc := Value.idx) ?_).cost (t := fun i ↦ R (P i) * (columns (P i) + 1))
      (fun i ↦ Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
    intro D l r
    exact (((r.eq (hk.pull l)).choose
      (((hj.pull l).add ((u.pull l).nat 1)).minIdx (hm.pull l))
      (((h.fst.pull l).atD r ((u.pull l).nat 0)).minIdx (hm.pull l)))).congr fun i ↦ by
        simp only [lab,decide_eq_true_eq]; split <;> rfl
  suffices table : signedFactorization_aux_C G (fun i ↦ gec (grid (R (P i)) (columns (P i)) (F i)))
      (fun i ↦ R (P i) * (columns (P i) + 1)) from labels.pair table
  refine hr.rangeTab (F := fun i r ↦ (List.range (columns (P i))).map (F i r))
    (enc := Value.list ce) (fun i ↦ columns (P i)) ?_
  intro D l r
  refine (hm.pull l).rangeMap (F := fun i ↦ F i.1 i.2.val) (enc := ce) ?_
  intro E t c
  have L := interface_aux_lift.trans t l
  have U := u.pull L
  have H := h.snd.pull L
  have K := hk.pull L
  have J := hj.pull L
  have I := r.pull t
  have entry := U.pivotEntry (I.eq K) (U.gridCell H K J) (U.gridCell H I c)
    (U.gridCell H K c) (U.gridCell H I J)
  exact entry

private theorem pivotStep (u : signedFactorization_aux_C G (fun _ ↦ Units))
    (h : signedFactorization_aux_C G (fun i ↦ stateCode (S i))) (hj : signedFactorization_aux_C G (fun i ↦ .idx (j i)))
    (hr : signedFactorization_aux_C G (fun i ↦ .idx (R (P i)))) (hm : signedFactorization_aux_C G (fun i ↦ .idx (columns (P i)))) :
    signedFactorization_aux_C G (fun i ↦ stateCode (Algorithm.step (P i) (S i) (j i)))
      (fun i ↦ R (P i) * (columns (P i) + 1)) := by
  have H := h
  unfold stateCode at H
  have find : signedFactorization_aux_C G (fun i ↦ .idx (Algorithm.candidate (P i) (S i) (j i)))
      (fun i ↦ R (P i) * (columns (P i) + 1)) := by
    let Q := fun i k ↦ decide ((S i).1.getD k 0 = 0) && nonzero (Algorithm.cell (S i).2 k (j i))
    refine ((u.firstR (p := Q) hr hr (fun _ ↦ 0) ?_).cost ?_).congr ?_
    · intro D l r a
      have z := (u.pull l).nat 0
      exact (((H.fst.pull l).atD a z).eq z).and ((u.pull l).unary (F := nonzero)
        ((u.pull l).gridCell (H.snd.pull l) a (hj.pull l)))
    · intro i; simp; exact Nat.le_mul_of_pos_right _ (by omega)
    · intro i
      change Value.idx _ = .idx ((((List.range (R (P i))).filter (Q i)) ++ [R (P i)]).headD 0)
      cases (List.range (R (P i))).filter (Q i) <;> rfl
  refine find.share fun D l k ↦ ?_
  refine ((((k.lt (hr.pull l)).free _).choose
    ((u.pull l).pivot (P := P) (h.pull l) (hj.pull l) k (hr.pull l) (hm.pull l))
    ((h.pull l).free _))).congr ?_
  intro i
  simp only [id_eq,Algorithm.step,decide_eq_true_eq]
  split <;> rfl

private theorem stateSpace (x : pk) (l : List ℕ) :
    let z := stateCode (l.foldl (Algorithm.step x) (Algorithm.init x))
    z.words ≤ R x * (columns x + 1) + R x + 1 + (R x * (columns x * 3 + columns x + 1) + R x + 1) + 1 ∧
    z.width ≤ 0 := by
  have bd (v : List ℕ) (hl : v.length = R x) (hv : ∀ i ∈ v, i ≤ columns x) (f : ℕ → ℕ → Algorithm.Cell) :
      let z := stateCode (v,grid (R x) (columns x) f)
      z.words ≤ R x * (columns x + 1) + R x + 1 + (R x * (columns x * 3 + columns x + 1) + R x + 1) + 1 ∧
      z.width ≤ 0 := by
    have g := Value.list_words (enc := Value.idx) (xs := v) (w := columns x + 1)
      (fun i hi ↦ Nat.succ_le_succ (hv i hi))
    rw [hl] at g
    refine ⟨Nat.add_le_add (Nat.add_le_add g ?_) le_rfl,?_⟩
    · refine (Value.list_words (w := columns x * 3 + columns x + 1) ?_).trans (by simp [grid])
      intro row hrow
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hrow
      exact (Value.list_words (w := 3) (fun _ _ ↦ le_rfl)).trans (by simp)
    · exact max_le (Value.list_width fun _ _ ↦ Nat.zero_le _)
        (Value.list_width fun _ _ ↦ Value.list_width fun _ _ ↦ le_rfl)
  induction l using List.reverseRecOn with
  | nil =>
    exact bd _ (List.length_replicate ..) (by simp) (readCell x)
  | append_singleton l j ih =>
    rw [List.foldl_append,List.foldl_cons,List.foldl_nil]
    unfold Algorithm.step
    dsimp only
    split
    · refine bd _ (by simp) ?_ _
      intro i hi
      obtain ⟨r,_,rfl⟩ := List.mem_map.mp hi
      split <;> exact min_le_right ..
    · exact ih

/-- The two shore filters cost at most quadratic work. Each column in their
concatenation costs one row scan and at most one tableau update. -/
private def budget (x : pk) := (R x + 1) * (columns x + 1) * (columns x + 1)

private theorem boundCols (x : pk) (b : Bool) : (shoreCols x b).length ≤ columns x := by
  unfold shoreCols
  exact (List.length_filter_le ..).trans (le_of_eq List.length_range)

private theorem boundRows (x : pk) (z : Algorithm.State) (b : Bool) : (rowIds x z b).length ≤ R x := by
  unfold rowIds
  exact (List.length_filter_le ..).trans (le_of_eq List.length_range)

private theorem equalBit (u : signedFactorization_aux_C G (fun _ ↦ Units)) (h : signedFactorization_aux_C G (fun i ↦ .bit (f i))) (b : Bool) :
    signedFactorization_aux_C G (fun i ↦ .bit (decide (f i = b))) :=
  h.bitCases (F := fun _ a ↦ .bit (decide (a = b))) fun _ ↦ u.bit _

private theorem colsProgram (u : signedFactorization_aux_C G (fun _ ↦ Units)) (hm : signedFactorization_aux_C G (fun i ↦ .idx (columns (P i))))
    (mask : signedFactorization_aux_C G (fun i ↦ .list .bit (P i).2.2.1)) (b : Bool) :
    signedFactorization_aux_C G (fun i ↦ .list .idx (shoreCols (P i) b)) (fun i ↦ budget (P i)) := by
  unfold shoreCols
  refine (u.filterR hm ?_).cost ?_
  · intro D l j a
    exact (u.pull l).equalBit ((mask.pull l).atD a ((u.pull l).bit false)) b
  intro i
  unfold budget
  nlinarith [Nat.le_mul_of_pos_left ((columns (P i) + 1) * (columns (P i) + 1))
    (Nat.succ_pos (R (P i)))]

private theorem rowsProgram (u : signedFactorization_aux_C G (fun _ ↦ Units)) (hr : signedFactorization_aux_C G (fun i ↦ .idx (R (P i))))
    (mask : signedFactorization_aux_C G (fun i ↦ .list .bit (P i).2.2.1))
    (labels : signedFactorization_aux_C G (fun i ↦ .list .idx (S i).1))
    (hrm : ∀ i, R (P i) ≤ columns (P i)) (b : Bool) :
    signedFactorization_aux_C G (fun i ↦ .list .idx (rowIds (P i) (S i) b)) (fun i ↦ budget (P i)) := by
  unfold rowIds
  refine (u.filterR hr ?_).cost ?_
  · intro D l j a
    have U := u.pull l
    exact U.equalBit ((mask.pull l).atD (((labels.pull l).atD a (U.nat 0)).sub (U.nat 1))
      (U.bit false)) b
  intro i
  unfold budget
  have le := hrm i
  nlinarith [Nat.mul_le_mul le (Nat.add_le_add_right le 2),
    Nat.le_mul_of_pos_left ((columns (P i) + 1) * (columns (P i) + 1)) (Nat.succ_pos (R (P i)))]

set_option maxHeartbeats 1300000 in
private theorem normalize (u : signedFactorization_aux_C G (fun _ ↦ Units)) (hr : signedFactorization_aux_C G (fun i ↦ .idx (R (P i))))
    (hm : signedFactorization_aux_C G (fun i ↦ .idx (columns (P i)))) (mask : signedFactorization_aux_C G (fun i ↦ .list .bit (P i).2.2.1))
    (initial : signedFactorization_aux_C G (fun i ↦ stateCode (Algorithm.init (P i)))) :
    signedFactorization_aux_C G (fun i ↦ stateCode (Algorithm.normalized (P i))) (fun i ↦ budget (P i)) := by
  have cols : signedFactorization_aux_C G (fun i ↦ .list .idx (bothCols (P i))) (fun i ↦ budget (P i)) := by
    refine (u.colsProgram (P := P) hm mask true).share fun D l a ↦ ?_
    refine ((u.colsProgram (P := P) hm mask false).pull l).share fun E t b ↦ ?_
    refine ((a.pull t).append b).cost fun i ↦ ?_
    simp only [budget,id_eq]
    rw [mul_assoc]
    exact le_trans (by nlinarith [boundCols (P i) true,boundCols (P i) false])
      (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  refine cols.share fun D l h ↦ ?_
  let A := fun i j ↦ stateCode (((bothCols (P i)).take j).foldl (Algorithm.step (P i)) (Algorithm.init (P i)))
  let d := fun i ↦ R (P i) * (columns (P i) + 1)
  have r := (hr.pull l).count
  have m := (hm.pull l).count
  have w := ((((r.mul (m.add (.const 1))).add r).add (.const 1)).add
    (((r.mul (((m.mul (.const 3)).add m).add (.const 1))).add r).add (.const 1))).add (.const 1)
  refine ((h.len.roll (a := A) d (initial.pull l) w ?_ ?_).major 2 ?_).congr fun i ↦ by
    simp [A,Algorithm.normalized]
  · intro i j _
    have a := stateSpace (P i) ((bothCols (P i)).take j)
    exact ⟨a.1,a.2.trans (Nat.zero_le _)⟩
  · intro E t j st
    have L := interface_aux_lift.trans t l
    have g := (h.pull t).get (j := fun i ↦ i.2) j
    have rr := hr.pull L
    have mm := hm.pull L
    have res := (u.pull L).pivotStep (P := fun i ↦ P i.1)
      (S := fun i ↦ ((bothCols (P i.1)).take i.2.val).foldl (Algorithm.step (P i.1)) (Algorithm.init (P i.1)))
      (j := fun i ↦ (bothCols (P i.1)).get i.2) st g
      rr mm
    refine res.congr ?_
    intro i
    simp only [A,List.take_succ_eq_append_getElem i.2.isLt,List.foldl_append,List.foldl_cons,
      List.foldl_nil,List.get_eq_getElem]
  intro i
  have len : (bothCols (P i)).length ≤ 2 * columns (P i) := by
    rw [bothCols,List.length_append,two_mul]
    exact Nat.add_le_add (boundCols _ _) (boundCols _ _)
  simp only [d,budget]
  have hd : R (P i) * (columns (P i) + 1) + 1 ≤ (R (P i) + 1) * (columns (P i) + 1) := by
    rw [add_mul,one_mul]; omega
  have le := Nat.mul_le_mul len hd
  rw [mul_right_comm 2,mul_assoc 2] at le
  apply (Nat.add_le_add_right le 1).trans
  have he := Nat.mul_le_mul_left ((R (P i)+1)*(columns (P i)+1)) (show columns (P i) ≤ columns (P i) + 1 from Nat.le_succ _)
  omega

private def blockCode (B : Algorithm.Blocks) :=
  Value.pair (.pair (.idx (Algorithm.top B)) (.idx (Algorithm.bot B)))
    (.pair (.pair (.idx (nx B)) (.idx (ny B)))
      (.pair (gec (dgrid B)) (.pair (gec (cgrid B)) (gec (egrid B)))))

private theorem restrict {r c : Ω → List ℕ} {A : Ω → Algorithm.Grid}
    (u : signedFactorization_aux_C G (fun _ ↦ Units)) (h : signedFactorization_aux_C G (fun i ↦ gec (A i)))
    (a : signedFactorization_aux_C G (fun i ↦ .list .idx (r i))) (b : signedFactorization_aux_C G (fun i ↦ .list .idx (c i)))
    (le : ∀ i, (r i).length ≤ R (P i)) (lc : ∀ i, (c i).length ≤ columns (P i)) :
    signedFactorization_aux_C G (fun i ↦ gec (restrictGrid (A i) (r i) (c i))) (fun i ↦ budget (P i)) := by
  unfold restrictGrid
  refine a.map (d := fun i ↦ (c i.1).length) ?_ ?_
  · intro i
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
    unfold budget
    apply Nat.le_succ_of_le
    apply le_trans _ (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
    exact Nat.mul_le_mul ((le i).trans (Nat.le_succ _)) (Nat.succ_le_succ (lc i))
  intro D l j
  refine (b.pull l).map (d := fun _ ↦ 0) (by simp) ?_
  intro E t k
  have L := interface_aux_lift.trans t l
  exact (u.pull L).gridCell (h.pull L) (j.pull t) k

private theorem splitProgram (u : signedFactorization_aux_C G (fun _ ↦ Units)) (hr : signedFactorization_aux_C G (fun i ↦ .idx (R (P i))))
    (hm : signedFactorization_aux_C G (fun i ↦ .idx (columns (P i)))) (mask : signedFactorization_aux_C G (fun i ↦ .list .bit (P i).2.2.1))
    (z : signedFactorization_aux_C G (fun i ↦ stateCode (S i))) (hrm : ∀ i, R (P i) ≤ columns (P i)) :
    signedFactorization_aux_C G (fun i ↦ blockCode (splitGrid (P i) (S i))) (fun i ↦ budget (P i)) := by
  unfold stateCode at z
  have rows := u.rowsProgram (P := P) (S := S) hr mask z.fst hrm
  have cols := u.colsProgram (P := P) hm mask
  refine (((rows true).pair (rows false)).pair ((cols true).pair (cols false))).share fun D l a ↦ ?_
  have U := u.pull l
  have A := z.snd.pull l
  have L := (a.fst.fst.len.pair a.fst.snd.len).free (fun i ↦ budget (P i))
  have K := (a.snd.fst.len.pair a.snd.snd.len).free (fun i ↦ budget (P i))
  exact L.pair (K.pair ((U.restrict (P := P) A a.fst.fst a.snd.fst
    (fun i ↦ boundRows _ _ _) (fun i ↦ boundCols _ _)).pair
    ((U.restrict (P := P) A a.fst.fst a.snd.snd (fun i ↦ boundRows _ _ _) (fun i ↦ boundCols _ _)).pair
      (U.restrict (P := P) A a.fst.snd a.snd.snd (fun i ↦ boundRows _ _ _) (fun i ↦ boundCols _ _)))))

local notation "Inst" => signedFactorization_aux_instance

private abbrev data (d : Inst) := SignedSums.IO.packet d.A d.X

private def source : Ctx Inst :=
  interface_aux_env.mk signedFactorization_aux_dim (fun _ ↦ 3) signedFactorization_aux_input
    (fun _ ↦ le_rfl) signedFactorization_aux_inputSize.1 signedFactorization_aux_inputSize.2
    (fun _ ↦ ⟨_,_,rfl⟩)

set_option maxHeartbeats 1400000 in
private theorem startData :
    signedFactorization_aux_C source (fun _ ↦ Units) ∧
    signedFactorization_aux_C source (fun i ↦ blockCode (blocks (data i))) (fun i ↦ budget (data i)) := by
  have inp : signedFactorization_aux_C source (fun i ↦ .pair Units (.pair (.integerMatrix i.A) (.mask i.X))) :=
    interface_aux_arg source
  have u := inp.fst
  have mat := inp.snd.fst
  unfold Value.integerMatrix Value.integerVector Value.rats at mat
  have mask : signedFactorization_aux_C source (fun i ↦ .list .bit (data i).2.2.1) :=
    inp.snd.snd.congr fun i ↦ signedFactorization_aux_mask _ _
  have r := mat.len
  have m := inp.snd.snd.len
  have initRun : signedFactorization_aux_C source (fun i ↦ stateCode (Algorithm.init (data i))) (fun i ↦ budget (data i)) := by
    have labels : signedFactorization_aux_C source (fun i ↦ .list .idx (List.replicate i.k 0)) (fun i ↦ i.k) := by
      refine (r.rangeMap (F := fun _ _ ↦ 0) (enc := Value.idx)
        (fun _ l _ ↦ (u.pull l).nat 0)).congr fun i ↦ ?_
      simp
    have table : signedFactorization_aux_C source (fun i ↦ gec (grid i.k i.n (readCell (data i))))
        (fun i ↦ i.k * (i.n + 1)) := by
      unfold grid
      refine r.rangeTab (fun i ↦ i.n) ?_
      intro D l j
      have row := (mat.pull l).get (j := fun i ↦ i.2) j
      refine (m.pull l).rangeMap ?_
      intro E t k
      have x := (row.pull t).get (j := fun i ↦ i.2) k
      have z := ((u.pull l).pull t).zero
      refine (((z.leQ x).not).pair (x.leQ z).not).congr fun i ↦ ?_
      rw [show readCell (data i.1.1) i.1.2 i.2 = pack (i.1.1.A i.1.2 i.2) from packet_cell _ _ _ _]
      simp [signedFactorization_aux_cell,pack]
      constructor <;> apply Bool.eq_iff_iff.mpr <;> simp
    refine (labels.cost ?_).pair (table.cost ?_)
    · intro i; change i.k ≤ (i.k+1)*(i.n+1)*(i.n+1)
      exact le_trans ((Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))) (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
    · intro i; change i.k * (i.n+1) ≤ (i.k+1)*(i.n+1)*(i.n+1)
      exact le_trans (Nat.mul_le_mul_right _ (Nat.le_succ _)) (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  refine ⟨u,initRun.share fun D l initState ↦ ?_⟩
  refine ((u.pull l).normalize (P := data) (r.pull l) (m.pull l) (mask.pull l) initState).share
    fun E t z ↦ ?_
  have L := interface_aux_lift.trans t l
  refine (u.pull L).splitProgram (P := data) (S := fun i ↦ Algorithm.normalized (data i))
    (r.pull L) (m.pull L) (mask.pull L) z ?_
  intro i
  change i.k ≤ i.n
  have rank : (overQ i.A).rank = i.k := ((signedFactorization_aux_full i.A).mp i.full).2
  exact rank.symm.le.trans (by simpa using (overQ i.A).rank_le_card_width)

open private select_good mem_pairs from GroupOptimization.TU.SignedFactorization

private theorem selectProduct [Inhabited α] [Inhabited β] (l : List α) (r : List β)
    (p : α × β → Bool) :
    Algorithm.select (l.flatMap fun a ↦ r.map fun b ↦ (a,b)) p =
    let test := fun a ↦ r.any (fun b ↦ p (a,b))
    let a := Algorithm.select l test
    if l.any test then (a,Algorithm.select r (fun b ↦ p (a,b))) else default := by
  induction l with
  | nil => simp [Algorithm.select]
  | cons a l ih =>
    let f := fun b ↦ p (a,b)
    have e : (r.map fun b ↦ (a,b)).filter p = (r.filter f).map (fun b ↦ (a,b)) := by
      clear ih
      induction r with
      | nil => rfl
      | cons b r ih' => cases hb : p (a,b) <;> simp [f,hb,show (r.map fun b ↦ (a,b)).filter p =
          (r.filter (fun b ↦ p (a,b))).map (fun b ↦ (a,b)) from ih']
    by_cases h : r.any f = true
    · have ne : r.filter f ≠ [] := by
        obtain ⟨b,hb,ht⟩ := List.any_eq_true.mp h
        exact List.ne_nil_of_mem (List.mem_filter.mpr ⟨hb,ht⟩)
      change r.any (fun b ↦ p (a,b)) = true at h
      cases he : r.filter f with
      | nil => contradiction
      | cons b bs =>
        unfold f at he
        simp [Algorithm.select,List.filter_append,e,f,h,he]
    · have he := List.filter_eq_nil_iff.mpr (List.any_eq_false.mp (Bool.eq_false_iff.mpr h))
      change r.any (fun b ↦ p (a,b)) ≠ true at h
      simp only [Algorithm.select] at ih ⊢
      simp only [List.flatMap_cons,List.filter_append,e,he,List.map_nil,List.nil_append,
        List.any_cons,Bool.eq_false_iff.mpr h,Bool.false_or,List.filter_cons_of_neg (p := fun x ↦ r.any fun y ↦ p (x,y)) h]
      exact ih

private theorem anyProduct (l : List α) (r : List β) (p : α × β → Bool) :
    (l.flatMap fun a ↦ r.map fun b ↦ (a,b)).any p = l.any fun a ↦ r.any fun b ↦ p (a,b) := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true,List.mem_flatMap,List.mem_map]
  constructor
  · rintro ⟨_,⟨a,ha,b,hb,rfl⟩,e⟩
    exact ⟨a,ha,b,hb,e⟩
  · rintro ⟨a,ha,b,hb,e⟩
    exact ⟨_,⟨a,ha,b,hb,rfl⟩,e⟩

private def liveRow (y : Algorithm.Blocks) (i : ℕ) :=
  (List.range (ny y)).any fun j ↦ nonzero (Algorithm.cell (cgrid y) i j)

private def liveCol (y : Algorithm.Blocks) (j : ℕ) :=
  (List.range (Algorithm.top y)).any fun i ↦ nonzero (Algorithm.cell (cgrid y) i j)

private abbrev rect (y : Algorithm.Blocks) := Algorithm.pairs (Algorithm.top y) (ny y)

private def anchor (y : Algorithm.Blocks) :=
  (Algorithm.select (List.range (Algorithm.top y)) (liveRow y),Algorithm.select (List.range (ny y)) (liveCol y))

private def goodAt (y : Algorithm.Blocks) (p : ℕ × ℕ) := (rect y).any fun q ↦ hasMinor y (p,q)

private theorem minorIff (y : Algorithm.Blocks) (p q : ℕ × ℕ) :
    hasMinor y (p,q) = true ↔
      Algorithm.val (Algorithm.cell (cgrid y) p.1 p.2) * Algorithm.val (Algorithm.cell (cgrid y) q.1 q.2) ≠
      Algorithm.val (Algorithm.cell (cgrid y) p.1 q.2) * Algorithm.val (Algorithm.cell (cgrid y) q.1 p.2) := by
  simp [hasMinor,testMinor,minorValue,sub_eq_zero]

/-- Any nonzero row and any nonzero column can anchor a nonzero order-two minor
when the block has one. The entry at their intersection may vanish. -/
private theorem goodIff (y : Algorithm.Blocks) (witness : (rect y).any (goodAt y) = true)
    (p : ℕ × ℕ) (hp : p ∈ rect y) :
    goodAt y p = (liveRow y p.1 && liveCol y p.2) := by
  let g := fun i j ↦ Algorithm.val (Algorithm.cell (cgrid y) i j)
  have ⟨hi,hj⟩ := mem_pairs.mp hp
  apply Bool.eq_iff_iff.mpr
  simp only [goodAt,liveRow,liveCol,List.any_eq_true,Bool.and_eq_true,nonzero,decide_eq_true_eq,
    List.mem_range,minorIff,rect,mem_pairs]
  constructor
  · rintro ⟨q,⟨hq,hr⟩,hne⟩
    by_cases h : g p.1 p.2 = 0
    · change g p.1 p.2 * g q.1 q.2 ≠ g p.1 q.2 * g q.1 p.2 at hne
      rw [h,zero_mul] at hne
      obtain ⟨a,b⟩ := mul_ne_zero_iff.mp (Ne.symm hne)
      exact ⟨⟨_,hr,a⟩,⟨_,hq,b⟩⟩
    exact ⟨⟨_,hj,h⟩,⟨_,hi,h⟩⟩
  rintro ⟨⟨j,hj',a⟩,⟨i,hi',b⟩⟩
  by_cases h : g p.1 p.2 = 0
  · refine ⟨(i,j),⟨hi',hj'⟩,?_⟩
    change g p.1 p.2 * g i j ≠ g p.1 j * g i p.2
    rw [h,zero_mul]
    exact (mul_ne_zero a b).symm
  by_contra missing
  have e (k l : ℕ) (hk : k < Algorithm.top y) (hl : l < ny y) :
      g p.1 p.2 * g k l = g p.1 l * g k p.2 := by
    by_contra ne
    exact missing ⟨(k,l),⟨hk,hl⟩,ne⟩
  obtain ⟨u,hu,hit⟩ := List.any_eq_true.mp witness
  obtain ⟨v,hv,ne⟩ := List.any_eq_true.mp hit
  obtain ⟨hu,hu'⟩ := mem_pairs.mp hu
  obtain ⟨hv,hv'⟩ := mem_pairs.mp hv
  apply (minorIff y u v).mp ne
  apply mul_left_cancel₀ (mul_ne_zero h h)
  change _ * (g u.1 u.2 * g v.1 v.2) = _ * (g u.1 v.2 * g v.1 u.2)
  rw [mul_mul_mul_comm, e _ _ hu hu',e _ _ hv hv',mul_mul_mul_comm (g p.1 p.2) (g p.1 p.2),
    e _ _ hu hv',e _ _ hv hu']
  ring

private theorem select_range_mem {t : ℕ} (ht : 0 < t) (p : ℕ → Bool) :
    Algorithm.select (List.range t) p < t := by
  by_cases he : (List.range t).any p = true
  · exact List.mem_range.mp (select_good _ _ (List.any_eq_true.mp he)).1
  rw [Algorithm.select,List.filter_eq_nil_iff.mpr (List.any_eq_false.mp (Bool.eq_false_iff.mpr he))]
  exact ht

/-- The ordered search through pairs of corners takes linear work in the size of
C. Select the first live row and column separately, then scan for the opposite
corner. This also preserves the order used in the factor correctness proof. -/
private theorem anchorEq (y : Algorithm.Blocks) (h : (rect y).any (goodAt y) = true) :
    Algorithm.select (rect y) (goodAt y) = anchor y := by
  obtain ⟨⟨i,j⟩,hp,hp'⟩ := List.any_eq_true.mp h
  rw [goodIff y h _ hp] at hp'
  have row : (List.range (Algorithm.top y)).any (liveRow y) = true :=
    List.any_eq_true.mpr ⟨i,List.mem_range.mpr (mem_pairs.mp hp).1,(Bool.and_eq_true _ _).mp hp' |>.1⟩
  have col : (List.range (ny y)).any (liveCol y) = true :=
    List.any_eq_true.mpr ⟨j,List.mem_range.mpr (mem_pairs.mp hp).2,(Bool.and_eq_true _ _).mp hp' |>.2⟩
  have e : Algorithm.select (rect y) (goodAt y) =
      Algorithm.select (rect y) (fun p ↦ liveRow y p.1 && liveCol y p.2) :=
    congrArg (fun l : List (ℕ × ℕ) ↦ l.headD default) (List.filter_congr (goodIff y h))
  have test : (fun a ↦ (List.range (ny y)).any (fun b ↦ liveRow y a && liveCol y b)) = liveRow y := by
    funext a
    cases liveRow y a <;> simp [col]
  rw [e,rect,Algorithm.pairs,selectProduct]
  dsimp only
  rw [test,row,ite_eq_left rfl]
  have hd := (select_good _ _ (List.any_eq_true.mp row)).2
  simp [hd,anchor]

private theorem twoEq (y : Algorithm.Blocks) : twoRef y =
    if goodAt y (anchor y) then
      (anchor y, Algorithm.select (rect y) (fun q ↦ hasMinor y (anchor y,q))) else default := by
  rw [twoRef,refs,selectProduct]
  change (if (rect y).any (goodAt y) then (Algorithm.select (rect y) (goodAt y),
    Algorithm.select (rect y) (fun q ↦ hasMinor y (Algorithm.select (rect y) (goodAt y),q))) else default) = _
  by_cases h : (rect y).any (goodAt y) = true
  · have hg := (select_good _ _ (List.any_eq_true.mp h)).2
    rw [anchorEq y h] at hg
    rw [ite_eq_left h,anchorEq y h,ite_eq_left hg]
  have he : ¬goodAt y (anchor y) = true := by
    intro hit
    obtain ⟨q,hq,_⟩ := List.any_eq_true.mp hit
    obtain ⟨hr,hc⟩ := mem_pairs.mp hq
    exact h (List.any_eq_true.mpr ⟨_,mem_pairs.mpr
      ⟨select_range_mem (Nat.zero_lt_of_lt hr) _,select_range_mem (Nat.zero_lt_of_lt hc) _⟩,hit⟩)
  rw [ite_eq_right h,ite_eq_right he]

private def pt (p : ℕ × ℕ) := Value.pair (.idx p.1) (.idx p.2)

private def rc (z : Algorithm.Ref) := Value.pair (pt z.1) (pt z.2)

private theorem search {p : Ω → ℕ × ℕ → Bool} (u : signedFactorization_aux_C G (fun _ ↦ Units))
    (r : signedFactorization_aux_C G (fun i ↦ .idx (n i))) (h : signedFactorization_aux_C G (fun i ↦ .idx (m i)))
    (body : ∀ {δ : Type} {D : Ctx δ} {π : δ → Ω}, Move D G π →
      ∀ a b : δ → ℕ, signedFactorization_aux_C D (fun i ↦ .idx (a i)) → signedFactorization_aux_C D (fun i ↦ .idx (b i)) →
      signedFactorization_aux_C D (fun i ↦ .bit (p (π i) (a i,b i)))) :
    signedFactorization_aux_C G (fun i ↦ .pair (.bit ((Algorithm.pairs (n i) (m i)).any (p i)))
      (pt (Algorithm.select (Algorithm.pairs (n i) (m i)) (p i)))) (fun i ↦ (n i+1)*(m i+1)) := by
  let test := fun i a ↦ (List.range (m i)).any fun b ↦ p i (a,b)
  let a := fun i ↦ Algorithm.select (List.range (n i)) (test i)
  have row (D : Ctx (Steps n)) (l : Move D G Sigma.fst)
      (j : Steps n → ℕ) (hj : signedFactorization_aux_C D (fun i ↦ .idx (j i))) :
      signedFactorization_aux_C D (fun i ↦ .bit (test i.1 (j i))) (fun i ↦ m i.1) := by
    refine ((u.pull l).anyR (p := fun i b ↦ p i.1 (j i,b)) (h.pull l) (fun _ ↦ 0) ?_).cost (t := fun i ↦ m i.1) (by simp)
    intro E t k hk
    exact body (interface_aux_lift.trans t l) _ _ (hj.pull t) hk
  have ha : signedFactorization_aux_C G (fun i ↦ .idx (a i)) (fun i ↦ (n i+1)*(m i+1)) :=
    (u.firstR (p := test) r (u.nat 0) m row).cost fun i ↦ by gcongr; omega
  have hp := (u.anyR (p := test) r m row).cost (t := fun i ↦ (n i+1)*(m i+1))
    (fun i ↦ by gcongr; omega)
  refine ha.share fun D l j ↦ ?_
  have b := (u.pull l).firstR (p := fun i b ↦ p i (a i,b)) (h.pull l) ((u.pull l).nat 0)
    (fun _ ↦ 0) (fun _ t _ k ↦ body (interface_aux_lift.trans t l) _ _ (j.pull t) k)
  have z := (u.pull l).nat 0
  refine ((hp.pull l).pair ((hp.pull l).choose ((j.free _).pair (b.cost ?_))
    ((z.pair z).free _))).congr ?_
  · intro i; simp only [mul_one,zero_add]; nlinarith
  intro i
  rw [Algorithm.pairs,anyProduct,selectProduct]
  simp only [a,test,id_eq]
  split <;> rfl

variable {Y : Ω → Algorithm.Blocks}

private theorem anchors (u : signedFactorization_aux_C G (fun _ ↦ Units)) (h : signedFactorization_aux_C G (fun i ↦ blockCode (Y i))) :
    signedFactorization_aux_C G (fun i ↦ pt (anchor (Y i))) (fun i ↦ (Algorithm.top (Y i)+1)*(ny (Y i)+1)) := by
  unfold blockCode at h
  have A := h.snd.snd.snd.fst
  refine signedFactorization_aux_C.pair
    ((u.firstR (p := fun i ↦ liveRow (Y i)) h.fst.fst (u.nat 0) (fun i ↦ ny (Y i)) ?_).cost
      (fun i ↦ by nlinarith))
    ((u.firstR (p := fun i ↦ liveCol (Y i)) h.snd.fst.snd (u.nat 0) (fun i ↦ Algorithm.top (Y i)) ?_).cost
      (fun i ↦ by nlinarith))
  · intro D l a j
    unfold liveRow
    refine ((u.pull l).anyR (h.snd.fst.snd.pull l) (fun _ ↦ 0) ?_).cost (by simp)
    intro E t b k
    have L := interface_aux_lift.trans t l
    exact (u.pull L).unary (F := nonzero) ((u.pull L).gridCell (A.pull L) (j.pull t) k)
  intro D l b k
  unfold liveCol
  refine ((u.pull l).anyR (h.fst.fst.pull l) (fun _ ↦ 0) ?_).cost (by simp)
  intro E t a j
  have L := interface_aux_lift.trans t l
  exact (u.pull L).unary (F := nonzero) ((u.pull L).gridCell (A.pull L) j (k.pull t))

private theorem reference (u : signedFactorization_aux_C G (fun _ ↦ Units)) (h : signedFactorization_aux_C G (fun i ↦ blockCode (Y i))) :
    signedFactorization_aux_C G (fun i ↦ rc (twoRef (Y i))) (fun i ↦ (Algorithm.top (Y i)+1)*(ny (Y i)+1)) := by
  refine (u.anchors h).share fun D l a ↦ ?_
  have U := u.pull l
  unfold blockCode at h
  have H := h.pull l
  have searchRun := U.search (p := fun i q ↦ hasMinor (Y i) (anchor (Y i),q)) H.fst.fst H.snd.fst.snd
  have z := U.nat 0
  suffices res : signedFactorization_aux_C D (fun i ↦ .pair (.bit (goodAt (Y i) (anchor (Y i))))
      (pt (Algorithm.select (rect (Y i)) (fun q ↦ hasMinor (Y i) (anchor (Y i),q)))))
      (fun i ↦ (Algorithm.top (Y i)+1)*(ny (Y i)+1)) by
    refine (res.fst.choose ((a.free _).pair res.snd) (((z.pair z).pair (z.pair z)).free _)).congr ?_
    intro i
    rw [twoEq]
    split <;> rfl
  apply searchRun
  intro δ E π t i j I J
  unfold pt at a
  have A := H.snd.snd.snd.fst.pull t
  have C := U.pull t
  have x := a.fst.pull t
  have y := a.snd.pull t
  exact four (F := fun v w b c ↦ .bit (testMinor v w b c))
    (C.gridCell A x y) (C.gridCell A x J) (C.gridCell A I y) (C.gridCell A I J)
    fun _ _ _ _ ↦ C.bit _

private theorem countR (u : signedFactorization_aux_C G (fun _ ↦ Units)) (h : signedFactorization_aux_C G (fun i ↦ .idx (n i)))
    (body : ∀ D : Ctx (Steps n), Move D G Sigma.fst →
      ∀ j : Steps n → ℕ, signedFactorization_aux_C D (fun i ↦ .idx (j i)) → signedFactorization_aux_C D (fun i ↦ .bit (p i.1 (j i)))) :
    signedFactorization_aux_C G (fun i ↦ .idx ((List.range (n i)).countP (p i))) n := by
  refine (u.sweep (L := fun i ys ↦ .idx (ys.countP (p i))) h (fun _ ↦ 0) (u.nat 0)
    (h.count.add (.const 1)) ?_ ?_).cost (by simp)
  · intro i ys sub
    have hl := sub.length_le
    rw [List.length_range] at hl
    exact ⟨Nat.succ_le_succ (List.countP_le_length.trans hl),Nat.zero_le _⟩
  intro D l j ys _ hj st
  exact ((body D l j hj).choose (st.add ((u.pull l).nat 1)) st).congr fun i ↦ by
    cases he : p i.1 (j i) <;> simp [he]

private theorem excluding (m j : ℕ) (p : ℕ → Bool) (hj : j < m) :
    ((List.range m).any fun k ↦ decide (j ≠ k) && p k) =
    decide (0 < (List.range m).countP p - if p j then 1 else 0) := by
  have e := List.countP_erase p (List.range m) j
  simp only [List.mem_range.mpr hj,true_and] at e
  rw [← e]
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq,List.countP_pos_iff,
    List.nodup_range.mem_erase_iff]
  exact ⟨fun ⟨k,hk,ne,h⟩ ↦ ⟨k,⟨Ne.symm ne,hk⟩,h⟩,fun ⟨k,⟨ne,hk⟩,h⟩ ↦ ⟨k,hk,Ne.symm ne,h⟩⟩

private def via (y : Algorithm.Blocks) (xs : List Algorithm.Cell) (b : Bool) (i : ℕ) (c : Algorithm.Cell) (k : ℕ) :=
  [false,true].any fun v ↦ edgeOK c (Algorithm.cell (egrid y) i k) b v && bitAt xs k v

private def totals (y : Algorithm.Blocks) (xs : List Algorithm.Cell) (b : Bool) (c : Algorithm.Cell) :=
  (List.range (Algorithm.bot y)).map fun i ↦ (List.range (ny y)).countP (via y xs b i c)

private theorem nextEq (y : Algorithm.Blocks) (xs : List Algorithm.Cell) (j : ℕ) (b : Bool) (hj : j < ny y) :
    nextBit y xs j b = (List.range (Algorithm.bot y)).any fun i ↦
      let c := Algorithm.cell (egrid y) i j
      decide (0 < (totals y xs b c).getD i 0 - if via y xs b i c j then 1 else 0) := by
  rw [nextBit,Algorithm.pairs,anyProduct]
  apply Bool.eq_iff_iff.mpr
  rw [List.any_eq_true,List.any_eq_true]
  apply exists_congr
  intro i
  apply and_congr_right
  intro hi
  have lt := List.mem_range.mp hi
  have e (c : Algorithm.Cell) : (totals y xs b c).getD i 0 = (List.range (ny y)).countP (via y xs b i c) := by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (by simp [totals,lt])]
    simp [totals]
  dsimp only
  rw [e,← excluding _ _ _ hj]
  rfl

variable {V : Ω → List Algorithm.Cell}

private theorem viaProgram (u : signedFactorization_aux_C G (fun _ ↦ Units)) (h : signedFactorization_aux_C G (fun i ↦ blockCode (Y i)))
    (v : signedFactorization_aux_C G (fun i ↦ .list ce (V i))) (b : Bool) (c : Algorithm.Cell)
    (r : signedFactorization_aux_C G (fun i ↦ .idx (n i))) (j : signedFactorization_aux_C G (fun i ↦ .idx (m i))) :
    signedFactorization_aux_C G (fun i ↦ .bit (via (Y i) (V i) b (n i) c (m i))) := by
  unfold blockCode at h
  have z := u.gridCell h.snd.snd.snd.snd r j
  have a := v.atD j (u.constCell (false,false))
  let ok := fun i t ↦ edgeOK c (Algorithm.cell (egrid (Y i)) (n i) (m i)) b t && bitAt (V i) (m i) t
  have test (t) : signedFactorization_aux_C G (fun i ↦ .bit (ok i t)) :=
    (u.unary (F := fun x ↦ edgeOK c x b t) z).and (u.unary (F := fun x ↦ takeSign x t) a)
  exact ((test false).choose (u.bit true) (test true)).congr fun i ↦ by
    change _ = Value.bit ([false,true].any (ok i))
    cases he : ok i false <;> simp [he]

private theorem shareCells {F : Ω → Algorithm.Cell → Value}
    (prog : ∀ c, signedFactorization_aux_C G (fun i ↦ F i c) s)
    (body : ∀ D : Ctx Ω, Move D G id → (∀ c, signedFactorization_aux_C D (fun i ↦ F i c)) → signedFactorization_aux_C D y s) :
    signedFactorization_aux_C G y s := by
  refine (((prog (false,false)).pair (prog (false,true))).pair
    ((prog (true,false)).pair (prog (true,true)))).share fun D l h ↦ body D l ?_
  rintro ⟨a,b⟩
  cases a <;> cases b
  · exact h.fst.fst
  · exact h.fst.snd
  · exact h.snd.fst
  · exact h.snd.snd

/-- Count eligible neighbors once for each row, sign and possible entry.
Removing the queried column itself then costs a single index subtraction. -/
private theorem oneSign (u : signedFactorization_aux_C G (fun _ ↦ Units)) (h : signedFactorization_aux_C G (fun i ↦ blockCode (Y i)))
    (v : signedFactorization_aux_C G (fun i ↦ .list ce (V i))) (b : Bool) :
    signedFactorization_aux_C G (fun i ↦ .list .bit ((List.range (ny (Y i))).map fun j ↦ nextBit (Y i) (V i) j b))
      (fun i ↦ (Algorithm.bot (Y i)+1)*(ny (Y i)+1)) := by
  have H := h
  unfold blockCode at H
  have r := H.fst.snd
  have m := H.snd.fst.snd
  refine shareCells (F := fun i c ↦ .list .idx (totals (Y i) (V i) b c)) ?_ ?_
  · intro c
    unfold totals
    refine (r.rangeTab (fun i ↦ ny (Y i)) ?_).cost fun i ↦ Nat.mul_le_mul_right _ (Nat.le_succ _)
    intro D l a
    refine (u.pull l).countR (m.pull l) ?_
    intro E t j k
    have L := interface_aux_lift.trans t l
    exact (u.pull L).viaProgram (h.pull L) (v.pull L) b c (a.pull t) k
  intro D l counts
  refine ((m.pull l).rangeTab (fun i ↦ Algorithm.bot (Y i)) ?_).cost ?_
  · intro E t j
    let pred := fun (i : Steps (fun i ↦ ny (Y i))) a ↦
      let c := Algorithm.cell (egrid (Y i.1)) a i.2.val
      decide (0 < (totals (Y i.1) (V i.1) b c).getD a 0 - if via (Y i.1) (V i.1) b a c i.2.val then 1 else 0)
    have L := interface_aux_lift.trans t l
    refine (((u.pull L).anyR (p := pred) (r.pull L) (fun _ ↦ 0) ?_).cost (t := fun i ↦ Algorithm.bot (Y i.1)) (by simp)).congr
      fun i ↦ congrArg Value.bit (nextEq _ _ _ _ i.2.isLt).symm
    intro F q a k
    have T := interface_aux_lift.trans q L
    have U := u.pull T
    have entry := U.gridCell (H.snd.snd.snd.snd.pull T) k (j.pull q)
    refine entry.cellCases (F := fun i c ↦ .bit (decide (0 <
      (totals (Y i.1.1) (V i.1.1) b c).getD (a i) 0 -
      if via (Y i.1.1) (V i.1.1) b (a i) c i.1.2.val then 1 else 0))) ?_
    intro c
    have z := U.nat 0
    have n := ((counts c).pull (interface_aux_lift.trans q t)).atD k z
    have ok := U.viaProgram (h.pull T) (v.pull T) b c k (j.pull q)
    exact (z.lt (n.sub (show signedFactorization_aux_C F (fun i ↦ .idx
        (if via (Y i.1.1) (V i.1.1) b (a i) c i.1.2.val then 1 else 0)) from
      (ok.choose (U.nat 1) z).congr fun i ↦ by simp only [id_eq]; split <;> rfl)))
  · intro i; simp only [id_eq]; nlinarith

private theorem advance (u : signedFactorization_aux_C G (fun _ ↦ Units)) (h : signedFactorization_aux_C G (fun i ↦ blockCode (Y i)))
    (v : signedFactorization_aux_C G (fun i ↦ .list ce (V i))) :
    signedFactorization_aux_C G (fun i ↦ .list ce (levelsNext (Y i) (V i)))
      (fun i ↦ (Algorithm.bot (Y i)+1)*(ny (Y i)+1)) := by
  refine ((u.oneSign h v true).pair (u.oneSign h v false)).share fun D l z ↦ ?_
  unfold blockCode at h
  have m := h.snd.fst.snd.pull l
  unfold levelsNext
  refine (m.rangeMap ?_).cost ?_
  · intro E t k
    have f := ((u.pull l).pull t).bit false
    refine (((z.fst.pull t).atD k f).pair ((z.snd.pull t).atD k f)).congr ?_
    intro i
    simp [List.getD_eq_getElem?_getD,signedFactorization_aux_cell,id_eq]
  intro i; simp only [id_eq]; nlinarith

set_option maxHeartbeats 950000 in
private theorem coords (u : signedFactorization_aux_C G (fun _ ↦ Units)) (h : signedFactorization_aux_C G (fun i ↦ blockCode (Y i)))
    (ref : signedFactorization_aux_C G (fun i ↦ rc (twoRef (Y i)))) (b : Bool)
    (j : signedFactorization_aux_C G (fun i ↦ .idx (n i))) :
    signedFactorization_aux_C G (fun i ↦ ce (Algorithm.coord (Y i) b (n i))) := by
  unfold blockCode at h
  unfold rc pt at ref
  have A := h.snd.snd.snd.fst
  have x := ref.fst.fst
  have y := ref.fst.snd
  have z := ref.snd.fst
  have w := ref.snd.snd
  let g := fun i ↦ Algorithm.cell (cgrid (Y i))
  let r := fun i ↦ twoRef (Y i)
  let F := fun i a d ↦ ce (cramerCell b (g i (r i).1.1 (r i).1.2)
    (g i (r i).1.1 (r i).2.2) (g i (r i).2.1 (r i).1.2) (g i (r i).2.1 (r i).2.2) a d)
  refine (u.gridCell A x j).cellCases (F := fun i a ↦ F i a (g i (r i).2.1 (n i))) ?_
  intro a
  refine (u.gridCell A z j).cellCases (F := fun i d ↦ F i a d) ?_
  intro d
  exact four (F := fun s t v w ↦ ce (cramerCell b s t v w a d))
    (u.gridCell A x y) (u.gridCell A x w) (u.gridCell A z y) (u.gridCell A z w)
    fun _ _ _ _ ↦ u.constCell _

private theorem initialLevel (u : signedFactorization_aux_C G (fun _ ↦ Units)) (h : signedFactorization_aux_C G (fun i ↦ blockCode (Y i)))
    (ref : signedFactorization_aux_C G (fun i ↦ rc (twoRef (Y i)))) :
    signedFactorization_aux_C G (fun i ↦ .list ce (levelsBase (Y i))) (fun i ↦ ny (Y i)) := by
  have H := h
  unfold blockCode at H
  unfold levelsBase
  refine H.snd.fst.snd.rangeMap ?_
  intro D l j
  have U := u.pull l
  have q := U.coords (h.pull l) (ref.pull l) true j
  exact (U.unary (F := fun x ↦ isSign x true) q).pair (U.unary (F := fun x ↦ isSign x false) q)

private theorem accept (u : signedFactorization_aux_C G (fun _ ↦ Units)) (h : signedFactorization_aux_C G (fun i ↦ blockCode (Y i)))
    (ref : signedFactorization_aux_C G (fun i ↦ rc (twoRef (Y i))))
    (v : signedFactorization_aux_C G (fun i ↦ .list ce (Algorithm.levels (Y i) (m i))))
    (j : signedFactorization_aux_C G (fun i ↦ .idx (n i))) (b : Bool) :
    signedFactorization_aux_C G (fun i ↦ .bit (accepted (Y i) (m i) (n i,b))) :=
  (u.unary (F := nonzero) (u.coords h ref false j)).and
    (u.unary (F := fun x ↦ takeSign x b) (v.atD j (u.constCell (false,false))))

private def viable (y : Algorithm.Blocks) (d j : ℕ) :=
  [false,true].any fun b ↦ accepted y d (j,b)

private theorem viableCode (u : signedFactorization_aux_C G (fun _ ↦ Units)) (h : signedFactorization_aux_C G (fun i ↦ blockCode (Y i)))
    (ref : signedFactorization_aux_C G (fun i ↦ rc (twoRef (Y i))))
    (v : signedFactorization_aux_C G (fun i ↦ .list ce (Algorithm.levels (Y i) (m i))))
    (j : signedFactorization_aux_C G (fun i ↦ .idx (n i))) :
    signedFactorization_aux_C G (fun i ↦ .bit (viable (Y i) (m i) (n i))) :=
  ((u.accept h ref v j false).choose (u.bit true) (u.accept h ref v j true)).congr fun i ↦ by
    cases he : accepted (Y i) (m i) (n i,false) <;> simp [viable,he]

private def winner (y : Algorithm.Blocks) (d : ℕ) := Algorithm.select (candidates y) (accepted y d)

private def phase (y : Algorithm.Blocks) (d : ℕ) :=
  orientCell (winner y d).2 (Algorithm.coord y false (winner y d).1)

private theorem winEq (y : Algorithm.Blocks) (d : ℕ) :
    let a := Algorithm.select (List.range (ny y)) (viable y d)
    winner y d = if atDepth y d then
      (a,Algorithm.select [false,true] fun b ↦ accepted y d (a,b)) else default := by
  have e : candidates y = (List.range (ny y)).flatMap fun j ↦ [false,true].map (fun b ↦ (j,b)) := rfl
  rw [winner,atDepth,e,anyProduct,selectProduct]
  rfl

private theorem atEq (y : Algorithm.Blocks) (d : ℕ) : atDepth y d = (List.range (ny y)).any (viable y d) :=
  anyProduct (List.range (ny y)) [false,true] (accepted y d)

set_option maxHeartbeats 950000 in
private theorem phaseCode (u : signedFactorization_aux_C G (fun _ ↦ Units)) (h : signedFactorization_aux_C G (fun i ↦ blockCode (Y i)))
    (ref : signedFactorization_aux_C G (fun i ↦ rc (twoRef (Y i))))
    (v : signedFactorization_aux_C G (fun i ↦ .list ce (Algorithm.levels (Y i) (m i)))) :
    signedFactorization_aux_C G (fun i ↦ .pair (.bit (atDepth (Y i) (m i))) (ce (phase (Y i) (m i))))
      (fun i ↦ ny (Y i)) := by
  let size := fun i ↦ ny (Y i)
  let p := fun i ↦ viable (Y i) (m i)
  let a := fun i ↦ Algorithm.select (List.range (size i)) (p i)
  have H := h
  unfold blockCode at H
  have eval (D : Ctx (Steps size)) (l : Move D G Sigma.fst) (j : Steps size → ℕ)
      (k : signedFactorization_aux_C D (fun i ↦ .idx (j i))) : signedFactorization_aux_C D (fun i ↦ .bit (p i.1 (j i))) :=
    (u.pull l).viableCode (h.pull l) (ref.pull l) (v.pull l) k
  have hit : signedFactorization_aux_C G (fun i ↦ .bit (atDepth (Y i) (m i))) size :=
    ((u.anyR (p := p) H.snd.fst.snd (fun _ ↦ 0) eval).cost (t := size) (by simp [size])).congr
      fun i ↦ congrArg Value.bit (atEq _ _).symm
  have find : signedFactorization_aux_C G (fun i ↦ .idx (a i)) size :=
    (u.firstR (p := p) H.snd.fst.snd (u.nat 0) (fun _ ↦ 0) eval).cost (by simp [size])
  refine (hit.pair find).share fun D l z ↦ ?_
  have U := u.pull l
  have test := U.accept (h.pull l) (ref.pull l) (v.pull l) z.snd
  have b : signedFactorization_aux_C D (fun i ↦ .bit (Algorithm.select [false,true] fun b ↦ accepted (Y i) (m i) (a i,b))) :=
    ((test false).not.and (test true)).congr fun i ↦ by
      cases h₁ : accepted (Y i) (m i) (a i,false) <;>
        cases h₂ : accepted (Y i) (m i) (a i,true) <;>
          simp [id_eq,Algorithm.select,h₁,h₂]
  have pt : signedFactorization_aux_C D (fun i ↦ .pair (.idx (winner (Y i) (m i)).1)
      (.bit (winner (Y i) (m i)).2)) :=
    (z.fst.choose (z.snd.pair b) ((U.nat 0).pair (U.bit false))).congr fun i ↦ by
      rw [winEq]
      split <;> rfl
  have c := U.coords (h.pull l) (ref.pull l) false pt.fst
  refine (z.fst.pair (pt.snd.bitCases (F := fun i b ↦ ce (orientCell b
    (Algorithm.coord (Y i) false (winner (Y i) (m i)).1))) ?_)).free _
  exact fun b ↦ c.cellCases (F := fun _ x ↦ ce (orientCell b x)) fun _ ↦ U.constCell _

open private levels_succ from GroupOptimization.TU.SignedFactorization

/- Claim B.P uses a shortest support path. At depth d the vector records the
two possible signs at each column. Save the first success, including the tie
breaking within its level. No pivot used only to prove TU needs to be performed. -/
private def found (y : Algorithm.Blocks) (d : ℕ) := (List.range d).any (atDepth y)

private def saved (y : Algorithm.Blocks) (d : ℕ) :=
  Value.pair (.bit (found y d)) (ce (phase y (Algorithm.select (List.range d) (atDepth y))))

private def current (y : Algorithm.Blocks) (d : ℕ) := Value.pair (.bit (atDepth y d)) (ce (phase y d))

private def frame (y : Algorithm.Blocks) (d : ℕ) :=
  Value.pair (.list ce (Algorithm.levels y d)) (saved y d)

private theorem saveStep (y : Algorithm.Blocks) (d : ℕ) :
    saved y (d+1) =
      if found y d then saved y d else if atDepth y d then current y d else saved y d := by
  have any : found y (d+1) = (found y d || atDepth y d) := by simp [found,List.range_succ]
  unfold saved
  rw [any,List.range_succ,Algorithm.select,Algorithm.select,List.filter_append]
  cases h : found y d with
  | false =>
    have e := List.filter_eq_nil_iff.mpr (List.any_eq_false.mp h)
    cases hd : atDepth y d <;> simp [e,hd,current]
  | true =>
    obtain ⟨x,hx,ht⟩ := List.any_eq_true.mp h
    have ne := List.ne_nil_of_mem (List.mem_filter.mpr ⟨hx,ht⟩)
    cases e : (List.range d).filter (atDepth y) with
    | nil => contradiction
    | cons a l => rfl

private theorem frameSpace (y : Algorithm.Blocks) (d : ℕ) :
    (frame y d).words ≤ ny y * 3 + ny y + 1 + 5 + 1 ∧ (frame y d).width ≤ 0 := by
  have len : (Algorithm.levels y d).length = ny y := by
    cases d with
    | zero => simp [Algorithm.levels,levelsBase]
    | succ d => simp [levels_succ,levelsNext]
  have w := Value.list_words (enc := ce) (xs := Algorithm.levels y d) (w := 3) (fun _ _ ↦ le_rfl)
  rw [len] at w
  exact ⟨Nat.add_le_add (Nat.add_le_add w le_rfl) le_rfl,
    max_le (Value.list_width fun _ _ ↦ le_rfl) le_rfl⟩

private theorem frameStep (u : signedFactorization_aux_C G (fun _ ↦ Units)) (h : signedFactorization_aux_C G (fun i ↦ blockCode (Y i)))
    (ref : signedFactorization_aux_C G (fun i ↦ rc (twoRef (Y i)))) (st : signedFactorization_aux_C G (fun i ↦ frame (Y i) (m i))) :
    signedFactorization_aux_C G (fun i ↦ frame (Y i) (m i + 1)) (fun i ↦ (Algorithm.bot (Y i)+1)*(ny (Y i)+1)) := by
  unfold frame at st ⊢
  have adv := u.advance h st.fst
  have cand := (u.phaseCode h ref st.fst).cost (t := fun i ↦ (Algorithm.bot (Y i)+1)*(ny (Y i)+1))
    fun i ↦ by nlinarith
  have z := st.snd.free (fun i ↦ (Algorithm.bot (Y i)+1)*(ny (Y i)+1))
  have flag := z
  unfold saved at flag
  exact (adv.pair (flag.fst.choose z (cand.fst.choose cand z))).congr fun i ↦ by
    rw [levels_succ,saveStep]; rfl

set_option maxHeartbeats 950000 in
private theorem orientProgram (u : signedFactorization_aux_C G (fun _ ↦ Units)) (h : signedFactorization_aux_C G (fun i ↦ blockCode (Y i)))
    (ref : signedFactorization_aux_C G (fun i ↦ rc (twoRef (Y i)))) :
    signedFactorization_aux_C G (fun i ↦ ce (Algorithm.orientation (Y i)))
      (fun i ↦ (ny (Y i)+1) * ((Algorithm.bot (Y i)+1)*(ny (Y i)+1)+1)) := by
  let d := fun i ↦ (Algorithm.bot (Y i)+1)*(ny (Y i)+1)
  let T := fun i ↦ (ny (Y i)+1)*(d i+1)
  have H := h
  unfold blockCode at H
  have n := H.snd.fst.snd
  have initCost (i : Ω) : ny (Y i) ≤ T i := (Nat.le_succ _).trans
    (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  refine ((u.initialLevel h ref).cost initCost).share fun D l base ↦ ?_
  have ph := (u.pull l).phaseCode (m := fun _ ↦ 0) (h.pull l) (ref.pull l) base
  refine (ph.cost (t := T) initCost).share fun E t p ↦ ?_
  have L := interface_aux_lift.trans t l
  have U := u.pull L
  have m := n.pull L
  have a : signedFactorization_aux_C E (fun i ↦ frame (Y i) 0) :=
    (base.pull t).pair ((U.bit false).pair p.snd)
  have w := ((((m.count.mul (.const 3)).add m.count).add (.const 1)).add (.const 5)).add (.const 1)
  suffices out : signedFactorization_aux_C E (fun i ↦ frame (Y i) (ny (Y i)+1)) T by
    unfold frame saved at out
    exact out.snd.snd
  refine (m.add (U.nat 1)).roll (a := fun i ↦ frame (Y i)) d a w ?_ ?_
  · intro i j _
    have b := frameSpace (Y i) j
    exact ⟨b.1,b.2.trans (Nat.zero_le _)⟩
  intro F r _ st
  have K := interface_aux_lift.trans r L
  exact (u.pull K).frameStep (h.pull K) (ref.pull K) st

private theorem rational (u : signedFactorization_aux_C G (fun _ ↦ Units)) (h : signedFactorization_aux_C G (fun i ↦ ce (a i))) :
    signedFactorization_aux_C G (fun i ↦ .rat (qval (a i))) := by
  refine h.cellCases (F := fun _ c ↦ .rat (qval c)) ?_
  rintro ⟨b,c⟩
  have one : signedFactorization_aux_C G (fun _ ↦ .rat 1) := u.snd
  cases b <;> cases c <;> simp only [qval,Algorithm.val,Bool.false_eq_true,ite_false,ite_true,
    Int.cast_neg,Int.cast_one,Int.cast_zero]
  · exact u.zero
  · exact one
  · exact u.minus
  · exact u.minus

private abbrev Entries (G : Ctx Ω) (F : Ω → ℕ → ℕ → Algorithm.Cell) :=
  ∀ (δ : Type) (D : Ctx δ) (π : δ → Ω), Move D G π →
    ∀ a b : δ → ℕ, signedFactorization_aux_C D (fun i ↦ .idx (a i)) → signedFactorization_aux_C D (fun i ↦ .idx (b i)) →
      signedFactorization_aux_C D (fun i ↦ ce (F (π i) (a i) (b i)))

private theorem old {A : Ω → Algorithm.Grid} (u : signedFactorization_aux_C G (fun _ ↦ Units)) (h : signedFactorization_aux_C G (fun i ↦ gec (A i))) :
    Entries G (fun i ↦ Algorithm.cell (A i)) :=
  fun _ _ _ l _ _ j k ↦ (u.pull l).gridCell (h.pull l) j k

private theorem fill (u : signedFactorization_aux_C G (fun _ ↦ Units)) (a : Algorithm.Cell) : Entries G (fun _ _ _ ↦ a) :=
  fun _ _ _ l _ _ _ _ ↦ (u.pull l).constCell _

private def rowsCode (s : ℕ) (v : Algorithm.Grid) := Value.list (signedFactorization_aux_row s) (asRows v)

set_option maxHeartbeats 950000 in
private theorem make {A F : Ω → ℕ → ℕ → Algorithm.Cell} (u : signedFactorization_aux_C G (fun _ ↦ Units))
    (r : signedFactorization_aux_C G (fun i ↦ .idx (n i))) (m' : signedFactorization_aux_C G (fun i ↦ .idx (m i)))
    (s : ℕ) (left : Entries G A) (right : Entries G F) :
    signedFactorization_aux_C G (fun i ↦ rowsCode s (makeRows (n i) (m i) s (A i) (F i)))
      (fun i ↦ n i * (m i + 1)) := by
  let row := fun i j ↦ ((List.range (m i)).map (A i j) ++ (List.range s).map (F i j)).map qval
  have eq (i) : asRows (makeRows (n i) (m i) s (A i) (F i)) = (List.range (n i)).map (row i) := by
    rw [asRows,makeRows,List.map_map]; rfl
  refine (r.rangeTab (enc := signedFactorization_aux_row s) (F := row) m ?_).congr
    fun i ↦ by rw [rowsCode,eq]
  intro D l j
  have a : signedFactorization_aux_C D (fun i ↦ .list .rat ((List.range (m i.1)).map fun k ↦ qval (A i.1 i.2 k)))
      (fun i ↦ m i.1) := by
    refine (m'.pull l).rangeMap ?_
    intro E t k
    have L := interface_aux_lift.trans t l
    exact (u.pull L).rational (left _ _ _ L _ _ (j.pull t) k)
  have f : signedFactorization_aux_C D (fun i ↦ .list .rat ((List.range s).map fun k ↦ qval (F i.1 i.2 k)))
      (fun _ ↦ s) := by
    refine ((u.pull l).nat s).rangeMap ?_
    intro E t k
    have L := interface_aux_lift.trans t l
    exact (u.pull L).rational (right _ _ _ L _ _ (j.pull t) k)
  refine (a.pair (f.major (s+1) ?_)).congr ?_
  · intro i; exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  intro i
  simp only [signedFactorization_aux_row,row,List.map_append,List.map_map,Function.comp_def,
    List.length_append,List.length_map,List.length_range,Nat.add_sub_cancel]
  rw [List.take_left' (by simp),List.drop_left' (by simp)]

private theorem joinRows {s' : ℕ} {A B : Ω → Algorithm.Grid}
    (h : signedFactorization_aux_C G (fun i ↦ rowsCode s' (A i)) s)
    (k : signedFactorization_aux_C G (fun i ↦ rowsCode s' (B i)) s)
    (le : ∀ i, (A i).length + (B i).length ≤ s i + 1) :
    signedFactorization_aux_C G (fun i ↦ rowsCode s' (A i ++ B i)) s := by
  unfold rowsCode at h k ⊢
  refine (h.pair k).share fun D l z ↦ ?_
  refine ((z.fst.append z.snd).major 2 ?_).congr fun i ↦ by simp only [asRows,List.map_append]
  intro i
  simp only [asRows,List.length_map]
  have := le i
  omega

private theorem rowBound (x : pk) :
    let y := blocks x
    Algorithm.top y ≤ R x ∧ Algorithm.bot y ≤ R x ∧ nx y ≤ columns x ∧ ny y ≤ columns x :=
  ⟨boundRows x (Algorithm.normalized x) true,boundRows x (Algorithm.normalized x) false,
    boundCols x true,boundCols x false⟩

private theorem area {a b : ℕ} {x : pk} (h : a ≤ R x + 1) (k : b ≤ columns x + 1) :
    a * b ≤ budget x :=
  (Nat.mul_le_mul h k).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))

set_option maxHeartbeats 950000 in
private theorem emit {F B K : Ω → ℕ → ℕ → Algorithm.Cell} {d : ℕ}
    (u : signedFactorization_aux_C G (fun _ ↦ Units)) (h : signedFactorization_aux_C G (fun i ↦ blockCode (blocks (P i))))
    (s : ℕ) (hd : d ≤ 2) (hh : ∀ i, d ≤ R (P i)+1)
    (l : Entries G F) (r : Entries G B) (k : Entries G K) :
    signedFactorization_aux_C G (fun i ↦
      let y := blocks (P i)
      signedFactorization_aux_result s
        (makeRows (Algorithm.top y) (nx y) s (Algorithm.cell (dgrid y)) (F i),
        makeRows d (ny y) s (B i) (K i) ++
        makeRows (Algorithm.bot y) (ny y) s (Algorithm.cell (egrid y)) (fun _ _ ↦ pack 0)))
      (fun i ↦ budget (P i)) := by
  unfold blockCode at h
  have left := u.make (A := fun i ↦ Algorithm.cell (dgrid (blocks (P i)))) (F := F) h.fst.fst h.snd.fst.fst s (u.old h.snd.snd.fst) l
  have right := u.make (A := B) (F := K) (u.nat d) h.snd.fst.snd s r k
  have low := u.make (A := fun i ↦ Algorithm.cell (egrid (blocks (P i)))) (F := fun _ _ _ ↦ pack 0)
    h.fst.snd h.snd.fst.snd s (u.old h.snd.snd.snd.snd) (u.fill (pack 0))
  refine signedFactorization_aux_C.pair (left.cost ?_) (joinRows (right.cost ?_) (low.cost ?_) ?_)
  · intro i
    exact area ((rowBound (P i)).1.trans (Nat.le_succ _)) (Nat.succ_le_succ (rowBound (P i)).2.2.1)
  · intro i; exact area (hh i) (Nat.succ_le_succ (rowBound (P i)).2.2.2)
  · intro i
    exact area ((rowBound (P i)).2.1.trans (Nat.le_succ _)) (Nat.succ_le_succ (rowBound (P i)).2.2.2)
  intro i
  simp only [makeRows,List.length_map,List.length_range]
  have b := (rowBound (P i)).2.1
  have e : R (P i)+1 ≤ budget (P i) := le_trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
    (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  omega

set_option maxHeartbeats 950000 in
private theorem two (u : signedFactorization_aux_C G (fun _ ↦ Units))
    (h : signedFactorization_aux_C G (fun i ↦ blockCode (blocks (P i)))) :
    signedFactorization_aux_C G (fun i ↦ signedFactorization_aux_result 1 (twoGrids (blocks (P i))))
      (fun i ↦ budget (P i)) := by
  have H := h
  unfold blockCode at H
  let g := fun i ↦ cgrid (blocks (P i))
  let a := fun i ↦ oneRef (blocks (P i))
  have A := H.snd.snd.snd.fst
  have z : signedFactorization_aux_C G (fun i ↦ pt (a i)) (fun i ↦ budget (P i)) := by
    refine ((u.search (p := fun i q ↦ nonzero (Algorithm.cell (g i) q.1 q.2))
      H.fst.fst H.snd.fst.snd ?_).snd).cost (t := fun i ↦ budget (P i)) ?_
    · intro δ D π l _ _ j k
      exact (u.pull l).unary (F := nonzero) ((u.pull l).gridCell (A.pull l) j k)
    intro i
    exact area (Nat.succ_le_succ (rowBound (P i)).1) (Nat.succ_le_succ (rowBound (P i)).2.2.2)
  refine z.share fun D l ref ↦ ?_
  unfold pt at ref
  have U := u.pull l
  refine U.emit (P := P) (K := fun _ _ _ ↦ pack 1) (F := fun i r _ ↦ mulCell (Algorithm.cell (g i) r (a i).2)
    (Algorithm.cell (g i) (a i).1 (a i).2)) (B := fun i _ c ↦ Algorithm.cell (g i) (a i).1 c)
    (h.pull l) 1 (d := 1) (by decide) (fun _ ↦ Nat.succ_pos _) ?_ ?_ (U.fill (pack 1))
  · intro δ E π t _ _ j _
    have T := interface_aux_lift.trans t l
    have V := u.pull T
    exact V.binary mulCell (V.gridCell (A.pull T) j (ref.snd.pull t))
      (V.gridCell (A.pull T) (ref.fst.pull t) (ref.snd.pull t))
  intro δ E π t _ _ _ j
  have T := interface_aux_lift.trans t l
  exact (u.pull T).gridCell (A.pull T) (ref.fst.pull t) j

private theorem fresh (u : signedFactorization_aux_C G (fun _ ↦ Units)) (x : signedFactorization_aux_C G (fun i ↦ ce (a i)))
    (y : signedFactorization_aux_C G (fun i ↦ ce (b i))) (j : signedFactorization_aux_C G (fun i ↦ .idx (n i))) :
    signedFactorization_aux_C G (fun i ↦ ce (fresh3 (a i) (b i) (n i))) :=
  ((j.eq (u.nat 0)).choose x ((j.eq (u.nat 1)).choose y (u.binary thirdCell x y))).congr fun i ↦ by
    simp only [fresh3,decide_eq_true_eq]
    split_ifs <;> rfl

private theorem triangle (u : signedFactorization_aux_C G (fun _ ↦ Units)) : Entries G (fun _ ↦ triCell) := by
  intro δ D π l _ _ i j
  have U := u.pull l
  exact ((j.eq (U.nat 2)).choose (U.constCell (pack (-1)))
    ((i.eq j).choose (U.constCell (pack 1)) (U.constCell (pack 0)))).congr fun a ↦ by
      simp only [triCell,decide_eq_true_eq]
      split_ifs <;> rfl

private theorem orientCost (x : pk) :
    let y := blocks x
    (ny y + 1) * ((Algorithm.bot y+1)*(ny y+1)+1) + 1 ≤ 2 * (budget x + 1) := by
  let y := blocks x
  let K := (R x+1)*(columns x+1)
  have b : Algorithm.bot y + 1 ≤ R x + 1 := Nat.succ_le_succ (rowBound x).2.1
  have m : ny y + 1 ≤ columns x + 1 := Nat.succ_le_succ (rowBound x).2.2.2
  have k : 1 ≤ K := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  have q : (Algorithm.bot y + 1) * (ny y + 1) + 1 ≤ 2 * K := by
    have l : (Algorithm.bot y + 1) * (ny y + 1) ≤ K := Nat.mul_le_mul b m
    omega
  have le := Nat.mul_le_mul m q
  rw [mul_comm (columns x+1),mul_assoc] at le
  change _ + 1 ≤ 2 * (K * (columns x+1) + 1)
  exact (Nat.add_le_add_right le 1).trans (by omega)

set_option maxHeartbeats 1500000 in
private theorem three (u : signedFactorization_aux_C G (fun _ ↦ Units))
    (h : signedFactorization_aux_C G (fun i ↦ blockCode (blocks (P i)))) (pos : ∀ i, 0 < R (P i)) :
    signedFactorization_aux_C G (fun i ↦ signedFactorization_aux_result 3 (threeGrids (blocks (P i))))
      (fun i ↦ budget (P i)) := by
  let y := fun i ↦ blocks (P i)
  let a := fun i ↦ Algorithm.orientation (y i)
  let c := fun i ↦ twoRef (y i)
  have z := (u.reference h).cost (t := fun i ↦ budget (P i)) fun i ↦
    area (Nat.succ_le_succ (rowBound (P i)).1) (Nat.succ_le_succ (rowBound (P i)).2.2.2)
  refine z.share fun D l ref ↦ ?_
  have orient := ((u.pull l).orientProgram (Y := y) (h.pull l) ref).major
    (t := fun i ↦ budget (P i)) 2 (fun i ↦ orientCost (P i))
  refine orient.share fun E t sign ↦ ?_
  have L := interface_aux_lift.trans t l
  have U := u.pull L
  refine U.emit (P := P) (d := 2) (K := fun _ ↦ triCell)
    (F := fun i r ↦ fresh3 (mulCell (a i) (Algorithm.cell (cgrid (y i)) r (c i).1.2))
      (Algorithm.cell (cgrid (y i)) r (c i).2.2))
    (B := fun i r j ↦ if r = 0 then mulCell (a i) (Algorithm.coord (y i) false j) else Algorithm.coord (y i) true j)
    (h.pull L) 3 le_rfl (fun i ↦ Nat.succ_le_succ (pos i)) ?_ ?_ U.triangle
  · intro δ W π w _ _ r j
    have C := U.pull w
    have H := (h.pull L).pull w
    have Rf := (ref.pull t).pull w
    unfold blockCode at H
    unfold rc pt at Rf
    have A := H.snd.snd.snd.fst
    exact C.fresh (C.binary mulCell (sign.pull w) (C.gridCell A r Rf.fst.snd))
      (C.gridCell A r Rf.snd.snd) j
  intro δ W π w _ col r j
  have C := U.pull w
  have q := C.coords (Y := fun i ↦ y (π i)) ((h.pull L).pull w) ((ref.pull t).pull w) (n := col)
  exact ((r.eq (C.nat 0)).choose (C.binary mulCell (sign.pull w) (q false j))
    (q true j)).congr fun i ↦ by
      simp only [decide_eq_true_eq]; split <;> rfl

private theorem work (d : Inst) : budget (data d) + 1 ≤ 9 * d.k * d.n ^ 2 := by
  change (d.k+1)*(d.n+1)*(d.n+1)+1 ≤ _
  have k : d.k + 1 ≤ 2 * d.k := by have := d.pos; omega
  have n : d.n + 1 ≤ 2 * d.n := by have := d.cols; omega
  have p : 1 ≤ d.k * d.n ^ 2 := Nat.mul_pos d.pos (pow_pos d.cols _)
  have le := Nat.mul_le_mul (Nat.mul_le_mul k n) n
  exact (Nat.add_le_add le p).trans (le_of_eq (by ring))

private def runSpec (C s : ℕ) (f : signedFactorization_aux_algorithm) :=
  ∃ (p : Program) (e : ℕ), ∀ d : Inst, ∀ t, e ≤ t →
    ∀ P : Value → Prop, P (signedFactorization_aux_result s (signedFactorization_aux_output f d)) →
      FactorRun p C t d.A d.X P

private theorem run (s : ℕ) (f : signedFactorization_aux_algorithm)
    (alg : signedFactorization_aux_C source (fun d ↦ signedFactorization_aux_result s (signedFactorization_aux_output f d))
      (fun i ↦ budget (data i))) : ∃ C, ∀ K, C ≤ K → runSpec K s f := by
  obtain ⟨p,a,c,time,h⟩ := alg
  obtain ⟨e,bound⟩ := time.bound
  refine ⟨c*9,fun K le ↦ ⟨p,e,fun d t ht _ accept ↦ ?_⟩⟩
  obtain ⟨ex,z,b,w,ops,hw⟩ := h d
  refine ⟨_,_,_,ex,z,(bound d).trans (Nat.pow_le_pow_right (by omega) ht),b,ops,?_,accept⟩
  exact hw.trans ((Nat.mul_le_mul_left c (work d)).trans
    (by rw [← mul_assoc,← mul_assoc]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ le)))

private theorem bothCases :
    ∃ C : ℕ, ∀ (s : ℕ) (f : signedFactorization_aux_algorithm),
      (s = 1 ∧ f = twoGrids ∘ blocks ∨ s = 3 ∧ f = threeGrids ∘ blocks) → runSpec C s f := by
  obtain ⟨u,b⟩ := startData
  obtain ⟨c,h⟩ := run 1 (twoGrids ∘ blocks)
    (b.share (fun _ l z ↦ (u.pull l).two (P := data) z))
  obtain ⟨k,g⟩ := run 3 (threeGrids ∘ blocks)
    (b.share (fun _ l z ↦ (u.pull l).three (P := data) z fun i ↦ i.pos))
  refine ⟨max c k,?_⟩
  rintro s f (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
  · exact h _ (le_max_left ..)
  · exact g _ (le_max_right ..)

end signedFactorization_aux_C
end FactorOperations

private theorem signedFactorization_aux_program :
    ∃ C : ℕ,
    (∃ (p : Program) (e : ℕ), ∀ t, e ≤ t → ∀ {k n} (A : Matrix (Fin k) (Fin n) ℤ)
      (M : Matroid (Fin n)) (X : Finset (Fin n)), FullTU A → ColumnMatroid A M → RankOneCut M X →
        FactorRun p C t A X (Factorization A X 1 (fun a b ↦ a 0 + b 0 = 0))) ∧
    (∃ (p : Program) (e : ℕ), ∀ t, e ≤ t → ∀ {k n} (A : Matrix (Fin k) (Fin n) ℤ)
      (M : Matroid (Fin n)) (X : Finset (Fin n)) (𝒟 : Set (Set (Fin n))),
      FullTU A → ColumnMatroid A M → Separators M 𝒟 → RankTwoCut M 𝒟 X →
        FactorRun p C t A X (Factorization A X 3 (fun a b ↦ cycd a + cycd b = 0))) := by
  -- Bound all operations of the two specific algorithms, including index arithmetic.
  obtain ⟨C,both⟩ : ∃ C : ℕ, ∀ (s : ℕ) (f : signedFactorization_aux_algorithm),
      (s = 1 ∧ f = twoGrids ∘ blocks ∨ s = 3 ∧ f = threeGrids ∘ blocks) →
      ∃ (p : Program) (e : ℕ), ∀ d : signedFactorization_aux_instance, ∀ t, e ≤ t →
        ∀ P : Value → Prop, P (signedFactorization_aux_result s (signedFactorization_aux_output f d)) →
          FactorRun p C t d.A d.X P := signedFactorization_aux_C.bothCases
  refine ⟨C,?_,?_⟩
  · obtain ⟨p,e,h⟩ := both 1 (twoGrids ∘ blocks) (.inl ⟨rfl,rfl⟩)
    refine ⟨p,e,fun t ht {k n} A M X ha hm hc ↦ ?_⟩
    obtain ⟨hk,hn⟩ := signedFactorization_aux_pos (X := X) hm hc.2.2.1
    exact h ⟨k,n,A,X,ha,hk,hn⟩ t ht _ (signedFactorization_aux_two ha hm hc)
  · obtain ⟨p,e,h⟩ := both 3 (threeGrids ∘ blocks) (.inr ⟨rfl,rfl⟩)
    refine ⟨p,e,fun t ht {k n} A M X 𝒟 ha hm hd hc ↦ ?_⟩
    obtain ⟨hk,hn⟩ := signedFactorization_aux_pos (X := X) hm
      (le_trans (by decide : 2 ≤ 3) hc.2.2.2.2.2.2.2.1)
    exact h ⟨k,n,A,X,ha,hk,hn⟩ t ht _ (signedFactorization_aux_three ha hm hd hc)

end FactorProof

/-- Lemma B.17 (Signed factorization). A and both output factors are TU of full row rank.
At connectivity one with both ranks at least two, form a proper 2-sum. For a proper 3-sum assume
M is connected with no such unsplit cut. Use an unsplit cut of connectivity two with at least
four elements and rank at least three on each shore. Matching opposite singleton entries or
opposite cyclic differences on the new (1,1,1) triangles recovers the integer kernel of A exactly.
Both constructions use O(kn²) Appendix A operations with ternary register values. -/
theorem signedFactorization :
    ∃ (q₂ q₃ : Program) (C d : ℕ), ∀ {k n : ℕ} (A : Matrix (Fin k) (Fin n) ℤ)
      (M : Matroid (Fin n)) (𝒟 : Set (Set (Fin n))) (X : Finset (Fin n)),
      FullTU A → ColumnMatroid A M → Separators M 𝒟 →
      (RankOneCut M X → FactorRun q₂ C d A X
        (Factorization A X 1 (fun a b ↦ a 0 + b 0 = 0))) ∧
      (RankTwoCut M 𝒟 X → FactorRun q₃ C d A X
        (Factorization A X 3 (fun a b ↦ cycd a + cycd b = 0))) := by
  obtain ⟨C,⟨q₂,d₂,h₂⟩,⟨q₃,d₃,h₃⟩⟩ := signedFactorization_aux_program
  exact ⟨q₂,q₃,C,max d₂ d₃,fun {k n} A M 𝒟 X ha hm hd ↦
    ⟨h₂ _ (le_max_left ..) A M X ha hm,h₃ _ (le_max_right ..) A M X 𝒟 ha hm hd⟩⟩

end GroupOptimization.DeltaModularIP
end
