import GroupOptimization.DeltaModularIP.LabelsOfWordsAfterBoundedDeletion.ChoosingSegments
import GroupOptimization.DeltaModularIP.LabelsOfWordsAfterBoundedDeletion.ChoosingSegmentsHelpers
import GroupOptimization.DeltaModularIP.LabelsOfWordsAfterBoundedDeletion.LinkingMarks
import GroupOptimization.DeltaModularIP.LabelsOfWordsAfterBoundedDeletion.SimultaneousRepresentatives

noncomputable section

namespace GroupOptimization.DeltaModularIP.Words

open SignedGraph
open scoped Classical

variable {V E U G : Type} {H : SignedGraph V E} {a b n k : ℕ}

variable {Ψ : Subgraph H}

variable {q d b₀ r₀ : ℕ} {η : ℝ}

/-! ## Statements -/

section

variable [Fintype V] [Fintype E] [AddCommGroup G] [Fintype G]

variable {A : Finset V} {Ω : Finset V → Set (State V)} {M : Path (cover H)}

open private LinkedFence.join LinkedFence.join_start LinkedFence.join_finish from GroupOptimization.EP.WellLinkedFence
open Shared

omit [Fintype V] [Fintype E] in
private lemma anchoredFenceFromMarkedPathExplicit_aux_avoid {c m : ℕ} (hc : 0 < c)
    (hn : 2*m ≤ n) (R : Fin c → Path (cover H))
    (i : Fin c) {S : Set (State V)} {P : Fin n → Path (cover H)}
    (link : Linkage P S (mates S))
    (light : ∀ j, i ≠ j → ¬ Dense P (1/(2*c)) (R j)) :
    ∃ Q : Fin m → Path (cover H), Linkage Q S (mates S) ∧
      ∀ l, ∀ x ∈ ⋃ j, (R j).states, x.1 ∈ (Q l).vertices → x ∈ (R i).states := by
  let Z := fun j ↦ {l | ¬ DisjointOver (P l).states (R j).states}
  let F := (Finset.univ : Finset (Fin c)).erase i
  let B := F.biUnion fun j ↦ (Z j).toFinset
  have bd (j) (hj : j ∈ F) : 2*c*(Z j).toFinset.card ≤ n := by
    have lt : ((Z j).ncard : ℝ) < (1/(2*c)) * n :=
      lt_of_not_ge (light j (Finset.mem_erase.mp hj).1.symm)
    rw [div_mul_eq_mul_div,one_mul,lt_div_iff₀ (by positivity),mul_comm] at lt
    rw [← Set.ncard_eq_toFinset_card']
    exact_mod_cast lt.le
  have count : 2 * B.card ≤ n := by
    apply Nat.le_of_mul_le_mul_left _ hc
    rw [← mul_assoc,mul_comm c]
    calc
      _ ≤ 2*c*(∑ j ∈ F, (Z j).toFinset.card) := Nat.mul_le_mul_left _ Finset.card_biUnion_le
      _ ≤ ∑ _j ∈ F, n := by rw [Finset.mul_sum]; exact Finset.sum_le_sum bd
      _ ≤ _ := by simpa using Nat.mul_le_mul_right n (show F.card ≤ c by
        simpa using Finset.card_le_univ F)
  obtain ⟨f,hf⟩ := Function.Embedding.exists_of_card_le_finset
    (α := Fin m) (s := Bᶜ) (by rw [Finset.card_compl,Fintype.card_fin,Fintype.card_fin]; omega)
  refine ⟨fun l ↦ P (f l),⟨fun _ ↦ link.1 _,fun _ _ ne ↦ link.2 (f.injective.ne ne)⟩,?_⟩
  intro l x hx hv
  obtain ⟨j,hx⟩ := Set.mem_iUnion.mp hx
  by_cases eq : j = i
  · exact eq ▸ hx
  have off : f l ∉ B := Finset.mem_compl.mp (hf (Set.mem_range_self l))
  exact (off (Finset.mem_biUnion.mpr ⟨j,Finset.mem_erase.mpr ⟨eq,Finset.mem_univ _⟩,
    Set.mem_toFinset.mpr (fun dis ↦ Set.disjoint_left.mp dis hv ⟨_,hx,rfl⟩)⟩)).elim

/-- With a single choice of direction on each segment all trimmed returns are
same-side returns. They give a negative set for each selected segment. -/
private lemma anchoredFenceFromMarkedPathExplicit_aux_force (hM : MarkedPath H q d A Ω M)
    (hb : 2 ≤ b₀) (hr : 2 ≤ r₀) (hF : NoFence H A r₀ b₀)
    {c : ℕ} (hc : q < c)
    (n : ℕ) (hn : 2 * u q (s₀ b₀ r₀) c ≤ n) (hz : 16*c*z (s₀ b₀ r₀) ≤ n)
    (hk : 1+c+c^2*cDense (s₀ b₀ r₀) n (1/(2*c)) ≤ k)
    (R : Fin k → Path (cover H)) (refs : References A R)
    (S : Fin k → Set (State V)) (sub : ∀ j, S j ⊆ (R j).states)
    (marks : ∀ j, OverMarks A (S j) n) : False := by
  have pos : 0 < c := by omega
  have kn : 0 < k := by omega
  have le : n ≤ d := by
    let j : Fin k := ⟨0,kn⟩
    rw [← hM.size,← (marks j).2.1,← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard_of_injOn Prod.fst (fun x hx ↦ (marks j).2.2 x hx) (marks j).1
  have flip (i) : OverMarks A (mates (S i)) n := by
    refine ⟨?_,(Set.ncard_image_of_injective _ (Function.Involutive.injective
      (signsAlongTheDoubleCover_aux_mate (V := V)))).trans (marks i).2.1,?_⟩
    · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ eq
      exact congrArg mate ((marks i).1 hx hy eq)
    · rintro _ ⟨x,hx,rfl⟩
      exact (marks i).2.2 x hx
  choose P hl using fun i ↦ simultaneousRepresentatives_aux_light R (le_refl n)
    (linkingMarks hM n le _ _ (marks i) (flip i))
  let η := 1/(2*(c:ℝ))
  let Z := fun i ↦ {j | Dense (P i) η (R j)}
  have bound (i) : (Z i).toFinset.card ≤ cDense (s₀ b₀ r₀) n η := by
    rw [← Set.ncard_eq_toFinset_card']
    by_contra! h
    have he : 0 < η ∧ η ≤ 1 := by
      have cp : (1:ℝ) ≤ c := by exact_mod_cast pos
      exact ⟨by unfold η; positivity, (div_le_iff₀ (by positivity)).mpr (by linarith)⟩
    have order : 8 * (z (s₀ b₀ r₀) : ℝ) / η ≤ n := by
      unfold η
      rw [div_div_eq_mul_div,div_one]
      have t : 16 * (c:ℝ) * z (s₀ b₀ r₀) ≤ n := by exact_mod_cast hz
      linarith
    have cl : (cover H).MateClosed := by
      constructor
      · exact (anchoredFenceFromMarkedPathExplicit_aux_closed H ∅).1
      · exact fun e x y ↦ ⟨fun a ↦ simultaneousRepresentatives_aux_flip a,fun a ↦ by
          simpa only [cover,signsAlongTheDoubleCover_aux_mate] using
            simultaneousRepresentatives_aux_flip (H := H) a⟩
    let D : DenseContacts H q d b₀ r₀ n k η := ⟨A,Ω,M,hM,⟨hb,hr⟩,he,order,cover H,cl,
      S i,⟨Set.subset_univ _,(marks i).1⟩,R,refs,P i,hl i,h⟩
    exact simultaneousRepresentatives_aux_no hF (anchoredFenceFromDenseContacts D)
  obtain ⟨e,avoid⟩ := choosingSegments pos hk
    (fun i ↦ (Z i).toFinset) bound
  let L := R ∘ e
  let W := ⋃ j, (L j).states
  have free : MateFree W := by
    intro x hx y hy eq
    obtain ⟨i,hx⟩ := Set.mem_iUnion.mp hx
    obtain ⟨j,hy⟩ := Set.mem_iUnion.mp hy
    by_cases ne : i = j
    · subst j; exact refs.1 _ hx hy eq
    exact (Set.disjoint_left.mp (refs.2.1 (e.injective.ne ne)) ⟨x,hx,eq⟩ ⟨y,hy,rfl⟩).elim
  have req (i) :
      ∃ T ⊆ (L i).states, HasHeads H A T ∧
        ∃ Q : Fin (u q (s₀ b₀ r₀) c) → Path (anchoredFenceFromMarkedPathExplicit_aux_exterior H W),
          Linkage Q T (mates T) := by
    obtain ⟨Q,hq,home⟩ := anchoredFenceFromMarkedPathExplicit_aux_avoid pos hn L i (hl (e i)).1
      (fun j ne hd ↦ avoid i j ne (Set.mem_toFinset.mpr hd))
    exact anchoredFenceFromMarkedPathExplicit_aux_request free
      ((sub (e i)).trans (Set.subset_iUnion (fun j ↦ (L j).states) i)) (marks (e i)).2.2 hq home
  choose T ht heads links using req
  obtain ⟨Q,rep,sep⟩ := simultaneousRepresentatives hM hb hr hF c pos _
    (anchoredFenceFromMarkedPathExplicit_aux_closed H W) T
    (fun i ↦ ⟨Set.subset_univ _,(refs.1 _).mono (ht i)⟩) links heads
  exact hc.not_ge (anchoredFenceFromMarkedPathExplicit_aux_return hM.loopless hM.packing L
    (fun i ↦ refs.1 _) (fun _ _ ne ↦ refs.2.1 (e.injective.ne ne)) T ht Q rep sep)

open Flow.MarkedSegments in
omit [Fintype E] in
private lemma anchoredFenceFromMarkedPathExplicit_aux_block (hH : Loopless H)
    (L : List (Flow.State V)) (h : Block A n L)
    (t : Flow.Trail (rounding_aux_dart hH) Finset.univ L) :
    ∃ P : Path (cover H), MateFree P.states ∧ P.first.1 ∈ A ∧ P.last.1 ∈ A ∧
      P.vertices ⊆ (Flow.used L : Set V) ∧ ∃ S ⊆ P.states, OverMarks A S n := by
  let l := L.map rounding_aux_code.symm
  have ne : l ≠ [] := by simpa [l] using h.ne
  have nd : (l.map Prod.fst).Nodup := by
    unfold l
    rw [List.map_map]
    exact t.2.1
  have chain : l.IsChain (linkingMarks_aux_graph (cover H)).Adj := by
    apply (List.isChain_map _).mpr
    exact t.1.imp fun _ _ ⟨e,a⟩ ↦ ⟨e,(rounding_aux_goes hH _ _ _).mp a⟩
  let Q : DirectedPaths.DirPath (linkingMarks_aux_graph (cover H)) :=
    ⟨⟨l,ne,chain⟩,nd.of_map _⟩
  obtain ⟨P,hf,he,hv⟩ := linkingMarks_aux_path Q (fun _ _ ↦ Set.mem_univ _)
  have free : MateFree P.states := fun x hx y hy ↦
    List.inj_on_of_nodup_map nd ((hv x).mp hx) ((hv y).mp hy)
  refine ⟨P,free,?_,?_,?_,?_⟩
  · rw [hf,show Q.start = rounding_aux_code.symm (L.head h.ne) from List.head_map ne]
    exact h.start
  · rw [he,show Q.finish = rounding_aux_code.symm (L.getLast h.ne) from List.getLast_map ne]
    exact h.stop
  · rintro _ ⟨x,hx,rfl⟩
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp ((hv _).mp hx)
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨y,hy,rfl⟩)
  · have simple : (marks A L).Nodup := (List.Nodup.of_map _ t.2.1).filter _
    obtain ⟨U,sub,card⟩ := Finset.exists_subset_card_eq
      (h.many.trans_eq (List.toFinset_card_of_nodup simple).symm)
    let S := rounding_aux_code.symm '' (U : Set (Flow.State V))
    have inside : S ⊆ P.states := by
      rintro _ ⟨x,hx,rfl⟩
      exact (hv _).mpr (List.mem_map.mpr
        ⟨x,(mem_marks.mp (List.mem_toFinset.mp (sub hx))).1,rfl⟩)
    refine ⟨S,inside,free.mono inside,?_,?_⟩
    · unfold S
      rw [Set.ncard_image_of_injective _ rounding_aux_code.symm.injective,
        Set.ncard_coe_finset,card]
    · rintro _ ⟨x,hx,rfl⟩
      exact (mem_marks.mp (List.mem_toFinset.mp (sub hx))).2

private def anchoredFenceFromMarkedPathExplicit_aux_point (H : SignedGraph V E) (x : State V) :
    Path (cover H) :=
  ⟨⟨0,fun _ ↦ x,Fin.elim0⟩,⟨Set.subset_univ _,fun i ↦ Fin.elim0 i⟩,fun _ _ _ ↦ (show ∀ i j : Fin 1, i = j by omega) _ _⟩

/- In the proof of Lemma K.7, assume (F) for contradiction. All departures follow M.
Each return and the intervening subpath project to a closed walk of sign −1 in H.
Lemma K.1 gives c vertex-disjoint unbalanced cycles, contradicting c > q. -/

open Flow.MarkedSegments in
private lemma anchoredFenceFromMarkedPathExplicit_aux_blocks (hM : MarkedPath H q d A Ω M)
    (hb : 2 ≤ b₀) (hr : 2 ≤ r₀) (hF : NoFence H A r₀ b₀)
    {c : ℕ} (hc : q < c)
    (n : ℕ) (hn : 2 * u q (s₀ b₀ r₀) c ≤ n) (hz : 16*c*z (s₀ b₀ r₀) ≤ n)
    (hk : 1+c+c^2*cDense (s₀ b₀ r₀) n (1/(2*c)) ≤ k)
    (L : Fin k → List (Flow.State V))
    (blocks : ∀ i, Block A n (L i) ∧ Flow.Trail (rounding_aux_dart hM.loopless) Finset.univ (L i))
    (dis : Pairwise fun i j ↦ Disjoint (Flow.used (L i)) (Flow.used (L j))) : False := by
  choose R free start stop sub S inside marks using fun i ↦
    anchoredFenceFromMarkedPathExplicit_aux_block hM.loopless (L i) (blocks i).1 (blocks i).2
  have sep : Pairwise fun i j ↦ DisjointOver (R i).states (R j).states :=
    fun i j ne ↦ Set.disjoint_left.mpr fun _ a b ↦ Finset.disjoint_left.mp (dis ne) (sub i a) (sub j b)
  have cong (x : Fin k → State V) (hx : ∀ i, x i ∈ (R i).states) :
      CongestionAtMost (fun i ↦ anchoredFenceFromMarkedPathExplicit_aux_point H (x i)) 4 := by
    intro v
    refine le_trans (Set.ncard_le_one_iff_subsingleton.mpr ?_) (by decide)
    rintro ⟨i,a⟩ hi ⟨j,b⟩ hj
    have eq : i = j := by
      by_contra ne
      exact Set.disjoint_left.mp (sep ne) ⟨x i,hx i,show (x i).1 = v from hi⟩ ⟨x j,hx j,hj⟩
    subst j
    exact congrArg (Sigma.mk i) (show a = b by
      have a' : a.val < 0+1 := a.isLt
      have b' : b.val < 0+1 := b.isLt
      omega)
  exact anchoredFenceFromMarkedPathExplicit_aux_force hM hb hr hF hc n hn hz hk R
    ⟨free,sep,(fun i ↦ anchoredFenceFromMarkedPathExplicit_aux_point H (R i).first),
      (fun i ↦ anchoredFenceFromMarkedPathExplicit_aux_point H (R i).last),
      fun i ↦ ⟨start i,rfl,rfl,stop i⟩,
      cong (fun i ↦ (R i).first) (fun i ↦ Set.mem_range_self 0),
      cong (fun i ↦ (R i).last) (fun i ↦ Set.mem_range_self (Fin.last _))⟩ S inside marks

private lemma anchoredFenceFromMarkedPathExplicit_aux_positive (s : ℕ) : 0 < z s := by
  unfold z fenceK
  dsimp only
  exact Nat.add_pos_left (Nat.mul_pos (by omega) (Nat.factorial_pos _)) _

/-- Lemma K.7 (A fence from disjoint segments of marks). Under (M), for c > q and d ≥ νn,
a mate-free subgraph of Γ_H contains an (r₀,b₀)-fence with anchoring congestion at most ten. -/
theorem anchoredFenceFromMarkedPathExplicit (hM : MarkedPath H q d A Ω M)
    (hb : 2 ≤ b₀) (hr : 2 ≤ r₀) (c : ℕ) (hc : q < c) :
    let s := s₀ b₀ r₀
    let n := max (2 * u q s c) (16 * c * z s)
    let cBar := cDense s n (1 / (2 * (c : ℝ)))
    let ν := 1 + c + c^2 * cBar
    ν * n ≤ d → HasAnchoredFence (cover H) A r₀ b₀ 10 := by
  intro s n cBar ν size
  by_contra hF
  have pos : 0 < n := lt_of_lt_of_le (Nat.mul_pos (Nat.mul_pos (by decide) (by omega))
    (anchoredFenceFromMarkedPathExplicit_aux_positive s)) (le_max_right _ _)
  let L := anchoredFenceFromMarkedPathExplicit_aux_list M
  have marks : A ⊆ Flow.used L := fun _ hv ↦
    (anchoredFenceFromMarkedPathExplicit_aux_used M).mpr (hM.marked hv)
  have enough : ν * n ≤ (Flow.MarkedSegments.marks A L).length :=
    size.trans (hM.size.symm.trans_le (Flow.MarkedSegments.length_marks marks))
  obtain ⟨B, blocks, dis⟩ := Flow.MarkedSegments.intervals ν pos
    (anchoredFenceFromMarkedPathExplicit_aux_trail hM.loopless M hM.free) enough
  exact anchoredFenceFromMarkedPathExplicit_aux_blocks hM hb hr hF hc n (le_max_left _ _)
    (le_max_right _ _) le_rfl B (fun i ↦ ⟨(blocks i).1, (blocks i).2.1⟩) dis

end
end GroupOptimization.DeltaModularIP.Words
end
