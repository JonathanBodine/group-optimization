import GroupOptimization.DeltaModularIP.LabelsOfWordsAfterBoundedDeletion.AnchoredFenceFromDenseContacts
import GroupOptimization.DeltaModularIP.LabelsOfWordsAfterBoundedDeletion.Rounding
import GroupOptimization.DeltaModularIP.LabelsOfWordsAfterBoundedDeletion.SimultaneousRepresentativesHelpers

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

private def simultaneousRepresentatives_aux_drop (Ψ : Subgraph H) (B : Set V) :
    Subgraph H where
  states := {x ∈ Ψ.states | x.1 ∉ B}
  arc e x y := Ψ.arc e x y ∧ x.1 ∉ B ∧ y.1 ∉ B
  valid h := ⟨⟨(Ψ.valid h.1).1,h.2.1⟩,⟨(Ψ.valid h.1).2.1,h.2.2⟩,(Ψ.valid h.1).2.2⟩

omit [Fintype V] [Fintype E] in
private lemma simultaneousRepresentatives_aux_closed (hc : Ψ.MateClosed) (B : Set V) :
    (simultaneousRepresentatives_aux_drop Ψ B).MateClosed := by
  constructor
  · ext x
    constructor
    · rintro ⟨y,⟨hy,hn⟩,rfl⟩
      exact ⟨hc.1 ▸ (show mate y ∈ mates Ψ.states from ⟨y,hy,rfl⟩),hn⟩
    · rintro ⟨hx,hn⟩
      rw [← hc.1] at hx
      obtain ⟨y,hy,rfl⟩ := hx
      exact ⟨y,⟨hy,hn⟩,rfl⟩
  · intro e x y
    exact ⟨fun h ↦ ⟨(hc.2 _ _ _).mp h.1,h.2.2,h.2.1⟩,
      fun h ↦ ⟨(hc.2 _ _ _).mpr h.1,h.2.2,h.2.1⟩⟩

private def simultaneousRepresentatives_aux_sub (S : Set (State V)) (B : Set V) :=
  {x ∈ S | x.1 ∉ B}

omit [Fintype E] in
private lemma simultaneousRepresentatives_aux_heads {S : Set (State V)} (h : HasHeads H A S)
    (B : Set V) : HasHeads H A (simultaneousRepresentatives_aux_sub S B) := by
  obtain ⟨P,ends,hp⟩ := h
  let f : simultaneousRepresentatives_aux_sub S B → S := fun x ↦ ⟨x.val,x.property.1⟩
  exact ⟨fun x ↦ P (f x),fun x ↦ ends _,simultaneousRepresentatives_aux_cong hp
    (show Function.Injective f from fun _ _ e ↦ Subtype.ext (congrArg (fun x : S ↦ x.val) e))⟩

omit [Fintype V] [Fintype E] in
private lemma simultaneousRepresentatives_aux_avoid {S : Set (State V)}
    {P : Fin n → Path Ψ} (hl : Linkage P S (mates S)) (R : Path Ψ)
    (hs : ¬ Dense P (1/2) R) {m : ℕ} (hm : 2*m ≤ n) :
    ∃ T : Fin m → Path (simultaneousRepresentatives_aux_drop Ψ R.vertices),
      Linkage T (simultaneousRepresentatives_aux_sub S R.vertices)
        (mates (simultaneousRepresentatives_aux_sub S R.vertices)) := by
  let Z := {i | ¬ DisjointOver (P i).states R.states}
  have lt : 2 * Z.ncard < n := by
    have h : (Z.ncard : ℝ) < (1/2) * (n : ℝ) := lt_of_not_ge hs
    exact_mod_cast (show (2:ℝ)*Z.ncard < n by linarith)
  have le : Fintype.card (Fin m) ≤ Fintype.card (↥(Zᶜ : Set (Fin n))) := by
    rw [Fintype.card_fin, Set.fintypeCard_eq_ncard, Set.ncard_compl, Nat.card_fin]
    omega
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le le
  let g := fun i ↦ (f i).val
  have safe (i) (x) (hx : x ∈ (P (g i)).states) : x.1 ∉ R.vertices := by
    have dis : DisjointOver (P (g i)).states R.states := not_not.mp (f i).property
    exact Set.disjoint_left.mp dis ⟨x,hx,rfl⟩
  let T : Fin m → Path (simultaneousRepresentatives_aux_drop Ψ R.vertices) := fun i ↦
    ⟨(P (g i)).toWalk,
     ⟨fun _ h ↦ ⟨(P _).inside.1 h, safe i _ h⟩,fun j ↦
       ⟨(P (g i)).inside.2 j,safe i _ (Set.mem_range_self j.castSucc),
        safe i _ (Set.mem_range_self j.succ)⟩⟩, (P _).simple⟩
  refine ⟨T, fun i ↦ ⟨⟨(hl.1 _).1,safe i _ (Set.mem_range_self 0)⟩,?_⟩,
    fun _ _ h ↦ hl.2 (fun e ↦ h (f.injective (Subtype.ext e)))⟩
  obtain ⟨x,hx,e⟩ := (hl.1 (g i)).2
  have last : (P (g i)).last.1 ∉ R.vertices := safe i _ (Set.mem_range_self (Fin.last _))
  rw [← e] at last
  exact ⟨x,⟨hx,last⟩,e⟩

private def simultaneousRepresentatives_aux_restore {B : Set V}
    (P : Path (simultaneousRepresentatives_aux_drop Ψ B)) : Path Ψ :=
  ⟨P.toWalk,⟨fun _ h ↦ (P.inside.1 h).1,fun i ↦ (P.inside.2 i).1⟩,P.simple⟩

private lemma simultaneousRepresentatives_aux_sparse {j : ℕ} (hM : MarkedPath H q d A Ω M)
    (hb : 2 ≤ b₀) (hr : 2 ≤ r₀) (hF : NoFence H A r₀ b₀) (hc : Ψ.MateClosed)
    (S : Fin j → Set (State V)) (hS : ∀ i, S i ⊆ Ψ.states ∧ MateFree (S i))
    {R : Fin k → Path Ψ} (refs : References A R)
    (P : Fin j → Fin n → Path Ψ) (light : ∀ i, Lightest R (S i) (P i))
    (hn : 16 * z (s₀ b₀ r₀) ≤ n)
    (hk : j * cDense (s₀ b₀ r₀) n (1/2) < k) :
    ∃ r, ∀ i, ¬ Dense (P i) (1/2) (R r) := by
  let Z := fun i ↦ {r | Dense (P i) (1/2) (R r)}
  have le (i) : (Z i).ncard ≤ cDense (s₀ b₀ r₀) n (1/2) := by
    by_contra! h
    have order : 8 * (z (s₀ b₀ r₀) : ℝ) / (1/2) ≤ n := by
      have : (16:ℝ) * z (s₀ b₀ r₀) ≤ n := by exact_mod_cast hn
      linarith
    let D : DenseContacts H q d b₀ r₀ n k (1/2) :=
      ⟨A,Ω,M,hM,⟨hb,hr⟩,by norm_num,order,Ψ,hc,S i,hS i,R,refs,P i,light i,h⟩
    exact simultaneousRepresentatives_aux_no hF (anchoredFenceFromDenseContacts D)
  let U := Finset.univ.biUnion fun i ↦ (Z i).toFinset
  have card : U.card < (Finset.univ : Finset (Fin k)).card := by
    refine Finset.card_biUnion_le.trans_lt ((Finset.sum_le_sum
      (fun i _ ↦ (Set.ncard_eq_toFinset_card' (Z i)).symm.trans_le (le i))).trans_lt ?_)
    simpa using hk
  obtain ⟨r,_,h⟩ := Finset.exists_mem_notMem_of_card_lt_card card
  exact ⟨r,fun i hi ↦ h (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Set.mem_toFinset.mpr hi⟩)⟩

/-- Lemma K.6 (Simultaneous representatives). Under (M) and (F), linkages of order
u_j and heads of congestion four for each of the j sets give one mate-free path
per set, pairwise disjoint over H. -/
theorem simultaneousRepresentatives (hM : MarkedPath H q d A Ω M)
    (hb : 2 ≤ b₀) (hr : 2 ≤ r₀) (hF : NoFence H A r₀ b₀) (j : ℕ) (hj : 1 ≤ j)
    (Ψ : Subgraph H) (hΨ : Ψ.MateClosed) (S : Fin j → Set (State V))
    (hS : ∀ i, S i ⊆ Ψ.states ∧ MateFree (S i))
    (hlink : ∀ i, ∃ P : Fin (u q (s₀ b₀ r₀) j) → Path Ψ, Linkage P (S i) (mates (S i)))
    (hheads : ∀ i, HasHeads H A (S i)) :
    ∃ T : Fin j → Path Ψ, (∀ i, Representative (T i) (S i)) ∧
      Pairwise fun i j ↦ DisjointOver (T i).states (T j).states := by
  induction j generalizing Ψ with
  | zero => omega
  | succ j ih =>
    obtain ⟨k,R,count,rep,dis⟩ := rounding hM Ψ hΨ (S 0) (hS 0).1 (hS 0).2 (hlink 0)
    cases j with
    | zero =>
      rw [u] at count
      let r : Fin k := ⟨0,by omega⟩
      exact ⟨fun _ ↦ R r,fun i ↦ by rw [show i = 0 by omega]; exact rep r,
        fun i j h ↦ (h (by omega)).elim⟩
    | succ j =>
      let s := s₀ b₀ r₀
      let m := u q s (j+1)
      let n := max (2*m) (16*z s)
      let c := cDense s n (1/2)
      have bound : u q s (j+2) = max n (q + 2*((j+1)*c + 1)) := by rw [u]
      have le : n ≤ u q s (j+2) := (le_max_left _ _).trans_eq bound.symm
      have large : (j+1)*c < k := by
        have h : q + 2*((j+1)*c + 1) ≤ 2*k+q :=
          (le_max_right n _).trans (bound.symm.trans_le count)
        omega
      have refs := simultaneousRepresentatives_aux_refs (hheads 0) rep dis
      choose P light using fun i : Fin (j+1) ↦
        simultaneousRepresentatives_aux_light R le (hlink i.succ)
      obtain ⟨r,hr⟩ := simultaneousRepresentatives_aux_sparse hM hb hr hF hΨ
        (fun i : Fin (j+1) ↦ S i.succ) (fun i ↦ hS i.succ) refs P light
        (le_max_right _ _) large
      let B := (R r).vertices
      let Ψ' := simultaneousRepresentatives_aux_drop Ψ B
      let S' := fun i : Fin (j+1) ↦ simultaneousRepresentatives_aux_sub (S i.succ) B
      have good (i) : S' i ⊆ Ψ'.states ∧ MateFree (S' i) :=
        ⟨fun _ h ↦ ⟨(hS _).1 h.1,h.2⟩,
          fun _ hx _ hy ↦ (hS i.succ).2 hx.1 hy.1⟩
      have link (i) : ∃ Q : Fin m → Path Ψ', Linkage Q (S' i) (mates (S' i)) :=
        simultaneousRepresentatives_aux_avoid (light i).1 (R r) (hr i) (le_max_left _ _)
      obtain ⟨T,ht,dt⟩ := ih (by omega) Ψ' (simultaneousRepresentatives_aux_closed hΨ B)
        S' good link (fun i ↦ simultaneousRepresentatives_aux_heads (hheads i.succ) B)
      let Q := fun i ↦ simultaneousRepresentatives_aux_restore (T i)
      have sep (i) : DisjointOver (R r).states (Q i).states := by
        apply Set.disjoint_left.mpr
        rintro _ hx ⟨x,hx',rfl⟩
        exact ((T i).inside.1 hx').2 hx
      refine ⟨Fin.cons (R r) Q,?_,?_⟩
      · intro i
        cases i using Fin.cases with
        | zero => exact rep r
        | succ i =>
          rw [Fin.cons_succ]
          obtain ⟨hf,hx,y,hy,eq⟩ := ht i
          exact ⟨hf,hx.1,y,hy.1,eq⟩
      · intro i l h
        cases i using Fin.cases <;> cases l using Fin.cases <;>
          simp only [Fin.cons_zero,Fin.cons_succ]
        · exact (h rfl).elim
        · exact sep _
        · exact Disjoint.symm (sep _)
        · exact dt (fun eq ↦ h (congrArg Fin.succ eq))

end
end GroupOptimization.DeltaModularIP.Words
end
