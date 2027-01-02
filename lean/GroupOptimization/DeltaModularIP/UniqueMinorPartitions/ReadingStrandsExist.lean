import GroupOptimization.DeltaModularIP.Shared.Segments.Layout
import GroupOptimization.DeltaModularIP.UniqueMinorPartitions.PathsAcrossStrandCutHelpers

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Function Matrix Module
open scoped Classical
open UniqueMinor

section

open Shared

/-- Move each switch to the gap just after the last retained row on its left.
Strict comparisons of the new switches lift to strict comparisons of the old ones. -/
private theorem readingStrandsExist_aux_tight {R C K : Type} [Fintype R]
    {N : ℕ} {A : Matrix R C (ZMod 2)} (L : Strands A K N)
    (agree : ∀ a b,
      let common := {c | L.Contact a c ∧ L.Contact b c}
      (∀ i ∈ common, ∀ j ∈ common, L.gap a i < L.gap a j → L.gap b i ≤ L.gap b j) ∨
      (∀ i ∈ common, ∀ j ∈ common, L.gap a i < L.gap a j → L.gap b j ≤ L.gap b i)) :
    ∃ M : Strands A K (N+1), Uncrossed M ∧ M.strand = L.strand ∧
      ∀ i, (M.pos i).val = (L.pos i).val := by
  choose gap read last using fun a c ↦ Track.cutAt {i | L.strand i = a}
    (fun i ↦ (L.pos i).val) (fun i ↦ A i c) (L.initial a c) (N+1) (fun i ↦ (L.pos i).isLt)
      (by
        intro i hi j hj le ne eq
        exact ne ((L.values a i c hi).mpr (lt_of_le_of_lt le ((L.values a j c hj).mp eq))))
  let M : Strands A K (N+1) :=
    ⟨L.strand,fun i ↦ (L.pos i).castSucc,gap,L.initial,
      fun i j same eq ↦ L.distinct i j same (Fin.castSucc_injective _ eq),
      fun a i c hi ↦ read a c i hi⟩
  have test (a i c) (h : M.strand i = a) :
      M.pos i < M.gap a c ↔ L.pos i < L.gap a c :=
    (M.values a i c h).symm.trans (L.values a i c h)
  have hit (a c) (h : M.Contact a c) : L.Contact a c := by
    obtain ⟨⟨i,hi,lo⟩,j,hj,up⟩ := h
    exact ⟨⟨i,hi,(test a i c hi).mp lo⟩,j,hj,le_of_not_gt
      fun lt ↦ up.not_gt ((test a j c hj).mpr lt)⟩
  have mono (a i j) (hj : M.Contact a j) (lt : M.gap a i < M.gap a j) :
      L.gap a i < L.gap a j := by
    obtain ⟨x,hx,e⟩ := last a j hj.1
    change (gap a i).val < (gap a j).val at lt
    have left : M.pos x < M.gap a j := Nat.lt_of_succ_le e.le
    have right : ¬ M.pos x < M.gap a i :=
      Nat.not_lt_of_ge (show (gap a i).val ≤ (L.pos x).val by omega)
    exact lt_of_le_of_lt (le_of_not_gt fun h ↦ right ((test a x i hx).mpr h))
      ((test a x j hx).mp left)
  refine ⟨M,⟨fun a c h ↦ last a c h.1,?_⟩,rfl,fun _ ↦ rfl⟩
  intro a b
  rcases agree a b with inc|dec
  · left
    intro i hi j hj lt
    exact le_of_not_gt fun rev ↦ (inc i ⟨hit _ _ hi.1,hit _ _ hi.2⟩
      j ⟨hit _ _ hj.1,hit _ _ hj.2⟩ (mono _ _ _ hj.1 lt)).not_gt (mono _ _ _ hi.2 rev)
  right
  intro i hi j hj lt
  exact le_of_not_gt fun rev ↦ (dec i ⟨hit _ _ hi.1,hit _ _ hi.2⟩
    j ⟨hit _ _ hj.1,hit _ _ hj.2⟩ (mono _ _ _ hj.1 lt)).not_gt (mono _ _ _ hj.2 rev)

/-- Lemma D.42, Step 1 (Strands of readings, T1–T2). Twice the bound of Lemma D.33
suffices for an uncrossed partition in which the readings of each site are consecutive
on one strand and neighboring sites lie on different strands. -/
theorem readingStrandsExist {h kTr n : ℕ} {S T : Type} [Fintype S] [Fintype T]
    (_hh : 1 ≤ h) (_tr : StrandBound h kTr) (P : PathData n S T)
    (_hn : 3 ≤ n) (_hP : AdmissiblePath h P) :
    ∃ (K : Type) (_ : Fintype K) (N : ℕ) (L : Strands (readingArray P) K N),
      Fintype.card K ≤ 2 * kTr ∧ ReadingStrands L := by
  obtain _ | d := n
  · omega
  let r := kTr^(d+1)+1
  let B := P.array (Prod.fst : Fin (d+1) × Fin r → _) (Prod.fst : Fin d × Fin (r+1) → _)
    (fun i ↦ 2*(i.2.val : ℤ)+1) (fun j ↦ 2*(j.2.val : ℤ))
  obtain ⟨K,inst,N,L,size,unc⟩ := _tr B ⟨_hP.1.1,_hP.1.2.1,_hP.1.2.2 _ _ _ _⟩
  have path : Timed.path (d := d) (asTimed P) := by
    intro i j
    change P.jump i j = _
    rw [_hP.2]
    simp [Ψ, Fin.ext_iff]
  have e : Segments.rounds (asTimed P) r = asChart B := by
    unfold Segments.rounds Timed.table asChart
    congr 1
    funext i j
    simp [Timed.reading,asTimed,B,Data.array,Data.A₁]
  let M : Track.Plan (Segments.rounds (asTimed P) r) K N :=
    ⟨L.strand,L.pos,L.gap,L.initial,L.distinct,fun a i j h ↦ by
      rw [e]; exact L.values a i j h⟩
  obtain ⟨u,v,lt,same⟩ := Segments.common size M.place
  have sep := Segments.separated M u v path lt same
  let row := Segments.side (n := d) u v
  let col := fun j : Fin d ↦ (j,v.castSucc)
  let place := fun x : Reading (d+1) ↦ (L.strand (x.1,u),Segments.parity x.1)
  have atPlace (x : Reading (d+1)) : L.strand (row x) = (place x).1 := by
    rcases x with ⟨i,_|_⟩
    · rfl
    exact (same i).symm
  have entries (x : Reading (d+1)) (j : Fin d) :
      readingArray P x j = B.A (row x) (col j) := by
    have h := (Segments.earlyLate (asTimed P) u v lt).1 x j
    rw [e] at h
    exact h.symm
  let F : Strands (readingArray P) (K × Fin 2) N :=
    ⟨place,L.pos ∘ row,fun a j ↦ L.gap a.1 (col j),fun a j ↦ L.initial a.1 (col j),
      by
        intro x y eq pos
        have he := L.distinct _ _ ((atPlace x).trans
          ((congrArg Prod.fst eq).trans (atPlace y).symm)) pos
        rcases x with ⟨i,_|_⟩ <;> rcases y with ⟨j,_|_⟩ <;>
          simp [row,Segments.side,lt.ne,lt.ne.symm] at he ⊢ <;> assumption,
      fun a i j h ↦ by
        rw [entries]
        exact L.values _ _ _ ((atPlace i).trans (congrArg Prod.fst h))⟩
  have hit (a j) (h : F.Contact a j) : L.Contact a.1 (col j) := by
    obtain ⟨⟨i,hi,lo⟩,l,hl,up⟩ := h
    exact ⟨⟨row i,(atPlace i).trans (congrArg Prod.fst hi),lo⟩,
      row l,(atPlace l).trans (congrArg Prod.fst hl),up⟩
  obtain ⟨G,good,pl,pos⟩ := readingStrandsExist_aux_tight F (by
    intro a b
    rcases unc.2 a.1 b.1 with inc|dec
    · exact .inl fun i hi j hj ↦ inc (col i) ⟨hit _ _ hi.1,hit _ _ hi.2⟩
        (col j) ⟨hit _ _ hj.1,hit _ _ hj.2⟩
    exact .inr fun i hi j hj ↦ dec (col i) ⟨hit _ _ hi.1,hit _ _ hi.2⟩
      (col j) ⟨hit _ _ hj.1,hit _ _ hj.2⟩)
  refine ⟨_,inferInstance,_,G,by simp only [Fintype.card_prod,Fintype.card_fin]; omega,good,?_,?_⟩
  · intro i
    rw [pl]
    refine ⟨rfl,?_⟩
    rintro ⟨j,b⟩ eq ⟨lo,hi⟩
    by_cases ne : i = j
    · subst j
      cases b <;> simp at lo hi <;> exact lo.not_ge hi.le
    obtain ⟨track,par⟩ := Prod.mk.inj eq.symm
    have s := sep i j ne par track
    simp only [Fin.lt_def,Fin.val_min,Fin.val_max,pos] at lo hi
    change Segments.separate (fun x ↦ (F.pos x).val) i j at s
    rcases s with s|s
    · exact hi.not_ge (max_le (s false b).le (s true b).le)
    · exact lo.not_ge (le_min (s b false).le (s b true).le)
  intro x y eq
  rw [pl] at eq
  have par : x.1.val % 2 = y.1.val % 2 := congrArg Fin.val (congrArg Prod.snd eq)
  omega

end
end GroupOptimization.DeltaModularIP
end
