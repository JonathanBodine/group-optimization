import GroupOptimization.DeltaModularIP.GraphicHostReduction.CoordinatesAtASeparation
import GroupOptimization.DeltaModularIP.GraphicHostReduction.FinalHost
import GroupOptimization.DeltaModularIP.SignedGraphsAndTransversals.Definitions

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Matrix GroupSFM.Machine ResiduePatterns GainGraphs
open scoped Classical
open SignedCycles

namespace graphicHostReduction_aux_construction

open GraphicHost Shared.Binary Finset

variable {m n : ℕ} {b : Block}

lemma ker_dual (S : TUBlocks n) :
    S.space true = Shared.Binary.dual (S.space false) := by
  ext x
  rw [mem_dual]
  change (overQ (S.M.fromRows S.P)).mulVecLin x = 0 ↔ _
  rw [mulVecLin_apply]
  constructor
  · intro hx y hy
    change y ∈ Submodule.span ℚ (Set.range (overQ (S.M.fromRows S.P)).row) at hy
    induction hy using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨i,rfl⟩ := hv
      exact congrFun hx i
    | zero => simp
    | add u v _ _ hu hv => rw [add_dotProduct,hu,hv,add_zero]
    | smul a u _ hu => rw [smul_dotProduct,hu,smul_zero]
  intro h
  exact funext fun i ↦ h _ (Submodule.subset_span ⟨i,rfl⟩)

private lemma spaces (S : TUBlocks n) (S' : TUBlocks (n+m))
    (e : ∀ x, x ∈ S.space true ↔ Fin.append x (0 : Fin m → ℚ) ∈ S'.space true) :
    HostSpaces S S' := by
  let R := (S'.space false).map (read ℚ (Fin.castAdd m))
  have dot (x : Fin n → ℚ) (y : Fin (n+m) → ℚ) :
      y ⬝ᵥ Fin.append x (0 : Fin m → ℚ) = (read ℚ (Fin.castAdd m) y) ⬝ᵥ x := by
    simp [read,dotProduct,Fin.sum_univ_add]
  have eq : Shared.Binary.dual (S.space false) = Shared.Binary.dual R := by
    ext x
    rw [← ker_dual,e,ker_dual,mem_dual,mem_dual]
    constructor
    · rintro h _ ⟨y,hy,rfl⟩
      exact (dot x y) ▸ h y hy
    intro h y hy
    rw [dot]
    exact h _ ⟨y,hy,rfl⟩
  have he : S.space false = R := by
    rw [← Shared.Binary.dual_dual (S.space false),eq,Shared.Binary.dual_dual]
  exact ⟨e,he,congrArg μ he⟩

private def exportSum (K : Configuration b) (x : Fin b.size → ℚ) :=
  ∑ j, overQ (K.site j).P *ᵥ fun f ↦ Fin.append x (0 : Fin K.newCols → ℚ) f.val

private def privateOK (K : Configuration b) (x : Fin b.size → ℚ) :=
  ∀ j, (fun f : (K.site j).F ↦ Fin.append x (0 : Fin K.newCols → ℚ) f.val) ∈ kernel (K.site j).M

private lemma total {H : Host m} (G : GraphicRealization H) (x : Fin H.d → ℚ) :
    ∑ v, (G.Υ *ᵥ x) v = 0 := by
  have column (i : Fin H.d) : ∑ v, G.Υ.col i v = 0 := by
    have eq := G.incidence (finalHost_aux_J H i)
    rw [finalHost_aux_unit,mulVec_single_one] at eq
    rw [eq]
    simp [GraphicHost.χ,Finset.sum_sub_distrib,Pi.single_apply]
  simp only [mulVec,dotProduct]
  rw [sum_comm]
  apply sum_eq_zero
  intro i _
  rw [← sum_mul]
  exact mul_eq_zero_of_left (column i) _

private lemma supports {H : Host m} (G : GraphicRealization H) (x : Fin H.d → ℚ)
    (off : ∀ v ∉ Set.range G.π, (G.Υ *ᵥ x) v = 0) :
    ∃ ξ : zeroSum m, x = H.ω ξ := by
  let y := G.Υ *ᵥ x
  let z := fun i ↦ y (G.π i)
  have eq : y = ∑ j, z j • Pi.single (G.π j) (1 : ℚ) := by
    ext v
    by_cases hv : v ∈ Set.range G.π
    · obtain ⟨j,rfl⟩ := hv
      simp [Pi.single_apply,z]
    have h (i) : v ≠ G.π i := fun e ↦ hv ⟨i,e.symm⟩
    simp [h,y,off v hv]
  have zero : z ∈ zeroSum m := by
    change ∑ j, z j = 0
    have h : ∑ v, y v = 0 := total G x
    rw [eq] at h
    simp only [Finset.sum_apply,Pi.smul_apply] at h
    rw [sum_comm] at h
    simpa [Pi.single_apply] using h
  refine ⟨⟨z,zero⟩,G.injective ?_⟩
  rw [mulVecLin_apply,mulVecLin_apply,G.traces]
  exact eq

private lemma recover (K : Configuration b) (G : GraphicRealization K.H) (x : Fin b.size → ℚ) :
    (x ∈ kernel b.M ↔ privateOK K x ∧
      ∀ v ∉ Set.range G.π, (G.Υ *ᵥ exportSum K x) v = 0) ∧
    (x ∈ kernel b.M → overQ b.P *ᵥ x =
      ∑ j, (G.Υ *ᵥ exportSum K x) (G.π j) • b.terminal j) := by
  have key (hx : x ∈ kernel b.M) : ∃ ξ : zeroSum b.m, privateOK K x ∧
      G.Υ *ᵥ exportSum K x = ∑ j, ξ.val j • Pi.single (G.π j) (1 : ℚ) ∧
      overQ b.P *ᵥ x = ∑ j, ξ.val j • b.terminal j := by
    let ξ : zeroSum b.m := ⟨_,firstConfiguration_aux_traces b x⟩
    have inK : (x,ξ) ∈ b.allowedPairs := by
      apply (firstConfiguration_aux_relation b x ξ).mpr
      rw [← (firstConfiguration_aux_Ainfo b).2.2] at hx
      exact ⟨hx,rfl⟩
    obtain ⟨priv,eq⟩ := (K.recovers x ξ).mpr inK
    refine ⟨ξ,priv,?_,inK.2⟩
    change exportSum K x = K.H.ω ξ at eq
    rw [eq,G.traces]
  constructor
  · constructor
    · intro h
      obtain ⟨ξ,priv,eq,_⟩ := key h
      refine ⟨priv,fun v hv ↦ ?_⟩
      have ne (i) : v ≠ G.π i := fun e ↦ hv ⟨i,e.symm⟩
      rw [eq]
      simp [ne]
    rintro ⟨priv,off⟩
    obtain ⟨ξ,eq⟩ := supports G _ off
    exact ((K.recovers x ξ).mp ⟨priv,eq⟩).1
  intro h
  obtain ⟨ξ,_,eq,trace⟩ := key h
  rw [trace,eq]
  simp [Pi.single_apply]

open GroupSFM Module

private def pick (H : Host m) (k : ℕ) : Finset (Fin H.h) :=
  findingSeparations_aux_first (overQ H.C) k (findingSeparations_aux_list (overQ H.C))

private def hit (H : Host m) (k : ℕ) := Separation (overQ H.C) k (pick H k)

private lemma result (H : Host m) (k : ℕ) :
    findingSeparations_aux_result (overQ H.C) k =
      .pair (.bit (decide (hit H k))) (if hit H k then .mask (pick H k) else .bit false) := by
  by_cases h : hit H k <;> simp only [hit,pick] at h <;>
    simp [findingSeparations_aux_result,hit,pick,h,GroupConstrainedIP.withResult,
      GroupConstrainedIP.noResult]

private lemma miss (H : Host m) (k : ℕ) (hk : k ≤ 2) (prior : NoneBelow (overQ H.C) k)
    (h : ¬ hit H k) : NoneBelow (overQ H.C) (k+1) := by
  intro l hl
  rcases lt_or_eq_of_le (Nat.le_of_lt_succ hl) with lt|rfl
  · exact prior l lt
  have distinct : Function.Injective (overQ H.C).col := by
    intro i j eq
    by_contra ne
    exact H.simple ne ⟨absorption_aux_nz,absorption_aux_nz,1,by rw [one_smul,eq]⟩
  have correct := findingSeparations_aux_correct (overQ H.C) distinct hk prior
  dsimp only at correct
  rw [result] at correct
  rcases correct with ok|⟨X,eq,_⟩
  · exact ok.2
  simp [GroupConstrainedIP.withResult,h] at eq

private def shore (H : Host m) (k : ℕ) : Finset (Fin H.h) :=
  if SpansAnchors H (pick H k) then (pick H k)ᶜ else pick H k

private lemma orient (K : Configuration b) (k : ℕ) (hk : LeastSeparation K.H k (pick K.H k)) :
    LeastSeparation K.H k (shore K.H k) ∧ SpansAnchors K.H (shore K.H k)ᶜ := by
  obtain ⟨_,_,_,exec⟩ := coordinatesAtASeparation
  have split := (exec K k _ hk).1
  unfold shore
  split
  · rename_i h
    refine ⟨⟨hk.1,?_,hk.2.2⟩,by rwa [compl_compl]⟩
    rw [Separation,compl_compl,inf_comm]
    exact ⟨hk.2.1.1,hk.2.1.2.2,hk.2.1.2.1⟩
  rename_i h
  exact ⟨hk,by_contra fun hn ↦ h (split.mpr hn)⟩

private def pivot (K : Configuration b) (k : ℕ) (hk : LeastSeparation K.H k (pick K.H k)) :
    Configuration b :=
  let a := orient K k hk
  let D := coordinatesAtASeparation_aux_coordinates (H := K.H) (X := shore K.H k)
    (ν := k) a.1.2.1.1
  let η := coordinatesAtASeparation_aux_sign D
  absorption_aux_K K D η (coordinatesAtASeparation_aux_correct K a.1 D) a.1 a.2

private lemma pivot_bounds (K : Configuration b) (k : ℕ) (hk : LeastSeparation K.H k (pick K.H k)) :
    let J := pivot K k hk
    J.H.d < K.H.d ∧ J.H.h ≤ K.H.h + 2 ∧ J.newCols ≤ K.newCols + K.H.h := by
  have a := orient K k hk
  have dim : finrank ℚ (shared K.H (shore K.H k)) = k := a.1.2.1.1
  let D := coordinatesAtASeparation_aux_coordinates dim
  let η := coordinatesAtASeparation_aux_sign D
  have sp := coordinatesAtASeparation_aux_correct K a.1 D
  obtain ⟨_,lt,le⟩ := absorption_aux_bounds D η sp dim a.2 a.1
  exact ⟨lt,le,Nat.add_le_add_left ((card_le_univ (shore K.H k)).trans_eq (Fintype.card_fin _)) _⟩

section

variable {Ω : Type} {E : Env Ω} {B : Ω → Block} {K : ∀ u, Configuration (B u)} {k : Ω → ℕ}

private lemma search_program (hc : SP E (fun u ↦ (K u).encode)) (hi : SP E (fun u ↦ .idx (k u))) :
    SP E (fun u ↦ .pair (.bit (decide (hit (K u).H (k u))))
      (if hit (K u).H (k u) then .mask (pick (K u).H (k u)) else .bit false)) := by
  have a : SP E (fun u ↦ .mat (overQ (K u).H.C)) := hc.snd.fst.snd.fst
  exact (findingSeparations_aux_searchProgram a hc.snd.fst.fst hi).congr fun _ ↦ result _ _

private lemma pivot_program (hk : ∀ u, LeastSeparation (K u).H (k u) (pick (K u).H (k u)))
    (hc : SP E (fun u ↦ (K u).encode)) (hx : SP E (fun u ↦ .mask (pick (K u).H (k u)))) :
    SP E (fun u ↦ (pivot (K u) (k u) (hk u)).encode) := by
  have ha := coordinatesAtASeparation_aux_anchorRun (H := fun u ↦ (K u).H) hc.snd.fst hx
  have hs : SP E (fun u ↦ .mask (shore (K u).H (k u))) := by
    refine (ha.ite hx.findingSeparation_aux_otherShore hx).congr fun u ↦ ?_
    unfold shore
    split <;> rfl
  have least := fun u ↦ (orient (K u) _ (hk u)).1
  have hy := fun u ↦ (orient (K u) _ (hk u)).2
  have dim : ∀ u, finrank ℚ (shared (K u).H (shore (K u).H (k u))) = k u :=
    fun u ↦ (least u).2.1.1
  let D := fun u ↦ coordinatesAtASeparation_aux_coordinates (dim u)
  let η := fun u ↦ coordinatesAtASeparation_aux_sign (D u)
  have sep : ∀ u, (D u).Separator (η u) := fun u ↦ coordinatesAtASeparation_aux_correct
    (K u) (least u) (D u)
  have hd := coordinatesAtASeparation_aux_program dim hc.snd.fst hs
  exact absorption_aux_program (K := K) (D := D) (η := η) sep least hy hc hs hd

end

private def scan (K : Configuration b) :
    (t k : ℕ) → k + t = 3 → NoneBelow (overQ K.H.C) k → Configuration b
  | 0, _, _, _ => K
  | t+1, k, len, prior =>
    if h : hit K.H k then pivot K k ⟨by omega,h,prior⟩
    else scan K t (k+1) (by omega) (miss K.H k (by omega) prior h)

private lemma scan_bounds (K : Configuration b) (t k : ℕ) (len : k+t=3)
    (prior : NoneBelow (overQ K.H.C) k) :
    let J := scan K t k len prior
    (J.H.d < K.H.d ∨ J = K ∧ NoneBelow (overQ K.H.C) 3) ∧
      J.H.h ≤ K.H.h + 2 ∧ J.newCols ≤ K.newCols + K.H.h := by
  induction t generalizing k with
  | zero =>
    have eq : k = 3 := by omega
    subst k
    exact ⟨.inr ⟨rfl,prior⟩,Nat.le_add_right _ _,Nat.le_add_right _ _⟩
  | succ t ih =>
    dsimp only [scan]
    split
    · rename_i h
      obtain ⟨lt,le,hc⟩ := pivot_bounds K k ⟨by omega,h,prior⟩
      exact ⟨.inl lt,le,hc⟩
    exact ih _ _ _

set_option maxHeartbeats 1000000 in
private lemma scan_program {Ω : Type} {E : Env Ω} {B : Ω → Block} {K : ∀ u, Configuration (B u)}
    (t k : ℕ) (len : k+t=3) (prior : ∀ u, NoneBelow (overQ (K u).H.C) k)
    (hc : SP E (fun u ↦ (K u).encode)) (hi : SP E (fun _ ↦ .idx k)) :
    SP E (fun u ↦ (scan (K u) t k len (prior u)).encode) := by
  induction t generalizing Ω k with
  | zero => exact hc
  | succ t ih =>
    let ok := fun u ↦ hit (K u).H k
    have h := search_program hc hi
    apply h.fst.branch
    · let l := E.on_lift ok
      have hx : SP (E.on ok) (fun i ↦ .mask (pick (K i.val).H k)) := by
        exact (h.snd.pull l).congr fun i ↦ ite_eq_left i.property
      have least : ∀ i : {u // ok u}, LeastSeparation (K i.val).H k (pick (K i.val).H k) :=
        fun i ↦ ⟨by omega,i.property,prior i.val⟩
      have prog := pivot_program (Ω := {u // ok u}) (E := E.on ok)
        (B := fun i ↦ B i.val) (K := fun i ↦ K i.val) (k := fun _ ↦ k) least (hc.pull l) hx
      refine prog.congr fun i ↦ ?_
      rw [scan,dite_eq_left i.property]
    let l := E.on_lift fun u ↦ ¬ ok u
    have more : ∀ i : {u // ¬ ok u}, NoneBelow (overQ (K i.val).H.C) (k+1) :=
      fun i ↦ miss _ _ (by omega) (prior i.val) i.property
    have prog := ih (Ω := {u // ¬ok u}) (E := E.on fun u ↦ ¬ok u)
      (B := fun i ↦ B i.val) (K := fun i ↦ K i.val) (k+1) (by omega) more (hc.pull l)
      ((hi.pull l).add (Run.one _))
    refine prog.congr fun i ↦ ?_
    rw [scan,dite_eq_right i.property]

private def step (K : Configuration b) :=
  scan K 3 0 rfl fun _ h ↦ (Nat.not_lt_zero _ h).elim

def state (K : Configuration b) : ℕ → Configuration b
  | 0 => K
  | i+1 => step (state K i)

private lemma bounds (K : Configuration b) (i : ℕ) :
    let J := state K i
    (J.H.d + i ≤ K.H.d ∨ NoneBelow (overQ J.H.C) 3) ∧
      J.H.d ≤ K.H.d ∧ J.H.h ≤ K.H.h + 2*i ∧
      J.newCols ≤ K.newCols + i * (K.H.h + 2*i) := by
  induction i with
  | zero => simp [state]
  | succ i ih =>
    rw [state]
    obtain ⟨stop,hd,hh,hc⟩ := ih
    have h : (step (state K i) |>.H.d) < (state K i).H.d ∨
        step (state K i) = state K i ∧ NoneBelow (overQ (state K i).H.C) 3 :=
      (scan_bounds (state K i) 3 0 rfl (fun _ h ↦ (Nat.not_lt_zero _ h).elim)).1
    have count := (scan_bounds (state K i) 3 0 rfl (fun _ h ↦ (Nat.not_lt_zero _ h).elim)).2
    change (step (state K i)).H.h ≤ _ ∧ (step (state K i)).newCols ≤ _ at count
    refine ⟨?_,?_,by omega,?_⟩
    · rcases h with lt|⟨e,final⟩
      · rcases stop with active|final
        · left; omega
        right
        have unchanged : step (state K i) = state K i := by
          have a : ¬hit (state K i).H 0 := final 0 (by decide) _
          have b : ¬hit (state K i).H 1 := final 1 (by decide) _
          have c : ¬hit (state K i).H 2 := final 2 (by decide) _
          simp [step,scan,a,b,c]
        rwa [unchanged]
      right
      rwa [e]
    · rcases h with lt|⟨e,_⟩
      · exact lt.le.trans hd
      rwa [e]
    rw [Nat.succ_mul]
    have := Nat.mul_le_mul_left i (show K.H.h + 2*i ≤ K.H.h + 2*(i+1) by omega)
    omega

private def last (K : Configuration b) := state K (K.H.d+1)

private lemma finished (K : Configuration b) : NoneBelow (overQ (last K).H.C) 3 :=
  (bounds K (K.H.d+1)).1.resolve_left (by omega)

private lemma site_count (K : Configuration b) : K.s ≤ b.size + K.newCols := by
  choose f mem using fun j ↦ (K.site j).nonempty
  have inj : Function.Injective f := by
    intro i j eq
    exact (K.partition (f i)).unique (mem i) (eq.symm ▸ mem j)
  simpa using Fintype.card_le_of_injective f inj

private lemma matrix_width {r c : ℕ} {M : Matrix (Fin r) (Fin c) ℤ}
    (hm : ∀ i j, M i j ∈ Set.range SignType.cast) : (Value.integerMatrix M).width ≤ 3 := by
  apply Value.mat_width (A := overQ M)
  intro i j
  change RationalTape.ratSize (M i j) ≤ 3
  obtain ⟨a,ha⟩ := hm i j
  rw [← ha]
  cases a <;> decide

private lemma width_bound (K : Configuration b) : K.encode.width ≤ 3 := by
  obtain ⟨hc,hs⟩ := absorption_aux_ternary K
  refine max_le (max_le (Nat.zero_le _) (Nat.zero_le _)) (max_le
    (max_le (Nat.zero_le _) (max_le (matrix_width hc) ?_)) ?_)
  · refine Finset.sup_le fun i _ ↦ Finset.sup_le fun j _ ↦ ?_
    dsimp only
    split
    · exact max_le (Nat.zero_le _) (Nat.zero_le _)
    exact Nat.zero_le _
  refine Finset.sup_le fun j _ ↦ ?_
  let F := K.site j
  let o := F.F.orderIsoOfFin rfl
  refine max_le (Finset.sup_le fun _ _ ↦ Nat.zero_le _)
    (max_le (matrix_width (M := F.M.submatrix id o) (fun i f ↦ (hs j).1 i (o f)))
      (max_le (Finset.sup_le fun _ _ ↦ Nat.zero_le _)
        (max_le (matrix_width (M := F.P.submatrix id o) (fun i f ↦ (hs j).2 i (o f)))
          (Finset.sup_le fun _ _ ↦ Nat.zero_le _))))

private lemma words_bound {Ω : Type} {N : Ω → ℕ} {B : Ω → Block} {K : ∀ u, Configuration (B u)}
    (hn : Time N (fun u ↦ (B u).size)) (hm : Time N (fun u ↦ (B u).m))
    (hd : Time N (fun u ↦ (K u).H.d)) (hh : Time N (fun u ↦ (K u).H.h))
    (he : Time N (fun u ↦ (K u).newCols)) : Time N (fun u ↦ (K u).encode.words) := by
  have hs := (hn.add he).mono fun u ↦ site_count (K u)
  refine WordCost.pair (WordCost.pair (hn.add (.const 1)) (he.add (.const 1)))
    (WordCost.pair (coordinatesAtASeparation_aux_words hm hd hh) (WordCost.vec hs ?_))
  exact absorption_aux_siteWords (Ω := Steps (fun u ↦ (K u).s))
    (H := fun i ↦ (K i.1).H) (F := fun i ↦ (K i.1).site i.2)
    ((hn.add he).pull Sigma.fst) (hd.pull Sigma.fst) (hh.pull Sigma.fst)

private lemma last_program {Ω : Type} {E : Env Ω} {B : Ω → Block}
    {K : ∀ u, Configuration (B u)} (hc : SP E (fun u ↦ (K u).encode)) :
    SP E (fun u ↦ (last (K u)).encode) := by
  let T := fun u ↦ (K u).H.d + 1
  have ha : SP E (fun u ↦ .mat (overQ (K u).H.C)) := hc.snd.fst.snd.fst
  have ct : SP E (fun u ↦ .idx (T u)) := ha.len.add (Run.one E)
  have hm : SP E (fun u ↦ .idx (B u).m) := hc.snd.fst.snd.snd.len
  let J := fun i : Steps T ↦ state (K i.1) i.2.val
  have store : Storage E T (fun u t ↦ (state (K u) t).encode) (fun _ _ _ ↦ True) := by
    refine ⟨?_,(Small.const 3).mono fun i ↦ width_bound (J i)⟩
    have ht := ct.idx_time.pull (Sigma.fst (β := fun u ↦ Fin (T u)))
    have hh := (hc.snd.fst.fst.idx_time.pull (Sigma.fst (β := fun u ↦ Fin (T u)))).add
      ((Small.const 2).mul ht)
    refine words_bound (K := J) (hc.fst.fst.idx_time.pull Sigma.fst) (hm.idx_time.pull Sigma.fst)
      (ht.mono fun i ↦ (bounds _ _).2.1.trans (Nat.le_succ _)) (hh.mono fun i ↦ ?_)
      (((hc.fst.snd.idx_time.pull Sigma.fst).add (ht.mul hh)).mono fun i ↦ ?_)
    · exact (bounds _ _).2.2.1.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ i.2.isLt.le) _)
    exact (bounds _ _).2.2.2.trans (Nat.add_le_add_left (Nat.mul_le_mul i.2.isLt.le
      (Nat.add_le_add_left (Nat.mul_le_mul_left _ i.2.isLt.le) _)) _)
  refine ct.loop hc store fun D _ _ hs _ ↦ ?_
  exact scan_program (K := J) 3 0 rfl (fun _ _ h ↦ (Nat.not_lt_zero _ h).elim) hs (Run.zero D)

private def reduced (b : Block) := last (firstConfiguration_aux_K b)

private lemma block_program {Ω : Type} {E : Env Ω} {B : Ω → Block}
    (quiet : ∀ i, E.oracle i = silent)
    (hs : SP E (fun u ↦ .pair (B u).S.input (.idx (B u).i.val))) :
    ∃ G : ∀ u, GraphicRealization (reduced (B u)).H,
      finalHost_aux_runs E (fun u ↦ start (E.src u))
        (fun u ↦ .pair (reduced (B u)).encode (G u).encode) := by
  let K := fun u ↦ reduced (B u)
  have hk : SP E (fun u ↦ (K u).encode) :=
    last_program (K := fun u ↦ firstConfiguration_aux_K (B u))
      (firstConfiguration_aux_program (b := B) hs)
  have seed : SP E (fun _ ↦ .pair (.idx 1) (.rat 1)) := (Run.one E).both (Run.oneQ E)
  have pre : SP E (fun u ↦ start (K u).H.input) := seed.both hk.snd.fst
  have size : Time E.N (fun u ↦ (K u).H.h + (K u).H.d + (B u).m) :=
    (hk.snd.fst.fst.idx_time.add hk.snd.fst.snd.fst.len.idx_time).add
      hk.snd.fst.snd.snd.len.idx_time
  have width : Time E.N (fun u ↦ (start (K u).H.input).width) := by
    refine (Small.const 3).mono fun u ↦ max_le (by decide) ?_
    exact (le_max_left _ _).trans ((le_max_right _ _).trans (width_bound (K u)))
  obtain ⟨p,d,e,exec⟩ := finalHost
  choose t out run free time bits ok using fun u ↦
    exec (K u) (finished (firstConfiguration_aux_K (B u)))
  choose G eq using ok
  refine ⟨G,finalHost_aux_both (finalHost_aux_seed quiet hk)
    (finalHost_aux_comp (finalHost_aux_seed quiet pre) ?_)⟩
  change finalHost_aux_runs E _ (fun u ↦ (G u).encode)
  rw [← show out = _ from funext eq]
  have cost := (size.add width).add (.const 2)
  exact ⟨p,t,run,free,(cost.pow d).mono time,((cost.pow e).mono bits).of_time⟩

section

variable {r : ℕ} {H : Host m} (G : GraphicRealization H)
    (ι : Fin G.v ↪ Fin r) (σ : Fin G.v → ℤˣ)

private def incident (T : Finset (Fin H.h)) : Finset (Fin G.v) :=
  T.image (G.Γ.tail ∘ G.e) ∪ T.image (G.Γ.head ∘ G.e)

private lemma incident_card {T : Finset (Fin H.h)}
    (ht : T.card ≤ 1 ∨ GraphicHost.Triangle H.C T) : (incident G T).card ≤ 3 := by
  rcases ht with small|tri
  · exact (card_union_le _ _).trans ((Nat.add_le_add (card_image_le.trans small)
      (card_image_le.trans small)).trans (by decide))
  obtain ⟨a,ha⟩ := G.triangles T tri
  have ends_in (c) (hc : c ∈ T) :
      G.Γ.tail (G.e c) ∈ ({a 0,a 1,a 2} : Finset _) ∧
      G.Γ.head (G.e c) ∈ ({a 0,a 1,a 2} : Finset _) := by
    have he : ends G.Γ (G.e c) ∈ ({s(a 0,a 1),s(a 1,a 2),s(a 2,a 0)} : Finset _) :=
      ha ▸ mem_image_of_mem (ends G.Γ ∘ G.e) hc
    simp only [ends,mem_insert,mem_singleton,Sym2.eq_iff] at he ⊢
    tauto
  refine le_trans (card_le_card (show incident G T ⊆ {a 0,a 1,a 2} from ?_)) card_le_three
  intro u hu
  rcases mem_union.mp hu with h|h
  · obtain ⟨c,hc,rfl⟩ := mem_image.mp h
    exact (ends_in c hc).1
  obtain ⟨c,hc,rfl⟩ := mem_image.mp h
  exact (ends_in c hc).2

private def labels (T : Finset (Fin H.h)) : TerminalList r where
  grounded := false
  sign := fun w ↦ if h : ∃ u ∈ incident G T, ι u = w then some (σ h.choose) else none

private lemma labels_sign (T : Finset (Fin H.h)) (w : Fin r) (ε : ℤˣ) :
    (labels G ι σ T).sign w = some ε ↔ ∃ u ∈ incident G T, ι u = w ∧ σ u = ε := by
  unfold labels
  dsimp only
  split
  · rename_i h
    constructor
    · exact fun eq ↦ ⟨h.choose,h.choose_spec.1,h.choose_spec.2,Option.some.inj eq⟩
    rintro ⟨u,_,hu,rfl⟩
    rw [ι.injective (h.choose_spec.2.trans hu.symm)]
  rename_i h
  exact ⟨by simp,fun ⟨u,hu,e,_⟩ ↦ (h ⟨u,hu,e⟩).elim⟩

private lemma labels_count {T : Finset (Fin H.h)}
    (ht : T.card ≤ 1 ∨ GraphicHost.Triangle H.C T) : terminalCount (labels G ι σ T) ≤ 3 := by
  simp only [terminalCount,labels,TerminalList.arity,Bool.false_eq_true,ite_false,add_zero]
  refine (card_le_card (show _ ⊆ (incident G T).image ι from ?_)).trans
    (card_image_le.trans (incident_card G ht))
  intro w hw
  have h := (mem_filter.mp hw).2
  split at h
  · rename_i ok
    exact mem_image.mpr ok
  contradiction

private def liftZ : Matrix (Fin G.v) (Fin H.d) ℤ :=
  Matrix.of fun v i ↦ (G.Υ v i).num

private lemma exactLift : overQ (liftZ G) = G.Υ := by
  ext v i
  have eq := G.incidence (finalHost_aux_J H i)
  rw [finalHost_aux_unit,mulVec_single_one] at eq
  change ((G.Υ.col i v).num : ℚ) = G.Υ.col i v
  rw [eq]
  simp only [GraphicHost.χ,Pi.sub_apply,Pi.single_apply]
  split_ifs <;> norm_num

private def vertexMap : Matrix (Fin r) (Fin G.v) ℤ :=
  Matrix.of fun w u ↦ signedUnit (ι u) (σ u) w

private def outputP {c : ℕ} (F : Site c H) := vertexMap G ι σ * liftZ G * F.P

private lemma lift_incidence (c : Fin H.h) :
    liftZ G *ᵥ H.C.col c =
      Pi.single (G.Γ.tail (G.e c)) 1 - Pi.single (G.Γ.head (G.e c)) 1 := by
  ext v
  apply Int.cast_injective (α := ℚ)
  have eq := G.incidence c
  rw [← exactLift] at eq
  simpa [mulVec,dotProduct,overQ,col,GraphicHost.χ,Pi.single_apply] using congrFun eq v

private lemma circuits {c : ℕ} (F : Site c H) (z) (hz : Circuit (kernel F.M) z) :
    outputP G ι σ F *ᵥ z = 0 ∨
      ∃ x ∈ (labels G ι σ F.T).entries, ∃ y ∈ (labels G ι σ F.T).entries,
        outputP G ι σ F *ᵥ z = x - y := by
  have good (u) (hu : u ∈ incident G F.T) :
      (vertexMap G ι σ).col u ∈ (labels G ι σ F.T).entries :=
    .inr ⟨ι u,σ u,(labels_sign G ι σ F.T _ _).mpr ⟨u,hu,rfl,rfl⟩,rfl⟩
  rw [outputP,← mulVec_mulVec,← mulVec_mulVec]
  rcases F.exports z hz with h|⟨a,ha,h⟩
  · exact .inl (by rw [h,mulVec_zero,mulVec_zero])
  right
  have ht := good (G.Γ.tail (G.e a)) (mem_union_left _ (mem_image_of_mem (G.Γ.tail ∘ G.e) ha))
  have hh := good (G.Γ.head (G.e a)) (mem_union_right _ (mem_image_of_mem (G.Γ.head ∘ G.e) ha))
  rcases h with h|h
  · exact ⟨_,ht,_,hh,by rw [h,lift_incidence,mulVec_sub,mulVec_single_one,mulVec_single_one]⟩
  exact ⟨_,hh,_,ht,by rw [h,mulVec_neg,lift_incidence,neg_sub,mulVec_sub,
    mulVec_single_one,mulVec_single_one]⟩

end

section

variable {r : ℕ} {K : Configuration b} (G : GraphicRealization K.H)
    (ι : Fin G.v ↪ Fin r) (σ : Fin G.v → ℤˣ)

private def coupling (x : Fin b.size → ℚ) : Fin r → ℚ :=
  ∑ j, overQ (outputP G ι σ (K.site j)) *ᵥ
    fun f ↦ Fin.append x (0 : Fin K.newCols → ℚ) f.val

private lemma coupling_eq (x : Fin b.size → ℚ) :
    coupling G ι σ x = overQ (vertexMap G ι σ) *ᵥ (G.Υ *ᵥ exportSum K x) := by
  rw [← exactLift,exportSum,mulVec_sum,mulVec_sum]
  apply sum_congr rfl
  intro j _
  have eq : overQ (outputP G ι σ (K.site j)) =
      overQ (vertexMap G ι σ) * overQ (liftZ G) * overQ (K.site j).P := by
    rw [outputP,overQ,Matrix.map_mul,Matrix.map_mul]
    rfl
  rw [eq,mulVec_mulVec,mulVec_mulVec]

private lemma coupling_at (x : Fin b.size → ℚ) (u : Fin G.v) :
    coupling G ι σ x (ι u) = (σ u : ℤ) * (G.Υ *ᵥ exportSum K x) u := by
  rw [coupling_eq]
  simp [vertexMap,overQ,mulVec,dotProduct,signedUnit,ite_mul]

private lemma coupling_off (x : Fin b.size → ℚ) (w : Fin r) (hw : w ∉ Set.range ι) :
    coupling G ι σ x w = 0 := by
  rw [coupling_eq]
  have h (i) : w ≠ ι i := fun e ↦ hw ⟨i,e.symm⟩
  simp [vertexMap,overQ,mulVec,dotProduct,signedUnit,h]

private lemma recover_sites (x : Fin b.size → ℚ) :
    x ∈ kernel b.M ↔ privateOK K x ∧
      ∀ u ∉ Set.range G.π, coupling G ι σ x (ι u) = 0 := by
  rw [(recover K G x).1]
  apply and_congr_right
  intro _
  refine forall_congr' fun u ↦ forall_congr' fun _ ↦ ?_
  rw [coupling_at,mul_eq_zero]
  simp

private lemma recover_coupling (x : Fin b.size → ℚ) (hx : x ∈ kernel b.M)
    (old : Fin b.S.v ↪ Fin r)
    (term : ∀ j u, ((vertexMap G ι σ (old u) (G.π j) : ℤ) : ℚ) = b.terminal j u) :
    ∀ u, coupling G ι σ x (old u) = (overQ b.P *ᵥ x) u := by
  intro u
  rw [coupling_eq,(recover K G x).2 hx,Finset.sum_apply]
  let y := G.Υ *ᵥ exportSum K x
  let A := overQ (vertexMap G ι σ)
  have support : Function.support (fun v ↦ A (old u) v * y v) ⊆ Set.range G.π := by
    intro v hv
    by_contra h
    exact hv (mul_eq_zero_of_right _ (((recover K G x).1.mp hx).2 v h))
  change ∑ v, A (old u) v * y v = _
  symm
  refine Fintype.sum_of_injective G.π G.π.injective _ _ (fun v hv ↦
    by_contra fun h ↦ hv (support h)) ?_
  intro i
  change y (G.π i) * b.terminal i u =
    ((vertexMap G ι σ (old u) (G.π i) : ℤ) : ℚ) * y (G.π i)
  rw [term,mul_comm]

end

/-- A site after its columns and vertices have been placed in the common ground sets. -/
structure Piece (n v : ℕ) where
  F : Finset (Fin n)
  r : ℕ
  M : Matrix (Fin r) (Fin n) ℤ
  P : Matrix (Fin v) (Fin n) ℤ
  L : TerminalList v

namespace Piece

variable {v t : ℕ}

def Valid (W : Piece n v) : Prop :=
  W.F.Nonempty ∧ TU (W.M.submatrix id (Subtype.val : W.F → Fin n)) ∧
  (∀ e ∉ W.F, W.M.col e = 0 ∧ W.P.col e = 0) ∧
  terminalCount W.L ≤ 3 ∧
  ∀ z, Circuit (kernel (W.M.submatrix id (Subtype.val : W.F → Fin n))) z →
    W.P.submatrix id Subtype.val *ᵥ z = 0 ∨
      ∃ x ∈ W.L.entries, ∃ y ∈ W.L.entries, W.P.submatrix id Subtype.val *ᵥ z = x - y

variable (W : Fin t → Piece n v)

def rowIndex : (Σ i, Fin (W i).r) ≃ Fin (∑ i, (W i).r) := finSigmaFinEquiv

def fullM : Matrix (Fin (∑ i, (W i).r)) (Fin n) ℤ :=
  Matrix.of fun u ↦
    let k := (rowIndex W).symm u
    (W k.1).M k.2

def system : TUBlocks n where
  m := ∑ i, (W i).r
  v := v
  t := t
  M := fullM W
  P := ∑ i, (W i).P
  part := fun i ↦ (W i).F
  Λ := fun i ↦ (W i).L

def owner (u : Fin (system W).m) : Fin (system W).t := ((rowIndex W).symm u).1

lemma entry (i) (k : Fin (W i).r) (e : Fin n) :
    fullM W (rowIndex W ⟨i,k⟩) e = (W i).M k e := by
  exact congrArg (fun p : Σ i, Fin (W i).r ↦ (W p.1).M p.2 e) ((rowIndex W).symm_apply_apply ⟨i,k⟩)

private lemma own (i) (k : Fin (W i).r) : owner W (rowIndex W ⟨i,k⟩) = i := by
  simp [owner,system]

private lemma private_rows (h : ∀ i, Valid (W i)) : PrivateRows (system W) (owner W) := by
  intro u e
  obtain ⟨⟨i,k⟩,rfl⟩ := (rowIndex W).surjective u
  rw [own]
  change e ∉ (W i).F → fullM W _ _ = 0
  rw [entry]
  exact fun he ↦ congrFun ((h i).2.2.1 e he).1 k

lemma private_kernel (x : Fin n → ℚ) :
    x ∈ kernel (system W).M ↔ ∀ i, x ∈ kernel (W i).M := by
  constructor
  · intro h i
    change overQ (W i).M *ᵥ x = 0
    ext k
    have eq : (overQ (fullM W) *ᵥ x) (rowIndex W ⟨i,k⟩) = 0 := congrFun h _
    simpa [mulVec,dotProduct,overQ,entry] using eq
  intro h
  change overQ (fullM W) *ᵥ x = 0
  ext u
  obtain ⟨⟨i,k⟩,rfl⟩ := (rowIndex W).surjective u
  have eq : (overQ (W i).M *ᵥ x) k = 0 := congrFun (h i) _
  simpa [mulVec,dotProduct,overQ,entry] using eq

lemma coupling_sum (x : Fin n → ℚ) :
    overQ (system W).P *ᵥ x = ∑ i, overQ (W i).P *ᵥ x := by
  change overQ (∑ i, (W i).P) *ᵥ x = _
  ext j
  simp only [mulVec,dotProduct,overQ,Matrix.map_apply,Int.coe_castRingHom,Matrix.sum_apply,
    Int.cast_sum,Finset.sum_mul,Finset.sum_apply]
  rw [sum_comm]

private lemma block_tu (h : ∀ i, Valid (W i)) (part : Pairwise fun i j ↦
    Disjoint (W i).F (W j).F) (i : Fin t) : TU ((system W).block i) := by
  let A := (W i).M.submatrix id (Subtype.val : (W i).F → Fin n)
  have ht : TU (A.fromRows (replicateRow Unit 0)) :=
    (fromRows_replicateRow0_isTotallyUnimodular_iff A).mpr (h i).2.1
  let f := fun p : Σ j, Fin (W j).r ↦
    if e : p.1 = i then Sum.inl (e ▸ p.2 : Fin (W i).r) else Sum.inr ()
  have eq : (system W).block i =
      (A.fromRows (replicateRow Unit 0)).submatrix (f ∘ (rowIndex W).symm) id := by
    dsimp only [TUBlocks.block,system]
    ext u j
    obtain ⟨⟨k,l⟩,rfl⟩ := (rowIndex W).surjective u
    rw [submatrix_apply,id_eq,entry,submatrix_apply,Function.comp_apply,Equiv.symm_apply_apply]
    by_cases e : k = i
    · subst k
      simp [A,f]
    have off : j.val ∉ (W k).F := disjoint_left.mp (part (Ne.symm e)) j.property
    have eq : (W k).M l j.val = 0 := congrFun ((h k).2.2.1 _ off).1 l
    simp [eq,f,e]
  rw [eq]
  exact ht.submatrix _ _

private lemma block_ker (h : ∀ i, Valid (W i)) (part : Pairwise fun i j ↦
    Disjoint (W i).F (W j).F) (i : Fin t) :
    kernel ((system W).block i) =
      kernel ((W i).M.submatrix id (Subtype.val : (W i).F → Fin n)) := by
  dsimp only [TUBlocks.block,system]
  ext x
  change overQ ((fullM W).submatrix id Subtype.val) *ᵥ x = 0 ↔
    overQ ((W i).M.submatrix id Subtype.val) *ᵥ x = 0
  constructor
  · intro eq
    ext k
    simpa [mulVec,dotProduct,overQ,entry] using congrFun eq (rowIndex W ⟨i,k⟩)
  intro eq
  ext u
  obtain ⟨⟨k,l⟩,rfl⟩ := (rowIndex W).surjective u
  by_cases e : k = i
  · subst k
    simpa [mulVec,dotProduct,overQ,entry] using congrFun eq l
  have off (j : (W i).F) : (W k).M l j.val = 0 :=
    congrFun ((h k).2.2.1 _ (disjoint_left.mp (part (Ne.symm e)) j.property)).1 l
  simp [mulVec,dotProduct,overQ,entry,off]

lemma coupling_entry (h : ∀ i, Valid (W i)) (part : Pairwise fun i j ↦
    Disjoint (W i).F (W j).F) (i : Fin t) (e : Fin n) (he : e ∈ (W i).F) (u : Fin v) :
    (system W).P u e = (W i).P u e := by
  change (∑ i, (W i).P) u e = _
  rw [Matrix.sum_apply,sum_eq_single_of_mem i (mem_univ _)]
  exact fun j _ ne ↦ congrFun ((h j).2.2.1 _ (disjoint_left.mp (part ne.symm) he)).2 u

lemma correct (h : ∀ i, Valid (W i)) (part : Pairwise fun i j ↦
    Disjoint (W i).F (W j).F) (cover : ∀ e, ∃ i, e ∈ (W i).F) :
    System (system W) ∧ PrivateRows (system W) (owner W) ∧
      ∀ i, terminalCount ((system W).Λ i) ≤ 3 := by
  have pr := private_rows W h
  refine ⟨⟨⟨fun i ↦ ⟨(h i).1,block_tu W h part i⟩,part,fun u ↦ ⟨_,pr u⟩⟩,cover,?_⟩,
    pr,fun i ↦ (h i).2.2.2.1⟩
  intro i z hz
  rw [block_ker W h part i] at hz
  have eq : (system W).coupling i =
      (W i).P.submatrix id (Subtype.val : (W i).F → Fin n) :=
    Matrix.ext fun u j ↦ coupling_entry W h part i _ j.property u
  rw [eq]
  exact (h i).2.2.2.2 z hz

section

variable {E : Type} [Fintype E] {r : ℕ} (a : E ↪ Fin n)

private def extend (A : Matrix (Fin r) E ℤ) : Matrix (Fin r) (Fin n) ℤ :=
  Matrix.of fun i e ↦ ∑ f, if e = a f then A i f else 0

private lemma extend_at (A : Matrix (Fin r) E ℤ) (i) (f) :
    extend a A i (a f) = A i f := by simp [extend]

private lemma extend_out (A : Matrix (Fin r) E ℤ) (e) (he : e ∉ univ.image a) :
    (extend a A).col e = 0 := by
  have ne (f) : e ≠ a f := fun eq ↦ he (mem_image.mpr ⟨_,mem_univ f,eq.symm⟩)
  ext i
  simp [Matrix.col,extend,ne]

private lemma extend_mul (A : Matrix (Fin r) E ℤ) (x : Fin n → ℚ) :
    overQ (extend a A) *ᵥ x = overQ A *ᵥ (x ∘ a) := by
  ext i
  symm
  refine Fintype.sum_of_injective a a.injective _ _ ?_ ?_
  · intro e he
    have eq : extend a A i e = 0 :=
      congrFun (extend_out a A e (by simpa using he)) i
    simp [overQ,eq]
  intro f
  simp [overQ,extend_at]

private def place (M : Matrix (Fin r) E ℤ) (P : Matrix (Fin v) E ℤ) (L : TerminalList v) :
    Piece n v := ⟨univ.image a,r,extend a M,extend a P,L⟩

private lemma valid_place (M : Matrix (Fin r) E ℤ) (P : Matrix (Fin v) E ℤ) (L : TerminalList v)
    (ne : Nonempty E) (tu : TU M) (ht : terminalCount L ≤ 3)
    (hc : ∀ z, Circuit (kernel M) z → P *ᵥ z = 0 ∨
      ∃ x ∈ L.entries, ∃ y ∈ L.entries, P *ᵥ z = x - y) :
    Valid (place a M P L) := by
  let g : E → ↥(univ.image a) := fun f ↦ ⟨a f,mem_image_of_mem a (mem_univ f)⟩
  have bij : Function.Bijective g := by
    refine ⟨fun x y eq ↦ a.injective (congrArg Subtype.val eq),?_⟩
    intro f
    obtain ⟨x,_,hx⟩ := mem_image.mp f.property
    exact ⟨x,Subtype.ext hx⟩
  let e := Equiv.ofBijective g bij
  have eq {s : ℕ} (A : Matrix (Fin s) E ℤ) :
      (extend a A).submatrix id (Subtype.val : ↥(univ.image a) → Fin n) = A.submatrix id e.symm := by
    ext i j
    obtain ⟨f,rfl⟩ := e.surjective j
    rw [submatrix_apply,submatrix_apply,Equiv.symm_apply_apply]
    exact extend_at a A i f
  refine ⟨univ_nonempty.image _,?_,fun f h ↦ ⟨extend_out a M f h,extend_out a P f h⟩,ht,?_⟩
  · change TU ((extend a M).submatrix id (Subtype.val : ↥(univ.image a) → Fin n))
    rw [eq]
    exact tu.submatrix _ _
  intro z hz
  dsimp only [place] at hz ⊢
  rw [eq] at hz
  rw [eq]
  have res := hc _ (firstConfiguration_aux_transport M e.symm hz)
  let good := fun v ↦ v = 0 ∨ ∃ x ∈ L.entries, ∃ y ∈ L.entries, v = x - y
  exact (congrArg good (firstConfiguration_aux_reindex P e.symm z)).mp res

end

section

variable {K : Configuration b} (G : GraphicRealization K.H) (ι : Fin G.v ↪ Fin v)
    (σ : Fin G.v → ℤˣ) (a : Fin (b.size + K.newCols) ↪ Fin n)

private def site (j : Fin K.s) : Piece n v :=
  let F := K.site j
  place ((Function.Embedding.subtype (· ∈ F.F)).trans a) F.M
    (outputP G ι σ F) (labels G ι σ F.T)

private lemma site_valid (j : Fin K.s) : Valid (site G ι σ a j) :=
  valid_place _ _ _ _ (K.site j).nonempty.to_subtype (K.site j).tu
    (labels_count G ι σ (K.site j).assigned) (circuits G ι σ (K.site j))

private lemma site_partition (e : Fin n) :
    e ∈ Set.range a ↔ ∃! j, e ∈ (site G ι σ a j).F := by
  constructor
  · rintro ⟨f,rfl⟩
    obtain ⟨j,h,uniq⟩ := K.partition f
    refine ⟨j,mem_image.mpr ⟨⟨f,h⟩,mem_univ _,rfl⟩,?_⟩
    intro k hk
    obtain ⟨g,_,eq⟩ := mem_image.mp hk
    have e : g.val = f := a.injective eq
    exact uniq k (e ▸ g.property)
  rintro ⟨j,h,_⟩
  obtain ⟨g,_,eq⟩ := mem_image.mp h
  exact ⟨g.val,eq⟩

private lemma site_kernel (x : Fin n → ℚ) (y : Fin b.size → ℚ)
    (eq : x ∘ a = Fin.append y (0 : Fin K.newCols → ℚ)) :
    (∀ j, x ∈ kernel (site G ι σ a j).M) ↔ privateOK K y := by
  unfold privateOK
  apply forall_congr'
  intro j
  let e := Function.Embedding.subtype (· ∈ (K.site j).F)
  change overQ (extend (e.trans a) (K.site j).M) *ᵥ x = 0 ↔ _
  rw [extend_mul]
  change overQ (K.site j).M *ᵥ ((x ∘ a) ∘ e) = 0 ↔ _
  rw [eq]
  rfl

private lemma site_coupling (x : Fin n → ℚ) (y : Fin b.size → ℚ)
    (eq : x ∘ a = Fin.append y (0 : Fin K.newCols → ℚ)) :
    (∑ j, overQ (site G ι σ a j).P *ᵥ x) = coupling G ι σ y := by
  apply sum_congr rfl
  intro j _
  let e := Function.Embedding.subtype (· ∈ (K.site j).F)
  change overQ (extend (e.trans a) (outputP G ι σ (K.site j))) *ᵥ x = _
  rw [extend_mul]
  change overQ (outputP G ι σ (K.site j)) *ᵥ ((x ∘ a) ∘ e) = _
  rw [eq]
  rfl

end

section

variable (S : TUBlocks n) (o : Fin S.m → Fin S.t) (i : Fin S.t)

private def rows := univ.filter fun u ↦ o u = i

private def oldM := (S.block i).submatrix ((rows S o i).orderEmbOfFin rfl) id

private lemma old_kernel (h : System S) (hp : PrivateRows S o) :
    kernel (oldM S o i) = kernel (S.block i) := by
  ext x
  change overQ (oldM S o i) *ᵥ x = 0 ↔ overQ (S.block i) *ᵥ x = 0
  constructor
  · intro hx
    ext u
    by_cases e : o u = i
    · obtain ⟨k,hk⟩ := (show u ∈ Set.range ((rows S o i).orderEmbOfFin rfl) by
        rw [range_orderEmbOfFin]; simp [rows,e])
      rw [← hk]
      exact congrFun hx k
    have off (j : S.part i) : S.M u j.val = 0 :=
      hp u _ (disjoint_left.mp (h.1.2.1 (Ne.symm e)) j.property)
    simp [mulVec,dotProduct,overQ,TUBlocks.block,off]
  intro hx
  exact funext fun k ↦ congrFun hx ((rows S o i).orderEmbOfFin rfl k)

variable (d : ℕ)

private def oldL : TerminalList (S.v+d) :=
  ⟨(S.Λ i).grounded,Fin.append (S.Λ i).sign (fun _ ↦ none)⟩

private def oldP : Matrix (Fin (S.v+d)) (S.part i) ℤ :=
  Matrix.of fun w j ↦ Fin.append (fun u ↦ S.coupling i u j) (0 : Fin d → ℤ) w

private lemma old_count : terminalCount (oldL S i d) ≤ terminalCount (S.Λ i) := by
  apply Nat.add_le_add_right
  unfold TerminalList.arity
  apply le_trans _ (card_image_le (f := Fin.castAdd d))
  apply card_le_card
  intro w hw
  have h := (mem_filter.mp hw).2
  revert h
  refine Fin.addCases ?_ ?_ w
  · intro u hu
    exact mem_image.mpr ⟨u,by simpa [oldL] using hu,rfl⟩
  intro u hu
  simp [oldL] at hu

private lemma old_entry (x) (h : x ∈ (S.Λ i).entries) :
    Fin.append x (0 : Fin d → ℤ) ∈ (oldL S i d).entries := by
  rcases h with ⟨g,rfl⟩|⟨u,ε,h,rfl⟩
  · refine .inl ⟨g,?_⟩
    exact funext (Fin.addCases (by simp) (by simp))
  refine .inr ⟨Fin.castAdd d u,ε,by simp [oldL,h],?_⟩
  ext w
  refine Fin.addCases ?_ ?_ w
  · intro j
    simp [signedUnit]
  intro j
  simp [signedUnit]

private lemma old_terminal (h : System S) (hp : PrivateRows S o) (z)
    (hz : Circuit (kernel (oldM S o i)) z) :
    oldP S i d *ᵥ z = 0 ∨ ∃ x ∈ (oldL S i d).entries, ∃ y ∈ (oldL S i d).entries,
      oldP S i d *ᵥ z = x - y := by
  rw [old_kernel S o i h hp] at hz
  rcases h.2.2 i z hz with eq|⟨x,hx,y,hy,eq⟩
  · left
    ext w
    refine Fin.addCases ?_ ?_ w
    · intro j
      simpa [mulVec,oldP] using congrFun eq j
    intro j
    simp [mulVec,oldP]
  refine .inr ⟨_,old_entry S i d _ hx,_,old_entry S i d _ hy,?_⟩
  ext w
  refine Fin.addCases ?_ ?_ w
  · intro j
    simpa [mulVec,oldP] using congrFun eq j
  intro j
  simp [mulVec,oldP]

def keep (m : ℕ) :=
  place ((Function.Embedding.subtype (· ∈ S.part i)).trans (Fin.castAddEmb m))
    (oldM S o i) (oldP S i d) (oldL S i d)

private lemma keep_valid (m : ℕ) (h : System S) (hp : PrivateRows S o)
    (small : terminalCount (S.Λ i) ≤ 3) : Valid (keep S o i d m) :=
  valid_place _ _ _ _ (h.1.1 i).1.to_subtype ((h.1.1 i).2.submatrix _ _)
    ((old_count S i d).trans small) (old_terminal S o i d h hp)

end

private def fiber (k : Fin t) : Fin (W k).r ≃ {u // owner W u = k} :=
  Equiv.ofBijective (fun j ↦ ⟨rowIndex W ⟨k,j⟩,own W _ _⟩) (by
    constructor
    · intro a b h
      have eq : (⟨k,a⟩ : Σ i, Fin (W i).r) = ⟨k,b⟩ :=
        (rowIndex W).injective (congrArg Subtype.val h)
      simpa using eq
    rintro ⟨u,hu⟩
    obtain ⟨⟨i,j⟩,rfl⟩ := (rowIndex W).surjective u
    rw [own] at hu
    subst i
    exact ⟨j,rfl⟩)

private lemma owned {m d : ℕ} (S : TUBlocks n) (o : Fin S.m → Fin S.t) (i : Fin S.t)
    (hp : PrivateRows S o) (U : Piece (n+m) (S.v+d)) (eq : U = keep S o i d m) :
    ∃ f : {u // o u = i} ≃ Fin U.r, ∀ u j, U.M (f u) (Fin.castAdd m j) = S.M u j := by
  subst U
  let e : {u // o u = i} ≃ ↥(rows S o i) := Equiv.subtypeEquivRight fun u ↦ by simp [rows]
  let r := (rows S o i).orderIsoOfFin rfl
  refine ⟨e.trans r.toEquiv.symm,fun u j ↦ ?_⟩
  let a := (Function.Embedding.subtype (· ∈ S.part i)).trans (Fin.castAddEmb m)
  change extend a (oldM S o i) (r.symm (e u)) (Fin.castAdd m j) = _
  by_cases h : j ∈ S.part i
  · rw [show Fin.castAdd m j = a ⟨j,h⟩ from rfl,extend_at]
    change S.M (r (r.symm (e u))).val j = S.M u j
    rw [OrderIso.apply_symm_apply]
    rfl
  have off : Fin.castAdd m j ∉ univ.image a := by
    rintro he
    obtain ⟨f,_,hf⟩ := mem_image.mp he
    have : f.val = j := (Fin.castAddEmb m).injective hf
    exact h (this ▸ f.property)
  rw [hp u j (by rwa [u.property])]
  exact congrFun (extend_out a _ _ off) _

private lemma keep_F {m d : ℕ} (S : TUBlocks n) (o : Fin S.m → Fin S.t) (i : Fin S.t) :
    (keep S o i d m).F = (S.part i).image (Fin.castAdd m) := by
  ext j
  simp [keep,place,mem_image]

private lemma unchanged {m d : ℕ} (S : TUBlocks n) (o : Fin S.m → Fin S.t) (i : Fin S.t)
    (hp : PrivateRows S o) {t : ℕ} (A : Fin t → Piece (n+m) (S.v+d))
    (h : ∀ k, Valid (A k)) (part : Pairwise fun i j ↦ Disjoint (A i).F (A j).F)
    (k : Fin t) (e : A k = keep S o i d m) :
    Unchanged S (system A) (Fin.castAddEmb d) o (owner A) i k := by
  have ef : (A k).F = (S.part i).image (Fin.castAdd m) := by rw [e,keep_F]
  refine ⟨ef,?_,?_,?_,?_,?_⟩
  · change (A k).L.grounded = _
    rw [e]
    rfl
  · intro u
    change (A k).L.sign (Fin.castAdd d u) = _
    simp [e,keep,place,oldL]
  · change ∀ u : Fin (S.v+d), u ∉ Set.range (Fin.castAdd d) → (A k).L.sign u = none
    intro u
    refine Fin.addCases ?_ ?_ u
    · exact fun j hj ↦ (hj ⟨j,rfl⟩).elim
    intro j _
    simp [e,keep,place,oldL]
  · obtain ⟨f,hf⟩ := owned S o i hp (A k) e
    refine ⟨f.trans (fiber A k),fun u j ↦ ?_⟩
    exact (entry A k (f u) _).trans (hf u j)
  intro j hj
  have mem : Fin.castAdd m j ∈ (A k).F := ef.symm ▸ mem_image_of_mem _ hj
  have ep (u : Fin (S.v+d)) :
      (system A).P u (Fin.castAdd m j) = oldP S i d u ⟨j,hj⟩ := by
    rw [coupling_entry A h part k _ mem,e]
    exact extend_at ((Function.Embedding.subtype (· ∈ S.part i)).trans (Fin.castAddEmb m))
      (oldP S i d) u ⟨j,hj⟩
  constructor
  · intro u
    exact (ep (Fin.castAdd d u)).trans (by simp [oldP,TUBlocks.coupling])
  change ∀ u : Fin (S.v+d), u ∉ Set.range (Fin.castAdd d) → _
  intro u
  refine Fin.addCases ?_ ?_ u
  · exact fun j hj ↦ (hj ⟨j,rfl⟩).elim
  intro l _
  simpa [oldP] using ep (Fin.natAdd S.v l)

end Piece

section

variable (S : TUBlocks n)

def restrict (i : Fin S.t) (x : Fin n → ℚ) := fun e : S.part i ↦ x e

lemma private_split (o : Fin S.m → Fin S.t) (h : System S) (hp : PrivateRows S o)
    (x : Fin n → ℚ) :
    x ∈ kernel S.M ↔ ∀ i, restrict S i x ∈ kernel (S.block i) := by
  have eq (u) : (overQ (S.block (o u)) *ᵥ restrict S (o u) x) u = (overQ S.M *ᵥ x) u := by
    refine Fintype.sum_of_injective (Subtype.val : ↥(S.part (o u)) → Fin n)
      Subtype.val_injective _ _ ?_ (fun _ ↦ rfl)
    intro e he
    have off := hp u e (fun a ↦ he ⟨⟨_,a⟩,rfl⟩)
    simp [overQ,off]
  constructor
  · intro hx i
    change overQ (S.block i) *ᵥ restrict S i x = 0
    ext u
    by_cases e : o u = i
    · subst i
      exact (eq u).trans (congrFun hx u)
    have off (j : S.part i) : S.M u j.val = 0 :=
      hp u _ (disjoint_left.mp (h.1.2.1 (Ne.symm e)) j.property)
    simp [mulVec,dotProduct,TUBlocks.block,overQ,off]
  exact fun hx ↦ funext fun u ↦ (eq u).symm.trans (congrFun (hx (o u)) u)

lemma sum_split (h : System S) (x : Fin n → ℚ) :
    overQ S.P *ᵥ x = ∑ i, overQ (S.coupling i) *ᵥ restrict S i x := by
  let a := fun p : Σ i, ↥(S.part i) ↦ p.2.val
  have bij : Function.Bijective a := by
    constructor
    · rintro ⟨i,e⟩ ⟨j,f⟩ (eq : e.val = f.val)
      by_cases hij : i = j
      · subst j
        exact congrArg (Sigma.mk i) (Subtype.ext eq)
      exact (disjoint_left.mp (h.1.2.1 hij) e.property (eq.symm ▸ f.property)).elim
    intro e
    obtain ⟨i,he⟩ := h.2.1 e
    exact ⟨⟨i,⟨e,he⟩⟩,rfl⟩
  ext u
  rw [Finset.sum_apply]
  change ∑ e, overQ S.P u e * x e = _
  rw [← Equiv.sum_comp (Equiv.ofBijective a bij),Fintype.sum_sigma]
  rfl

lemma kernel_iff (x : Fin n → ℚ) :
    x ∈ S.space true ↔ x ∈ kernel S.M ∧ overQ S.P *ᵥ x = 0 := by
  change overQ (S.M.fromRows S.P) *ᵥ x = 0 ↔ overQ S.M *ᵥ x = 0 ∧ _
  constructor
  · intro h
    exact ⟨funext fun i ↦ congrFun h (.inl i),funext fun i ↦ congrFun h (.inr i)⟩
  rintro ⟨a,b⟩
  ext (i|i)
  · exact congrFun a i
  exact congrFun b i

end

/-- A family of replacements, with a separate set of new vertices for each old block. -/
structure Family {n : ℕ} (S : TUBlocks n) (m d : ℕ) where
  count : Fin S.t → ℕ
  pieces : ∀ i, Fin (count i) → Piece (n+m) (S.v+d)
  fresh : Fin S.t → Set (Fin (S.v+d))

namespace Family

variable {d : ℕ} {S : TUBlocks n} (D : Family S m d)

def index : (Σ i, Fin (D.count i)) ≃ Fin (∑ i, D.count i) := finSigmaFinEquiv

def all (k : Fin (∑ i, D.count i)) := D.pieces ((D.index.symm k).1) ((D.index.symm k).2)

private def parent (k : Fin (∑ i, D.count i)) := (D.index.symm k).1

lemma element (i) (j) : D.all (D.index ⟨i,j⟩) = D.pieces i j :=
  congrArg (fun p : Σ i, Fin (D.count i) ↦ D.pieces p.1 p.2) (D.index.symm_apply_apply ⟨i,j⟩)

private lemma parent_at (i) (j) : D.parent (D.index ⟨i,j⟩) = i := by simp [parent]

def output := Piece.system D.all

def flow (i : Fin S.t) (x : Fin n → ℚ) :=
  ∑ j, overQ (D.pieces i j).P *ᵥ Fin.append x (0 : Fin m → ℚ)

def ok (i : Fin S.t) (x : Fin n → ℚ) :=
  ∀ j, Fin.append x (0 : Fin m → ℚ) ∈ kernel (D.pieces i j).M

private lemma kernel_formula (x : Fin n → ℚ) :
    Fin.append x (0 : Fin m → ℚ) ∈ D.output.space true ↔
      (∀ i, D.ok i x) ∧ ∑ i, D.flow i x = 0 := by
  rw [kernel_iff,output,Piece.private_kernel,Piece.coupling_sum,← Equiv.sum_comp D.index,
    Fintype.sum_sigma]
  apply and_congr
  · refine ⟨fun h i j ↦ ?_,?_⟩
    · have hx := h (D.index ⟨i,j⟩)
      rw [element] at hx
      exact hx
    intro h k
    obtain ⟨⟨i,j⟩,rfl⟩ := D.index.surjective k
    rw [element]
    exact h i j
  simp only [element,flow]
  rfl

def Respects (i : Fin S.t) : Prop :=
    (∀ w, w ∈ D.fresh i → w ∉ Set.range (Fin.castAdd d : Fin S.v → Fin (S.v+d))) ∧
    (∀ x, (restrict S i x ∈ kernel (S.block i) ↔
      D.ok i x ∧ ∀ w ∈ D.fresh i, D.flow i x w = 0) ∧
      (restrict S i x ∈ kernel (S.block i) →
        ∀ u, D.flow i x (Fin.castAdd d u) = (overQ (S.coupling i) *ᵥ restrict S i x) u) ∧
      ∀ w ∉ Set.range (Fin.castAdd d), w ∉ D.fresh i → D.flow i x w = 0)

private lemma host_spaces (o : Fin S.m → Fin S.t) (hs : System S) (hp : PrivateRows S o)
    (fresh : Pairwise fun i j ↦ Disjoint (D.fresh i) (D.fresh j))
    (resp : ∀ i, D.Respects i) : HostSpaces S D.output := by
  apply spaces
  intro x
  rw [D.kernel_formula,kernel_iff,private_split S o hs hp,sum_split S hs]
  let p := fun i ↦ overQ (S.coupling i) *ᵥ restrict S i x
  let f := fun i ↦ D.flow i x
  have eq (h : ∀ i, restrict S i x ∈ kernel (S.block i)) (u : Fin S.v) :
      (∑ i, f i) (Fin.castAdd d u) = (∑ i, p i) u := by
    rw [Finset.sum_apply,Finset.sum_apply]
    exact sum_congr rfl fun i _ ↦ ((resp i).2 x).2.1 (h i) u
  constructor
  · rintro ⟨h,zero⟩
    refine ⟨fun i ↦ (((resp i).2 x).1.mp (h i)).1,?_⟩
    ext w
    by_cases old : w ∈ Set.range (Fin.castAdd d : Fin S.v → Fin (S.v+d))
    · obtain ⟨u,rfl⟩ := old
      exact (eq h u).trans (congrFun zero _)
    rw [Finset.sum_apply]
    apply sum_eq_zero
    intro i _
    by_cases hi : w ∈ D.fresh i
    · exact (((resp i).2 x).1.mp (h i)).2 w hi
    exact ((resp i).2 x).2.2 w old hi
  rintro ⟨h,zero⟩
  have ok' (i) : restrict S i x ∈ kernel (S.block i) := by
    refine ((resp i).2 x).1.mpr ⟨h i,fun w hw ↦ ?_⟩
    have hz := congrFun zero w
    rw [Finset.sum_apply,sum_eq_single_of_mem i (mem_univ _)] at hz
    · exact hz
    intro j _ ne
    exact ((resp j).2 x).2.2 w ((resp i).1 w hw) (Set.disjoint_left.mp (fresh ne.symm) hw)
  exact ⟨ok',funext fun u ↦ (eq ok' u).symm.trans (congrFun zero _)⟩

def OldOrNew (i : Fin S.t) (u : Fin (S.v+d)) (ε : ℤˣ) :=
  (∃ w, Fin.castAdd d w = u ∧ (S.Λ i).sign w = some ε) ∨
  (u ∉ Set.range (Fin.castAdd d) ∧ ε = 1)

def Local (o : Fin S.m → Fin S.t) (i : Fin S.t) :=
  D.Respects i ∧
  (∀ j, (D.pieces i j).Valid ∧
    (∀ l, Fin.castAdd m l ∈ (D.pieces i j).F → l ∈ S.part i) ∧
    ∀ u ε, (D.pieces i j).L.sign u = some ε → OldOrNew i u ε) ∧
  (terminalCount (S.Λ i) ≤ 3 → ∃ j, (∀ l, l = j) ∧ D.pieces i j = Piece.keep S o i d m)

private lemma assemble (o : Fin S.m → Fin S.t) (hs : System S) (hp : PrivateRows S o)
    (fresh : Pairwise fun i j ↦ Disjoint (D.fresh i) (D.fresh j))
    (local_ok : ∀ i, D.Local o i)
    (ungrounded : ∀ i j, (D.pieces i j).L.grounded = false)
    (partition : ∀ e, ∃! k, e ∈ (D.all k).F) :
    Replaces S D.output o (Piece.owner D.all) ∧ HostSpaces S D.output := by
  have h (k) := ((local_ok (D.parent k)).2.1 (D.index.symm k).2)
  have valid (k) : (D.all k).Valid := (h k).1
  have part : Pairwise fun i j ↦ Disjoint (D.all i).F (D.all j).F := by
    intro i j ne
    exact disjoint_left.mpr fun e hi hj ↦ ne ((partition e).unique hi hj)
  obtain ⟨sys,pr,ct⟩ := Piece.correct D.all valid part (fun e ↦ (partition e).exists)
  refine ⟨⟨sys,pr,ct,fun k ↦ ungrounded (D.parent k) (D.index.symm k).2,
    Fin.castAddEmb d,D.parent,fun _ ↦ rfl,
    fun k ↦ (h k).2.1,fun k ↦ (h k).2.2,?_⟩,D.host_spaces o hs hp fresh
      (fun i ↦ (local_ok i).1)⟩
  intro i small
  obtain ⟨j,uniq,e⟩ := (local_ok i).2.2 small
  refine ⟨D.index ⟨i,j⟩,D.parent_at i j,?_,Piece.unchanged S o i hp D.all valid part _
    ((D.element i j).trans e)⟩
  intro k hk
  obtain ⟨⟨l,a⟩,rfl⟩ := D.index.surjective k
  rw [D.parent_at] at hk
  subst l
  rw [uniq a]

private lemma local_keep (o : Fin S.m → Fin S.t) (hs : System S) (hp : PrivateRows S o)
    (i : Fin S.t) (small : terminalCount (S.Λ i) ≤ 3)
    (hf : D.fresh i = ∅) (j : Fin (D.count i)) (uniq : ∀ k, k = j)
    (eq : D.pieces i j = Piece.keep S o i d m) : D.Local o i := by
  have sig : ∀ w ε, (Piece.oldL S i d).sign w = some ε → OldOrNew i w ε := by
    intro w
    refine Fin.addCases ?_ ?_ w
    · intro u ε he
      exact .inl ⟨u,rfl,by simpa [Piece.oldL] using he⟩
    intro u ε he
    simp [Piece.oldL] at he
  refine ⟨?_,?_,fun _ ↦ ⟨j,uniq,eq⟩⟩
  · refine ⟨by simp [hf],fun x ↦ ?_⟩
    have ker : D.ok i x ↔ restrict S i x ∈ kernel (S.block i) := by
      unfold ok
      rw [show (∀ k, Fin.append x (0 : Fin m → ℚ) ∈ kernel (D.pieces i k).M) ↔
        Fin.append x (0 : Fin m → ℚ) ∈ kernel (D.pieces i j).M from
        ⟨fun a ↦ a j,fun a k ↦ (uniq k).symm ▸ a⟩,eq,← Piece.old_kernel S o i hs hp]
      change overQ (Piece.extend ((Function.Embedding.subtype (· ∈ S.part i)).trans
        (Fin.castAddEmb m)) (Piece.oldM S o i)) *ᵥ Fin.append x (0 : Fin m → ℚ) = 0 ↔ _
      rw [Piece.extend_mul]
      simp [Function.comp_def]
      rfl
    have he : D.flow i x = overQ (Piece.oldP S i d) *ᵥ restrict S i x := by
      rw [flow,sum_eq_single_of_mem j (mem_univ _) (fun l _ h ↦ (h (uniq l)).elim),eq]
      change overQ (Piece.extend _ _) *ᵥ _ = _
      rw [Piece.extend_mul]
      simp [Function.comp_def]
      rfl
    refine ⟨by simp [ker,hf],?_,?_⟩
    · intro _ u
      simp [he,Piece.oldP,mulVec,overQ]
    intro w
    refine Fin.addCases ?_ ?_ w
    · exact fun u hu ↦ (hu ⟨u,rfl⟩).elim
    intro u _ _
    simp [he,Piece.oldP,mulVec,overQ]
  intro k
  rw [uniq k,eq]
  refine ⟨Piece.keep_valid _ _ _ _ _ hs hp small,?_,sig⟩
  intro l hl
  rw [Piece.keep_F] at hl
  simpa using hl

section

variable {K : Configuration b} (G : GraphicRealization K.H) (a : Fin G.v ↪ Fin d)

private def address (u : Fin G.v) : Fin (b.S.v+d) :=
  if h : u ∈ Set.range G.π then Fin.castAdd d (firstConfiguration_aux_v b h.choose)
    else Fin.natAdd b.S.v (a u)

private def polarity (u : Fin G.v) : ℤˣ :=
  if h : u ∈ Set.range G.π then firstConfiguration_aux_ε b h.choose else 1

private lemma address_terminal (j) :
    address G a (G.π j) = Fin.castAdd d (firstConfiguration_aux_v b j) := by
  have h : G.π j ∈ Set.range G.π := ⟨j,rfl⟩
  rw [address,dite_eq_left h,G.π.injective h.choose_spec]

private lemma polarity_terminal (j) :
    polarity G (G.π j) = firstConfiguration_aux_ε b j := by
  have h : G.π j ∈ Set.range G.π := ⟨j,rfl⟩
  rw [polarity,dite_eq_left h,G.π.injective h.choose_spec]

private def vertices : Fin G.v ↪ Fin (b.S.v+d) where
  toFun := address G a
  inj' := by
    intro u v
    by_cases hu : u ∈ Set.range G.π
    · obtain ⟨i,rfl⟩ := hu
      rw [address_terminal]
      by_cases hv : v ∈ Set.range G.π
      · obtain ⟨j,rfl⟩ := hv
        rw [address_terminal]
        intro e
        have eq : firstConfiguration_aux_v b i = firstConfiguration_aux_v b j :=
          (Fin.castAddEmb d).injective e
        exact congrArg G.π (((firstConfiguration_aux_V b).orderIsoOfFin rfl).injective
          (Subtype.ext eq))
      simp [address,hv]
    rw [address,dite_eq_right hu]
    by_cases hv : v ∈ Set.range G.π
    · obtain ⟨j,rfl⟩ := hv
      rw [address_terminal]
      simp
    rw [address,dite_eq_right hv]
    exact fun e ↦ a.injective ((Fin.natAddEmb b.S.v).injective e)

private def newSet : Set (Fin (b.S.v+d)) := (vertices G a) '' (Set.range G.π)ᶜ

private lemma fresh_address (w : Fin (b.S.v+d)) (hw : w ∈ newSet G a) :
    ∃ u, w = Fin.natAdd b.S.v (a u) := by
  obtain ⟨u,hu,rfl⟩ := hw
  exact ⟨u,dite_eq_right (show u ∉ Set.range G.π from hu)⟩

private lemma kept_sign (u) : OldOrNew (S := b.S) b.i (vertices G a u) (polarity G u) := by
  change OldOrNew _ (address G a u) _
  by_cases h : u ∈ Set.range G.π
  · obtain ⟨j,rfl⟩ := h
    rw [address_terminal,polarity_terminal]
    exact .inl ⟨_,rfl,(Option.some_get _).symm⟩
  rw [address,dite_eq_right h,polarity,dite_eq_right h]
  exact .inr ⟨by rintro ⟨w,e⟩; simp at e,rfl⟩

private lemma vertex_term (j u) :
    ((vertexMap G (vertices G a) (polarity G) (Fin.castAdd d u) (G.π j) : ℤ) : ℚ) =
      b.terminal j u := by
  change ((signedUnit (address G a (G.π j)) (polarity G (G.π j)) (Fin.castAdd d u) : ℤ) : ℚ) =
    ((signedUnit (firstConfiguration_aux_v b j) (firstConfiguration_aux_ε b j) u : ℤ) : ℚ)
  simp [address_terminal,polarity_terminal,signedUnit]

private def blockCols (b : Block) (K : Configuration b) (c : Fin K.newCols ↪ Fin m) :
    Fin (b.size + K.newCols) ↪ Fin (b.n + m) where
  toFun := Fin.append (Fin.castAdd m ∘ (b.S.part b.i).orderEmbOfFin rfl) (Fin.natAdd b.n ∘ c)
  inj' := by
    intro u v
    refine Fin.addCases ?_ ?_ u
    · intro i
      refine Fin.addCases ?_ ?_ v
      · intro j
        simp
      intro j
      simp
    intro i
    refine Fin.addCases ?_ ?_ v
    · intro j
      simp
    intro j
    simp

private lemma blockCols_fun (c : Fin K.newCols ↪ Fin m) :
    ⇑(blockCols b K c) =
      Fin.append (Fin.castAdd m ∘ (b.S.part b.i).orderEmbOfFin rfl) (Fin.natAdd b.n ∘ c) := rfl

private lemma cols_old (c : Fin K.newCols ↪ Fin m) (j : Fin b.n) :
    Fin.castAdd m j ∈ Set.range (blockCols b K c) ↔ j ∈ b.S.part b.i := by
  change _ ↔ j ∈ (↑(b.S.part b.i) : Set (Fin b.n))
  rw [← range_orderEmbOfFin (s := b.S.part b.i) rfl]
  constructor
  · rintro ⟨f,eq⟩
    revert eq
    refine Fin.addCases ?_ ?_ f
    · intro i h
      exact ⟨i,by simpa [blockCols_fun] using h⟩
    intro i h
    simp [blockCols_fun] at h
  rintro ⟨i,rfl⟩
  exact ⟨Fin.castAdd _ i,by simp [blockCols_fun]⟩

private lemma cols_new (c : Fin K.newCols ↪ Fin m) (j : Fin m) :
    Fin.natAdd b.n j ∈ Set.range (blockCols b K c) ↔ j ∈ Set.range c := by
  constructor
  · rintro ⟨f,eq⟩
    revert eq
    refine Fin.addCases ?_ ?_ f
    · intro i h
      simp [blockCols_fun] at h
    intro i h
    exact ⟨i,by simpa [blockCols_fun] using h⟩
  rintro ⟨i,rfl⟩
  exact ⟨Fin.natAdd _ i,by simp [blockCols_fun]⟩

private def blockPoint (b : Block) (x : Fin b.n → ℚ) : Fin b.size → ℚ :=
  x ∘ (b.S.part b.i).orderEmbOfFin rfl

private lemma readCols (c : Fin K.newCols ↪ Fin m) (x : Fin b.n → ℚ) :
    (Fin.append x (0 : Fin m → ℚ)) ∘ blockCols b K c =
      Fin.append (blockPoint b x) (0 : Fin K.newCols → ℚ) := by
  ext j
  refine Fin.addCases ?_ ?_ j
  · intro f
    simp [blockCols_fun,blockPoint]
  intro f
  simp [blockCols_fun]

private lemma block_eq (x : Fin b.n → ℚ) :
    (restrict b.S b.i x ∈ kernel (b.S.block b.i) ↔ blockPoint b x ∈ kernel b.M) ∧
    overQ (b.S.coupling b.i) *ᵥ restrict b.S b.i x = overQ b.P *ᵥ blockPoint b x := by
  let e := ((b.S.part b.i).orderIsoOfFin rfl).toEquiv
  have eq {l} (A : Matrix (Fin l) (Fin b.n) ℤ) :
      overQ (A.submatrix id (Subtype.val : b.S.part b.i → Fin b.n)) *ᵥ restrict b.S b.i x =
      overQ (A.submatrix id ((b.S.part b.i).orderEmbOfFin rfl)) *ᵥ blockPoint b x := by
    ext u
    unfold mulVec dotProduct
    rw [← Equiv.sum_comp e]
    rfl
  exact ⟨congrArg (· = 0) (eq b.S.M) |>.to_iff,eq b.S.P⟩

private lemma local_big (R : Family b.S m d) (o : Fin b.S.m → Fin b.S.t)
    (c : Fin K.newCols ↪ Fin m)
    (e : Fin (R.count b.i) ≃ Fin K.s) (hf : R.fresh b.i = newSet G a)
    (eq : ∀ j, R.pieces b.i j =
      Piece.site G (vertices G a) (polarity G) (blockCols b K c) (e j)) :
    R.Local o b.i := by
  refine ⟨?_,?_,?_⟩
  · refine ⟨?_,fun x ↦ ?_⟩
    · rw [hf]
      intro w hw
      obtain ⟨u,rfl⟩ := fresh_address G a _ hw
      rintro ⟨v,hv⟩
      simp at hv
    have ker : R.ok b.i x ↔ privateOK K (blockPoint b x) := by
      rw [← Piece.site_kernel G (vertices G a) (polarity G) (blockCols b K c)
        _ _ (readCols c x),← e.forall_congr_right]
      apply forall_congr'
      intro j
      rw [eq j]
    have he : R.flow b.i x = coupling G (vertices G a) (polarity G) (blockPoint b x) := by
      rw [← Piece.site_coupling G (vertices G a) (polarity G) (blockCols b K c)
        _ _ (readCols c x),← Equiv.sum_comp e]
      simp only [flow,eq]
    rw [ker,he,hf,(block_eq x).1,(block_eq x).2]
    refine ⟨?_,fun hx ↦ recover_coupling G (vertices G a) (polarity G) _ hx
      (Fin.castAddEmb d) (vertex_term G a),?_⟩
    · rw [recover_sites G (vertices G a) (polarity G)]
      simp [newSet]
    intro w hw hn
    apply coupling_off
    rintro ⟨u,rfl⟩
    by_cases h : u ∈ Set.range G.π
    · obtain ⟨j,rfl⟩ := h
      exact hw ⟨_,(address_terminal G a j).symm⟩
    exact hn ⟨u,h,rfl⟩
  · intro j
    rw [eq]
    refine ⟨Piece.site_valid _ _ _ _ _,?_,?_⟩
    · intro l hl
      apply (cols_old c l).mp
      obtain ⟨f,_,eq⟩ := mem_image.mp hl
      exact ⟨f.val,eq⟩
    intro w ε he
    obtain ⟨u,_,rfl,rfl⟩ := (labels_sign G (vertices G a) (polarity G)
      (K.site (e j)).T w ε).mp he
    exact kept_sign G a u
  intro small
  have large := b.many
  unfold terminalCount at small
  omega

end
end Family

structure Data where
  n : ℕ
  S : TUBlocks n
  o : Fin S.m → Fin S.t
  valid : System S
  priv : PrivateRows S o
  ungrounded : ∀ i, (S.Λ i).grounded = false

private def Data.large (A : Data) (i : Fin A.S.t) := 4 ≤ (A.S.Λ i).arity

private def Data.block (A : Data) (i : Fin A.S.t) (h : A.large i) : Block :=
  ⟨A.n,A.S,i,A.valid.1,A.valid.2.1,A.ungrounded,A.valid.2.2,h⟩

inductive Work (A : Data) (i : Fin A.S.t)
  | small (h : ¬ A.large i)
  | large (h : A.large i) (G : GraphicRealization (reduced (A.block i h)).H)

namespace Work

open Family

variable {A : Data} {i : Fin A.S.t} {d : ℕ}

def cols : Work A i → ℕ
  | small _ => 0
  | large h _ => (reduced (A.block i h)).newCols

def verts : Work A i → ℕ
  | small _ => 0
  | large _ G => G.v

private def count : Work A i → ℕ
  | small _ => 1
  | large h _ => (reduced (A.block i h)).s

private def build (p : Work A i) : (Fin p.cols ↪ Fin m) → (Fin p.verts ↪ Fin d) →
    Fin p.count → Piece (A.n + m) (A.S.v + d) :=
  match p with
  | small _ => fun _ _ _ ↦ Piece.keep A.S A.o i d m
  | large h G => fun c a ↦ Piece.site G (vertices G a) (polarity G)
      (blockCols (A.block i h) (reduced (A.block i h)) c)

/-- Lemma 11.2(i). A retained block inherits its list. At a new site the list
consists of signed units at the incident vertices of the graphic realization. -/
private lemma ungrounded (p : Work A i) (c : Fin p.cols ↪ Fin m) (a : Fin p.verts ↪ Fin d)
    (j : Fin p.count) : (p.build c a j).L.grounded = false := by
  cases p with
  | small => exact A.ungrounded i
  | large => rfl

private def fresh (p : Work A i) : (Fin p.verts ↪ Fin d) → Set (Fin (A.S.v+d)) :=
  match p with
  | small _ => fun _ ↦ ∅
  | large _ G => fun a ↦ newSet G a

private lemma correct (p : Work A i) (c : Fin p.cols ↪ Fin m) (a : Fin p.verts ↪ Fin d)
    (R : Family A.S m d) (e : Fin (R.count i) ≃ Fin p.count) (hf : R.fresh i = p.fresh a)
    (eq : ∀ j, R.pieces i j = p.build c a (e j)) : R.Local A.o i := by
  cases p with
  | small h =>
    have ht : terminalCount (A.S.Λ i) ≤ 3 := by
      simp [terminalCount,A.ungrounded]
      unfold Data.large at h
      omega
    have eu (k) : k = e.symm (0 : Fin 1) := e.injective (Subsingleton.elim (α := Fin 1) _ _)
    exact local_keep R A.o A.valid A.priv i ht hf _ eu (eq _)
  | large h G =>
    exact local_big (K := reduced (A.block i h)) G a R A.o c e hf eq

private lemma fresh_mem (p : Work A i) (a : Fin p.verts ↪ Fin d) (w)
    (h : w ∈ p.fresh a) : ∃ u, w = Fin.natAdd A.S.v (a u) := by
  cases p with
  | small => exact False.elim h
  | large h' G => exact fresh_address G a _ h

private def covers (p : Work A i) (c : Fin p.cols ↪ Fin m) : Fin (A.n+m) → Prop :=
  Fin.addCases (fun j ↦ j ∈ A.S.part i) (fun j ↦ j ∈ Set.range c)

private lemma membership (p : Work A i) (c : Fin p.cols ↪ Fin m) (a : Fin p.verts ↪ Fin d)
    (j : Fin (A.n+m)) :
    (p.covers c j ↔ ∃! k, j ∈ (p.build c a k).F) ∧
      (∀ k, j ∈ (p.build c a k).F → p.covers c j) := by
  cases p with
  | small h =>
    have eq : (small h).covers c j ↔ j ∈ (Piece.keep A.S A.o i d m).F := by
      rw [Piece.keep_F]
      refine Fin.addCases ?_ ?_ j
      · intro e; simp [covers]
      intro e
      have ne : e ∉ Set.range c := by rintro ⟨k,_⟩; exact Fin.elim0 k
      simp [covers]
      simp at ne
      exact ne
    exact ⟨⟨fun hj ↦ ⟨(0 : Fin 1),eq.mp hj,fun k _ ↦ Subsingleton.elim (α := Fin 1) k 0⟩,
      fun ⟨_,hk,_⟩ ↦ eq.mpr hk⟩,fun _ ↦ eq.mpr⟩
  | large h G =>
    let b := A.block i h
    let l := blockCols b (reduced b) c
    have eq : (large h G).covers c j ↔ j ∈ Set.range l := by
      refine Fin.addCases ?_ ?_ j
      · intro e
        rw [covers,Fin.addCases_left]
        exact (cols_old (K := reduced b) c e).symm
      intro e
      rw [covers,Fin.addCases_right]
      exact (cols_new (K := reduced b) c e).symm
    refine ⟨eq.trans (Piece.site_partition G (vertices G a) (polarity G) l j),?_⟩
    intro k hk
    obtain ⟨f,_,ef⟩ := mem_image.mp hk
    exact eq.mpr ⟨f.val,ef⟩

end Work

section

variable {A : Data} (P : ∀ i, Work A i)

def slot {t : ℕ} (r : Fin t → ℕ) (i : Fin t) : Fin (r i) ↪ Fin (∑ k, r k) :=
  (Function.Embedding.sigmaMk (β := fun i ↦ Fin (r i)) i).trans finSigmaFinEquiv.toEmbedding

private lemma slot_ne {t : ℕ} {r : Fin t → ℕ} {i j : Fin t} {a : Fin (r i)} {b : Fin (r j)}
    (e : slot r i a = slot r j b) : i = j :=
  congrArg Sigma.fst (show (⟨i,a⟩ : Σ i, Fin (r i)) = ⟨j,b⟩ from
    (finSigmaFinEquiv (n := r)).injective e)

def family : Family A.S (∑ i, (P i).cols) (∑ i, (P i).verts) where
  count i := (P i).count
  pieces i := (P i).build (slot (fun j ↦ (P j).cols) i) (slot (fun j ↦ (P j).verts) i)
  fresh i := (P i).fresh (slot (fun j ↦ (P j).verts) i)

private lemma cover (e : Fin (A.n + ∑ i, (P i).cols)) :
    ∃! i, (P i).covers (slot (fun j ↦ (P j).cols) i) e := by
  refine Fin.addCases ?_ ?_ e
  · intro u
    obtain ⟨i,hi⟩ := A.valid.2.1 u
    simp only [Work.covers,Fin.addCases_left]
    exact ⟨i,hi,fun j hj ↦ by_contra fun ne ↦ disjoint_left.mp (A.valid.1.2.1 ne) hj hi⟩
  intro u
  obtain ⟨⟨i,k⟩,rfl⟩ := (finSigmaFinEquiv (n := fun i ↦ (P i).cols)).surjective u
  simp only [Work.covers,Fin.addCases_right]
  exact ⟨i,⟨k,rfl⟩,fun j ⟨l,eq⟩ ↦ slot_ne (r := fun j ↦ (P j).cols) (i := j) (a := l) (j := i) (b := k) eq⟩

private lemma partition (e : Fin (A.n + ∑ i, (P i).cols)) :
    ∃! k, e ∈ ((family P).all k).F := by
  let D := family P
  let rows := fun i ↦ slot (fun j ↦ (P j).verts) i
  let cols := fun i ↦ slot (fun j ↦ (P j).cols) i
  obtain ⟨i,hi,uniq⟩ := cover P e
  obtain ⟨k,hk,one⟩ := ((P i).membership (cols i) (rows i) e).1.mp hi
  refine ⟨D.index ⟨i,k⟩,?_,?_⟩
  · exact (congrArg (fun B ↦ e ∈ B.F) (D.element i k)).symm.mp hk
  intro j hj
  obtain ⟨⟨l,a⟩,rfl⟩ := D.index.surjective j
  rw [Family.element] at hj
  have eq := uniq l (((P l).membership (cols l) (rows l) e).2 a hj)
  subst l
  exact congrArg D.index (congrArg (Sigma.mk i) (one a hj))

/-- Lemma 11.2, Appendix F. Slot allocation gives each parent its own fresh vertices.
The local conditions include the private kernel with the fresh columns set to zero and
equality of the exports at every old vertex. Both assembly and sign restoration use
this certificate for the very same family of replacement pieces. -/
lemma hostSeparation :
    (Pairwise fun i j ↦ Disjoint ((family P).fresh i) ((family P).fresh j)) ∧
      ∀ i, (family P).Local A.o i := by
  constructor
  · intro i j ne
    apply Set.disjoint_left.mpr
    intro w hi hj
    obtain ⟨u,hu⟩ := (P i).fresh_mem (slot (fun j ↦ (P j).verts) i) w hi
    obtain ⟨v,hv⟩ := (P j).fresh_mem (slot (fun j ↦ (P j).verts) j) w hj
    exact ne (slot_ne ((Fin.natAddEmb A.S.v).injective (hu.symm.trans hv)))
  intro i
  exact (P i).correct (slot (fun j ↦ (P j).cols) i) (slot (fun j ↦ (P j).verts) i)
    (family P) (Equiv.refl _) rfl (fun _ ↦ rfl)

lemma verified :
    Replaces A.S (family P).output A.o (Piece.owner (family P).all) ∧
      HostSpaces A.S (family P).output := by
  refine (family P).assemble A.o A.valid A.priv (hostSeparation P).1 (hostSeparation P).2
    (fun i ↦ (P i).ungrounded (slot (fun j ↦ (P j).cols) i) (slot (fun j ↦ (P j).verts) i))
    (partition P)

end

namespace Compute

open private GroupSFM.Machine.by_parts from GroupOptimization.Minimization.Control

variable {Ω : Type} {E : Env Ω} {s x : Ω → Value}

private abbrev Does (E : Env Ω) (x : Ω → Value) :=
  finalHost_aux_runs E (fun u ↦ start (E.src u)) x

private lemma branch {C : Ω → Prop} [DecidablePred C]
    (test : Does E (fun u ↦ .bit (decide (C u))))
    (yes : Does (E.on C) fun u ↦ x u.val)
    (no : Does (E.on (fun u ↦ ¬ C u)) fun u ↦ x u.val) : Does E x := by
  obtain ⟨p,a,ha,fa,ta,ba⟩ := test
  obtain ⟨q,b,hb,fb,tb,bb⟩ := yes
  obtain ⟨r,c,hc,fc,tc,bc⟩ := no
  let d := fun u ↦ if t : C u then b ⟨u,t⟩ else c ⟨u,t⟩
  have db : (fun u : {u // C u} ↦ d u.val) = b := funext fun u ↦ dite_eq_left u.property
  have dc : (fun u : {u // ¬C u} ↦ d u.val) = c := funext fun u ↦ dite_eq_right u.property
  have time : Time E.N (fun u ↦ (d u).time) := by
    apply GroupSFM.Machine.by_parts (C := C)
    · rw [← db] at tb; exact tb
    rw [← dc] at tc; exact tc
  have bits : Small E.N E.pre (fun u ↦ (d u).bits) := by
    apply GroupSFM.Machine.by_parts (C := C)
    · rw [← db] at bb; exact bb
    rw [← dc] at bc; exact bc
  refine ⟨.branch p q r,fun u ↦ (a u).join (d u),?_,?_,(ta.add time).add (.const 1),ba.max bits⟩
  · intro u
    have h := ha u
    dsimp only at h ⊢
    by_cases hu : C u
    · rw [decide_eq_true hu] at h
      rw [show d u = _ from congrFun db ⟨u,hu⟩]
      exact .branchT h (hb ⟨u,hu⟩)
    rw [decide_eq_false hu] at h
    rw [show d u = _ from congrFun dc ⟨u,hu⟩]
    exact .branchF h (hc ⟨u,hu⟩)
  intro u
  by_cases hu : C u
  · simp [Cost.join,d,hu,fa,fb]
  simp [Cost.join,d,hu,fa,fc]

private def stepEnv (E : Env Ω) {n : Ω → ℕ} (hn : Time E.N n) : Env (Steps n) where
  oracle i := E.oracle i.1
  N i := E.N i.1
  src i := .pair (E.src i.1) (.idx i.2.val)
  pre i := E.pre i.1
  words := ((E.words.pull Sigma.fst).add
    ((hn.pull (Sigma.fst (β := fun u ↦ Fin (n u)))).mono fun i ↦ (show (Value.idx i.2.val).words ≤ n i.1 from i.2.isLt))).add (.const 1)
  width := (E.width.pull Sigma.fst).max (.const 0)

private lemma tab {n : Ω → ℕ} {y : ∀ u, Fin (n u) → Value}
    (quiet : ∀ u, E.oracle u = silent) (count : SP E (fun u ↦ .idx (n u)))
    (body : Does (stepEnv E count.idx_time) fun i ↦ y i.1 i.2) :
    Does E (fun u ↦ .vec (n u) (y u)) := by
  let D := stepEnv E count.idx_time
  let arg := fun i : Steps n ↦ Value.pair (start (E.src i.1)) (.idx i.2.val)
  have fits : Seed.Integral.Fits D.N D.pre arg := by
    have h : Seed.Integral.Fits E.N E.pre (fun u ↦ start (E.src u)) :=
      ⟨((Small.const 4).add E.words).add (.const 1),(Small.const 3).max E.width⟩
    have hi : Time D.N (fun i ↦ (Value.idx i.2.val).words) :=
      (count.idx_time.pull (Sigma.fst (β := fun u ↦ Fin (n u)))).mono fun i ↦ i.2.isLt
    exact ⟨((h.1.pull Sigma.fst).add hi).add (.const 1),(h.2.pull Sigma.fst).max (.const 0)⟩
  have init : finalHost_aux_runs D arg (fun i ↦ start (D.src i)) := by
    have prep := (fits.first.comp fits.first.out.first).pair
      ((fits.first.comp fits.first.out.second).pair fits.second)
    obtain ⟨t,run,time,bits⟩ := prep
    exact ⟨.code _,t,fun i ↦ .code (run i),fun i ↦ (Seed.Integral.noCalls (run i)).1,time,bits⟩
  obtain ⟨p,a,ha,fa,ta,ba⟩ := finalHost_aux_seed quiet count
  obtain ⟨q,b,hb,fb,tb,bb⟩ := finalHost_aux_comp init body
  obtain ⟨time,bits⟩ := Seed.Euclidean.iterations (P := E.pre) (t := b) count.idx_time tb bb
  refine ⟨.tab p q,fun u ↦ (a u).join (.many fun i ↦ b ⟨u,i⟩),
    fun u ↦ .tab (ha u) fun i ↦ hb ⟨u,i⟩,?_,(ta.add time).add (.const 1),ba.max bits⟩
  intro u
  simp [Cost.join,Cost.many,fa,fb]

def src (A : Data) := Value.pair A.S.input (.vec A.S.m fun u ↦ .idx (A.o u).val)

private def encode {A : Data} {i : Fin A.S.t} : Work A i → Value
  | .small _ => .bit false
  | .large h G => .pair (reduced (A.block i h)).encode G.encode

private lemma size_test {A : Ω → Data} {i : ∀ u, Fin (A u).S.t}
    (hs : SP E (fun u ↦ src (A u))) (hi : SP E (fun u ↦ .idx (i u).val)) :
    SP E (fun u ↦ .bit (decide ((A u).large (i u)))) := by
  have ht := (hs.fst.snd.snd.snd.get (i := i) hi).snd.snd
  have hmask : SP E (fun u ↦ .mask (univ.filter
      fun j ↦ (((A u).S.Λ (i u)).sign j).isSome)) := by
    refine ht.len.mask fun D l hj ↦ ?_
    refine ((ht.pull l).get (i := Sigma.snd) hj).fst.congr fun j ↦ ?_
    simp
  have h := (Run.one E).add (Run.one E)
  exact ((h.add (Run.one E)).lt hmask.card).iff fun _ ↦ Iff.rfl

private lemma calculate {A : Ω → Data} {i : ∀ u, Fin (A u).S.t}
    (quiet : ∀ u, E.oracle u = silent) (hs : SP E (fun u ↦ src (A u)))
    (hi : SP E (fun u ↦ .idx (i u).val)) :
    ∃ P : ∀ u, Work (A u) (i u), Does E (fun u ↦ encode (P u)) := by
  let C := fun u ↦ (A u).large (i u)
  let l := E.on_lift C
  let B := fun u : {u // C u} ↦ (A u.val).block (i u.val) u.property
  obtain ⟨G,hg⟩ := block_program (B := B) (E := E.on C) (fun u ↦ quiet u.val)
    ((hs.fst.pull l).both (hi.pull l))
  let P := fun u ↦ if h : C u then Work.large h (G ⟨u,h⟩) else Work.small h
  refine ⟨P,branch (C := C) (finalHost_aux_seed quiet (size_test (A := A) (i := i) hs hi)) ?_ ?_⟩
  · have eq : (fun u : {u // C u} ↦ encode (P u.val)) =
        (fun u ↦ Value.pair (reduced (B u)).encode (G u).encode) := by
      funext u
      rw [show P u.val = _ from dite_eq_left u.property]
      rfl
    rw [eq]
    exact hg
  apply finalHost_aux_seed (fun u ↦ quiet u.val)
  refine (Run.no _).congr fun u ↦ ?_
  rw [show P u.val = _ from dite_eq_right u.property]
  rfl

private lemma compute_all {A : Ω → Data} (quiet : ∀ u, E.oracle u = silent)
    (hs : SP E (fun u ↦ src (A u))) :
    ∃ P : ∀ u i, Work (A u) i, Does E (fun u ↦ .vec (A u).S.t fun i ↦ encode (P u i)) := by
  have count : SP E (fun u ↦ .idx (A u).S.t) := hs.fst.snd.snd.snd.len
  let D := stepEnv E count.idx_time
  have l : Lift D E Sigma.fst := ⟨fun _ ↦ rfl,rfl,fun _ _ h ↦ h,(Run.arg D).fst⟩
  obtain ⟨P,hp⟩ := calculate (A := fun u : Steps (fun u ↦ (A u).S.t) ↦ A u.1)
    (i := Sigma.snd) (E := D) (fun u ↦ quiet u.1) (hs.pull l) (Run.arg D).snd
  exact ⟨fun u i ↦ P ⟨u,i⟩,tab quiet count hp⟩

def resultCode {A : Data} (P : ∀ i, Work A i) :=
  Value.pair (family P).output.input
    (.vec (family P).output.m fun u ↦ .idx (Piece.owner (family P).all u).val)

private def ready {A : Data} (P : ∀ i, Work A i) :=
  Value.pair (src A) (.vec A.S.t fun i ↦ encode (P i))

def budget (A : Data) := A.n + A.S.m + A.S.v + A.S.t

private lemma input_words : Time budget (fun A ↦ (src A).words) := by
  have hn : Time budget (fun A ↦ A.n) := Small.base.mono fun A ↦ by unfold budget; omega
  have hm : Time budget (fun A ↦ A.S.m) := Small.base.mono fun A ↦ by unfold budget; omega
  have hv : Time budget (fun A ↦ A.S.v) := Small.base.mono fun A ↦ by unfold budget; omega
  have ht : Time budget (fun A ↦ A.S.t) := Small.base.mono fun A ↦ by unfold budget; omega
  refine WordCost.pair (WordCost.pair (hn.add (.const 1)) (WordCost.pair ?_
    (WordCost.pair ?_ (WordCost.vec ht ?_)))) (WordCost.vec hm (WordCost.index (ht.pull Sigma.fst)))
  · exact WordCost.vec hm (WordCost.vec (hn.pull Sigma.fst) (.const 1))
  · exact WordCost.vec hv (WordCost.vec (hn.pull Sigma.fst) (.const 1))
  exact WordCost.pair (WordCost.vec (hn.pull Sigma.fst) (.const 1))
    (WordCost.pair (.const 1) (WordCost.vec (hv.pull Sigma.fst) (.const 3)))

def Pack :=
  ∀ {Ω : Type} {D : Env Ω} {A : Ω → Data} (P : ∀ u i, Work (A u) i),
    SP D (fun u ↦ ready (P u)) → SP D (fun u ↦ resultCode (P u))

lemma finish (pack : Pack) :
    ∃ (q : Program) (d e : ℕ), ∀ A : Data,
      BitRun q d e (budget A) (src A) fun out ↦
        ∃ P : ∀ i, Work A i, out = resultCode P := by
  let F : Env Data := ⟨fun _ ↦ silent,budget,src,fun A B ↦ (start (src A)).width ≤ B,input_words,
    Small.budget fun _ _ h ↦ le_trans (le_max_right _ _) h⟩
  obtain ⟨P,hp⟩ := compute_all (A := id) (E := F) (fun _ ↦ rfl) (Run.arg F)
  have data : Does F (fun u ↦ ready (P u)) :=
    finalHost_aux_both (finalHost_aux_seed (fun _ ↦ rfl) (Run.arg F)) hp
  obtain ⟨words,bits⟩ := finalHost_aux_out data
  let D : Env Data := ⟨fun _ ↦ silent,F.N,fun u ↦ ready (P u),F.pre,words,bits⟩
  have seed : SP F (fun _ ↦ .pair (.idx 1) (.rat 1)) := (Run.one F).both (Run.oneQ F)
  have before : Does F (fun u ↦ start (D.src u)) :=
    finalHost_aux_both (finalHost_aux_seed (fun _ ↦ rfl) seed) data
  have after : finalHost_aux_runs F (fun u ↦ start (D.src u)) (fun u ↦ resultCode (P u)) :=
    finalHost_aux_seed (E := D) (fun _ ↦ rfl) (pack (A := id) P (Run.arg D))
  obtain ⟨p,t,he,hc,⟨a,ht⟩,e,hb⟩ := finalHost_aux_comp before after
  exact ⟨p,a,e,fun u ↦ ⟨t u,_,he u,hc u,ht u (start (src u)).width trivial,hb u _ le_rfl,P u,rfl⟩⟩

section

variable {t : Ω → ℕ} {r : ∀ u, Fin (t u) → ℕ} {i : ∀ u, Fin (t u)}

private def counts {t : ℕ} (r : Fin t → ℕ) := Value.vec t fun i ↦ .idx (r i)

private lemma offset (hr : SP E (fun u ↦ counts (r u)))
    (hi : SP E (fun u ↦ .idx (i u).val)) :
    SP E (fun u ↦ .idx (∑ j : Fin (i u).val, r u (Fin.castLE (i u).isLt.le j))) := by
  refine hi.sumIdx fun _ l hj ↦ ?_
  exact (hr.pull l).get (i := fun j ↦ Fin.castLE (i j.1).isLt.le j.2) hj

lemma at_slot {j : ∀ u, Fin (r u (i u))}
    (hr : SP E (fun u ↦ counts (r u))) (hi : SP E (fun u ↦ .idx (i u).val))
    (hj : SP E (fun u ↦ .idx (j u).val)) :
    SP E (fun u ↦ .idx (slot (r u) (i u) (j u)).val) := by
  refine ((offset hr hi).add hj).congr fun u ↦ ?_
  exact congrArg Value.idx (finSigmaFinEquiv_apply (n := r u) ⟨i u,j u⟩).symm

private def address {s : ℕ} (r : Fin s → ℕ) (k : Fin (∑ i, r i)) :=
  (finSigmaFinEquiv (n := r)).symm k

private lemma inverse {k : ∀ u, Fin (∑ j, r u j)} (hr : SP E (fun u ↦ counts (r u)))
    (hk : SP E (fun u ↦ .idx (k u).val)) :
    SP E (fun u ↦ .idx (address (r u) (k u)).1.val) ∧
      SP E (fun u ↦ .idx (address (r u) (k u)).2.val) := by
  let R := fun u j ↦ ∃ l, slot (r u) j l = k u
  let a := fun u ↦ address (r u) (k u)
  have ex (u) : ∃ j, R u j :=
    ⟨(a u).1,(a u).2,(finSigmaFinEquiv (n := r u)).apply_symm_apply _⟩
  have hi : SP E (fun u ↦ .idx (a u).1.val) := by
    refine (hr.len.selectIndex (R := R) ex ?_).congr fun u ↦ ?_
    · intro D l hj
      refine ((hr.pull l).get (i := Sigma.snd) hj).any fun F f hb ↦ ?_
      exact (at_slot (E := F) (t := fun v ↦ t v.1.1) (r := fun v ↦ r v.1.1) (i := fun v ↦ v.1.2)
        (j := Sigma.snd) (hr.pull (f.trans l)) (hj.pull f) hb).eqFin (hk.pull (f.trans l))
    obtain ⟨b,e⟩ := pick_spec (ex u)
    have eq : (⟨_,b⟩ : Σ j, Fin (r u j)) = a u :=
      (finSigmaFinEquiv (n := r u)).injective (e.trans (finSigmaFinEquiv.apply_symm_apply _).symm)
    exact congrArg (fun p : Σ j, Fin (r u j) ↦ Value.idx p.1.val) eq
  refine ⟨hi,(hk.sub (offset (i := fun u ↦ (a u).1) hr hi)).congr fun u ↦ ?_⟩
  have eq := finSigmaFinEquiv_apply (n := r u) (a u)
  rw [show finSigmaFinEquiv (a u) = k u from Equiv.apply_symm_apply _ _] at eq
  rw [eq,Nat.add_sub_cancel_left]

private lemma flatten {f : ∀ u, (j : Fin (t u)) → Fin (r u j) → Value}
    (h : SP E (fun u ↦ .vec (t u) fun j ↦ .vec (r u j) (f u j))) :
    SP E (fun u ↦ .vec (∑ j, r u j) fun k ↦
      f u (address (r u) k).1 (address (r u) k).2) := by
  have hr : SP E (fun u ↦ counts (r u)) :=
    h.len.vec fun _ l hj ↦ ((h.pull l).get (i := Sigma.snd) hj).len
  refine hr.sumIdxArray.vec fun D l hk ↦ ?_
  obtain ⟨hi,hj⟩ := inverse (E := D) (t := fun k ↦ t k.1) (r := fun k ↦ r k.1) (k := Sigma.snd) (hr.pull l) hk
  exact ((h.pull l).get (i := fun k ↦ (address (r k.1) k.2).1) hi).get
    (i := fun k ↦ (address (r k.1) k.2).2) hj

end

def coded {n v} (W : Piece n v) :=
  Value.pair (.integerMatrix W.M)
    (.pair (.integerMatrix W.P) (.pair (.mask W.F) W.L.input))

private def merged {n v t} (W : Fin t → Piece n v) :=
  Value.pair (Piece.system W).input (.vec (Piece.system W).m fun u ↦ .idx (Piece.owner W u).val)

section

variable {t v n : Ω → ℕ} {W : ∀ u, Fin (t u) → Piece (n u) (v u)}

private lemma add_couplings (hn : SP E (fun u ↦ .idx (n u))) (hv : SP E (fun u ↦ .idx (v u)))
    (h : SP E (fun u ↦ .vec (t u) fun k ↦ coded (W u k))) :
    SP E (fun u ↦ .integerMatrix (∑ k, (W u k).P)) := by
  have m : SP E (fun u ↦ Value.mat (∑ k, overQ (W u k).P)) := by
    refine hv.vec fun D l hi ↦ (hn.pull l).vector fun F g hj ↦ ?_
    let e := g.trans l
    have z := (h.len.pull e).sumQ (x := fun i k ↦
      overQ (W i.1.1 k).P i.1.2 i.2) (fun T f hk ↦ by
        have row := ((h.pull (f.trans e)).get (i := Sigma.snd) hk).snd.fst
        exact (row.line (i := fun i ↦ i.1.1.2) (hi.pull (f.trans g))).entry
          (j := fun i ↦ i.1.2) (hj.pull f))
    exact z.congr fun i ↦ by rw [Matrix.sum_apply]
  refine m.congr fun u ↦ congrArg Value.mat
    (show (∑ k, overQ (W u k).P) = overQ (∑ k, (W u k).P) from ?_)
  ext i j
  simp [overQ,Matrix.sum_apply]

lemma merge_program (hn : SP E (fun u ↦ .idx (n u))) (hv : SP E (fun u ↦ .idx (v u)))
    (h : SP E (fun u ↦ .vec (t u) fun k ↦ coded (W u k))) :
    SP E (fun u ↦ merged (W u)) := by
  let r := fun u k ↦ (W u k).r
  have rows : SP E (fun u ↦ .vec (t u) fun k ↦ .integerMatrix (W u k).M) :=
    h.len.vec fun D l hi ↦ ((h.pull l).get (i := Sigma.snd) hi).fst
  have own : SP E (fun u ↦ .vec (t u) fun k ↦ .vec (r u k) fun _ ↦ .idx k.val) := by
    refine h.len.vec fun D l hi ↦ ?_
    exact ((rows.pull l).get (i := Sigma.snd) hi).len.vec fun _ l' _ ↦ hi.pull l'
  have rest : SP E (fun u ↦ .vec (t u) fun k ↦ .pair (.mask (W u k).F) (W u k).L.input) :=
    h.len.vec fun _ l hi ↦ ((h.pull l).get (i := Sigma.snd) hi).snd.snd
  have hm := flatten (r := r) (f := fun u k j ↦ .integerVector ((W u k).M j)) rows
  have ho := flatten (r := r) (f := fun _ k _ ↦ .idx k.val) own
  exact (hn.both (hm.both ((add_couplings hn hv h).both rest))).both ho

end

section

variable {n v t r : Ω → ℕ} {U : Ω → Type} [∀ u, Fintype (U u)]
    {a : ∀ u, U u ↪ Fin (n u)} {b : ∀ u, Fin (t u) ≃ U u}
    {M : ∀ u, Matrix (Fin (r u)) (U u) ℤ} {P : ∀ u, Matrix (Fin (v u)) (U u) ℤ}
    {L : ∀ u, TerminalList (v u)}

private lemma extend_program (hn : SP E (fun u ↦ .idx (n u)))
    (ha : SP E (fun u ↦ .vec (t u) fun j ↦ .idx (a u (b u j)).val))
    (hm : SP E (fun u ↦ .integerMatrix ((M u).submatrix id (b u)))) :
    SP E (fun u ↦ .integerMatrix (Piece.extend (a u) (M u))) := by
  refine hm.len.vec fun D l hi ↦ (hn.pull l).vector fun F f hj ↦ ?_
  let e := f.trans l
  have run := (ha.len.pull e).sumQ (x := fun i k ↦ if i.2 = a i.1.1 (b i.1.1 k) then
      ((M i.1.1 i.1.2 (b i.1.1 k) : ℤ) : ℚ) else 0) (fun T g hk ↦ by
    have matchCol := (hj.pull g).eq ((ha.pull (g.trans e)).get (i := Sigma.snd) hk)
    have x := (((hm.pull l).get (i := Sigma.snd) hi).pull (g.trans f)).get (i := Sigma.snd) hk
    refine (matchCol.ite x (Run.zeroQ T)).congr fun i ↦ ?_
    simp only [Fin.val_inj,submatrix_apply,id_eq]
    split <;> rfl)
  refine run.congr fun i ↦ ?_
  change _ = Value.rat ((Piece.extend (a i.1.1) (M i.1.1) i.1.2 i.2 : ℤ) : ℚ)
  simp only [Piece.extend,of_apply,Int.cast_sum,apply_ite Int.cast,Int.cast_zero]
  exact congrArg Value.rat (Equiv.sum_comp (b i.1.1)
    (fun j ↦ if i.2 = a i.1.1 j then ((M i.1.1 i.1.2 j : ℤ) : ℚ) else 0))

private lemma place_program (hn : SP E (fun u ↦ .idx (n u)))
    (ha : SP E (fun u ↦ .vec (t u) fun j ↦ .idx (a u (b u j)).val))
    (hm : SP E (fun u ↦ .integerMatrix ((M u).submatrix id (b u))))
    (hp : SP E (fun u ↦ .integerMatrix ((P u).submatrix id (b u))))
    (hl : SP E (fun u ↦ (L u).input)) :
    SP E (fun u ↦ coded (Piece.place (a u) (M u) (P u) (L u))) := by
  have mask : SP E (fun u ↦ .mask (univ.image (a u))) := by
    refine hn.mask fun D l hi ↦ ?_
    refine ((ha.len.pull l).any (R := fun i j ↦ i.2 = a i.1 (b i.1 j)) ?_).iff fun i ↦ ?_
    · intro F f hj
      exact ((hi.pull f).eq ((ha.pull (f.trans l)).get (i := Sigma.snd) hj)).iff
        fun _ ↦ Fin.val_inj
    simp only [mem_image,mem_univ,true_and]
    exact ⟨fun ⟨j,e⟩ ↦ ⟨_,e.symm⟩,fun ⟨j,e⟩ ↦ ⟨(b _).symm j,by simp [e]⟩⟩
  exact (extend_program (M := M) hn ha hm).both
    ((extend_program (M := P) hn ha hp).both (mask.both hl))

end

section

variable {A : Ω → Data} {i : ∀ u, Fin (A u).S.t} {d m : Ω → ℕ}

private lemma keep_program (hs : SP E (fun u ↦ src (A u)))
    (hi : SP E (fun u ↦ .idx (i u).val)) (hd : SP E (fun u ↦ .idx (d u)))
    (hm : SP E (fun u ↦ .idx (m u))) :
    SP E (fun u ↦ coded (Piece.keep (A u).S (A u).o (i u) (d u) (m u))) := by
  let f := fun u ↦ ((A u).S.part (i u)).orderIsoOfFin rfl
  let a := fun u ↦ (Function.Embedding.subtype (· ∈ (A u).S.part (i u))).trans (Fin.castAddEmb (m u))
  have ht := hs.fst.snd.snd.snd.get (i := i) hi
  have cols := ht.fst.orderedIndices fun _ ↦ rfl
  have rows : SP E (fun u ↦ .mask (Piece.rows (A u).S (A u).o (i u))) := by
    refine hs.snd.len.mask fun D l hj ↦ ?_
    refine (((hs.snd.pull l).get (i := Sigma.snd) hj).eq (hi.pull l)).iff fun j ↦ ?_
    simp [Piece.rows,Fin.val_inj]
  have mu : SP E (fun u ↦ .mat (overQ (A u).S.M)) := hs.fst.snd.fst
  have pu : SP E (fun u ↦ .mat (overQ (A u).S.P)) := hs.fst.snd.snd.fst
  refine place_program (a := a) (b := fun u ↦ (f u).toEquiv)
    (M := fun u ↦ Piece.oldM (A u).S (A u).o (i u))
    (P := fun u ↦ Piece.oldP (A u).S (i u) (d u))
    (L := fun u ↦ Piece.oldL (A u).S (i u) (d u))
    (hs.fst.fst.add hm) cols ?_ ?_ ?_
  · exact (mu.pickColumns cols).pickRows (rows.orderedIndices fun _ ↦ rfl)
  · have zero : SP E (fun u ↦ .vec (d u) fun _ ↦ .vec ((A u).S.part (i u)).card
        fun _ ↦ .rat 0) := hd.vec fun _ l _ ↦ (cols.len.pull l).vec fun T _ _ ↦ Run.zeroQ T
    refine ((pu.pickColumns cols).appendArray zero).congr fun u ↦ congrArg (Value.vec _) ?_
    funext w
    induction w using Fin.addCases with
    | left j =>
      rw [Fin.append_left]
      apply congrArg (Value.vec _)
      funext k
      simp [overQ,Piece.oldP,TUBlocks.coupling,f]
    | right j =>
      rw [Fin.append_right]
      apply congrArg (Value.vec _)
      funext k
      simp [Piece.oldP]
  have empty : SP E (fun u ↦ .vec (d u) fun _ ↦ .pair (.bit false) (.bit false)) :=
    hd.vec fun T _ _ ↦ (Run.no T).both (Run.no T)
  refine ht.snd.fst.both ((ht.snd.snd.appendArray empty).congr fun u ↦ congrArg (Value.vec _) ?_)
  funext w
  induction w using Fin.addCases <;> simp [Piece.oldL]

end

private def vertexCode {n v : ℕ} (ι : Fin n ↪ Fin v) (σ : Fin n → ℤˣ) :=
  Value.vec n fun j ↦ .pair (.idx (ι j).val) (.bit (decide (σ j = -1)))

section

variable {B : Ω → Block} {K : ∀ u, Configuration (B u)}
    {G : ∀ u, GraphicRealization (K u).H} {d : Ω → ℕ} {a : ∀ u, Fin (G u).v ↪ Fin (d u)}

private lemma vertex_program (hs : SP E (fun u ↦ firstConfiguration_aux_src (B u)))
    (hg : SP E (fun u ↦ (G u).encode))
    (ha : SP E (fun u ↦ .vec (G u).v fun j ↦ .idx (a u j).val)) :
    SP E (fun u ↦ vertexCode (Family.vertices (G u) (a u)) (Family.polarity (G u))) := by
  let v := fun u ↦ (G u).v
  have ht := (hs.fst.snd.snd.snd.get (i := fun u ↦ (B u).i) hs.snd).snd.snd
  have mask : SP E (fun u ↦ .mask (firstConfiguration_aux_V (B u))) := by
    refine ht.len.mask fun F l hj ↦ ?_
    exact ((ht.pull l).get (i := Sigma.snd) hj).fst.congr fun i ↦ by simp [firstConfiguration_aux_V]
  have orig := mask.orderedIndices (r := fun u ↦ (B u).m) fun _ ↦ rfl
  have hp := hg.snd.snd.snd.snd
  refine ha.len.vec fun D l hj ↦ ?_
  let R := fun i : Steps v ↦ fun k ↦ (G i.1).π k = i.2
  have hit : SP D (fun i ↦ .bit (decide (∃ k, R i k))) := by
    refine (hp.len.pull l).any fun F r hk ↦ ?_
    exact (((hp.pull (r.trans l)).get (i := Sigma.snd) hk).eq (hj.pull r)).iff fun _ ↦ Fin.val_inj
  apply hit.branchOn
  · intro F r
    let T := {i : Steps v // ∃ k, R i k}
    let z := r.trans l
    have pick : SP F (fun i : T ↦ .idx (Machine.pick i.property).val) := by
      refine (hp.len.pull z).selectIndex (R := fun i k ↦ R i.val k) (fun i ↦ i.property) ?_
      intro H s hk
      exact (((hp.pull (s.trans z)).get (i := Sigma.snd) hk).eq (hj.pull (s.trans r))).iff
        fun _ ↦ Fin.val_inj
    let j := fun i : T ↦ Machine.pick i.property
    have hv : SP F (fun i ↦ .idx (firstConfiguration_aux_v (B i.val.1) (j i)).val) :=
      (orig.pull z).indexAt pick
    have hn := ((ht.pull z).get (i := fun i ↦ firstConfiguration_aux_v (B i.val.1) (j i)) hv).snd
    refine (hv.both hn).congr fun i ↦ ?_
    let b := B i.val.1
    have eq : (G i.val.1).π (j i) = i.val.2 := pick_spec i.property
    have hz : (b.S.Λ b.i).sign (firstConfiguration_aux_v b (j i)) =
        some (firstConfiguration_aux_ε b (j i)) := (Option.some_get _).symm
    change Value.pair (.idx (firstConfiguration_aux_v b (j i)).val)
        (.bit (decide ((b.S.Λ b.i).sign (firstConfiguration_aux_v b (j i)) = some (-1)))) =
      .pair (.idx (Family.address (G i.val.1) (a i.val.1) i.val.2).val)
        (.bit (decide (Family.polarity (G i.val.1) i.val.2 = -1)))
    rw [hz,← eq,Family.address_terminal,Family.polarity_terminal]
    simp [b]
  intro F r
  let z := r.trans l
  have hv := (ht.len.pull z).add (((ha.pull l).get (i := Sigma.snd) hj).pull r)
  refine (hv.both (Run.no F)).congr fun i ↦ ?_
  have h : i.val.2 ∉ Set.range (G i.val.1).π := i.property
  change _ = Value.pair (.idx (Family.address (G i.val.1) (a i.val.1) i.val.2).val)
    (.bit (decide (Family.polarity (G i.val.1) i.val.2 = -1)))
  rw [Family.address,dite_eq_right h,Family.polarity,dite_eq_right h]
  simp

end

section

variable {m r : Ω → ℕ} {H : ∀ u, Host (m u)} {G : ∀ u, GraphicRealization (H u)}
    {ι : ∀ u, Fin (G u).v ↪ Fin (r u)} {σ : ∀ u, Fin (G u).v → ℤˣ}
    {T : ∀ u, Finset (Fin (H u).h)}

private lemma incident_program (hg : SP E (fun u ↦ (G u).encode))
    (ht : SP E (fun u ↦ .mask (T u))) :
    SP E (fun u ↦ .mask (incident (G u) (T u))) := by
  have he := hg.snd.snd.fst
  have ends := hg.snd.fst
  refine hg.fst.mask fun D l hi ↦ ?_
  let R := fun i : Steps (fun u ↦ (G u).v) ↦ fun j ↦ j ∈ T i.1 ∧
    ((G i.1).Γ.tail ((G i.1).e j) = i.2 ∨ (G i.1).Γ.head ((G i.1).e j) = i.2)
  refine ((ht.len.pull l).any (R := R) ?_).iff fun i ↦ ?_
  · intro F s hj
    let e := s.trans l
    have j := (he.pull e).get (i := Sigma.snd) hj
    have edge := (ends.pull e).get (i := fun k ↦ (G k.1.1).e k.2) j
    exact ((ht.pull e).mem hj).conj (((edge.fst.eq (hi.pull s)).iff fun _ ↦ Fin.val_inj).disj
      ((edge.snd.eq (hi.pull s)).iff fun _ ↦ Fin.val_inj))
  simp only [R,incident,mem_union,mem_image,Function.comp_apply]
  grind

private lemma labels_program (hr : SP E (fun u ↦ .idx (r u)))
    (hv : SP E (fun u ↦ vertexCode (ι u) (σ u)))
    (ht : SP E (fun u ↦ .mask (incident (G u) (T u)))) :
    SP E (fun u ↦ (labels (G u) (ι u) (σ u) (T u)).input) := by
  refine (Run.no E).both (Q := fun _ _ ↦ True) ?_
  refine hr.vec fun D l hw ↦ ?_
  let R := fun i : Steps r ↦ fun j ↦ j ∈ incident (G i.1) (T i.1) ∧ ι i.1 j = i.2
  have present : SP D (fun i ↦ .bit (decide (∃ j, R i j))) := by
    refine (ht.len.pull l).any fun F s hj ↦ ?_
    let e := s.trans l
    exact ((ht.pull e).mem hj).conj
      ((((hv.pull e).get (i := Sigma.snd) hj).fst.eq (hw.pull s)).iff fun _ ↦ Fin.val_inj)
  have minus : SP D (fun i ↦ .bit (decide (∃ j, R i j ∧ σ i.1 j = -1))) := by
    refine (ht.len.pull l).any fun F s hj ↦ ?_
    let e := s.trans l
    have hx := (hv.pull e).get (i := Sigma.snd) hj
    exact (((ht.pull e).mem hj).conj ((hx.fst.eq (hw.pull s)).iff fun _ ↦ Fin.val_inj)).conj hx.snd
  refine (present.both minus).congr fun i ↦ ?_
  have eq : decide (∃ j, R i j) =
      ((labels (G i.1) (ι i.1) (σ i.1) (T i.1)).sign i.2).isSome := by
    unfold R labels
    dsimp only
    split <;> rename_i h <;> simp [h]
  rw [eq]
  simp only [R,labels_sign,and_assoc]

end

section

variable {m r : Ω → ℕ} {H : ∀ u, Host (m u)} {G : ∀ u, GraphicRealization (H u)}
    {ι : ∀ u, Fin (G u).v ↪ Fin (r u)} {σ : ∀ u, Fin (G u).v → ℤˣ}

private lemma signed_map (hr : SP E (fun u ↦ .idx (r u)))
    (hv : SP E (fun u ↦ vertexCode (ι u) (σ u))) :
    SP E (fun u ↦ .mat (overQ (vertexMap (G u) (ι u) (σ u)))) := by
  refine hr.vec fun F l hi ↦ (hv.len.pull l).vector fun D f hj ↦ ?_
  have v := (hv.pull (f.trans l)).get (i := Sigma.snd) hj
  have z := v.snd.ite (Run.literal D (-1)) (Run.oneQ D)
  refine (((hi.pull f).eq v.fst).ite z (Run.zeroQ D)).congr fun j ↦ ?_
  let a := σ j.1.1 j.2
  have e : a = 1 ∨ a = -1 := (Int.isUnit_iff.mp a.isUnit).imp
    (fun e ↦ Units.ext e) (fun e ↦ Units.ext e)
  simp only [overQ,Matrix.map_apply,Int.coe_castRingHom,vertexMap,of_apply,signedUnit,Fin.val_inj]
  change (if _ then (if a = -1 then _ else _) else _) = Value.rat ((if _ then (a : ℤ) else 0 : ℤ) : ℚ)
  rcases e with e|e <;> rw [e] <;> split_ifs <;> norm_num at *

variable {n : Ω → ℕ} {F : ∀ u, Site (n u) (H u)}

private lemma exports (hr : SP E (fun u ↦ .idx (r u)))
    (hv : SP E (fun u ↦ vertexCode (ι u) (σ u))) (hg : SP E (fun u ↦ (G u).encode))
    (hf : SP E (fun u ↦ (F u).encode)) :
    SP E (fun u ↦ .integerMatrix ((outputP (G u) (ι u) (σ u) (F u)).submatrix id
      ((F u).F.orderIsoOfFin rfl))) := by
  have hp : SP E (fun u ↦ .mat (overQ ((F u).P.submatrix id ((F u).F.orderIsoOfFin rfl)))) :=
    hf.snd.snd.snd.fst
  have hu : SP E (fun u ↦ .mat (G u).Υ) := hg.snd.snd.snd.fst
  have p := ((signed_map (G := G) hr hv).matrixMul hu hp.len).matrixMul hp hf.fst.card
  refine p.congr fun u ↦ congrArg Value.mat ?_
  rw [← exactLift]
  have eq : (outputP (G u) (ι u) (σ u) (F u)).submatrix id ((F u).F.orderIsoOfFin rfl) =
      vertexMap (G u) (ι u) (σ u) * liftZ (G u) * (F u).P.submatrix id
        ((F u).F.orderIsoOfFin rfl) := by
    ext i j
    simp [outputP,Matrix.mul_apply]
  change _ = overQ ((outputP (G u) (ι u) (σ u) (F u)).submatrix id ((F u).F.orderIsoOfFin rfl))
  simp only [eq,overQ,Matrix.map_mul]

private lemma site_program {p : Ω → ℕ} {a : ∀ u, Fin (n u) ↪ Fin (p u)}
    (hr : SP E (fun u ↦ .idx (r u))) (hn : SP E (fun u ↦ .idx (p u)))
    (hv : SP E (fun u ↦ vertexCode (ι u) (σ u))) (hg : SP E (fun u ↦ (G u).encode))
    (ha : SP E (fun u ↦ .vec (n u) fun k ↦ .idx (a u k).val))
    (hf : SP E (fun u ↦ (F u).encode)) :
    SP E (fun u ↦ coded (Piece.place
      ((Function.Embedding.subtype (· ∈ (F u).F)).trans (a u)) (F u).M
      (outputP (G u) (ι u) (σ u) (F u)) (labels (G u) (ι u) (σ u) (F u).T))) := by
  let ord := fun u ↦ ((F u).F.orderIsoOfFin rfl).toEquiv
  have ind := hf.fst.orderedIndices fun _ ↦ rfl
  refine place_program (a := fun u ↦ (Function.Embedding.subtype (· ∈ (F u).F)).trans (a u))
    (b := ord) (M := fun u ↦ (F u).M) (P := fun u ↦ outputP (G u) (ι u) (σ u) (F u))
    (L := fun u ↦ labels (G u) (ι u) (σ u) (F u).T) hn ?_ hf.snd.fst
    (exports (G := G) (F := F) hr hv hg hf)
    (labels_program (G := G) (T := fun u ↦ (F u).T) hr hv
      (incident_program (G := G) hg hf.snd.snd.snd.snd))
  exact ind.len.vec fun _ l hk ↦ (ha.pull l).get
    (i := fun i ↦ (ord i.1 i.2).val) ((ind.pull l).indexAt hk)

end

section

variable {B : Ω → Block} {K : ∀ u, Configuration (B u)} {G : ∀ u, GraphicRealization (K u).H}
    {d m : Ω → ℕ} {a : ∀ u, Fin (G u).v ↪ Fin (d u)}
    {c : ∀ u, Fin (K u).newCols ↪ Fin (m u)}

private lemma large_program (hs : SP E (fun u ↦ firstConfiguration_aux_src (B u)))
    (hk : SP E (fun u ↦ (K u).encode)) (hg : SP E (fun u ↦ (G u).encode))
    (hd : SP E (fun u ↦ .idx (d u))) (hm : SP E (fun u ↦ .idx (m u)))
    (ha : SP E (fun u ↦ .vec (G u).v fun j ↦ .idx (a u j).val))
    (hc : SP E (fun u ↦ .vec (K u).newCols fun j ↦ .idx (c u j).val)) :
    SP E (fun u ↦ .vec (K u).s fun j ↦ coded (Piece.site (G u) (Family.vertices (G u) (a u))
      (Family.polarity (G u)) (Family.blockCols (B u) (K u) (c u)) j)) := by
  let b := fun u ↦ Family.blockCols (B u) (K u) (c u)
  have orig := (hs.fst.snd.snd.snd.get (i := fun u ↦ (B u).i) hs.snd).fst
  have hn := hs.fst.fst
  have hv := vertex_program (B := B) (K := K) (G := G) hs hg ha
  have hi : SP E (fun u ↦ .vec (K u).newCols fun j ↦ .idx ((B u).n + (c u j).val)) :=
    hc.len.vec fun _ l hj ↦ (hn.pull l).add ((hc.pull l).get (i := Sigma.snd) hj)
  have cols : SP E (fun u ↦ .vec ((B u).size + (K u).newCols) fun j ↦ .idx (b u j).val) := by
    refine ((orig.orderedIndices (r := fun u ↦ (B u).size) (fun _ ↦ rfl)).appendArray hi).congr
      fun u ↦ congrArg (Value.vec _) ?_
    funext j
    induction j using Fin.addCases <;> simp [b,Family.blockCols_fun]
  have nr := hs.fst.snd.snd.fst.len.add hd
  refine hk.snd.snd.len.vec fun D l hj ↦ ?_
  exact site_program (E := D) (H := fun i ↦ (K i.1).H) (G := fun i ↦ G i.1)
    (ι := fun i ↦ Family.vertices (G i.1) (a i.1)) (σ := fun i ↦ Family.polarity (G i.1))
    (F := fun i ↦ (K i.1).site i.2) (a := fun i ↦ b i.1)
    (nr.pull l) ((hn.add hm).pull l) (hv.pull l) (hg.pull l) (cols.pull l)
    ((hk.snd.snd.pull l).get (i := Sigma.snd) hj)

end

section

variable {A : Ω → Data} {i : ∀ u, Fin (A u).S.t} {P : ∀ u, Work (A u) (i u)}

private lemma as_small {A : Data} {i : Fin A.S.t} (p : Work A i) (h : ¬A.large i) :
    p = .small h := by
  cases p with
  | small => rfl
  | large l => exact (h l).elim

private lemma as_large {A : Data} {i : Fin A.S.t} (p : Work A i) (h : A.large i) :
    ∃ G, p = .large h G := by
  cases p with
  | small l => exact (l h).elim
  | large _ G => exact ⟨G,rfl⟩

private def lengths {A : Data} {i : Fin A.S.t} (p : Work A i) :=
  Value.pair (.idx p.cols) (.idx p.verts)

private lemma sizes (hs : SP E (fun u ↦ src (A u))) (hi : SP E (fun u ↦ .idx (i u).val))
    (hp : SP E (fun u ↦ encode (P u))) :
    SP E (fun u ↦ lengths (P u)) := by
  refine (size_test (A := A) (i := i) hs hi).branchOn ?_ ?_
  · intro F l
    choose G eq using fun u : {u // (A u).large (i u)} ↦ as_large (P u.val) u.property
    have h : SP F (fun u ↦ .pair (reduced ((A u.val).block (i u.val) u.property)).encode
        (G u).encode) := (hp.pull l).congr fun u ↦ by rw [eq u]; rfl
    exact (h.fst.fst.snd.both h.snd.fst).congr fun u ↦ by rw [eq u]; rfl
  intro F _
  exact ((Run.zero F).both (Run.zero F)).congr fun u ↦ by rw [as_small (P u.val) u.property]; rfl

variable {d m : Ω → ℕ} {a : ∀ u, Fin (P u).verts ↪ Fin (d u)}
    {c : ∀ u, Fin (P u).cols ↪ Fin (m u)}

private def array {A : Data} {i : Fin A.S.t} (p : Work A i) {m d : ℕ}
    (c : Fin p.cols ↪ Fin m) (a : Fin p.verts ↪ Fin d) :=
  Value.vec p.count fun j ↦ coded (p.build c a j)

private lemma fill_large (big : ∀ u, (A u).large (i u))
    (hs : SP E (fun u ↦ src (A u))) (hi : SP E (fun u ↦ .idx (i u).val))
    (hp : SP E (fun u ↦ encode (P u)))
    (hd : SP E (fun u ↦ .idx (d u))) (hm : SP E (fun u ↦ .idx (m u)))
    (ha : SP E (fun u ↦ .vec (P u).verts fun j ↦ .idx (a u j).val))
    (hc : SP E (fun u ↦ .vec (P u).cols fun j ↦ .idx (c u j).val)) :
    SP E (fun u ↦ array (P u) (c u) (a u)) := by
  choose G eq using fun u ↦ as_large (P u) (big u)
  have he := funext eq
  subst P
  let B := fun u ↦ (A u).block (i u) (big u)
  have h : SP E (fun u ↦ .pair (reduced (B u)).encode (G u).encode) := hp
  exact large_program (B := B) (K := fun u ↦ reduced (B u)) (G := G) (a := a) (c := c)
    (hs.fst.both hi) h.fst h.snd hd hm ha hc

private lemma fill_small (small : ∀ u, ¬(A u).large (i u))
    (hs : SP E (fun u ↦ src (A u))) (hi : SP E (fun u ↦ .idx (i u).val))
    (hd : SP E (fun u ↦ .idx (d u))) (hm : SP E (fun u ↦ .idx (m u))) :
    SP E (fun u ↦ array (P u) (c u) (a u)) := by
  have he := funext fun u ↦ as_small (P u) (small u)
  subst P
  have h := keep_program (A := A) (i := i) hs hi hd hm
  exact (Run.one E).vec fun _ l _ ↦ h.pull l

private lemma fill (hs : SP E (fun u ↦ src (A u))) (hi : SP E (fun u ↦ .idx (i u).val))
    (hp : SP E (fun u ↦ encode (P u)))
    (hd : SP E (fun u ↦ .idx (d u))) (hm : SP E (fun u ↦ .idx (m u)))
    (ha : SP E (fun u ↦ .vec (P u).verts fun j ↦ .idx (a u j).val))
    (hc : SP E (fun u ↦ .vec (P u).cols fun j ↦ .idx (c u j).val)) :
    SP E (fun u ↦ array (P u) (c u) (a u)) := by
  refine (size_test (A := A) (i := i) hs hi).branchOn ?_ ?_
  · intro F l
    exact fill_large (E := F) (A := fun u ↦ A u.val) (i := fun u ↦ i u.val)
      (P := fun u ↦ P u.val) (a := fun u ↦ a u.val) (c := fun u ↦ c u.val)
      (fun u ↦ u.property) (hs.pull l) (hi.pull l) (hp.pull l)
      (hd.pull l) (hm.pull l) (ha.pull l) (hc.pull l)
  intro F l
  exact fill_small (E := F) (A := fun u ↦ A u.val) (i := fun u ↦ i u.val)
    (P := fun u ↦ P u.val) (a := fun u ↦ a u.val) (c := fun u ↦ c u.val)
    (fun u ↦ u.property) (hs.pull l) (hi.pull l) (hd.pull l) (hm.pull l)

end

private lemma slots {t : Ω → ℕ} {r : ∀ u, Fin (t u) → ℕ} {i : ∀ u, Fin (t u)}
    (hr : SP E (fun u ↦ counts (r u))) (hi : SP E (fun u ↦ .idx (i u).val)) :
    SP E (fun u ↦ .vec (r u (i u)) fun j ↦ .idx (slot (r u) (i u) j).val) := by
  refine (hr.get (i := i) hi).vec fun D l hj ↦ ?_
  exact at_slot (E := D) (t := fun j ↦ t j.1) (r := fun j ↦ r j.1)
    (i := fun j ↦ i j.1) (j := Sigma.snd) (hr.pull l) (hi.pull l) hj

set_option maxHeartbeats 800000 in
lemma pack : Pack := by
  intro Ω D A P h
  have ht := h.snd.len
  let r := fun u i ↦ (P u i).verts
  let t := fun u i ↦ (P u i).cols
  have z : SP D (fun u ↦ .vec (A u).S.t fun i ↦ lengths (P u i)) := by
    refine ht.vec fun F l hi ↦ ?_
    exact sizes (E := F) (A := fun i ↦ A i.1) (i := Sigma.snd) (P := fun i ↦ P i.1 i.2)
      (h.fst.pull l) hi ((h.snd.pull l).get (i := Sigma.snd) hi)
  have hr : SP D (fun u ↦ counts (r u)) :=
    ht.vec fun _ l hi ↦ ((z.pull l).get (i := Sigma.snd) hi).snd
  have hc : SP D (fun u ↦ counts (t u)) :=
    ht.vec fun _ l hi ↦ ((z.pull l).get (i := Sigma.snd) hi).fst
  have parts : SP D (fun u ↦ .vec (A u).S.t fun i ↦
      array (P u i) (slot (t u) i) (slot (r u) i)) := by
    refine ht.vec fun F l hi ↦ ?_
    exact fill (E := F) (A := fun i ↦ A i.1) (i := Sigma.snd) (P := fun i ↦ P i.1 i.2)
      (a := fun i ↦ slot (r i.1) i.2) (c := fun i ↦ slot (t i.1) i.2) (h.fst.pull l) hi
      ((h.snd.pull l).get (i := Sigma.snd) hi) (hr.sumIdxArray.pull l) (hc.sumIdxArray.pull l)
      (slots (E := F) (t := fun i ↦ (A i.1).S.t) (r := fun i ↦ r i.1) (i := Sigma.snd)
        (hr.pull l) hi)
      (slots (E := F) (t := fun i ↦ (A i.1).S.t) (r := fun i ↦ t i.1) (i := Sigma.snd)
        (hc.pull l) hi)
  have flat := flatten (t := fun u ↦ (A u).S.t) (r := fun u i ↦ (P u i).count)
    (f := fun u i j ↦ coded ((family (P u)).pieces i j)) parts
  exact merge_program (W := fun u ↦ (family (P u)).all)
    (h.fst.fst.fst.add hc.sumIdxArray) (h.fst.fst.snd.snd.fst.len.add hr.sumIdxArray) flat

end Compute
end graphicHostReduction_aux_construction
end GroupOptimization.DeltaModularIP
end
