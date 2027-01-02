import GroupOptimization.DeltaModularIP.StableSetsAndBoxOptimization.StableSets.TwoVariableSystemsHelpers

noncomputable section

namespace GroupOptimization.DeltaModularIP.StableBox

open Matrix Module GroupSFM.Machine ResiduePatterns
open Polyhedra (intVec ratVec)
open Circuits (realMat)
open scoped Classical Pointwise

variable {n m t k g ν : ℕ} {E G : Type}

variable {H : SimpleGraph (Fin n)} {K : Type} [Ring K]

open oddCyclePackingLP_aux_Proof
open stableSetsWithPackingCertificate_aux_data
open simultaneousStableSets_aux_data

namespace twoVariableSystems_aux_data

open StableBoxApp Finset

variable {q : ℕ} [AddCommGroup G] [Fintype G] {R : Readings n m} {c : Fin n → ℤ}
  {ψ : (Fin n → ℤ) → G} {r : G} {s : Fin n → ℝ} {x : Fin n → ℤ}

open Shared Shared.Stable
open GroupConstrainedIP Certificates TrimodularIP.Program TrimodularIP.Margin GroupSFM
local notation "BinRun" => TrimodularIP.Margin.Binary

section

open Stable.Box Stable.Box.BoxLP Stable.WalkLP
open Stable.Clause (Literal)
open private FiniteLP.OptionalRequest FiniteLP.OptionalRequest.mk FiniteLP.OptionalRequest.src FiniteLP.OptionalRequest.solve FiniteLP.OptionalRequest.accept
  from GroupOptimization.DeltaModularIP.Shared.FiniteLP.OptionalLP

open private recover from GroupOptimization.DeltaModularIP.Shared.Stable.LabelRec

/-- Use the optional LP program (Paper II, Lemma 2.1) with the number of
input words as its operation parameter. Right hand sides may be large. -/
private theorem twoVariableSystems_aux_optional :
    ∃ (code : ICode) (d e : ℕ), ∀ {m n : ℕ} (P : FiniteLP.Problem (Fin m) (Fin n)),
      P.Small 2 → P.noRay → Runs code d e P.input.words P.input fun out ↦
        ∃ (p : ℕ) (x : Fin n → ℤ), 0 < p ∧
          ((∃ y, P.holds y) → P.maximizes (fun j ↦ (x j : ℚ) / (p : ℚ))) ∧
          out = .pair (.rat p) (.integerVector x) := by
  let N := fun i : FiniteLP.OptionalRequest 2 ↦ (FiniteLP.OptionalRequest.src i).words
  have words : Time N N := Small.base
  let E := make N FiniteLP.OptionalRequest.src words
  have arg : Act E FiniteLP.OptionalRequest.src := Act.arg _ rfl
  obtain ⟨out,ho,ok⟩ := FiniteLP.OptionalRequest.solve arg
  obtain ⟨code,d,e,run⟩ := Act.finish (N := N) (src := FiniteLP.OptionalRequest.src)
    (h := words) (accept := FiniteLP.OptionalRequest.accept) ho ok
  exact ⟨code,d,e,fun {m n} P small ray ↦ run (FiniteLP.OptionalRequest.mk m n P small ray)⟩

variable {Ω : Type} {D : Env Ω} {N K : Ω → ℕ}
  {C : ∀ i, Stable.Box.System (Fin (N i))}
  {d : ∀ i, Literal (Fin (N i)) → ℤ} {w : ∀ i, Fin (N i) → ℤ}

private theorem twoVariableSystems_aux_rhsCode (h : SP D (fun i ↦ .idx (N i)))
    (info : SP D (fun i ↦ twoVariableSystems_aux_payload (C i)))
    (lim : SP D (fun i ↦ (states (N i)).weights (d i))) :
    SP D (fun i ↦ (BoxLP.rows (N i)).weights fun p ↦ BoxLP.rhs (C i) (d i) p.1 p.2) := by
  let L := fun i ↦ states (N i)
  have len := statesCount h
  refine Stable.NumberLP.prodTable L L (fun i p ↦ .rat (BoxLP.rhs (C i) (d i) p.1 p.2)) len ?_
  refine len.vec fun F l a ↦ (len.pull l).vec fun U r b ↦ ?_
  have p := atKey (E := F) (fun i ↦ L i.1) a
  have q := atKey (E := U) (fun i ↦ L i.1.1) b
  have same := ((nodeParts (h.pull l) p).1.pull r).eqFin (nodeParts (h.pull (r.trans l)) q).1
  have up := (info.fst.pull l).entry a
  have aux := (lim.pull l).entry a
  have pair := (((info.snd.pull l).get (i := fun i ↦ i.2) a).pull r).entry b
  refine (same.ite (((up.addQ up).minQ aux).pull r) pair).congr fun i ↦ ?_
  by_cases eq : ((L i.1.1).e i.1.2).1 = ((L i.1.1).e i.2).1 <;>
    simp [BoxLP.rhs,L,states,vertices] at eq ⊢ <;> simp [eq,two_mul]
  rfl

private theorem twoVariableSystems_aux_tiltCode (k : SP D (fun i ↦ .rat (K i : ℤ)))
    (data : SP D (fun i ↦ .integerVector (w i))) :
    SP D (fun i ↦ .integerVector (Stable.Box.tilt (K i) (w i))) := by
  have radix : SP D (fun i ↦ .rat (Stable.Box.base (K i))) :=
    (((Run.const D 4).castQ.mulQ k).addQ (Run.const D 3).castQ).congr fun _ ↦ by simp [Stable.Box.base]
  have scale := radix.powQ data.len
  refine data.len.vector fun _ l j ↦ ?_
  have high := (scale.pull l).mulQ ((data.pull l).entry j)
  exact (high.addQ ((radix.pull l).powQ j)).congr fun _ ↦ by simp [Stable.Box.tilt]

private theorem twoVariableSystems_aux_gridAct (seed : Act D (fun _ ↦ Seed.seed true))
    (info : Act D (fun i ↦ twoVariableSystems_aux_payload (C i)))
    (lim : Act D (fun i ↦ (states (N i)).weights (d i)))
    (cost : Act D (fun i ↦ .integerVector (w i))) (sep : ∀ i, separates (C i).k (w i)) :
    ∃ t : ∀ i, Fin (N i) → ℤ,
      (∀ i, (∃ x, region (C i) (d i) x) → best (C i) (d i) (w i) (grid (t i))) ∧
      Act D (fun i ↦ .integerVector (Stable.Box.floor (t i))) := by
  let P := fun i ↦ BoxLP.model (C i) (d i) (w i)
  have mat := mapAct seed cost fun _ h ↦ BoxLP.matrixCode (n := N) h.len
  have b := mapAct seed (cost.pair (info.pair lim)) fun _ h ↦
    twoVariableSystems_aux_rhsCode (C := C) (d := d) h.fst.len h.snd.fst h.snd.snd
  have arg : Act D (fun i ↦ (P i).input) := seed.pair (mat.pair (b.pair cost))
  obtain ⟨q,a,e,run⟩ := twoVariableSystems_aux_optional
  obtain ⟨out,code,reply⟩ := subroutine (q := q) (d := a) (e := e) arg (wordBound arg)
    fun i ↦ run (P i) (BoxLP.small _ _ _) (BoxLP.noRay _ _ _)
  choose p x pos opt he using reply
  let t := fun i j ↦ 2 * x i j / (p i : ℤ)
  refine ⟨t,?_,?_⟩
  · rintro i ⟨z,hz⟩
    exact recover (sep i) (pos i) (BoxLP.decode _ _ _ _
      (opt i ⟨z,(BoxLP.feasible _ _ _ _).mpr hz⟩))
  have doubled : Act D (fun i ↦ .integerVector (t i)) := by
    refine computeAct seed (actCongr code he) fun E silent' h ↦ ?_
    have num : SP E (fun i ↦ .heights fun j ↦ 2 * x i j) := by
      refine h.snd.len.vector fun _ l j ↦ ?_
      have v := (h.snd.pull l).entry j
      exact (v.addQ v).congr fun _ ↦ by simp [two_mul]
    have den : SP E (fun i ↦ .heights fun _ : Fin (N i) ↦ (p i : ℤ)) := by
      refine h.snd.len.vector fun _ l _ ↦ ?_
      exact (h.fst.pull l).congr fun _ ↦ by simp
    have both := num.divArrayPass den silent' fun i _ ↦ by exact_mod_cast pos i
    exact both.share silent' fun _ l a ↦ a.fst.integer (l.silent silent')
  refine computeAct seed doubled fun E hs h ↦ ?_
  exact TrimodularIP.Short.Translation.divideCode (d := fun _ ↦ 2) hs h ((Run.const E 2).castQ)

end

section

open Stable.Box (holds limits grid best region gridDigits)
open Stable.Clause (Literal)
open IP

private def twoVariableSystems_aux_radius (g : ℕ) (R : Readings n m) := R.Ξ + g + 1

private def twoVariableSystems_aux_startLimits (k : ℕ) (_ : Literal (Fin n)) := 2 * (k : ℤ)

/-- An outstanding half bound can replace any one of the literal limits. -/
private def twoVariableSystems_aux_pending (k b : ℕ) (d l : Literal (Fin n) → ℤ) : Prop :=
  (∀ i, |l i| ≤ 2 * (k : ℤ) + 1) ∧ (univ.filter fun i ↦ l i ≠ d i).card ≤ b

private def twoVariableSystems_aux_tried (g ν : ℕ) (R : Readings n m) (c z : Fin n → ℤ)
    (b : ℕ) (d : Literal (Fin n) → ℤ) (xs : List (Fin n → ℤ)) : Prop :=
  let k := twoVariableSystems_aux_radius g R
  let C := twoVariableSystems_aux_system R z k
  (∀ y ∈ xs, intVec ℝ y ∈ R.Q) ∧
  ∀ l, twoVariableSystems_aux_pending k b d l → (∃ y, region C l y) →
    ∀ x, holds C x →
      (∀ t, best C l (Stable.Box.tilt k c) (grid t) → ∀ i, |t i - 2 * x i| ≤ 1) →
    ∀ {G : Type} [AddCommGroup G] [Fintype G], Fintype.card G ≤ g →
      ∀ ψ : (Fin n → ℤ) → G, R.labels ν ψ →
        ∃ y ∈ xs, ψ y = ψ (z+x) ∧ c ⬝ᵥ (z+x) ≤ c ⬝ᵥ y

private theorem twoVariableSystems_aux_leaf {z t : Fin n → ℤ} (hν : 1 ≤ ν)
    {d : Literal (Fin n) → ℤ} {xs : List (Fin n → ℤ)}
    (opt : (∃ y, region (twoVariableSystems_aux_system R z (twoVariableSystems_aux_radius g R)) d y) →
      best (twoVariableSystems_aux_system R z (twoVariableSystems_aux_radius g R)) d (Stable.Box.tilt (twoVariableSystems_aux_radius g R) c) (grid t))
    (lists : twoVariableSystems_aux_covers g (2*ν) (twoVariableSystems_aux_system R (z + Stable.Box.floor t) 1) (twoVariableSystems_aux_price c 1) xs) :
    twoVariableSystems_aux_tried g ν R c z 0 d (xs.map ((z + Stable.Box.floor t) + ·)) := by
  let u := z + Stable.Box.floor t
  constructor
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    exact ((twoVariableSystems_aux_holds ..).mp (lists.1 y hy)).1
  intro l pending exist x hx near G _ _ order ψ label
  have eq : l = d := by
    ext i
    by_contra ne
    have mem : i ∈ univ.filter fun i ↦ l i ≠ d i := mem_filter.mpr ⟨mem_univ _,ne⟩
    exact (not_lt_of_ge pending.2) (card_pos.mpr ⟨_,mem⟩)
  subst l
  have close := near _ (opt exist)
  have hy : holds (twoVariableSystems_aux_system R u 1) (z+x-u) := by
    refine (twoVariableSystems_aux_holds ..).mpr ⟨by simpa using ((twoVariableSystems_aux_holds ..).mp hx).1,fun i ↦ ?_⟩
    have := abs_le.mp (close i)
    simp only [u,Stable.Box.floor,Pi.sub_apply,Pi.add_apply,abs_le]
    omega
  have small : twoVariableSystems_aux_local (2*ν) (fun v ↦ ψ (u+v)) := by
    intro I X f h
    exact twoVariableSystems_aux_switch hν label (fun S ↦ u + X S) f fun i S T eq ↦ by
      simp only [Pi.add_apply,h i S T eq]
  obtain ⟨v,hv,ev,win⟩ := lists.2 order (fun v ↦ ψ (u+v)) small (ψ (z+x))
    ⟨_,hy,by simp⟩
  refine ⟨u+v,List.mem_map.mpr ⟨v,hv,rfl⟩,ev,?_⟩
  have le := (twoVariableSystems_aux_compare c 1 _ _ ((twoVariableSystems_aux_holds ..).mp hy).2
    ((twoVariableSystems_aux_holds ..).mp (lists.1 _ hv)).2).mp (win _ hy (by simp))
  rw [dotProduct_sub] at le
  rw [dotProduct_add c u]
  linarith

private theorem twoVariableSystems_aux_root {b : ℕ} (hν : 1 ≤ ν) (hb : BlockingBound g (2*ν) b)
    {a : Fractions n} {xs : List (Fin n → ℤ)} (center : twoVariableSystems_aux_center R.Q c a)
    (lists : twoVariableSystems_aux_tried g ν R c (twoVariableSystems_aux_floor a) b (twoVariableSystems_aux_startLimits (twoVariableSystems_aux_radius g R)) xs) :
    twoVariableSystems_aux_answer g ν R c xs := by
  let k := twoVariableSystems_aux_radius g R
  let z := twoVariableSystems_aux_floor a
  let s := ratVec ℝ a.val
  let C := twoVariableSystems_aux_system R z k
  have lift (y : Fin n → ℤ) (hy : intVec ℝ y ∈ R.Q ∧
      ∀ i, |(y i : ℝ) - s i| ≤ (R.Ξ : ℝ) + g) : holds C (y-z) := by
    refine (twoVariableSystems_aux_holds ..).mpr ⟨by simpa using hy.1,fun i ↦ ?_⟩
    have le := (abs_add_le ((y i : ℝ) - s i) (s i - (z i : ℝ))).trans
      (add_le_add (hy.2 i) (twoVariableSystems_aux_near a i))
    rw [sub_add_sub_cancel] at le
    rw [Pi.sub_apply]
    unfold k twoVariableSystems_aux_radius
    exact_mod_cast le
  refine ⟨s,center,lists.1,?_⟩
  rintro G _ _ order ψ lab r ⟨y,hy,ey⟩
  let φ := fun u ↦ ψ (z+u)
  let w := Stable.Box.tilt k c
  have small : twoVariableSystems_aux_local (2*ν) φ := by
    intro I X f h
    exact twoVariableSystems_aux_switch hν lab (fun S ↦ z + X S) f fun i S T eq ↦ by
      simp only [Pi.add_apply,h i S T eq]
  obtain ⟨x,hx,eq,win⟩ := twoVariableSystems_aux_bestExists C w (fun u ↦ φ u = r) ⟨_,lift _ hy,by simp [φ,ey]⟩
  obtain ⟨P,card,near⟩ := twoVariableSystems_aux_capture (ψ := φ) hb order small C w x hx
    (fun v hv e ↦ win v hv (e.trans eq)) (gridDigits k c).1
  have pending : twoVariableSystems_aux_pending k b (twoVariableSystems_aux_startLimits k) (limits C x P) := by
    constructor
    · intro i
      have h := abs_le.mp (((twoVariableSystems_aux_holds ..).mp hx).2 i.1)
      simp only [C,twoVariableSystems_aux_system,limits,Stable.Box.atLit,Stable.Box.act,abs_le]
      split_ifs <;> omega
    apply le_trans _ card
    refine card_le_card fun i hi ↦ by_contra fun no ↦ (mem_filter.mp hi).2 ?_
    simp [limits,C,twoVariableSystems_aux_system,twoVariableSystems_aux_startLimits,no]
  obtain ⟨v,hv,ev,le⟩ := lists.2 _ pending ⟨_,Stable.Box.relax (Stable.Box.lifted_region hx) P⟩
    x hx near order ψ lab
  refine ⟨v,hv,ev.trans eq,fun u hu eu ↦ ?_⟩
  have profit : c ⬝ᵥ (u-z) ≤ c ⬝ᵥ x := by
    refine le_of_not_gt fun gt ↦ (win _ (lift u hu) (by simp [φ,eu])).not_gt ?_
    exact (gridDigits k c).2 _ _ (twoVariableSystems_aux_small hx) (twoVariableSystems_aux_small (lift u hu)) gt
  change c ⬝ᵥ (z+x) ≤ _ at le
  rw [dotProduct_sub] at profit
  rw [dotProduct_add] at le
  linarith

end

section

variable {Ω Δ : Type} {N W : Ω → ℕ} {a b c : Ω → Value}

private def twoVariableSystems_aux_fit (N W : Ω → ℕ) (a : Ω → Value) :=
  Time N (fun i ↦ (a i).words) ∧ Time W (fun i ↦ (a i).width)

private theorem twoVariableSystems_aux_scales (r : twoVariableSystems_aux_run N W a b) : twoVariableSystems_aux_fit N W a ∧ twoVariableSystems_aux_fit N W b := by
  obtain ⟨_,_,exec,_,ht,hb⟩ := r
  exact ⟨⟨ht.mono fun i ↦ (ProgramBounds.execSize (exec i)).1,
    hb.mono fun i ↦ (ProgramBounds.execSize (exec i)).2.1⟩,
    ht.mono fun i ↦ (ProgramBounds.execSize (exec i)).2.2.1,
    hb.mono fun i ↦ (ProgramBounds.execSize (exec i)).2.2.2⟩

private theorem twoVariableSystems_aux_pairFit (h : twoVariableSystems_aux_fit N W a) (k : twoVariableSystems_aux_fit N W b) :
    twoVariableSystems_aux_fit N W (fun i ↦ .pair (a i) (b i)) := ⟨(h.1.add k.1).add (.const 1),h.2.max k.2⟩

private theorem twoVariableSystems_aux_pair (h : twoVariableSystems_aux_run N W a b) (k : twoVariableSystems_aux_run N W a c) :
    twoVariableSystems_aux_run N W a (fun i ↦ .pair (b i) (c i)) := by
  have u := (twoVariableSystems_aux_scales h).2
  have v := (twoVariableSystems_aux_scales k).2
  have p := twoVariableSystems_aux_pairFit u v
  obtain ⟨q,t,ex,zero,ht,hb⟩ := h
  obtain ⟨r,s,ey,none,st,sb⟩ := k
  exact ⟨.pair q r,fun i ↦ .pair (t i) (s i) (b i) (c i),fun i ↦ .pair (ex i) (ey i),
    fun i ↦ by simp [Cost.pair,Cost.join,zero,none],
    ((ht.add st).add (.const 1)).add (((((Small.const 1).add u.1).add v.1).add p.1).pow 2),
    (hb.max sb).max p.2⟩

private theorem twoVariableSystems_aux_prim (p : Prim) (h : twoVariableSystems_aux_fit N W a) (eval : ∀ i, p.eval (a i) = some (b i))
    (words : ∀ i, (b i).words ≤ (a i).words) (bits : ∀ i, (b i).width ≤ (a i).width) :
    twoVariableSystems_aux_run N W a b :=
  ⟨.code (.rational (.prim p)),fun i ↦ .step (a i) (b i),
   fun i ↦ .code (.rational (.prim (eval i))),fun _ ↦ rfl,
   ((h.1.add (h.1.mono words)).add (.const 1)).pow 2,h.2.max (h.2.mono bits)⟩

private theorem twoVariableSystems_aux_fst (h : twoVariableSystems_aux_fit N W (fun i ↦ .pair (a i) (b i))) :
    twoVariableSystems_aux_run N W (fun i ↦ .pair (a i) (b i)) a :=
  twoVariableSystems_aux_prim .fst h (fun _ ↦ rfl) (fun _ ↦ by simp [Value.words]; omega) (fun _ ↦ le_max_left ..)

private theorem twoVariableSystems_aux_snd (h : twoVariableSystems_aux_fit N W (fun i ↦ .pair (a i) (b i))) :
    twoVariableSystems_aux_run N W (fun i ↦ .pair (a i) (b i)) b :=
  twoVariableSystems_aux_prim .snd h (fun _ ↦ rfl) (fun _ ↦ by simp [Value.words]; omega) (fun _ ↦ le_max_right ..)

private theorem twoVariableSystems_aux_pull (h : twoVariableSystems_aux_run N W a b) (π : Δ → Ω) :
    twoVariableSystems_aux_run (N ∘ π) (W ∘ π) (a ∘ π) (b ∘ π) := by
  obtain ⟨p,t,exec,calls,ht,hb⟩ := h
  exact ⟨p,t ∘ π,fun i ↦ exec _,fun i ↦ calls _,ht.pull π,hb.pull π⟩

private theorem twoVariableSystems_aux_if {C : Ω → Prop} [DecidablePred C]
    (test : twoVariableSystems_aux_run N W a (fun i ↦ .bit (decide (C i))))
    (yes : twoVariableSystems_aux_run (fun i : Subtype C ↦ N i.1) (fun i ↦ W i.1) (fun i ↦ a i.1) (fun i ↦ b i.1))
    (no : twoVariableSystems_aux_run (fun i : {i // ¬C i} ↦ N i.1) (fun i ↦ W i.1) (fun i ↦ a i.1) (fun i ↦ b i.1)) :
    twoVariableSystems_aux_run N W a b := by
  obtain ⟨p,t,ep,cp,tp,bp⟩ := test
  obtain ⟨q,u,eq,cq,tq,bq⟩ := yes
  obtain ⟨r,v,er,cr,tr,br⟩ := no
  let k := fun i ↦ if h : C i then u ⟨i,h⟩ else v ⟨i,h⟩
  have ht : Time N (fun i ↦ (k i).time) := by
    obtain ⟨d,hd⟩ := tq.bound
    obtain ⟨e,he⟩ := tr.bound
    refine ⟨max d e,fun i B _ ↦ ?_⟩
    dsimp only [k]
    split
    · next h => exact (hd ⟨i,h⟩).trans ((Nat.pow_le_pow_left (show N i+2 ≤ N i+B+2 by omega) d).trans (Nat.pow_le_pow_right (by omega) (le_max_left ..)))
    next h => exact (he ⟨i,h⟩).trans ((Nat.pow_le_pow_left (show N i+2 ≤ N i+B+2 by omega) e).trans (Nat.pow_le_pow_right (by omega) (le_max_right ..)))
  have hb : Time W (fun i ↦ (k i).bits) := by
    obtain ⟨d,hd⟩ := bq.bound
    obtain ⟨e,he⟩ := br.bound
    refine ⟨max d e,fun i B _ ↦ ?_⟩
    dsimp only [k]
    split
    · next h => exact (hd ⟨i,h⟩).trans ((Nat.pow_le_pow_left (show W i+2 ≤ W i+B+2 by omega) d).trans (Nat.pow_le_pow_right (by omega) (le_max_left ..)))
    next h => exact (he ⟨i,h⟩).trans ((Nat.pow_le_pow_left (show W i+2 ≤ W i+B+2 by omega) e).trans (Nat.pow_le_pow_right (by omega) (le_max_right ..)))
  refine ⟨.branch p q r,fun i ↦ (t i).join (k i),?_,?_,(tp.add ht).add (.const 1),bp.max hb⟩
  · intro i
    dsimp only [k]
    split
    · next h => exact .branchT (by simpa [h] using ep i) (eq ⟨i,h⟩)
    next h => exact .branchF (by simpa [h] using ep i) (er ⟨i,h⟩)
  intro i
  simp only [Cost.join,cp,zero_add,k]
  split <;> [apply cq; apply cr]

end

section

variable {Ω : Type} {N W : Ω → ℕ} {a b c : Ω → Value}
  {m : Ω → ℕ} {v : ∀ i, Fin (m i) → Value}

private theorem twoVariableSystems_aux_then (h : twoVariableSystems_aux_run N W a b) (p : Prim) (eval : ∀ i, p.eval (b i) = some (c i))
    (words : ∀ i, (c i).words ≤ (b i).words) (bits : ∀ i, (c i).width ≤ (b i).width) :
    twoVariableSystems_aux_run N W a c := ProgramBounds.Runs.comp h (twoVariableSystems_aux_prim p (twoVariableSystems_aux_scales h).2 eval words bits)

private theorem twoVariableSystems_aux_length (h : twoVariableSystems_aux_run N W a (fun i ↦ .vec (m i) (v i))) :
    twoVariableSystems_aux_run N W a (fun i ↦ .idx (m i)) :=
  twoVariableSystems_aux_then h .len (fun _ ↦ rfl) (fun _ ↦ by simp [Value.words]) (fun _ ↦ Nat.zero_le _)

private theorem twoVariableSystems_aux_get {j : ∀ i, Fin (m i)}
    (h : twoVariableSystems_aux_run N W a (fun i ↦ .vec (m i) (v i)))
    (idx : twoVariableSystems_aux_run N W a (fun i ↦ .idx (j i).val)) :
    twoVariableSystems_aux_run N W a (fun i ↦ v i (j i)) := by
  refine twoVariableSystems_aux_then (twoVariableSystems_aux_pair h idx) .get (fun i ↦ by simp [Prim.eval]) ?_ ?_
  · intro i
    have := single_le_sum (f := fun k ↦ (v i k).words) (fun _ _ ↦ Nat.zero_le _) (mem_univ (j i))
    simp only [Value.words]
    omega
  intro i
  exact (Finset.le_sup (f := fun k ↦ (v i k).width) (mem_univ (j i))).trans (le_max_left ..)

private theorem twoVariableSystems_aux_tab (len : twoVariableSystems_aux_run N W a (fun i ↦ .idx (m i)))
    (body : twoVariableSystems_aux_run (fun i : Steps m ↦ N i.1) (fun i ↦ W i.1)
      (fun i ↦ .pair (a i.1) (.idx i.2.val)) (fun i ↦ v i.1 i.2)) :
    twoVariableSystems_aux_run N W a (fun i ↦ .vec (m i) (v i)) := by
  have hm : Time N m := (twoVariableSystems_aux_scales len).2.1.mono fun _ ↦ Nat.le_succ _
  obtain ⟨p,t,ex,z,ht,hb⟩ := len
  obtain ⟨q,u,ey,w,st,sb⟩ := body
  exact ⟨.tab p q,fun i ↦ (t i).join (.many fun j ↦ u ⟨i,j⟩),
    fun i ↦ .tab (ex i) (fun j ↦ ey ⟨i,j⟩),fun i ↦ by simp [Cost.join,Cost.many,z,w],
    (ht.add ((Small.sum (f := fun i j ↦ (u ⟨i,j⟩).time) st hm).add
      ((hm.add (.const 1)).pow 2))).add (.const 1),
    hb.max (Small.sup (f := fun i j ↦ (u ⟨i,j⟩).bits) sb)⟩

private theorem twoVariableSystems_aux_eq (h : twoVariableSystems_aux_run N W a b) (he : ∀ i, b i = c i) :
    twoVariableSystems_aux_run N W a c := funext he ▸ h

private theorem twoVariableSystems_aux_append {A : Ω → Type} {x y : ∀ i, List (A i)} {enc : ∀ i, A i → Value}
    (h : twoVariableSystems_aux_run N W a (fun i ↦ .list (enc i) (x i)))
    (k : twoVariableSystems_aux_run N W a (fun i ↦ .list (enc i) (y i))) :
    twoVariableSystems_aux_run N W a (fun i ↦ .list (enc i) (x i ++ y i)) := by
  let n := fun i ↦ (x i ++ y i).length
  have len : twoVariableSystems_aux_run N W a (fun i ↦ .idx (n i)) := by
    refine twoVariableSystems_aux_then (twoVariableSystems_aux_pair (twoVariableSystems_aux_length h) (twoVariableSystems_aux_length k)) .add
      (fun i ↦ by simp [n,Prim.eval]) (fun i ↦ ?_) (fun _ ↦ Nat.zero_le _)
    simp only [Value.words,n,List.length_append]
    omega
  have hn : Time N n := (twoVariableSystems_aux_scales len).2.1.mono fun _ ↦ Nat.le_succ _
  have fit : twoVariableSystems_aux_fit (fun i : Steps n ↦ N i.1) (fun i ↦ W i.1)
      (fun i ↦ .pair (a i.1) (.idx i.2.val)) := by
    have src := (twoVariableSystems_aux_scales len).1
    exact twoVariableSystems_aux_pairFit ⟨src.1.pull Sigma.fst,src.2.pull Sigma.fst⟩
      ⟨(hn.pull Sigma.fst).mono fun i ↦ i.2.isLt,.const 0⟩
  have hi := twoVariableSystems_aux_snd fit
  have left := ProgramBounds.Runs.comp (twoVariableSystems_aux_fst fit) (twoVariableSystems_aux_pull h Sigma.fst)
  have right := ProgramBounds.Runs.comp (twoVariableSystems_aux_fst fit) (twoVariableSystems_aux_pull k Sigma.fst)
  let C := fun i : Steps n ↦ i.2.val < (x i.1).length
  have test : twoVariableSystems_aux_run _ _ _ (fun i ↦ .bit (decide (C i))) :=
    twoVariableSystems_aux_then (twoVariableSystems_aux_pair hi (twoVariableSystems_aux_length left)) .lt (fun _ ↦ rfl) (fun _ ↦ by simp [Value.words])
      (fun _ ↦ Nat.zero_le _)
  refine twoVariableSystems_aux_tab len (twoVariableSystems_aux_if (C := C) test ?_ ?_)
  · let j := fun i : Subtype C ↦ (⟨i.1.2.val,i.2⟩ : Fin (x i.1.1).length)
    refine twoVariableSystems_aux_eq (twoVariableSystems_aux_get (j := j) (twoVariableSystems_aux_pull left Subtype.val) (twoVariableSystems_aux_pull hi Subtype.val)) fun i ↦ ?_
    simp only [List.get_eq_getElem,List.getElem_append_left i.2,j]
  let π := Subtype.val (p := fun i ↦ ¬ C i)
  let j := fun i : {i // ¬ C i} ↦
    (⟨i.1.2.val - (x i.1.1).length,by
      have ht := i.1.2.isLt
      simp only [n,List.length_append] at ht
      have : ¬ i.1.2.val < (x i.1.1).length := i.2
      omega⟩ : Fin (y i.1.1).length)
  have hj : twoVariableSystems_aux_run _ _ _ (fun i ↦ .idx (j i).val) :=
    twoVariableSystems_aux_then (twoVariableSystems_aux_pair (twoVariableSystems_aux_pull hi π) (twoVariableSystems_aux_pull (twoVariableSystems_aux_length left) π)) .sub (fun _ ↦ rfl)
      (fun i ↦ by simp only [Value.words,j,π,Function.comp_apply]; omega) (fun _ ↦ Nat.zero_le _)
  refine twoVariableSystems_aux_eq (twoVariableSystems_aux_get (j := j) (twoVariableSystems_aux_pull right π) hj) fun i ↦ ?_
  simp only [List.get_eq_getElem,List.getElem_append_right (Nat.le_of_not_gt i.2),j,π]

end

section

variable {Ω : Type} {N W L m : Ω → ℕ} {a b : Ω → Value}

private theorem twoVariableSystems_aux_compact (time : Time N L) (bits : Time W L)
    (words : Time L fun i ↦ (a i).words) (width : Time W fun i ↦ (a i).width)
    (h : Act (make L a words) b) : twoVariableSystems_aux_run N W a b := by
  obtain ⟨p,t,e,ht,d,hb⟩ := h
  obtain ⟨k,hk⟩ := Time.bound ht
  exact ⟨.code p,t,fun i ↦ .code (e i),fun i ↦ (Seed.Integral.noCalls (e i)).1,
    ((time.add (.const 2)).pow k).mono hk,
    (((bits.add width).add (.const 2)).pow d).mono fun i ↦ hb i (a i).width le_rfl⟩

private def twoVariableSystems_aux_prefix {m : ℕ} {A : Type} (x : Fin m.succ → List A) (j : ℕ) :=
  (List.range j).flatMap fun s ↦ if h : s < m+1 then x ⟨s,h⟩ else []

private theorem twoVariableSystems_aux_prefixNext {m : ℕ} {A : Type} (x : Fin m.succ → List A) (j : Fin (m+1)) :
    twoVariableSystems_aux_prefix x (j.val+1) = twoVariableSystems_aux_prefix x j.val ++ x j := by
  simp [twoVariableSystems_aux_prefix,List.range_succ]
  omega

private theorem twoVariableSystems_aux_prefixMem {m : ℕ} {A : Type} {x : Fin m.succ → List A} {j : ℕ} {y : A} :
    y ∈ twoVariableSystems_aux_prefix x j ↔ ∃ s : Fin (m+1), s.val < j ∧ y ∈ x s := by
  constructor
  · intro h
    obtain ⟨s,hs,hy⟩ := List.mem_flatMap.mp h
    split at hy
    · next lt => exact ⟨⟨s,lt⟩,List.mem_range.mp hs,hy⟩
    contradiction
  rintro ⟨s,h,hy⟩
  exact List.mem_flatMap.mpr ⟨s.val,List.mem_range.mpr h,by simpa [s.isLt] using hy⟩

private theorem twoVariableSystems_aux_prefixLength {m : ℕ} {A : Type} (x : Fin m.succ → List A) (j : ℕ)
    (w : ℕ) (h : ∀ s, (x s).length ≤ w) : (twoVariableSystems_aux_prefix x j).length ≤ j*w := by
  induction j with
  | zero => simp [twoVariableSystems_aux_prefix]
  | succ j ih =>
    rw [Nat.succ_mul]
    unfold twoVariableSystems_aux_prefix at *
    rw [List.range_succ,List.flatMap_append,List.length_append,List.flatMap_singleton]
    exact Nat.add_le_add ih (by split; apply h; simp)

variable {A : Ω → Type} {enc : ∀ i, A i → Value} {x : ∀ i, Fin (m i+1) → List (A i)}

private theorem twoVariableSystems_aux_prefixFit (hm : Time N m)
    (fit : twoVariableSystems_aux_fit (fun i : Steps (fun i ↦ m i+1) ↦ N i.1) (fun i ↦ W i.1)
      (fun i ↦ .list (enc i.1) (x i.1 i.2))) :
    twoVariableSystems_aux_fit (fun i : Steps (fun i ↦ m i+1) ↦ N i.1) (fun i ↦ W i.1)
      (fun i ↦ .list (enc i.1) (twoVariableSystems_aux_prefix (x i.1) i.2.val)) := by
  obtain ⟨d,hd⟩ := fit.1.bound
  obtain ⟨e,he⟩ := fit.2.bound
  have n : Time N N := Small.base
  have w := (n.add (.const 2)).pow d
  have l := hm.mul w
  constructor
  · refine ((((l.mul w).add l).add (.const 1)).pull Sigma.fst).mono fun i ↦ ?_
    have len : (twoVariableSystems_aux_prefix (x i.1) i.2.val).length ≤ m i.1 * (N i.1 + 2)^d := by
      refine (twoVariableSystems_aux_prefixLength _ _ _ (fun s ↦ ?_)).trans
        (Nat.mul_le_mul_right _ (Nat.le_of_lt_succ i.2.isLt))
      exact le_trans (by simp [Value.list,Value.words]; omega) (hd ⟨i.1,s⟩)
    refine (Value.list_words (w := (N i.1 + 2)^d) ?_).trans
      (Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_right _ len) len) _)
    intro y hy
    obtain ⟨s,_,hs⟩ := twoVariableSystems_aux_prefixMem.mp hy
    exact (Value.list_mem hs).1.trans (hd ⟨i.1,s⟩)
  have b : Time W W := Small.base
  refine (((b.add (.const 2)).pow e).pull Sigma.fst).mono fun i ↦ Value.list_width fun y hy ↦ ?_
  obtain ⟨s,_,hs⟩ := twoVariableSystems_aux_prefixMem.mp hy
  exact (Value.list_mem hs).2.trans (he ⟨i.1,s⟩)

/-- Concatenate the independent trials. The intermediate prefixes cost
time to copy, and their register widths are bounded by the largest trial. -/
private theorem twoVariableSystems_aux_collect {f : Ω → ℕ → Value} (hm : Time N m)
    (init : twoVariableSystems_aux_run N W a (fun i ↦ .pair (f i 0) (.list (enc i) [])))
    (test : twoVariableSystems_aux_run (fun i : Steps (fun j ↦ m j+1) ↦ N i.1) (fun i ↦ W i.1)
      (fun i ↦ f i.1 i.2.val) (fun i ↦ .bit (decide (i.2.val < m i.1))))
    (inc : twoVariableSystems_aux_run (fun i : Steps (fun j ↦ m j+1) ↦ N i.1) (fun i ↦ W i.1)
      (fun i ↦ f i.1 i.2.val) (fun i ↦ f i.1 (i.2.val+1)))
    (body : twoVariableSystems_aux_run (fun i : Steps (fun j ↦ m j+1) ↦ N i.1) (fun i ↦ W i.1)
      (fun i ↦ f i.1 i.2.val) (fun i ↦ .list (enc i.1) (x i.1 i.2))) :
    twoVariableSystems_aux_run N W a (fun i ↦ .list (enc i) (twoVariableSystems_aux_prefix (x i) (m i))) := by
  let y := fun i j ↦ Value.pair (f i j) (.list (enc i) (twoVariableSystems_aux_prefix (x i) j))
  have fit := twoVariableSystems_aux_pairFit (twoVariableSystems_aux_scales test).1
    (twoVariableSystems_aux_prefixFit (x := x) (enc := enc) hm (twoVariableSystems_aux_scales body).2)
  have state := twoVariableSystems_aux_fst fit
  have next := twoVariableSystems_aux_pair (ProgramBounds.Runs.comp state inc) (twoVariableSystems_aux_append (twoVariableSystems_aux_snd fit) (ProgramBounds.Runs.comp state body))
  have loop := ProgramBounds.Runs.loop (f := y) hm (ProgramBounds.Runs.comp state test) (twoVariableSystems_aux_eq next fun i ↦ by
    simp only [y,twoVariableSystems_aux_prefixNext])
  have h := ProgramBounds.Runs.comp init loop
  exact ProgramBounds.Runs.comp h (twoVariableSystems_aux_snd (twoVariableSystems_aux_scales h).2)

end

section

open Stable.Clause (Literal)
open Stable.WalkLP (states statesCount)

private def twoVariableSystems_aux_span (k : ℕ) := 4*k + 3

private def twoVariableSystems_aux_countTrials (n k : ℕ) := (states n).n * twoVariableSystems_aux_span k + 1

private def twoVariableSystems_aux_baseIndex (k : ℕ) (e : Literal (Fin n)) :=
  ((states n).e.symm e).val * twoVariableSystems_aux_span k

private def twoVariableSystems_aux_update (k : ℕ) (d : Literal (Fin n) → ℤ) (j : ℕ) (e : Literal (Fin n)) :=
  let s := twoVariableSystems_aux_baseIndex k e
  if s ≤ j ∧ j < s + twoVariableSystems_aux_span k then (j : ℤ) - s - (2 * (k : ℤ) + 1) else d e

private theorem twoVariableSystems_aux_separate {e f : Literal (Fin n)}
    (lt : ((states n).e.symm e).val < ((states n).e.symm f).val) :
    twoVariableSystems_aux_baseIndex k e + twoVariableSystems_aux_span k ≤ twoVariableSystems_aux_baseIndex k f := by
  unfold twoVariableSystems_aux_baseIndex
  rw [← Nat.succ_mul]
  exact Nat.mul_le_mul_right _ lt

private theorem twoVariableSystems_aux_advance {b : ℕ} {d l : Literal (Fin n) → ℤ}
    (pend : twoVariableSystems_aux_pending k (b+1) d l) :
    ∃ j < twoVariableSystems_aux_countTrials n k, twoVariableSystems_aux_pending k b (twoVariableSystems_aux_update k d j) l := by
  let S := univ.filter fun i ↦ l i ≠ d i
  by_cases done : S.card ≤ b
  · let j := (states n).n * twoVariableSystems_aux_span k
    have same : twoVariableSystems_aux_update k d j = d := by
      ext i
      have le : twoVariableSystems_aux_baseIndex k i + twoVariableSystems_aux_span k ≤ j := by
        unfold twoVariableSystems_aux_baseIndex j
        rw [← Nat.succ_mul]
        exact Nat.mul_le_mul_right _ ((states n).e.symm i).isLt
      simp [twoVariableSystems_aux_update,not_lt_of_ge le]
    exact ⟨j,Nat.lt_succ_self _,by rw [same]; exact ⟨pend.1,done⟩⟩
  obtain ⟨e,he⟩ := card_pos.mp (show 0 < S.card by omega)
  let v := (l e + (2 * (k : ℤ) + 1)).toNat
  have bound := abs_le.mp (pend.1 e)
  have lt : v < twoVariableSystems_aux_span k := by unfold v twoVariableSystems_aux_span; omega
  let j := twoVariableSystems_aux_baseIndex k e + v
  have range : twoVariableSystems_aux_baseIndex k e ≤ j ∧ j < twoVariableSystems_aux_baseIndex k e + twoVariableSystems_aux_span k :=
    ⟨Nat.le_add_right ..,Nat.add_lt_add_left lt _⟩
  have ok : j < twoVariableSystems_aux_countTrials n k := by
    have le : twoVariableSystems_aux_baseIndex k e + twoVariableSystems_aux_span k ≤ (states n).n * twoVariableSystems_aux_span k := by
      unfold twoVariableSystems_aux_baseIndex
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right _ ((states n).e.symm e).isLt
    exact range.2.trans_le (le.trans (Nat.le_succ _))
  have same : twoVariableSystems_aux_update k d j e = l e := by
    simp only [twoVariableSystems_aux_update,ite_eq_left range]
    unfold j v
    omega
  refine ⟨j,ok,pend.1,le_trans (card_le_card (t := S.erase e) ?_) ?_⟩
  · intro i hi
    have neq := (mem_filter.mp hi).2
    have ne : i ≠ e := by rintro rfl; exact neq same.symm
    have diff : ((states n).e.symm i).val ≠ ((states n).e.symm e).val :=
      fun eq ↦ ne ((states n).e.symm.injective (Fin.ext eq))
    have off : ¬(twoVariableSystems_aux_baseIndex k i ≤ j ∧ j < twoVariableSystems_aux_baseIndex k i + twoVariableSystems_aux_span k) := by
      rcases lt_or_gt_of_ne diff with a|a
      · exact fun h ↦ (twoVariableSystems_aux_separate a |>.trans range.1).not_gt h.2
      exact fun h ↦ (range.2.trans_le (twoVariableSystems_aux_separate a)).not_ge h.1
    exact mem_erase.mpr ⟨ne,mem_filter.mpr ⟨mem_univ _,by simpa only [twoVariableSystems_aux_update,ite_eq_right off] using neq⟩⟩
  rw [card_erase_of_mem he]
  have le : S.card ≤ b+1 := pend.2
  omega

private theorem twoVariableSystems_aux_merge {b : ℕ} {d : Literal (Fin n) → ℤ} {z : Fin n → ℤ}
    {x : Fin (twoVariableSystems_aux_countTrials n (twoVariableSystems_aux_radius g R)+1) → List (Fin n → ℤ)}
    (ok : ∀ j, twoVariableSystems_aux_tried g ν R c z b (twoVariableSystems_aux_update (twoVariableSystems_aux_radius g R) d j.val) (x j)) :
    twoVariableSystems_aux_tried g ν R c z (b+1) d (twoVariableSystems_aux_prefix x (twoVariableSystems_aux_countTrials n (twoVariableSystems_aux_radius g R))) := by
  constructor
  · intro y hy
    obtain ⟨j,_,mem⟩ := twoVariableSystems_aux_prefixMem.mp hy
    exact (ok j).1 y mem
  intro l pend ne v hv near G _ _ order ψ lab
  obtain ⟨j,hj,p⟩ := twoVariableSystems_aux_advance pend
  let i : Fin (twoVariableSystems_aux_countTrials n (twoVariableSystems_aux_radius g R)+1) := ⟨j,Nat.lt_succ_of_lt hj⟩
  obtain ⟨y,mem,eq,le⟩ := (ok i).2 l p ne v hv near order ψ lab
  exact ⟨y,twoVariableSystems_aux_prefixMem.mpr ⟨i,hj,mem⟩,eq,le⟩

variable {Ω : Type} {D : Env Ω} {N M K J : Ω → ℕ}
  {T : ∀ i, Readings (N i) (M i)} {d : ∀ i, Literal (Fin (N i)) → ℤ}

private theorem twoVariableSystems_aux_radiusCode (g : ℕ) (arg : SP D (fun i ↦ (T i).input)) :
    SP D (fun i ↦ .rat (twoVariableSystems_aux_radius g (T i) : ℤ)) :=
  ((twoVariableSystems_aux_xi (T := T) arg).addQ (Run.const D (g+1)).castQ).congr fun _ ↦ by
    simp [twoVariableSystems_aux_radius,add_assoc]

private theorem twoVariableSystems_aux_spanCode (cap : SP D (fun i ↦ .rat (K i : ℤ))) :
    SP D (fun i ↦ .rat (twoVariableSystems_aux_span (K i))) :=
  (((Run.const D 4).castQ.mulQ cap).addQ (Run.const D 3).castQ).congr fun _ ↦ by simp [twoVariableSystems_aux_span]

private theorem twoVariableSystems_aux_countCode (hn : SP D (fun i ↦ .idx (N i)))
    (cap : SP D (fun i ↦ .rat (K i : ℤ))) :
    SP D (fun i ↦ .rat (twoVariableSystems_aux_countTrials (N i) (K i))) :=
  (((statesCount hn).castQ.mulQ (twoVariableSystems_aux_spanCode cap)).addQ (Run.oneQ D)).congr fun _ ↦ by
    simp [twoVariableSystems_aux_countTrials]

private theorem twoVariableSystems_aux_updateCode (cap : SP D (fun i ↦ .rat (K i : ℤ)))
    (old : SP D (fun i ↦ (states (N i)).weights (d i))) (j : SP D (fun i ↦ .rat (J i))) :
    SP D (fun i ↦ (states (N i)).weights (twoVariableSystems_aux_update (K i) (d i) (J i))) := by
  have side := twoVariableSystems_aux_spanCode cap
  have off := (cap.addQ cap).addQ (Run.oneQ D)
  refine old.len.vec fun E l u ↦ ?_
  have s := u.castQ.mulQ (side.pull l)
  have test := (s.leQ (j.pull l)).conj ((j.pull l).ltQ (s.addQ (side.pull l)))
  have val := ((j.pull l).subQ s).subQ (off.pull l)
  refine (test.ite val ((old.pull l).get (i := fun i ↦ i.2) u)).congr fun i ↦ ?_
  simp only [twoVariableSystems_aux_update,twoVariableSystems_aux_baseIndex,Equiv.symm_apply_apply]
  have eq : (i.2.val * twoVariableSystems_aux_span (K i.1) ≤ J i.1 ∧ J i.1 < i.2.val * twoVariableSystems_aux_span (K i.1) + twoVariableSystems_aux_span (K i.1)) ↔
      ((i.2.val : ℚ) * twoVariableSystems_aux_span (K i.1) ≤ J i.1 ∧
        (J i.1 : ℚ) < i.2.val * (twoVariableSystems_aux_span (K i.1) : ℚ) + twoVariableSystems_aux_span (K i.1)) := by norm_cast
  split
  · next h => simp [eq.mpr h,two_mul]
  next h => simp [mt eq.mp h]

end

section

open Stable.WalkLP (states)
open Stable.Clause (Literal)

private def twoVariableSystems_aux_scale (i : twoVariableSystems_aux_instance q) := i.n+i.m

private def twoVariableSystems_aux_reg (i : twoVariableSystems_aux_instance q) := twoVariableSystems_aux_scale i + (twoVariableSystems_aux_src i).width

private def twoVariableSystems_aux_node (i : twoVariableSystems_aux_instance q) (z : Fin i.n → ℤ) (d : Literal (Fin i.n) → ℤ) :=
  Value.pair (.pair (twoVariableSystems_aux_src i) (.integerVector z)) ((states i.n).weights d)

private theorem twoVariableSystems_aux_srcWords (q : ℕ) : Time (twoVariableSystems_aux_scale (q := q)) (fun i ↦ (twoVariableSystems_aux_src i).words) := by
  have dim : Time (twoVariableSystems_aux_scale (q := q)) twoVariableSystems_aux_scale := Small.base
  have hn : Time (twoVariableSystems_aux_scale (q := q)) (fun i ↦ i.n) := dim.mono fun _ ↦ Nat.le_add_right ..
  have hm : Time (twoVariableSystems_aux_scale (q := q)) (fun i ↦ i.m) := dim.mono fun _ ↦ Nat.le_add_left ..
  have vec := (hn.add hn).add (.const 1)
  have mat := ((hm.mul vec).add hm).add (.const 1)
  refine (((mat.add (hm.mul (.const 6))).add vec).add (.const 16)).mono fun i ↦ ?_
  simp only [twoVariableSystems_aux_src,start,Readings.input,Value.words,Value.integerMatrix,Value.integerVector,
    Value.rats_words,sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  omega

private theorem twoVariableSystems_aux_scaleTime (q : ℕ) : Time (twoVariableSystems_aux_dim (q := q)) twoVariableSystems_aux_scale :=
  Small.base.mono fun _ ↦ Nat.le_add_right ..

private theorem twoVariableSystems_aux_scaleBits (q : ℕ) : Time (twoVariableSystems_aux_reg (q := q)) twoVariableSystems_aux_scale :=
  Small.base.mono fun _ ↦ Nat.le_add_right ..

private def twoVariableSystems_aux_num (g : ℕ) (i : twoVariableSystems_aux_instance q) := twoVariableSystems_aux_countTrials i.n (twoVariableSystems_aux_radius g i.R)

private theorem twoVariableSystems_aux_numTime (g q : ℕ) : Time (twoVariableSystems_aux_dim (q := q)) (twoVariableSystems_aux_num g) := by
  have base : Time (twoVariableSystems_aux_dim (q := q)) twoVariableSystems_aux_dim := Small.base
  have hn : Time (twoVariableSystems_aux_dim (q := q)) (fun i ↦ i.n) :=
    (twoVariableSystems_aux_scaleTime q).mono fun _ ↦ Nat.le_add_right ..
  have hΞ : Time (twoVariableSystems_aux_dim (q := q)) (fun i ↦ i.R.Ξ) := base.mono fun _ ↦ Nat.le_add_left ..
  have hk := (hΞ.add (.const g)).add (.const 1)
  exact ((hn.mul (.const 2)).mul (((Small.const 4).mul hk).add (.const 3))).add (.const 1)

variable {Ω : Type} {D : Env Ω} {U : Ω → twoVariableSystems_aux_instance q}
    {z : ∀ i, Fin (U i).n → ℤ} {d : ∀ i, Literal (Fin (U i).n) → ℤ}

private theorem twoVariableSystems_aux_nodeWords (U : Ω → twoVariableSystems_aux_instance q) (z : ∀ i, Fin (U i).n → ℤ)
    (d : ∀ i, Literal (Fin (U i).n) → ℤ) :
    Time (twoVariableSystems_aux_scale ∘ U) fun i ↦ (twoVariableSystems_aux_node (U i) (z i) (d i)).words := by
  have n : Time (twoVariableSystems_aux_scale ∘ U) (fun i ↦ (U i).n) := Small.base.mono fun _ ↦ Nat.le_add_right ..
  have f := n.mul (.const 2)
  simp only [twoVariableSystems_aux_node,Value.words,Stable.Numbering.weights,Value.integerVector,Value.rats_words]
  exact (((((twoVariableSystems_aux_srcWords q).pull U).add ((n.add n).add (.const 1))).add (.const 1)).add
    ((f.add f).add (.const 1))).add (.const 1)

private theorem twoVariableSystems_aux_boundAct (g : ℕ)
    (arg : Act D (fun i ↦ twoVariableSystems_aux_node (U i) (z i) (d i))) :
    Act D (fun i ↦ .rat (twoVariableSystems_aux_num g (U i))) := by
  refine mapAct arg.fst.fst.fst arg.fst.fst.snd fun _ h ↦ ?_
  exact twoVariableSystems_aux_countCode h.snd.len (twoVariableSystems_aux_radiusCode (T := fun i ↦ (U i).R) g h.fst)

set_option maxHeartbeats 900000 in
/-- The half-grid trial is independent of the outcomes of all other trials.
Its legal roundings lie in the translated unit box about the floor of the
optimizer. The component algorithm on that box may keep further feasible points. -/
private theorem twoVariableSystems_aux_trialAct {b : ℕ} (hg : 1 ≤ g) (hν : 1 ≤ ν)
    (hb : BlockingBound g (2*ν) b) (arg : Act D (fun i ↦ twoVariableSystems_aux_node (U i) (z i) (d i))) :
    ∃ xs : ∀ i, List (Fin (U i).n → ℤ),
      (∀ i, twoVariableSystems_aux_tried g ν (U i).R (U i).c (z i) 0 (d i) (xs i)) ∧
      Act D (fun i ↦ .list .integerVector (xs i)) := by
  have seed : Act D (fun _ ↦ Seed.seed true) := arg.fst.fst.fst
  have data := arg.fst.fst.snd.fst
  have cost := arg.fst.fst.snd.snd
  let k := fun i ↦ twoVariableSystems_aux_radius g (U i).R
  have radius : Act D (fun i ↦ .rat (k i : ℤ)) :=
    mapAct seed data fun _ h ↦ twoVariableSystems_aux_radiusCode (T := fun i ↦ (U i).R) g h
  have price := mapAct seed (radius.pair cost) fun _ h ↦ twoVariableSystems_aux_tiltCode h.fst h.snd
  have box := mapAct seed (data.pair (arg.fst.snd.pair radius)) fun E h ↦
    twoVariableSystems_aux_payloadCode (T := fun i ↦ (U i).R) (z := z) (K := k) h.fst h.snd.fst h.snd.snd
  obtain ⟨t,sol,floor⟩ := twoVariableSystems_aux_gridAct (C := fun i ↦ twoVariableSystems_aux_system (U i).R (z i) (k i))
    (w := fun i ↦ Stable.Box.tilt (k i) (U i).c) (d := d)
    seed box arg.snd price (fun i ↦ (Stable.Box.gridDigits _ _).1)
  let shift := fun i ↦ z i + Stable.Box.floor (t i)
  have origin : Act D (fun i ↦ .integerVector (shift i)) := by
    refine mapAct seed (arg.fst.snd.pair floor) fun _ h ↦ h.fst.len.vector fun _ l j ↦ ?_
    exact (((h.fst.pull l).entry j).addQ ((h.snd.pull l).entry j)).congr fun _ ↦ by simp [shift]
  obtain ⟨xs,ok,out⟩ := twoVariableSystems_aux_clippedCode (T := fun i ↦ (U i).R) (K := fun _ ↦ 1)
    hg (by omega) hb seed data cost origin seed.fst (fun i ↦ (U i).pack)
  refine ⟨fun i ↦ (xs i).map (shift i + ·),fun i ↦ twoVariableSystems_aux_leaf hν (sol i) (ok i),?_⟩
  refine mapAct seed (origin.pair out) fun E h ↦ ?_
  refine h.snd.listMap (d := fun _ ↦ Value.integerVector) (f := fun i ↦ (shift i + ·))
    fun F l y ↦ y.len.vector fun H r j ↦ ?_
  exact (((h.fst.pull (r.trans l)).entry j).addQ ((y.pull r).entry j)).congr fun _ ↦ by simp

end

section

open Stable.Clause (Literal)
open Stable.WalkLP (states)
open RationalTape

private def twoVariableSystems_aux_stepInput (i : twoVariableSystems_aux_instance q) (z : Fin i.n → ℤ) (d : Literal (Fin i.n) → ℤ)
    (j : ℕ) := Value.pair (twoVariableSystems_aux_node i z d) (.rat j)

private theorem twoVariableSystems_aux_tree {b : ℕ} (hg : 1 ≤ g) (hν : 1 ≤ ν) (hb : BlockingBound g (2*ν) b)
    (depth : ℕ) {Ω : Type} (U : Ω → twoVariableSystems_aux_instance q) (z : ∀ i, Fin (U i).n → ℤ)
    (d : ∀ i, Literal (Fin (U i).n) → ℤ)
    (width : Time (twoVariableSystems_aux_reg ∘ U) fun i ↦ (twoVariableSystems_aux_node (U i) (z i) (d i)).width) :
    ∃ xs : ∀ i, List (Fin (U i).n → ℤ),
      (∀ i, twoVariableSystems_aux_tried g ν (U i).R (U i).c (z i) depth (d i) (xs i)) ∧
      twoVariableSystems_aux_run (twoVariableSystems_aux_dim ∘ U) (twoVariableSystems_aux_reg ∘ U) (fun i ↦ twoVariableSystems_aux_node (U i) (z i) (d i))
        (fun i ↦ .list .integerVector (xs i)) := by
  induction depth generalizing Ω with
  | zero =>
    let E := make _ _ (twoVariableSystems_aux_nodeWords U z d)
    have arg : Act E (fun i ↦ twoVariableSystems_aux_node (U i) (z i) (d i)) := Act.arg _ rfl
    obtain ⟨xs,ok,out⟩ := twoVariableSystems_aux_trialAct (U := U) (z := z) (d := d) hg hν hb arg
    exact ⟨xs,ok,twoVariableSystems_aux_compact ((twoVariableSystems_aux_scaleTime q).pull U) ((twoVariableSystems_aux_scaleBits q).pull U)
      (twoVariableSystems_aux_nodeWords U z d) width out⟩
  | succ depth ih =>
    let A := fun i ↦ twoVariableSystems_aux_node (U i) (z i) (d i)
    let E := make _ _ (twoVariableSystems_aux_nodeWords U z d)
    have arg : Act E A := Act.arg _ rfl
    have compact {y : Ω → Value} (p : Act E y) : twoVariableSystems_aux_run (twoVariableSystems_aux_dim ∘ U) (twoVariableSystems_aux_reg ∘ U) A y :=
      twoVariableSystems_aux_compact ((twoVariableSystems_aux_scaleTime q).pull U) ((twoVariableSystems_aux_scaleBits q).pull U) (twoVariableSystems_aux_nodeWords U z d) width p
    let m := fun i ↦ twoVariableSystems_aux_num g (U i)
    let f := fun i j ↦ twoVariableSystems_aux_stepInput (U i) (z i) (d i) j
    have init : twoVariableSystems_aux_run (twoVariableSystems_aux_dim ∘ U) (twoVariableSystems_aux_reg ∘ U) A
        (fun i ↦ .pair (f i 0) (.list (@Value.integerVector (U i).n) [])) := by
      refine compact (mapAct arg.fst.fst.fst arg fun F h ↦ ?_)
      exact (h.both ((Run.zeroQ F).congr fun _ ↦ by simp)).both
        (Run.nil F (fun i ↦ @Value.integerVector (U i).n))
    have count := compact (twoVariableSystems_aux_boundAct (U := U) (z := z) (d := d) g arg)
    have size : Time (twoVariableSystems_aux_reg ∘ U) (fun i ↦ ratSize (m i)) := (twoVariableSystems_aux_scales count).2.2
    let J := Steps (fun i ↦ m i + 1)
    let π := fun i : J ↦ i.1
    let V := U ∘ π
    let X := fun i : J ↦ f i.1 i.2.val
    have words : Time (twoVariableSystems_aux_scale ∘ V) fun i ↦ (X i).words :=
      (((twoVariableSystems_aux_nodeWords U z d).pull π).add (.const 1)).add (.const 1)
    have bits : Time (twoVariableSystems_aux_reg ∘ V) fun i ↦ (X i).width := by
      refine (width.pull π).max ((size.pull π).mono fun i ↦ ?_)
      have le : i.2.val ≤ m i.1 := Nat.le_of_lt_succ i.2.isLt
      simp only [π,Value.width,ratSize,Rat.num_natCast,Rat.den_natCast,Int.natAbs_natCast]
      exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.size_le_size le) _) _
    let F := make _ _ words
    have key : Act F X := Act.arg _ rfl
    have unit : Act F (fun _ ↦ Seed.seed true) := key.fst.fst.fst.fst
    have next {y : J → Value} (p : Act F y) : twoVariableSystems_aux_run (twoVariableSystems_aux_dim ∘ V) (twoVariableSystems_aux_reg ∘ V) X y :=
      twoVariableSystems_aux_compact ((twoVariableSystems_aux_scaleTime q).pull V) ((twoVariableSystems_aux_scaleBits q).pull V) words bits p
    let D := fun i : J ↦ twoVariableSystems_aux_update (twoVariableSystems_aux_radius g (V i).R) (d i.1) i.2.val
    have descend : twoVariableSystems_aux_run (twoVariableSystems_aux_dim ∘ V) (twoVariableSystems_aux_reg ∘ V) X
        (fun i ↦ twoVariableSystems_aux_node (V i) (z i.1) (D i)) := by
      refine next (key.fst.fst.pair ?_)
      have cap := mapAct unit key.fst.fst.fst.snd.fst fun _ h ↦
        twoVariableSystems_aux_radiusCode (T := fun i ↦ (V i).R) g h
      exact mapAct unit (cap.pair (key.fst.snd.pair key.snd)) fun H h ↦
        twoVariableSystems_aux_updateCode (D := H) (N := fun i ↦ (V i).n) (d := fun i ↦ d i.1)
          (J := fun i ↦ i.2.val) h.fst h.snd.fst h.snd.snd
    obtain ⟨xs,ok,code⟩ := ih V (fun i ↦ z i.1) D (twoVariableSystems_aux_scales descend).2.2
    let Y := fun i (j : Fin (m i+1)) ↦ xs ⟨i,j⟩
    refine ⟨fun i ↦ twoVariableSystems_aux_prefix (Y i) (m i),fun i ↦ twoVariableSystems_aux_merge (x := Y i) (fun j ↦ ok ⟨i,j⟩),?_⟩
    have child := ProgramBounds.Runs.comp descend code
    refine twoVariableSystems_aux_collect (A := fun i ↦ Fin (U i).n → ℤ) (m := m) (x := Y)
      (enc := fun _ ↦ Value.integerVector) (f := f)
      ((twoVariableSystems_aux_numTime g q).pull U) init (next ?_) (next ?_) child
    · have t := twoVariableSystems_aux_boundAct (U := V) (z := fun i ↦ z i.1) (d := fun i ↦ d i.1) g key.fst
      exact mapAct unit (key.snd.pair t) fun _ h ↦ (h.fst.ltQ h.snd).iff fun _ ↦ Nat.cast_lt
    exact key.fst.pair (mapAct unit key.snd fun H h ↦
      (h.addQ (Run.oneQ H)).congr fun _ ↦ by simp)

end

/-- The outer loop iterates over numerical widths. Every call at a leaf has
only the original dimensions, plus two arrays of lengths n and 2n. -/
private theorem twoVariableSystems_aux_uniform (q : ℕ) (hg : 1 ≤ g) (hν : 1 ≤ ν) :
    ∃ xs : ∀ i : twoVariableSystems_aux_instance q, List (Fin i.n → ℤ),
      (∀ i, twoVariableSystems_aux_answer g ν i.R i.c (xs i)) ∧
      twoVariableSystems_aux_run twoVariableSystems_aux_dim twoVariableSystems_aux_reg twoVariableSystems_aux_src (fun i ↦ .ofList .integerVector (xs i)) := by
  have hv : 1 ≤ 2*ν := by omega
  obtain ⟨b,block⟩ := blockingPositiveSets g (2*ν) hg hv
  have hb : BlockingBound g (2*ν) (b+1) := by
    refine ⟨Nat.succ_pos _,?_⟩
    intro E G _ _ _ bound ψ label L f ring change
    obtain ⟨J,size,hit⟩ := (block bound ψ label).1 L f ring change
    exact ⟨J,Nat.le_succ_of_le size,hit⟩
  let E := make twoVariableSystems_aux_scale twoVariableSystems_aux_src (twoVariableSystems_aux_srcWords q)
  have arg : Act E twoVariableSystems_aux_src := Act.arg _ rfl
  have seed : Act E (fun _ ↦ Seed.seed true) := arg.fst
  obtain ⟨a,center,offset⟩ := twoVariableSystems_aux_centerCode (T := fun i : twoVariableSystems_aux_instance q ↦ i.R)
    (w := fun i ↦ i.c) seed arg.snd.fst arg.snd.snd (fun i ↦ i.bounded)
  let z := fun i ↦ twoVariableSystems_aux_floor (a i)
  let d := fun i : twoVariableSystems_aux_instance q ↦ twoVariableSystems_aux_startLimits (n := i.n) (twoVariableSystems_aux_radius g i.R)
  have init : Act E (fun i ↦ twoVariableSystems_aux_node i (z i) (d i)) := by
    refine (arg.pair offset).pair (mapAct seed arg.snd fun F h ↦ ?_)
    have k := twoVariableSystems_aux_radiusCode (T := fun i : twoVariableSystems_aux_instance q ↦ i.R) g h.fst
    refine (Stable.WalkLP.statesCount h.snd.len).vec fun _ l _ ↦ ?_
    exact ((k.addQ k).pull l).congr fun _ ↦ by simp [d,twoVariableSystems_aux_startLimits,two_mul]
  have run := twoVariableSystems_aux_compact (twoVariableSystems_aux_scaleTime q) (twoVariableSystems_aux_scaleBits q) (twoVariableSystems_aux_srcWords q)
    (Small.base.mono fun _ ↦ Nat.le_add_left ..) init
  obtain ⟨xs,trial,code⟩ := twoVariableSystems_aux_tree hg hν hb (b+1) (fun i : twoVariableSystems_aux_instance q ↦ i)
    z d (twoVariableSystems_aux_scales run).2.2
  exact ⟨xs,fun i ↦ twoVariableSystems_aux_root hν hb (center i) (trial i),ProgramBounds.Runs.comp run code⟩

end twoVariableSystems_aux_data

namespace twoVariableSystems_aux_data

open GroupSFM GroupConstrainedIP Certificates TrimodularIP.Program

private def twoVariableSystems_aux_raw {q : ℕ} (i : twoVariableSystems_aux_instance q) :=
  start (.pair i.R.systemInput (.integerVector i.c))

private def twoVariableSystems_aux_budget {q : ℕ} (i : twoVariableSystems_aux_instance q) :=
  twoVariableSystems_aux_scale i + (twoVariableSystems_aux_raw i).width

private theorem twoVariableSystems_aux_decode {Ω : Type} {D : Env Ω} {N M : Ω → ℕ}
    {T : ∀ i, Readings (N i) (M i)} (data : SP D (fun i ↦ (T i).systemInput)) :
    SP D (fun i ↦ (T i).input) := by
  refine data.fst.both (data.snd.fst.both (data.snd.snd.len.vec fun E l j ↦ ?_))
  let a := fun i : Steps M ↦ (T i.1).lower i.2
  have v : SP E (fun i ↦ .pair (.bit (decide (a i).isSome))
      (if (a i).isSome then .rat ((a i).getD 0 : ℤ) else .bit false)) := by
    refine ((data.snd.snd.pull l).get (i := fun i ↦ i.2) j).congr fun i ↦ ?_
    unfold a
    cases (T i.1).lower i.2 <;> simp
  refine (v.fst.both (v.fst.ite v.snd (Run.zeroQ E))).congr fun i ↦ ?_
  unfold a
  cases (T i.1).lower i.2 <;> simp

private theorem twoVariableSystems_aux_preprocess (q : ℕ) :
    twoVariableSystems_aux_run (twoVariableSystems_aux_dim (q := q)) twoVariableSystems_aux_budget twoVariableSystems_aux_raw twoVariableSystems_aux_src := by
  have words : Time (twoVariableSystems_aux_scale (q := q)) (fun i ↦ (twoVariableSystems_aux_raw i).words) := by
    refine (twoVariableSystems_aux_srcWords q).mono fun i ↦ le_of_eq ?_
    simp only [twoVariableSystems_aux_raw,twoVariableSystems_aux_src,start,
      Readings.systemInput,Readings.input,Value.words,Nat.add_left_cancel_iff,Nat.add_right_cancel_iff]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    cases i.R.lower j <;> rfl
  let E := make twoVariableSystems_aux_scale twoVariableSystems_aux_raw words
  have src : Act E twoVariableSystems_aux_raw := Act.arg _ rfl
  have initial : Act E twoVariableSystems_aux_src :=
    src.fst.pair ((mapAct src.fst src.snd.fst fun _ h ↦
      twoVariableSystems_aux_decode (T := fun i : twoVariableSystems_aux_instance q ↦ i.R) h).pair src.snd.snd)
  exact twoVariableSystems_aux_compact (twoVariableSystems_aux_scaleTime q) (Small.base.mono fun _ ↦ Nat.le_add_right ..)
    words (Small.base.mono fun _ ↦ Nat.le_add_left ..) initial

private theorem twoVariableSystems_aux_encoded (q : ℕ) (hg : 1 ≤ g) (hν : 1 ≤ ν) :
    ∃ xs : ∀ i : twoVariableSystems_aux_instance q, List (Fin i.n → ℤ),
      (∀ i, twoVariableSystems_aux_answer g ν i.R i.c (xs i)) ∧
      twoVariableSystems_aux_run twoVariableSystems_aux_dim twoVariableSystems_aux_budget twoVariableSystems_aux_raw (fun i ↦ .ofList .integerVector (xs i)) := by
  have convert := twoVariableSystems_aux_preprocess q
  obtain ⟨xs,ok,p,t,exec,zero,ht,hb⟩ := twoVariableSystems_aux_uniform q hg hν
  have size : Time (twoVariableSystems_aux_budget (q := q)) twoVariableSystems_aux_scale := Small.base.mono fun _ ↦ Nat.le_add_right ..
  have reg : Time (twoVariableSystems_aux_budget (q := q)) twoVariableSystems_aux_reg := size.add (twoVariableSystems_aux_scales convert).2.2
  obtain ⟨e,he⟩ := hb.bound
  exact ⟨xs,ok,ProgramBounds.Runs.comp convert ⟨p,t,exec,zero,ht,((reg.add (.const 2)).pow e).mono he⟩⟩

end twoVariableSystems_aux_data

/-- Theorem 15.4 (Two-variable systems with group-valued labels). Assume each component has
at most q vertex-disjoint unbalanced cycles. List integral maximizers for all attainable labels
in time polynomial in n, the number of readings and the total width Ξ of the two-sided readings.
Register lengths are polynomial in the binary input length for every Ξ. -/
theorem twoVariableSystems (q g ν : ℕ) (hg : 1 ≤ g) (hν : 1 ≤ ν) :
    ∃ (program : Program) (d e : ℕ), ∀ {n m : ℕ} (R : Readings n m) (c : Fin n → ℤ),
      Bornology.IsBounded R.Q →
      -- Fin.elim0 supplies no table placements, leaving exactly the signed graph of readings.
      ComponentPacking (linkGraph R.A Fin.elim0) q →
      let input := start (.pair R.systemInput (.integerVector c))
      let feasible := fun x : Fin n → ℤ ↦ intVec ℝ x ∈ R.Q
      ∃ cost out, program.Exec input cost out ∧ cost.calls = 0 ∧
        cost.time ≤ (n + m + R.Ξ + 2)^d ∧
        cost.bits ≤ (n + m + input.width + 2)^e ∧
        ∃ xs, out = .ofList .integerVector xs ∧ (∀ x ∈ xs, feasible x) ∧
          ∀ {G : Type} [AddCommGroup G] [Fintype G], Fintype.card G ≤ g →
            ∀ ψ : (Fin n → ℤ) → G, R.labels ν ψ → ListsMaxima xs feasible (c ⬝ᵥ ·) ψ := by
  obtain ⟨xs,ok,p,t,exec,zero,ht,hb⟩ := twoVariableSystems_aux_data.twoVariableSystems_aux_encoded q hg hν
  obtain ⟨d,hd⟩ := ht.bound
  obtain ⟨e,he⟩ := hb.bound
  refine ⟨p,d,e,?_⟩
  intro n m R c bounded pack
  let i : twoVariableSystems_aux_data.twoVariableSystems_aux_instance q := ⟨n,m,R,c,bounded,pack⟩
  obtain ⟨s,vertex,feas,lists⟩ := ok i
  refine ⟨t i,_,exec i,zero i,hd i,he i,xs i,rfl,feas,?_⟩
  intro G _ _ order ψ label
  exact twoVariableSystems_aux_data.twoVariableSystems_aux_restore hg hν bounded pack order label vertex (lists order ψ label)

end GroupOptimization.DeltaModularIP.StableBox
end
