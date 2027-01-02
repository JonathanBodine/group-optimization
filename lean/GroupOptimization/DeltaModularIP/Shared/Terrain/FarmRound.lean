import GroupOptimization.DeltaModularIP.Shared.PolyHit.ProtectValue
import GroupOptimization.DeltaModularIP.Shared.Terminals.TrioPath
import GroupOptimization.DeltaModularIP.Shared.Terrain.FarmExceptions

/-! # Linear readings of global heights and private row coefficients -/

noncomputable section
namespace GroupOptimization.DeltaModularIP.Shared.Terrain.Sorted.Farm

open Finset Matrix Gain Terminals

variable {s n k : ℕ} (F : Farm n s)

abbrev Index (d : Fin s → ℕ) := Σ i, Fin (d i)
abbrev Rows := Fin n ⊕ Index F.N
abbrev Cols := Fin n ⊕ Index F.K

def publicRow (A : Placement n) (a b : ℤ) (j : Fin n) :=
  a * (pathMatrix A 0 j - pathMatrix A 1 j) + b * (pathMatrix A 1 j - pathMatrix A 2 j)

def priv (i : Fin s) (l : Fin (F.N i)) (j : Fin s) (q : Fin (F.K j)) :=
  if e : j = i then (F.site i).T (e ▸ q) l else 0

def matrix : Matrix F.Rows F.Cols ℤ := Matrix.of fun r c ↦
  match r,c with
  | .inl i, .inl j => if j = i then 2 else 0
  | .inl _, .inr _ => 0
  | .inr ⟨i,l⟩, .inl j => publicRow (F.path i) ((F.site i).a l) ((F.site i).b l) j
  | .inr ⟨i,l⟩, .inr ⟨j,q⟩ => F.priv i l j q

def band (lo hi w : Fin n → ℤ) (m : ℤ) : Band F.Rows F.Cols where
  A := F.matrix
  lo := Sum.elim lo fun j ↦ (F.site j.1).I.lower j.2 - (F.site j.1).c j.2
  hi := Sum.elim hi fun j ↦ (F.site j.1).I.upper j.2 - (F.site j.1).c j.2
  w := Sum.elim w fun j ↦ 2 * m * (F.site j.1).w j.2

private theorem unit {I J : Type} {A : Matrix I J ℤ} (tu : A.IsTotallyUnimodular)
    (i : I) (j : J) : |A i j| ≤ 1 := by
  obtain ⟨s,hs⟩ := tu.apply i j
  rw [← hs]
  cases s <;> decide

private theorem coeff {D : Site n k} (ok : D.Valid) (j : Fin n) :
    |D.a j| ≤ 1 ∧ |D.b j| ≤ 1 := by
  obtain ⟨_,u,v,g⟩ := ok
  generalize D.a = a, D.b = b at g ⊢
  cases g with
  | none => simp
  | edge _ _ tu _ => exact ⟨unit tu 0 j,by simp⟩
  | pair _ _ _ _ tu _ => exact ⟨unit tu 0 (.inl j),unit tu (Fin.succ 0) (.inl j)⟩

private theorem pin_small (A : Placement n) (i : Fin 3) (j : Fin n) :
    |pathMatrix A i j| ≤ 1 := by
  rcases e : A i with _ | ⟨k,s⟩
  · simp [pathMatrix,e,Terminals.pin]
  cases s <;> simp [pathMatrix,e,Terminals.pin,Reading.unit,Stable.Box.act] <;> split <;> simp

theorem small (ok : F.Valid) (r : F.Rows) (c : F.Cols) : |F.matrix r c| ≤ 4 := by
  rcases r with i | ⟨i,l⟩ <;> rcases c with j | ⟨j,q⟩
  · simp [matrix]; split <;> decide
  · simp [matrix]
  · obtain ⟨a,b⟩ := coeff (ok i) l
    have single (x : ℤ) (hx : |x| ≤ 1) (u v : Fin 3) :
        |x * (pathMatrix (F.path i) u j - pathMatrix (F.path i) v j)| ≤ 2 := by
      rw [abs_mul]
      refine (mul_le_mul_of_nonneg_right hx (abs_nonneg _)).trans ?_
      rw [one_mul]
      exact (abs_sub _ _).trans (add_le_add (pin_small _ _ _) (pin_small _ _ _))
    exact (abs_add_le _ _).trans (add_le_add (single _ a 0 1) (single _ b 1 2))
  change |F.priv i l j q| ≤ 4
  unfold priv
  split
  · obtain ⟨_,_,_,g⟩ := ok i
    exact (unit (private_data g).1 _ _).trans (by decide)
  decide

def height (z : F.Cols → ℤ) (i : Fin n) := z (.inl i)
def localVar (z : F.Cols → ℤ) (i : Fin s) (r : Fin (F.K i)) := z (.inr ⟨i,r⟩)

def physical (p : ℕ) (z : F.Cols → ℤ) : F.Word :=
  fun i ↦ shift (F.site i).a (F.site i).b (F.site i).c p (place (F.path i) (F.height z)) +
    (F.site i).Tᵀ *ᵥ F.localVar z i

theorem global_read (z : F.Cols → ℤ) (i : Fin n) :
    (F.matrix *ᵥ z) (.inl i) = 2 * F.height z i := by
  simp [mulVec,dotProduct,Fintype.sum_sum_type,matrix,height]

private theorem pin_read (A : Placement n) (h : Fin n → ℤ) (j : Fin 3) :
    pathMatrix A j ⬝ᵥ h = place A h j := by
  rcases e : A j with _ | ⟨k,s⟩
  · simp [place,pathMatrix,e,Terminals.pin,dotProduct]
  cases s <;> simp [place,pathMatrix,e,Terminals.pin,dotProduct,Reading.unit,Stable.Box.act]

theorem local_read (p : ℕ) (z : F.Cols → ℤ) (i : Fin s) (l : Fin (F.N i)) :
    (F.matrix *ᵥ z) (.inr ⟨i,l⟩) = F.physical p z i l - p * (F.site i).c l := by
  have pr (a b : ℤ) : publicRow (F.path i) a b ⬝ᵥ F.height z =
      a * (place (F.path i) (F.height z) 0 - place (F.path i) (F.height z) 1) +
      b * (place (F.path i) (F.height z) 1 - place (F.path i) (F.height z) 2) := by
    rw [← pin_read,← pin_read,← pin_read]
    simp only [publicRow,dotProduct,add_mul,mul_assoc,sub_mul,sum_add_distrib,
      sum_sub_distrib,← mul_sum]
  rw [mulVec,dotProduct,Fintype.sum_sum_type]
  change publicRow _ _ _ ⬝ᵥ F.height z +
    (∑ j : Index F.K, F.priv i l j.1 j.2 * F.localVar z j.1 j.2) = _
  rw [pr,Fintype.sum_sigma,sum_eq_single i]
  · simp only [physical,shift,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mulVec,
      transpose_apply,dotProduct,priv,↓reduceDIte]
    ring
  · intro j _ ne
    simp [priv,ne]
  simp

end GroupOptimization.DeltaModularIP.Shared.Terrain.Sorted.Farm

end

/-! # Consecutive numbering for variable-width blocks, including empty blocks -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Terrain.Sorted.Farm

open GroupSFM GroupSFM.Machine
open Pricing (widths)

def blocks {s : ℕ} (d : Fin s → ℕ) : Stable.Numbering (Index d) :=
  ⟨∑ i, d i,finSigmaFinEquiv.symm⟩

def full {s : ℕ} (n : ℕ) (d : Fin s → ℕ) : Stable.Numbering (Fin n ⊕ Index d) :=
  (Stable.Numbering.fin n).sum (blocks d)

variable {Ω : Type} {E : Env Ω} {s n : Ω → ℕ} {d : ∀ i, Fin (s i) → ℕ}

theorem totalCode (hw : SP E (fun i ↦ widths (d i))) :
    SP E (fun i ↦ .idx (blocks (d i)).n) :=
  hw.len.sumIdx fun _ l j ↦ (hw.pull l).get (i := fun u ↦ u.2) j

private theorem addressCode {j : ∀ i, Fin (s i)} {k : ∀ i, Fin (d i (j i))}
    (hw : SP E (fun i ↦ widths (d i))) (hj : SP E (fun i ↦ .idx (j i).val))
    (hk : SP E (fun i ↦ .idx (k i).val)) :
    SP E (fun i ↦ .idx ((blocks (d i)).e.symm ⟨j i,k i⟩).val) := by
  have prefixSum := hj.sumIdx (x := fun i a ↦ d i (Fin.castLE (j i).isLt.le a)) fun _ l a ↦
    (hw.pull l).get (i := fun u ↦ Fin.castLE (j u.1).isLt.le u.2) a
  exact (prefixSum.add hk).congr fun i ↦ by
    change _ = Value.idx (finSigmaFinEquiv (n := d i) ⟨j i,k i⟩).val
    rw [finSigmaFinEquiv_apply]

private theorem locate {t : ∀ i, Fin (blocks (d i)).n}
    (hw : SP E (fun i ↦ widths (d i))) (ht : SP E (fun i ↦ .idx (t i).val)) :
    SP E (fun i ↦ .idx ((blocks (d i)).e (t i)).1.val) ∧
    SP E (fun i ↦ .idx ((blocks (d i)).e (t i)).2.val) := by
  let p := fun i ↦ (blocks (d i)).e (t i)
  have test (i) (j : Fin (s i)) (k : Fin (d i j)) :
      ((blocks (d i)).e.symm ⟨j,k⟩).val = (t i).val ↔ (⟨j,k⟩ : Index (d i)) = p i :=
    Fin.ext_iff.symm.trans (Equiv.symm_apply_eq _)
  have ex (i) : ∃ j, j = (p i).1 := ⟨_,rfl⟩
  have sel := hw.len.selectIndex (R := fun i j ↦ j = (p i).1) ex fun _ l hj ↦ by
    have len := (hw.pull l).get (i := fun u ↦ u.2) hj
    refine (len.any (R := fun i k ↦ (⟨i.2,k⟩ : Index (d i.1)) = p i.1) ?_).iff ?_
    · intro _ r hk
      have addr := addressCode (hw.pull (r.trans l)) (hj.pull r) hk
      exact (addr.eq (ht.pull (r.trans l))).iff fun i ↦ test _ _ _
    intro i
    constructor
    · rintro ⟨_,e⟩
      exact congrArg Sigma.fst e
    exact fun e ↦ by rw [e]; exact ⟨_,rfl⟩
  have hj : SP E (fun i ↦ .idx (p i).1.val) :=
    sel.congr fun i ↦ by rw [pick_spec (ex i)]
  refine ⟨hj,?_⟩
  have ex' (i) : ∃ k, k = (p i).2 := ⟨_,rfl⟩
  have sel' := (hw.get (i := fun i ↦ (p i).1) hj).selectIndex
      (R := fun i k ↦ k = (p i).2) ex' fun _ l hk ↦ by
    have addr := addressCode (hw.pull l) (hj.pull l) hk
    exact (addr.eq (ht.pull l)).iff fun i ↦ (test _ _ _).trans
      ⟨fun h ↦ eq_of_heq (Sigma.mk.inj h).2,fun h ↦ by rw [h]⟩
  exact sel'.congr fun i ↦ by rw [pick_spec (ex' i)]

theorem fullCode (f : ∀ i, Fin (n i) ⊕ Index (d i) → Value)
    (hw : SP E (fun i ↦ widths (d i)))
    (left : SP E (fun i ↦ .vec (n i) fun j ↦ f i (.inl j)))
    (right : SP E (fun i ↦ .vec (s i) fun j ↦ .vec (d i j) fun k ↦ f i (.inr ⟨j,k⟩))) :
    SP E (fun i ↦ (full (n i) (d i)).table (f i)) := by
  refine Stable.NumberLP.sumTable (fun i ↦ .fin (n i)) (fun i ↦ blocks (d i)) f left ?_
  refine (totalCode hw).vec fun _ l t ↦ ?_
  obtain ⟨j,k⟩ := locate (t := fun i ↦ i.2) (hw.pull l) t
  exact ((right.pull l).get j).get k

end GroupOptimization.DeltaModularIP.Shared.Terrain.Sorted.Farm

end

/-! # Encoding box endpoints and costs in row order -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Terrain.Sorted.Farm

open GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates
open Pricing (widths)

variable {Ω : Type} {E : Env Ω} {s n : Ω → ℕ} {F : ∀ i, Farm (n i) (s i)}
  {lo hi w : ∀ i, Fin (n i) → ℤ} {m : Ω → ℤ}

abbrev rows {n s : ℕ} (F : Farm n s) := full n F.N
abbrev cols {n s : ℕ} (F : Farm n s) := full n F.K

theorem rowWidths (a : SP E (fun i ↦ (F i).input)) :
    SP E (fun i ↦ widths (F i).N) :=
  a.snd.fst.len.vec fun _ l j ↦ ((a.snd.fst.pull l).get (i := fun u ↦ u.2) j).snd.fst.len

theorem colWidths (a : SP E (fun i ↦ (F i).input)) :
    SP E (fun i ↦ widths (F i).K) :=
  a.snd.fst.len.vec fun _ l j ↦ ((a.snd.fst.pull l).get (i := fun u ↦ u.2) j).fst.len

theorem lowCode (a : SP E (fun i ↦ (F i).input)) (b : SP E (fun i ↦ .integerVector (lo i))) :
    SP E (fun i ↦ (F i).rows.weights ((F i).band (lo i) (hi i) (w i) (m i)).lo) := by
  refine fullCode (n := n) (fun i j ↦ .rat (((F i).band (lo i) (hi i) (w i) (m i)).lo j))
    (rowWidths a) b ?_
  refine a.snd.fst.len.vec fun _ l j ↦ ?_
  have D := ((a.snd.fst.pull l).get (i := fun u ↦ u.2) j).snd.snd.snd
  refine D.fst.len.vec fun _ r k ↦ ?_
  exact (((D.snd.fst.fst.pull r).entry k).subQ ((D.fst.pull r).entry k)).congr
    fun _ ↦ by simp [band]

theorem highCode (a : SP E (fun i ↦ (F i).input)) (b : SP E (fun i ↦ .integerVector (hi i))) :
    SP E (fun i ↦ (F i).rows.weights ((F i).band (lo i) (hi i) (w i) (m i)).hi) := by
  refine fullCode (n := n) (fun i j ↦ .rat (((F i).band (lo i) (hi i) (w i) (m i)).hi j))
    (rowWidths a) b ?_
  refine a.snd.fst.len.vec fun _ l j ↦ ?_
  have D := ((a.snd.fst.pull l).get (i := fun u ↦ u.2) j).snd.snd.snd
  refine D.fst.len.vec fun _ r k ↦ ?_
  exact (((D.snd.fst.snd.pull r).entry k).subQ ((D.fst.pull r).entry k)).congr
    fun _ ↦ by simp [band]

theorem weightCode (a : SP E (fun i ↦ (F i).input))
    (b : SP E (fun i ↦ .integerVector (w i))) (c : SP E (fun i ↦ .rat (m i))) :
    SP E (fun i ↦ (F i).rows.weights ((F i).band (lo i) (hi i) (w i) (m i)).w) := by
  refine fullCode (n := n) (fun i j ↦ .rat (((F i).band (lo i) (hi i) (w i) (m i)).w j))
    (rowWidths a) b ?_
  refine a.snd.fst.len.vec fun _ l j ↦ ?_
  have D := ((a.snd.fst.pull l).get (i := fun u ↦ u.2) j).snd.snd.snd.snd.snd
  refine D.len.vec fun _ r k ↦ ?_
  have z := (c.addQ c).pull (r.trans l)
  exact (z.mulQ ((D.pull r).entry k)).congr fun _ ↦ by simp [band,two_mul]

end GroupOptimization.DeltaModularIP.Shared.Terrain.Sorted.Farm

end

/-! # Encoding global, terminal and private coefficients -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Terrain.Sorted.Farm

open GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates

variable {Ω : Type} {E : Env Ω} {s n : Ω → ℕ} {F : ∀ i, Farm (n i) (s i)}
  {i j : ∀ u, Fin (s u)} {k : ∀ u, Fin ((F u).N (i u))} {q : ∀ u, Fin ((F u).K (j u))}

private theorem privCode (a : SP E (fun u ↦ (F u).input))
    (hi : SP E (fun u ↦ .idx (i u).val)) (hk : SP E (fun u ↦ .idx (k u).val))
    (hj : SP E (fun u ↦ .idx (j u).val)) (hq : SP E (fun u ↦ .idx (q u).val)) :
    SP E (fun u ↦ .rat ((F u).priv (i u) (k u) (j u) (q u))) := by
  refine (hj.eqFin hi).branchOn ?_ ?_
  · intro _ l
    have T := ((a.snd.fst.get hi).fst.pull l)
    let r (u : {u // j u = i u}) := Fin.cast (congrArg (F u.val).K u.property) (q u.val)
    refine ((T.line (i := r) (hq.pull l)).entry (hk.pull l)).congr fun u ↦ ?_
    have trans {x y : Fin (s u.val)} (e : x = y) (p : Fin ((F u.val).K x)) :
        Fin.cast (congrArg (F u.val).K e) p = (e ▸ p : Fin ((F u.val).K y)) := by
      cases e
      rfl
    rw [priv,dite_eq_left u.property,← trans]
  intro D _
  exact (Run.zeroQ D).congr fun u ↦ by simp [priv,u.property]

private theorem publicCode {x : ∀ u, Fin (n u)} (a : SP E (fun u ↦ (F u).input))
    (hi : SP E (fun u ↦ .idx (i u).val)) (hk : SP E (fun u ↦ .idx (k u).val))
    (hx : SP E (fun u ↦ .idx (x u).val)) :
    SP E (fun u ↦ .rat (publicRow ((F u).path (i u)) (((F u).site (i u)).a (k u))
      (((F u).site (i u)).b (k u)) (x u))) := by
  have T := (a.snd.fst.get hi).snd
  have path := a.snd.snd.get hi
  have pin (t : Fin 3) := (path.line (i := fun _ ↦ t) (Run.const E t.val)).entry hx
  have A := (T.fst.entry hk).mulQ ((pin 0).subQ (pin 1))
  have B := (T.snd.fst.entry hk).mulQ ((pin 1).subQ (pin 2))
  exact (A.addQ B).congr fun _ ↦ by simp [publicRow]

private theorem privateRow (a : SP E (fun u ↦ (F u).input))
    (hi : SP E (fun u ↦ .idx (i u).val)) (hk : SP E (fun u ↦ .idx (k u).val)) :
    SP E (fun u ↦ (F u).cols.table fun c ↦ .rat ((F u).matrix (.inr ⟨i u,k u⟩) c)) := by
  refine fullCode (n := n) (fun u c ↦ .rat ((F u).matrix (.inr ⟨i u,k u⟩) c))
    (colWidths a) ?_ ?_
  · exact a.fst.vec fun _ l x ↦ publicCode (a.pull l) (hi.pull l) (hk.pull l) x
  refine a.snd.fst.len.vec fun _ l j ↦ ?_
  have T := ((a.snd.fst.pull l).get (i := fun u ↦ u.2) j).fst
  exact T.len.vec fun _ r q ↦ privCode (a.pull (r.trans l)) (hi.pull (r.trans l))
    (hk.pull (r.trans l)) (j.pull r) q

private theorem globalRow {x : ∀ u, Fin (n u)} (a : SP E (fun u ↦ (F u).input))
    (hx : SP E (fun u ↦ .idx (x u).val)) :
    SP E (fun u ↦ (F u).cols.table fun c ↦ .rat ((F u).matrix (.inl (x u)) c)) := by
  refine fullCode (n := n) (fun u c ↦ .rat ((F u).matrix (.inl (x u)) c))
    (colWidths a) ?_ ?_
  · refine a.fst.vec fun D l k ↦ ?_
    exact ((k.eqFin (hx.pull l)).ite (Run.const D 2).castQ (Run.zeroQ D)).congr
      fun _ ↦ by simp [matrix,apply_ite]
  refine a.snd.fst.len.vec fun _ l j ↦ ?_
  have T := ((a.snd.fst.pull l).get (i := fun u ↦ u.2) j).fst
  exact T.len.vec fun D _ _ ↦ (Run.zeroQ D).congr fun _ ↦ by simp [matrix]

theorem matrixCode (a : SP E (fun i ↦ (F i).input)) :
    SP E (fun i ↦ .integerMatrix ((F i).matrix.submatrix (F i).rows.e (F i).cols.e)) := by
  refine fullCode (n := n) (fun i r ↦ (F i).cols.table fun c ↦ .rat ((F i).matrix r c))
    (rowWidths a) ?_ ?_
  · exact a.fst.vec fun _ l x ↦ globalRow (a.pull l) x
  refine a.snd.fst.len.vec fun _ l i ↦ ?_
  have A := ((a.snd.fst.pull l).get (i := fun u ↦ u.2) i).snd.fst
  exact A.len.vec fun _ r k ↦ privateRow (a.pull (r.trans l)) (i.pull r) k

end GroupOptimization.DeltaModularIP.Shared.Terrain.Sorted.Farm

end

/-! # Exact comparison of the linear program and the doubled problem -/

namespace GroupOptimization.DeltaModularIP.Shared.Terrain.Sorted.Farm

open Matrix Gain Terminals.PanelProof Finset

variable {s n k p : ℕ} {F : Farm n s} {lo hi w : Fin n → ℤ} {m : ℤ}

private theorem coefficients {D : Site n k} (ok : D.Valid) {y : Fin n → ℤ}
    (h : ∃ v, (realMatrix D.T)ᵀ *ᵥ v = realGain y) :
    ∃ a, D.Tᵀ *ᵥ a = y := by
  obtain ⟨_,_,_,g⟩ := ok
  obtain ⟨tu,full,_⟩ := private_data g
  obtain ⟨v,e⟩ := h
  let L := lift full
  have inv : Lᵀ * D.Tᵀ = 1 := by rw [← transpose_mul,rightLift full tu,transpose_one]
  have inv' : realMatrix Lᵀ * (realMatrix D.T)ᵀ = 1 := by
    rw [realMatrix,realMatrix,← transpose_map,← Matrix.map_mul,inv,Matrix.map_one] <;> simp
  have hv : realGain (Lᵀ *ᵥ y) = v := by
    rw [← real_image,← e,mulVec_mulVec,inv',one_mulVec]
  refine ⟨Lᵀ *ᵥ y,?_⟩
  rw [← hv,show (realMatrix D.T)ᵀ = realMatrix D.Tᵀ from rfl,real_image] at e
  exact funext fun i ↦ Int.cast_injective (α := ℝ) (congrFun e i)

private theorem all_fibers (F : Farm n s) (p : ℕ) (z : F.Cols → ℤ) (i : Fin s) :
    Fiber (F.site i).T (F.site i).a (F.site i).b (F.site i).c p
      (place (F.path i) (F.height z)) (F.physical p z i) := by
  refine ⟨realGain (F.localVar z i),?_⟩
  rw [physical,add_sub_cancel_left]
  exact real_image (F.site i).Tᵀ _

theorem holds_iff (F : Farm n s) (lo hi w : Fin n → ℤ) (m : ℤ) (p : ℕ) (z : F.Cols → ℤ) :
    (F.band lo hi w m).holds p z ↔ F.scaled lo hi p (F.height z) (F.physical p z) := by
  constructor
  · intro ok
    constructor
    · intro i
      have h : p*lo i ≤ (F.matrix *ᵥ z) (.inl i) ∧
          (F.matrix *ᵥ z) (.inl i) ≤ p*hi i := ok (.inl i)
      rwa [global_read] at h
    intro i
    refine ⟨fun j ↦ ?_,all_fibers _ _ _ _⟩
    have h := ok (.inr ⟨i,j⟩)
    simp only [band,Sum.elim_inr,local_read F p] at h
    constructor <;> linarith
  intro ok i
  rcases i with i | ⟨i,j⟩
  · simpa only [band,Sum.elim_inl,global_read] using ok.1 i
  simp only [band,Sum.elim_inr,local_read F p]
  constructor <;> linarith only [(ok.2 i).1 j]

theorem encode_point {h : Fin n → ℤ} (ok : F.Valid) (point : F.inBox lo hi h)
    (w : Fin n → ℤ) (m : ℤ) :
    ∃ y, (F.band lo hi w m).holds 2 y ∧
      F.value w m (F.height y) (F.physical 2 y) = 2 * F.tilted w m h := by
  obtain ⟨x,scaled,price⟩ := realize w m point
  choose a ha using fun i ↦ coefficients (ok i) (scaled.2 i).2
  let y : F.Cols → ℤ := Sum.elim h (fun j ↦ a j.1 j.2)
  have eq : F.physical 2 y = x := by
    funext i
    exact add_eq_of_eq_sub' (ha i)
  refine ⟨y,?_,?_⟩
  · rw [holds_iff,eq]
    exact scaled
  rw [eq]
  exact price

def offset (F : Farm n s) (m : ℤ) := 2*m * F.price (fun i ↦ (F.site i).c)

theorem band_price (F : Farm n s) (lo hi w : Fin n → ℤ) (m : ℤ) (p : ℕ) (z : F.Cols → ℤ) :
    (F.band lo hi w m).price z =
      F.value w m (F.height z) (F.physical p z) - p * F.offset m := by
  have phys :
      (∑ q : Index F.N, 2*m * (F.site q.1).w q.2 * (F.matrix *ᵥ z) (.inr q)) =
      2*m * F.price (F.physical p z) - p * F.offset m := by
    rw [Fintype.sum_sigma]
    simp only [price,dotProduct,offset,mul_sum,← sum_sub_distrib]
    refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
    rw [local_read F p]
    ring
  have global :
      (∑ i, w i * (F.matrix *ᵥ z) (.inl i)) = 2 * (w ⬝ᵥ F.height z) := by
    rw [dotProduct,mul_sum]
    exact sum_congr rfl fun i _ ↦ by rw [global_read]; ring
  rw [Band.price,dotProduct,Fintype.sum_sum_type]
  simp only [band,Sum.elim_inl,Sum.elim_inr,global,phys,value]
  ring

variable (F lo hi w m) (e : Stable.Numbering F.Rows) (f : Stable.Numbering F.Cols)

theorem feasible_lp (ok : F.Valid) (ex : ∃ y, F.inBox lo hi y) :
    ∃ q, ((F.band lo hi w m).model e f).holds q := by
  obtain ⟨h,point⟩ := ex
  obtain ⟨z,hz,_⟩ := encode_point ok point w m
  have eq : (z ∘ f.e) ∘ f.e.symm = z := by ext; simp
  exact ⟨_,((F.band lo hi w m).clear e f (p := 2) (by decide) (z ∘ f.e)).mpr (eq.symm ▸ hz)⟩

theorem decode_lp (ok : F.Valid) (hm : 0 < m) (sep : F.Separates lo hi w m)
    (pos : 0 < p) {z : Fin f.n → ℤ}
    (opt : ((F.band lo hi w m).model e f).maximizes (fun j ↦ (z j : ℚ) / p)) :
    F.Opt lo hi w m (fun i ↦ 2 * z (f.e.symm (.inl i)) / (p:ℤ)) := by
  have hz := ((F.band lo hi w m).clear e f pos z).mp opt.1
  have point := (F.holds_iff lo hi w m p _).mp hz
  refine scaled.round ok pos hm point ?_ sep
  intro y hy
  obtain ⟨u,hu,eq⟩ := encode_point ok hy w m
  have cmp := (F.band lo hi w m).compare e f pos opt hu
  rw [band_price F lo hi w m 2,band_price F lo hi w m p _ ,eq] at cmp
  push_cast at cmp
  change (p:ℤ) * F.tilted w m y ≤ F.value w m (F.height (z ∘ f.e.symm))
    (F.physical p (z ∘ f.e.symm))
  linarith only [cmp]

end GroupOptimization.DeltaModularIP.Shared.Terrain.Sorted.Farm

/-! # Compiling the trial box to an optional bounded-entry LP -/

noncomputable section
namespace GroupOptimization.DeltaModularIP.Shared.Terrain.Sorted.Farm

open Matrix GroupSFM GroupSFM.Machine IP GroupConstrainedIP Certificates
open TrimodularIP.Program TrimodularIP.Margin

variable {Ω : Type} {src : Ω → Value} {s n : Ω → ℕ} {F : ∀ i, Farm (n i) (s i)}
  {lo hi w : ∀ i, Fin (n i) → ℤ} {m : Ω → ℤ}

private theorem build {E : Env Ω} {r : Ω → ℕ}
    {A : ∀ i, Matrix (Fin (r i)) (Fin (n i)) ℤ} {l h c : ∀ i, Fin (r i) → ℤ}
    (size : SP E (fun i ↦ .idx (n i))) (a : SP E (fun i ↦ .integerMatrix (A i)))
    (low : SP E (fun i ↦ .integerVector (l i))) (high : SP E (fun i ↦ .integerVector (h i)))
    (cost : SP E (fun i ↦ .integerVector (c i))) :
    SP E (fun i ↦ .pair (.integerMatrix (Gain.stack (A i) (-A i)))
      (.pair (.integerVector (Fin.append (h i) (-l i))) (.integerVector ((A i)ᵀ *ᵥ c i)))) := by
  have mat : SP E (fun i ↦ .mat (overQ (A i))) := a
  have tr : SP E (fun i ↦ .integerMatrix (A i)ᵀ) := mat.transposed size
  have b : SP E (fun i ↦ .integerVector (Fin.append (h i) (-l i))) :=
    Run.concat (U := fun _ ↦ ℤ) (encode := fun _ x ↦ Value.rat x)
      (x := h) (y := fun i ↦ -l i) high (negProgram low)
  exact (Gain.Complement.concat a (minus a)).both (b.both (tr.matrixVecZ cost))

abbrev trial {n s : ℕ} (F : Farm n s) (lo hi w : Fin n → ℤ) (m : ℤ) :=
  (F.band lo hi w m).model F.rows F.cols

theorem encodeLP (seed : Binary src (fun _ ↦ Seed.seed true))
    (a : Binary src (fun i ↦ (F i).input))
    (b : Binary src (fun i ↦ .integerVector (lo i)))
    (c : Binary src (fun i ↦ .integerVector (hi i)))
    (d : Binary src (fun i ↦ .integerVector (w i)))
    (e : Binary src (fun i ↦ .rat (m i))) :
    Binary src (fun i ↦ ((F i).trial (lo i) (hi i) (w i) (m i)).input) := by
  refine seed.pair (Binary.map seed (a.pair (b.pair (c.pair (d.pair e)))) fun _ h ↦ ?_)
  have size := h.fst.fst.add (totalCode (colWidths (F := F) h.fst))
  have low := lowCode (F := F) (lo := lo) (hi := hi) (w := w) (m := m) h.fst h.snd.fst
  have high := highCode (F := F) (lo := lo) (hi := hi) (w := w) (m := m) h.fst h.snd.snd.fst
  have cost := weightCode (F := F) (lo := lo) (hi := hi) (w := w) (m := m)
    h.fst h.snd.snd.snd.fst h.snd.snd.snd.snd
  exact build size (matrixCode (F := F) h.fst) low high cost

theorem takeHeight {z : ∀ i, Fin (F i).cols.n → ℤ}
    (seed : Binary src (fun _ ↦ Seed.seed true))
    (a : Binary src (fun i ↦ (F i).input))
    (v : Binary src (fun i ↦ .integerVector (z i))) :
    Binary src (fun i ↦ .integerVector fun j : Fin (n i) ↦ z i ((F i).cols.e.symm (.inl j))) := by
  refine Binary.map seed (a.pair v) fun _ h ↦ ?_
  exact h.fst.fst.vector fun _ l j ↦
    (h.snd.pull l).entry (j := fun u ↦ u.2.castAdd (blocks (F u.1).K).n) j

end GroupOptimization.DeltaModularIP.Shared.Terrain.Sorted.Farm

end

/-! # Exact optimization of an unlabelled trial box -/

namespace GroupOptimization.DeltaModularIP.Shared.Terrain.Sorted

theorem farmLP :
    open GroupSFM.Machine in
    ∀ {Ω : Type} {src : Ω → Value} {n s : Ω → ℕ} {F : ∀ i, Farm (n i) (s i)}
      {lo hi w : ∀ i, Fin (n i) → ℤ} {m : Ω → ℤ},
      BitData src (fun _ ↦ .pair (.idx 1) (.rat 1)) → BitData src (fun i ↦ (F i).input) →
      BitData src (fun i ↦ .integerVector (lo i)) → BitData src (fun i ↦ .integerVector (hi i)) →
      BitData src (fun i ↦ .integerVector (w i)) → BitData src (fun i ↦ .rat (m i)) →
      (∀ i, (F i).Valid) → (∀ i, 0 < m i) → (∀ i, (F i).Separates (lo i) (hi i) (w i) (m i)) →
      ∃ (flag : Ω → Bool) (y : ∀ i, Fin (n i) → ℤ),
        BitData src (fun i ↦ .pair (.bit (flag i)) (.integerVector (y i))) ∧
        ∀ i, (flag i = true ↔ ∃ z, (F i).inBox (lo i) (hi i) z) ∧
          (flag i = true → (F i).Opt (lo i) (hi i) (w i) (m i) (y i)) := by
  intro Ω src n s F lo hi w m seed a b c d e ok pos sep
  rw [bitData_iff] at seed a b c d e
  let P := fun i ↦ (F i).trial (lo i) (hi i) (w i) (m i)
  have arg := Farm.encodeLP (F := F) (lo := lo) (hi := hi) (w := w) (m := m) seed a b c d e
  obtain ⟨tag,p,x,spec,code⟩ := flagLP (P := P) seed arg
    (fun i ↦ Band.small _ _ _ ((F i).small (ok i))) (fun i ↦ Band.noRay _ _ _)
  have y := Farm.takeHeight (F := F) (z := fun i j ↦ 2 * x i j / (p i : ℤ)) seed a code.snd
  refine ⟨tag,_,bitData_iff.mpr (code.fst.pair y),fun i ↦ ?_⟩
  obtain ⟨pp,iff,reply⟩ := spec i
  have opt := fun h ↦ (F i).decode_lp (lo i) (hi i) (w i) (m i) (F i).rows (F i).cols
    (ok i) (pos i) (sep i) pp (reply h)
  exact ⟨⟨fun h ↦ ⟨_,(opt h).1⟩,fun h ↦ iff.mpr
    ((F i).feasible_lp (lo i) (hi i) (w i) (m i) (F i).rows (F i).cols (ok i) h)⟩,opt⟩

end GroupOptimization.DeltaModularIP.Shared.Terrain.Sorted

/-! # Computing each trial's signed bounds, perturbation and LP output -/

noncomputable section
namespace GroupOptimization.DeltaModularIP.Shared.Terrain.Sorted.Farm.Trials

open Stable GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates TrimodularIP.Margin
open Stable.Clause (Literal)
open Stable.Box.Guess

variable {Ω : Type} {E : Env Ω} {src : Ω → Value} {n s k : Ω → ℕ}
  {F : ∀ i, Farm (n i) (s i)} {t : ℕ}

private theorem digitsCode (ncode : SP E (fun i ↦ .idx (n i)))
    (kcode : SP E (fun i ↦ .idx (k i))) :
    SP E (fun i ↦ .integerVector (digits (n i) (k i))) := by
  refine Box.tiltCode (w := fun i ↦ (0 : Fin (n i) → ℤ)) kcode ?_
  exact ncode.vector fun D _ _ ↦ (Run.zeroQ D).congr fun _ ↦ by simp

private theorem scaleCode (ncode : SP E (fun i ↦ .idx (n i)))
    (kcode : SP E (fun i ↦ .idx (k i))) :
    SP E (fun i ↦ .rat (scale (n i) (k i))) := by
  have w := digitsCode ncode kcode
  unfold Value.integerVector Value.rats at w
  have a := w.sumQArray.mulQ (kcode.castQ.addQ kcode.castQ)
  exact ((a.addQ a).addQ (Run.oneQ E)).congr fun _ ↦ by simp [scale,noise,two_mul]

private theorem slotsCode (ncode : SP E (fun i ↦ .idx (n i)))
    (kcode : SP E (fun i ↦ .idx (k i))) :
    SP E (fun i ↦ .idx (slots (n i) (k i)).n) :=
  (ncode.mul (Run.const E 2)).mul ((kcode.add kcode).add (Run.one E))

theorem countCode (t : ℕ) (ncode : SP E (fun i ↦ .idx (n i)))
    (kcode : SP E (fun i ↦ .idx (k i))) :
    SP E (fun i ↦ .idx (count (n i) (k i) t)) :=
  smallCount (2*t) (slotsCode ncode kcode)

private theorem capCode {d : ∀ i, Literal (Fin (n i)) → ℤ} (b : Bool)
    (ncode : SP E (fun i ↦ .idx (n i))) (kcode : SP E (fun i ↦ .idx (k i)))
    (data : SP E (fun i ↦ (Numbering.fin (n i)).node.weights (d i))) :
    SP E (fun i ↦ .integerVector (cap (k i) (d i) b)) := by
  refine ncode.vector fun _ l j ↦ ?_
  have x := (data.pull l).entry
    (j := fun i : Steps n ↦ (Numbering.fin (n i.1)).node.e.symm (i.2,b))
    (WalkLP.nodeKey j b)
  have a := (kcode.pull l).castQ
  exact ((a.addQ a).minQ x).congr fun _ ↦ by simp [cap,two_mul]

private theorem endpoints {j : ∀ i, Fin (count (n i) (k i) t)}
    (ncode : SP E (fun i ↦ .idx (n i))) (kcode : SP E (fun i ↦ .idx (k i)))
    (key : SP E (fun i ↦ .idx (j i).val)) :
    SP E (fun i ↦ .pair (.integerVector (low (k i) (limitsAt (n i) (k i) t (j i))))
      (.integerVector (high (k i) (limitsAt (n i) (k i) t (j i))))) := by
  have bits := smallCode (2*t) (L := fun i ↦ slots (n i) (k i)) (a := j)
    (slotsCode ncode kcode) key
  have d := decodeCode ncode kcode bits
  exact (negProgram (capCode false ncode kcode d)).both (capCode true ncode kcode d)

theorem solveOne {j : ∀ i, Fin (count (n i) (k i) t)}
    (seed : Binary src (fun _ ↦ Seed.seed true))
    (data : Binary src (fun i ↦ (F i).input)) (radius : Binary src (fun i ↦ .idx (k i)))
    (key : Binary src (fun i ↦ .idx (j i).val)) (ok : ∀ i, (F i).Valid) :
    ∃ y : ∀ i, Fin (n i) → ℤ, Binary src (fun i ↦ .integerVector (y i)) ∧
      ∀ i, let d := limitsAt (n i) (k i) t (j i)
        (∃ u, (F i).inBox (low (k i) d) (high (k i) d) u) →
          (F i).Opt (low (k i) d) (high (k i) d) (digits (n i) (k i)) (scale (n i) (k i)) (y i) := by
  have arg := data.fst.pair radius
  have w := Binary.map seed arg fun _ h ↦ digitsCode h.fst h.snd
  have m := Binary.map seed arg fun _ h ↦ scaleCode h.fst h.snd
  have bounds := Binary.map seed (arg.pair key) fun _ h ↦
    endpoints (j := j) h.fst.fst h.fst.snd h.snd
  let d := fun i ↦ limitsAt (n i) (k i) t (j i)
  obtain ⟨flag,y,code,spec⟩ := farmLP (F := F)
    (lo := fun i ↦ low (k i) (d i)) (hi := fun i ↦ high (k i) (d i))
    (w := fun i ↦ digits (n i) (k i)) (m := fun i ↦ scale (n i) (k i))
    (bitData_iff.mpr seed) (bitData_iff.mpr data) (bitData_iff.mpr bounds.fst)
    (bitData_iff.mpr bounds.snd) (bitData_iff.mpr w) (bitData_iff.mpr m) ok
    (fun _ ↦ scale_pos _ _) (fun _ ↦ separates _ _ _)
  exact ⟨y,(bitData_iff.mp code).snd,fun i h ↦ (spec i).2 ((spec i).1.mpr h)⟩

end GroupOptimization.DeltaModularIP.Shared.Terrain.Sorted.Farm.Trials

end

/-! # A polynomial list of trials independent of the label tables -/

namespace GroupOptimization.DeltaModularIP.Shared.Terrain.Sorted

open GroupSFM GroupSFM.Machine TrimodularIP.Margin Farm.Trials

theorem farmTrials : FarmTrials := by
  intro g Ω src n s B F seed data radius ok lim
  rw [bitData_iff] at seed data radius
  obtain ⟨t,hit⟩ := PolyHit.polynomialHits g 3
  let k := fun i ↦ B i + 1
  let m := fun i ↦ count (n i) (k i) t
  have r : Binary src (fun i ↦ .idx (k i)) :=
    Binary.map seed radius fun E h ↦ h.add (Run.one E)
  have size : Binary src (fun i ↦ .idx (m i)) :=
    Binary.map seed (data.fst.pair r) fun _ h ↦ countCode t h.fst h.snd
  let key := Binary.arg (fun i : Steps m ↦ src i.1) (fun i ↦ .idx i.2.val)
  obtain ⟨y,code,win⟩ := solveOne (t := t) (F := fun i : Steps m ↦ F i.1)
    (k := fun i ↦ k i.1) (j := fun i ↦ i.2)
    (key.fst.seq (seed.pull Sigma.fst)) (key.fst.seq (data.pull Sigma.fst))
    (key.fst.seq (r.pull Sigma.fst)) key.snd (fun i ↦ ok i.1)
  refine ⟨m,fun i j ↦ y ⟨i,j⟩,bitData_iff.mpr (Binary.tab size code),fun i ↦ ?_⟩
  exact coverage hit (ok i) (lim i) (fun j ↦ win ⟨i,j⟩)

end GroupOptimization.DeltaModularIP.Shared.Terrain.Sorted

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Terrain.Sorted

open Matrix Gain Terminals PortMap GroupSFM GroupSFM.Machine
open scoped Classical

variable {n t f q : ℕ} {S : Shore.Family n} {p : Fin n → ℕ}
    {D : Boards (Shore.Domain S) p} {F : PortMap.Panel n (n*3) f}
    {A : Matrix (Fin (n*3)) (Fin t) ℤ} {P : Fin n → Placement t}

namespace SiteProof

variable {R : Matrix (Fin (t+f)) (Fin n) ℤ}

private theorem splitReal (H : Matrix (Fin t) (Fin n) ℤ) (M : Matrix (Fin f) (Fin n) ℤ)
    (u : Fin (t+f) → ℝ) : realMatrix (stack H M)ᵀ *ᵥ u =
    realMatrix Hᵀ *ᵥ (u ∘ Fin.castAdd f) + realMatrix Mᵀ *ᵥ (u ∘ Fin.natAdd t) := by
  funext j
  simp only [realMatrix,mulVec,dotProduct,Matrix.map_apply,transpose_apply,Fin.sum_univ_add,
    PanelProof.stack_left,PanelProof.stack_right,Pi.add_apply,Function.comp_apply]

private theorem realSub (x y : Fin n → ℤ) :
    realGain (x-y) = realGain x - realGain y := by ext i; simp [realGain]

private theorem realEq (x y : Fin n → ℤ) (eq : realGain x = realGain y) : x = y :=
  funext fun i ↦ Int.cast_injective (α := ℝ) (congrFun eq i)

theorem normalize (ok : PanelInverse F A R) (z : Fin n → ℤ) :
    R *ᵥ ((panelChart F A R).proj *ᵥ z) = 0 := by
  change R *ᵥ ((1 - (stack (F.back A) F.M)ᵀ * R) *ᵥ z) = 0
  rw [mulVec_mulVec,Matrix.mul_sub,Matrix.mul_one,← Matrix.mul_assoc,ok.left,
    Matrix.one_mul,sub_self,zero_mulVec]

theorem fixed (ok : PanelInverse F A R) (z : Fin n → ℤ) :
    (panelChart F A R).proj *ᵥ ((panelChart F A R).proj *ᵥ z) =
    (panelChart F A R).proj *ᵥ z := by
  let B := (panelChart F A R).proj *ᵥ z
  change (1 - (stack (F.back A) F.M)ᵀ * R) *ᵥ B = B
  rw [sub_mulVec,one_mulVec,← mulVec_mulVec,show R *ᵥ B = 0 from normalize ok z,mulVec_zero,sub_zero]

theorem decompose (x z : Fin n → ℤ)
    (eq : (panelChart F A R).proj *ᵥ x = z) :
    ∃ v, (realMatrix F.M)ᵀ *ᵥ v =
      realGain (x - z - (F.back A)ᵀ *ᵥ ((R *ᵥ x) ∘ Fin.castAdd f)) := by
  change (1 - (stack (F.back A) F.M)ᵀ * R) *ᵥ x = z at eq
  rw [sub_mulVec,one_mulVec,← mulVec_mulVec] at eq
  have comb : x - z = (stack (F.back A) F.M)ᵀ *ᵥ (R *ᵥ x) := by rw [← eq,sub_sub_cancel]
  refine ⟨realGain (R *ᵥ x) ∘ Fin.natAdd t,?_⟩
  rw [realSub,comb,← real_image (stack (F.back A) F.M)ᵀ,← real_image (F.back A)ᵀ,splitReal]
  rw [show realGain ((R *ᵥ x) ∘ Fin.castAdd f) = realGain (R *ᵥ x) ∘ Fin.castAdd f from rfl,
    add_sub_cancel_left]
  rfl

theorem canonical (ok : PanelInverse F A R) {x z : Fin n → ℤ} (zero : R *ᵥ z = 0)
    {h : Fin t → ℤ} (mem : ∃ v, (realMatrix F.M)ᵀ *ᵥ v = realGain (x - z - (F.back A)ᵀ *ᵥ h)) :
    (panelChart F A R).proj *ᵥ x = z ∧ (R *ᵥ x) ∘ Fin.castAdd f = h := by
  obtain ⟨v,hv⟩ := mem
  let M := (stack (F.back A) F.M)ᵀ
  let y := Fin.append (realGain h) v
  have rep : realMatrix M *ᵥ y = realGain (x-z) := by
    rw [splitReal,show y ∘ Fin.castAdd f = realGain h from funext (Fin.append_left _ _),
      show y ∘ Fin.natAdd t = v from funext (Fin.append_right _ _),real_image]
    change _ + (realMatrix F.M)ᵀ *ᵥ v = _
    rw [hv,realSub,add_sub_cancel]
  have left : realMatrix R * realMatrix M = 1 := by
    unfold realMatrix
    rw [← Matrix.map_mul,show R * M = 1 from ok.left,Matrix.map_one _ (map_zero _) (map_one _)]
  have eq : realGain (R *ᵥ x) = y := by
    have e := congrArg (realMatrix R *ᵥ ·) rep
    rw [mulVec_mulVec,left,one_mulVec,real_image,mulVec_sub,zero,sub_zero] at e
    exact e.symm
  constructor
  · have comb : M *ᵥ (R *ᵥ x) = x - z := by
      apply realEq
      rw [← real_image,eq,rep]
    change (1 - M * R) *ᵥ x = z
    rw [sub_mulVec,one_mulVec,← mulVec_mulVec,comb,sub_sub_cancel]
  apply realEq
  exact (congrArg (· ∘ Fin.castAdd f) eq).trans (funext (Fin.append_left _ _))

theorem equations {J : Base} {B : Reading.Chart J.n}
    (space : Cap.rowSpace J.T = Cap.rowSpace B.proj)
    {x y : Fin J.n → ℤ} (eq : B.proj *ᵥ x = B.proj *ᵥ y) : J.T *ᵥ x = J.T *ᵥ y := by
  have h : B.proj *ᵥ (x-y) = 0 := by rw [mulVec_sub,eq,sub_self]
  rw [← sub_eq_zero,← mulVec_sub]
  exact int_combined_kernel_mono (space.le.trans le_sup_left) h h

end SiteProof
end GroupOptimization.DeltaModularIP.Shared.Terrain.Sorted

end

/-! # Generating weights and forbidden literals from the path matrices -/

namespace GroupOptimization.DeltaModularIP.Shared.Terrain.Sorted

open Stable GroupSFM GroupSFM.Machine
open scoped Classical

variable {Ω : Type} {E : Env Ω} {n : Ω → ℕ} {A : ∀ i, Placement (n i)}
  {j : Ω → Fin Cubic.h}

private theorem anyThree (R : Ω → Fin 3 → Prop) [∀ i, DecidablePred (R i)]
    (code : ∀ k, SP E (fun i ↦ .bit (decide (R i k)))) :
    SP E (fun i ↦ .bit (decide (∃ k, R i k))) := by
  exact ((code 0).disj ((code 1).disj (code 2))).iff fun i ↦ by simp [Fin.exists_fin_succ]

private theorem deadCode (path : SP E (fun i ↦ .integerMatrix (Terminals.pathMatrix (A i))))
    (idx : SP E (fun i ↦ .idx (j i).val)) :
    SP E (fun i ↦ .bit (decide (dead (A i) (j i)))) := by
  refine Run.finiteBranch (key := j)
    (body := fun u i ↦ .bit (decide (dead (A i) u)))
    (fun u ↦ idx.eqFin (j := fun _ ↦ u) (Run.const E u.val)) ?_
  intro u
  by_cases yes : Cubic.goal u = true
  · refine (anyThree (E := E) (fun i k ↦ Cubic.incl u k ∧ A i k = none) ?_).congr
      fun _ ↦ by simp [dead, yes]
    intro k
    by_cases used : Cubic.incl u k
    · have line : SP E (fun i ↦ .integerVector (Terminals.pathMatrix (A i) k)) :=
        path.get (i := fun _ ↦ k) (Run.const E k.val)
      refine (line.len.all (R := fun i v ↦ Terminals.pathMatrix (A i) k v = 0) ?_).iff
        fun _ ↦ by simp [used, Terminals.pathMatrix_none, funext_iff]
      intro F l v
      exact (((line.pull l).entry v).eqQ (Run.zeroQ F)).iff fun i ↦ by simp
    exact (Run.no E).congr fun _ ↦ by simp [used]
  exact (Run.no E).congr fun _ ↦ by simp [dead, yes]

private theorem conflictCode {x : ∀ i, Clause.Literal (Fin (n i))}
    (size : SP E (fun i ↦ .idx (n i)))
    (path : SP E (fun i ↦ .integerMatrix (Terminals.pathMatrix (A i))))
    (idx : SP E (fun i ↦ .idx (j i).val))
    (key : SP E (fun i ↦ (Numbering.fin (n i)).node.key (x i))) :
    SP E (fun i ↦ .bit (decide (conflict (A i) (j i) (x i)))) := by
  obtain ⟨v, b⟩ := WalkLP.nodeParts size key
  have bit := Box.RoundCode.flag b
  refine Run.finiteBranch (key := j)
    (body := fun u i ↦ .bit (decide (conflict (A i) u (x i))))
    (fun u ↦ idx.eqFin (j := fun _ ↦ u) (Run.const E u.val)) ?_
  intro u
  let sign := fun i ↦ if Cubic.goal u then !(x i).2 else (x i).2
  have value : SP E (fun i ↦ .rat (Box.act (sign i) 1 : ℤ)) := by
    cases goal : Cubic.goal u
    · exact (bit.ite (Run.oneQ E) (Run.oneQ E).negQ).congr fun i ↦ by
        cases hi : (x i).2 <;> simp [sign, goal, hi, Box.act]
    · exact (bit.ite (Run.oneQ E).negQ (Run.oneQ E)).congr fun i ↦ by
        cases hi : (x i).2 <;> simp [sign, goal, hi, Box.act]
  refine (anyThree (E := E) (fun i k ↦ Cubic.incl u k ∧ A i k = some ((x i).1, sign i))
    ?_).congr fun _ ↦ congrArg Value.bit (decide_eq_decide.mpr Iff.rfl)
  intro k
  by_cases used : Cubic.incl u k
  · have line : SP E (fun i ↦ .integerVector (Terminals.pathMatrix (A i) k)) :=
      path.get (i := fun _ ↦ k) (Run.const E k.val)
    exact ((line.entry v).eqQ value).iff fun _ ↦ by simp [used, Terminals.pathMatrix_some]
  exact (Run.no E).congr fun _ ↦ by simp [used]

theorem layerBonusCode :
    open Finset in
    ∀ {Ω : Type} {E : Env Ω} {n s : Ω → ℕ}
      {A : ∀ u, Fin (s u) → Placement (n u)} {w : ∀ u, Fin (s u) → Fin Cubic.h → ℤ},
      SP E (fun u ↦ .idx (n u)) → SP E (fun u ↦ .idx (s u)) →
      SP E (fun u ↦ .vec (s u) fun i ↦ .integerMatrix (Terminals.pathMatrix (A u i))) →
      SP E (fun u ↦ .vec (s u) fun i ↦ .integerVector (w u i)) →
      SP E (fun u ↦ (layerScheme (A u) (w u)).input) := by
  intro Ω E n s A w size count paths data
  have dim := count.mul (Run.const E Cubic.h)
  refine size.both (Q := fun _ _ ↦ True) ?_
  refine Run.both (P := fun _ _ ↦ True) (Q := fun _ _ ↦ True) ?_ ?_
  · refine dim.vector fun F l p ↦ ?_
    have row := (count.pull l).gridRow (Run.const F Cubic.h) p
    have idx := (Run.const F Cubic.h).unpackVertex (count.pull l) p
    have path := (paths.pull l).get (i := fun i ↦ (finProdFinEquiv.symm i.2).1) row
    have old := (data.pull l).get (i := fun i ↦ (finProdFinEquiv.symm i.2).1) row
    have test := deadCode (j := fun i ↦ (finProdFinEquiv.symm i.2).2) path idx
    have price := old.entry (j := fun i ↦ (finProdFinEquiv.symm i.2).2) idx
    exact (test.ite (Run.zeroQ F) price).congr fun i ↦ by simp [layerScheme, apply_ite Value.rat]
  refine dim.vec fun F l p ↦ ((WalkLP.statesCount size).pull l).vec fun G r u ↦ ?_
  have row := (count.pull l).gridRow (Run.const F Cubic.h) p
  have idx := (Run.const F Cubic.h).unpackVertex (count.pull l) p
  have path := (paths.pull l).get (i := fun i ↦ (finProdFinEquiv.symm i.2).1) row
  have key := WalkLP.atKey (E := G) (fun i ↦ (Numbering.fin (n i.1.1)).node) u
  exact conflictCode (j := fun i ↦ (finProdFinEquiv.symm i.1.2).2)
    (size.pull (r.trans l)) (path.pull r) (idx.pull r) key

end GroupOptimization.DeltaModularIP.Shared.Terrain.Sorted

/-! # Reading signed literals and preserving balanced regions -/

namespace GroupOptimization.DeltaModularIP.Shared.Terrain.Sorted

open Finset Stable Gain.Reading
open scoped Classical

variable {n s : ℕ}

theorem place_roundAt (A : Placement n) (y : Fin n → ℤ) (b : Fin n → Bool) :
    place A (roundAt y b) = choice A y (localBits A b) := by
  funext j
  cases h : A j with
  | none => simp [choice, place, localBits, h]
  | some a =>
    obtain ⟨v, sign⟩ := a
    cases sign <;> cases hb : b v <;>
      simp [choice, place, localBits, roundAt, Box.act, h, hb] <;> omega

private theorem earned (A : Placement n) (j : Fin Cubic.h) (b : Fin n → Bool) :
    Cubic.earns (localBits A b) j ↔ ¬ dead A j ∧ ∀ v, ¬ conflict A j (v, b v) := by
  have sign : ∀ a d g : Bool, (d == a) = g ↔ a ≠ (if g then !d else d) := by decide
  constructor
  · intro earn
    constructor
    · rintro ⟨pos, k, used, ground⟩
      have := earn k used
      simp [localBits, ground, pos] at this
    · rintro v ⟨k, used, bad⟩
      have ok := earn k used
      rw [localBits, bad] at ok
      exact (sign _ _ _).mp ok rfl
  · rintro ⟨live, paid⟩ k used
    cases h : A k with
    | none =>
      have : Cubic.goal j ≠ true := fun yes ↦ live ⟨yes, k, used, h⟩
      simp [localBits, h, this]
    | some a =>
      obtain ⟨v, s⟩ := a
      rw [localBits, h]
      apply (sign s (b v) _).mpr
      exact fun eq ↦ paid v ⟨k, used, by simpa [eq] using h⟩

private theorem scheme_score (A : Fin s → Placement n) (w : Fin s → Fin Cubic.h → ℤ)
    (b : Fin n → Bool) : Bonus.score (layerScheme A w) b =
      ∑ i, ∑ j, if Cubic.earns (localBits (A i) b) j then w i j else 0 := by
  unfold Bonus.score
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  refine sum_congr rfl (fun i _ ↦ sum_congr rfl (fun j _ ↦ ?_))
  simp only [Bonus.paid, layerScheme, Equiv.symm_apply_apply, earned]
  split_ifs <;> tauto

private theorem opposite (v : Fin n) (a : Bool) : -unit (v,a) = unit (v,!a) := by
  funext i
  cases a <;> by_cases h : i = v <;> simp [unit, Box.act, h]

/-- Distinct literal positions in a placed triple have a physical row
for their signed difference. The physical ban uses the opposite sign
at its second endpoint. -/
private theorem local_color {M : Matrix (Fin (s * 3)) (Fin n) ℤ}
    {A : Placement n} {i : Fin s} (placed : Terminals.Placed (Terminals.rows M i) A)
    {S : Finset (Fin n)} {c : Fin n → Bool}
    (bal : ∀ x y : Clause.Literal (Fin n), x.1 ∈ S → y.1 ∈ S →
      (physical M).ban x y → (c x.1 == x.2) ≠ (c y.1 == y.2))
    {x y : Clause.Literal (Fin n)} (hx : x.1 ∈ S) (hy : y.1 ∈ S)
    {j : Fin Cubic.h} (p : conflict A j x) (q : conflict A j y) :
    (c x.1 == x.2) = (c y.1 == y.2) := by
  obtain ⟨k, _, left⟩ := p
  obtain ⟨l, _, right⟩ := q
  by_cases same : x.1 = y.1
  · rw [same] at left ⊢
    have eq := placed.same left right
    cases h : Cubic.goal j <;> simp [h] at eq <;> rw [eq]
  let a := if Cubic.goal j then !x.2 else x.2
  let b := if Cubic.goal j then !y.2 else y.2
  obtain ⟨u, row⟩ := placed.physical left right same
  have ban : (physical M).ban (x.1,a) (y.1,!b) := by
    refine ⟨same, ?_⟩
    rw [← opposite, ← sub_eq_add_neg]
    let r := (Shore.ports s).symm (.inl (i,u))
    rcases row with h | h
    · exact ⟨(r,true), h.symm⟩
    · exact ⟨(r,false), h.symm⟩
  have test : ∀ d e v w g : Bool,
      (d == (if g then !v else v)) ≠ (e == !(if g then !w else w)) →
        (d == v) = (e == w) := by decide
  exact test _ _ _ _ (Cubic.goal j) (bal (x.1,a) (y.1,!b) hx hy ban)

theorem layerBonus :
    open GroupSFM GroupSFM.Machine in
    ∀ {n s r : ℕ} (A : Fin s → Placement n) (w : Fin s → Fin Cubic.h → ℤ),
      (∃ M : Matrix (Fin (s * 3)) (Fin n) ℤ,
        Clause.Packing (Gain.Reading.physical M) r ∧
        ∀ i, Terminals.Placed (Terminals.rows M i) (A i)) →
      (∀ i j, 0 ≤ w i j) →
      (∀ u, 0 ≤ (layerScheme A w).reward u) ∧ Bonus.Packable (layerScheme A w) r ∧
      ∀ b, Bonus.score (layerScheme A w) b =
        ∑ i, ∑ j, if Cubic.earns (localBits (A i) b) j then w i j else 0 := by
  rintro n s r A w ⟨M, pack, placed⟩ nn
  refine ⟨?_, ?_, scheme_score A w⟩
  · intro u
    simp only [layerScheme]
    split
    · exact le_rfl
    exact nn _ _
  intro k B apart bad
  apply pack B apart
  intro i balanced
  obtain ⟨c, bal⟩ := balanced
  apply bad i
  refine ⟨c, ?_⟩
  intro u x y hx hy p q
  obtain ⟨⟨v, j⟩, rfl⟩ := finProdFinEquiv.surjective u
  simp only [layerScheme, Equiv.symm_apply_apply] at p q
  exact local_color (placed v) bal hx hy p q

end GroupOptimization.DeltaModularIP.Shared.Terrain.Sorted

/-! # Reading optimum prices and private words on a rounding cube -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Terrain.Sorted.Cube

open Finset
open scoped Classical

open Stable Stable.Clause GroupOptimization.DeltaModularIP.Shared.Terrain.Sorted.Cubic Matrix GroupSFM GroupSFM.Machine

variable {n s p q k : ℕ} {F : Farm n s} {select : Site.Selector}
  {y : Fin n → ℤ} {H : Type} [AddCommGroup H] {γ : ∀ i, Fin (F.N i) → H} {a : H}

variable {i : Fin s} {t : Bits} {b : Fin n → Bool}

theorem live_iff (ok : F.Valid) (sel : SelGood select) :
    live F select y i t ↔ (F.site i).feasible (choice (F.path i) y t) := by
  unfold live entry
  rw [(sel _ _ (ok i)).iff_exists]
  simp [Site.feasible]

theorem raw_score (ok : F.Valid) (sel : SelGood select) (ht : live F select y i t) :
    raw F select y i t = (F.site i).score (choice (F.path i) y t) := by
  have o := sel (F.site i) (choice (F.path i) y t) (ok i)
  refine (o.accepts ht).le_score.antisymm ?_
  obtain ⟨x,hx,e⟩ := Site.attained ((live_iff ok sel).mp ht)
  exact e.ge.trans (o.best x hx trivial)

theorem raw_bound (ok : F.Valid) (sel : SelGood select) (ht : live F select y i t) :
    |raw F select y i t| ≤ budget (F.site i).w := by
  have hx := ((sel _ _ (ok i)).accepts ht).1
  unfold raw dotProduct budget
  refine (abs_sum_le_sum_abs _ _).trans ?_
  apply sum_le_sum
  intro j _
  rcases hx.binary j with x | x <;>
    simp [entry, x]

theorem word_eq (F : Farm n s) (select : Site.Selector) (y : Fin n → ℤ)
    (b : Fin n → Bool) (i : Fin s) :
    word F select y b i = (entry F select y i (localBits (F.path i) b)).x := by
  simp [word, Farm.baseline, place_roundAt, entry]

theorem ready_iff (ok : F.Valid) (sel : SelGood select) :
    ready F select y b ↔ F.accepts (roundAt y b) (word F select y b) := by
  constructor
  · intro h i
    rw [place_roundAt, word_eq]
    exact (sel _ _ (ok i)).accepts (h i)
  intro h i
  rw [live_iff ok sel, ← place_roundAt]
  exact ⟨_,h i⟩

theorem live_zero (ok : F.Valid) (sel : SelGood select) (legal : F.Legal y)
    (i : Fin s) : live F select y i (fun _ ↦ false) := by
  rw [live_iff ok sel]
  suffices choice (F.path i) y (fun _ ↦ false) = layer 2 (place (F.path i) y) 0 from
    this.symm ▸ (legal i).1
  funext j
  simp [choice,layer]

theorem meet_join (A : Placement n) (y : Fin n → ℤ) (u v : Bits) :
    choice A y (u ⊓ v) = choice A y u ⊓ choice A y v ∧
    choice A y (u ⊔ v) = choice A y u ⊔ choice A y v := by
  constructor <;> funext j <;> cases hu : u j <;> cases hv : v j <;>
    simp [choice,hu,hv] <;> omega

theorem live_order (ok : F.Valid) (sel : SelGood select) (u v : Bits)
    (hu : live F select y i u) (hv : live F select y i v) :
    live F select y i (u ⊓ v) ∧ live F select y i (u ⊔ v) ∧
      raw F select y i u + raw F select y i v ≤
        raw F select y i (u ⊓ v) + raw F select y i (u ⊔ v) := by
  obtain ⟨ha,hb,hc⟩ := Site.supermodular (ok i) ((live_iff ok sel).mp hu)
    ((live_iff ok sel).mp hv)
  obtain ⟨ea,eb⟩ := meet_join (F.path i) y u v
  rw [← ea] at ha hc
  rw [← eb] at hb hc
  have a := (live_iff ok sel).mpr ha
  have d := (live_iff ok sel).mpr hb
  refine ⟨a,d,?_⟩
  rw [raw_score ok sel hu, raw_score ok sel hv, raw_score ok sel a, raw_score ok sel d]
  exact hc

end GroupOptimization.DeltaModularIP.Shared.Terrain.Sorted.Cube

end

/-! # Computing rounded global and signed terminal heights -/

namespace GroupOptimization.DeltaModularIP.Shared.Terrain.Sorted.Cube

open Matrix GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates
open TrimodularIP.Program TrimodularIP.Margin Stable
open scoped Classical

variable {Ω : Type} {src : Ω → Value} {n s : Ω → ℕ}
  {y : ∀ i, Fin (n i) → ℤ} {b : ∀ i, Fin (n i) → Bool}
  {A : ∀ i, Placement (n i)} {F : ∀ i, Farm (n i) (s i)} {j : ∀ i, Fin (s i)}

theorem roundCode (seed : Binary src (fun _ ↦ Seed.seed true))
    (v : Binary src (fun i ↦ .integerVector (y i)))
    (mask : Binary src (fun i ↦ .mask (Clause.Tested.bits (b i)))) :
    Binary src (fun i ↦ .integerVector (roundAt (y i) (b i))) := by
  refine Binary.integer seed (v.pair mask) fun E hs h ↦ ?_
  have num : SP E (fun i ↦ .heights fun j ↦ y i j + if b i j then 1 else 0) := by
    refine h.fst.len.vector fun D l j ↦ ?_
    have bit := (h.snd.pull l).mem j
    have add : SP D (fun u ↦ .rat (if b u.1 u.2 then 1 else 0)) :=
      (bit.ite (Run.oneQ D) (Run.zeroQ D)).congr fun _ ↦ by simp [Clause.Tested.bits,apply_ite]
    exact (((h.fst.pull l).entry j).addQ add).congr fun _ ↦ by simp [apply_ite]
  have den : SP E (fun i ↦ .heights fun _ : Fin (n i) ↦ (2:ℤ)) := by
    exact h.fst.len.vector fun D _ _ ↦ (Run.const D 2).castQ.congr fun _ ↦ by simp
  have both := num.divArrayPass den hs fun _ _ ↦ by decide
  exact both.share hs fun _ l q ↦ q.fst.integer (l.silent hs)

private theorem mulVec_path {n : ℕ} (A : Placement n) (y : Fin n → ℤ) :
    Terminals.pathMatrix A *ᵥ y = place A y := by
  funext j
  rcases e : A j with _ | ⟨k,s⟩
  · simp [place,Terminals.pathMatrix,e,Terminals.pin,mulVec,dotProduct]
  cases s <;> simp [place,Terminals.pathMatrix,e,Terminals.pin,mulVec,dotProduct,
    Gain.Reading.unit,Box.act]

theorem placeCode (seed : Binary src (fun _ ↦ Seed.seed true))
    (path : Binary src (fun i ↦ .integerMatrix (Terminals.pathMatrix (A i))))
    (v : Binary src (fun i ↦ .integerVector (y i))) :
    Binary src (fun i ↦ .integerVector (place (A i) (y i))) :=
  Binary.map seed (path.pair v) fun _ h ↦ (h.fst.matrixVecZ h.snd).congr fun _ ↦ by
    rw [mulVec_path]
    rfl

theorem fetch (seed : Binary src (fun _ ↦ Seed.seed true))
    (a : Binary src (fun i ↦ (F i).input))
    (key : Binary src (fun i ↦ .idx (j i).val)) :
    Binary src (fun i ↦ ((F i).site (j i)).input) ∧
    Binary src (fun i ↦ .integerMatrix (Terminals.pathMatrix ((F i).path (j i)))) :=
  ⟨Binary.map seed (a.snd.fst.pair key) fun _ h ↦ h.fst.get (i := j) h.snd,
    Binary.map seed (a.snd.snd.pair key) fun _ h ↦ h.fst.get (i := j) h.snd⟩

end GroupOptimization.DeltaModularIP.Shared.Terrain.Sorted.Cube

/-! # Reading the selected words and their joint acceptance bit -/

namespace GroupOptimization.DeltaModularIP.Shared.Terrain.Sorted.Cube

open GroupSFM GroupSFM.Machine TrimodularIP.Margin Stable
open scoped Classical

variable {select : Site.Selector} {Ω : Type} {src : Ω → Value} {n s : Ω → ℕ}
  {F : ∀ i, Farm (n i) (s i)} {y : ∀ i, Fin (n i) → ℤ}

private theorem replies (sel : SelCode select)
    (seed : Binary src (fun _ ↦ Seed.seed true))
    (data : Binary src (fun i ↦ (F i).input))
    (ok : ∀ i, (F i).Valid) (v : Binary src (fun i ↦ .integerVector (y i))) :
    Binary src (fun i ↦ .vec (s i) fun j ↦
      (select ((F i).site j) (place ((F i).path j) (y i))).input) := by
  have count : Binary src (fun i ↦ .idx (s i)) := Binary.map seed data.snd.fst fun _ h ↦ h.len
  let key := Binary.arg (fun i : Steps s ↦ src i.1) (fun i ↦ .idx i.2.val)
  have start := key.fst.seq (seed.pull Sigma.fst)
  have arg := key.fst.seq (data.pull Sigma.fst)
  obtain ⟨site,path⟩ := fetch (F := fun i : Steps s ↦ F i.1) (j := fun i ↦ i.2) start arg key.snd
  have placed := placeCode (A := fun i : Steps s ↦ (F i.1).path i.2)
    start path (key.fst.seq (v.pull Sigma.fst))
  refine Binary.tab count (bitData_iff.mp ?_)
  exact sel (D := fun i : Steps s ↦ (F i.1).site i.2)
    (h := fun i ↦ place ((F i.1).path i.2) (y i.1))
    (bitData_iff.mpr start) (bitData_iff.mpr site) (bitData_iff.mpr placed) (fun i ↦ ok i.1 i.2)

theorem wordCode (sel : SelCode select)
    (seed : BitData src (fun _ ↦ .pair (.idx 1) (.rat 1)))
    (data : BitData src (fun i ↦ (F i).input))
    (ok : ∀ i, (F i).Valid) (v : BitData src (fun i ↦ .integerVector (y i)))
    {b : ∀ i, Fin (n i) → Bool}
    (mask : BitData src (fun i ↦ .mask (Clause.Tested.bits (b i)))) :
    BitData src (fun i ↦ (F i).encode (word (F i) select (y i) (b i))) ∧
    BitData src (fun i ↦ .bit (decide (ready (F i) select (y i) (b i)))) := by
  rw [bitData_iff] at seed data v mask
  have r := replies (F := F) sel seed data ok (roundCode (b := b) seed v mask)
  constructor
  · exact bitData_iff.mpr (Binary.map seed r fun _ h ↦
      h.len.vec fun _ l j ↦ ((h.pull l).get (i := fun i ↦ i.2) j).snd)
  refine bitData_iff.mpr (Binary.map seed r fun _ h ↦ ?_)
  refine (h.len.all (R := fun i j ↦ live (F i) select (y i) j
    (localBits ((F i).path j) (b i))) ?_).iff fun _ ↦ Iff.rfl
  intro _ l j
  exact ((h.pull l).get (i := fun i ↦ i.2) j).fst.holds.iff fun _ ↦ by
    simp [place_roundAt,live,entry]

end GroupOptimization.DeltaModularIP.Shared.Terrain.Sorted.Cube

/-! # Computing the extension and the eleven coefficients on the arithmetic machine -/

namespace GroupOptimization.DeltaModularIP.Shared.Terrain.Sorted.Cubic

open Finset GroupSFM.Machine
open scoped Classical

variable {Ω : Type} {E : Env Ω} {D : Ω → Bits → Prop} {w : Ω → Bits → ℤ} {H : Ω → ℤ}

private theorem domain_code (bits : ∀ b, SP E (fun i ↦ .bit (decide (D i b))))
    (U : Finset Bits) : SP E (fun i ↦ .bit (decide (univ.filter (D i) = U))) := by
  have tests (S : Finset Bits) : SP E (fun i ↦ .bit (decide (∀ b ∈ S, D i b ↔ b ∈ U))) := by
    induction S using Finset.induction_on with
    | empty => exact ((Run.zeroQ E).eqQ (Run.zeroQ E)).iff fun _ ↦ by simp
    | @insert b S _ ih =>
      have single : SP E (fun i ↦ .bit (decide (D i b ↔ b ∈ U))) := by
        by_cases h : b ∈ U
        · exact (bits b).iff fun _ ↦ by simp [h]
        exact (bits b).neg.iff fun _ ↦ by simp [h]
      exact (single.conj ih).iff fun _ ↦ by simp
  exact (tests univ).iff fun i ↦ by simp [Finset.ext_iff]

private theorem max_code {g : Ω → Bits → ℤ} (entry : ∀ b, SP E (fun i ↦ .rat (g i b)))
    (S : Finset Bits) (ne : S.Nonempty) : SP E (fun i ↦ .rat (S.sup' ne (g i) : ℤ)) := by
  induction S using Finset.induction_on with
  | empty => simp at ne
  | @insert b S _ ih =>
    rcases S.eq_empty_or_nonempty with rfl | hs
    · exact (entry b).congr fun _ ↦ by simp
    exact ((entry b).maxQ (ih hs)).congr fun _ ↦ by simp [sup'_insert hs]

theorem extend_code (bits : ∀ b, SP E (fun i ↦ .bit (decide (D i b))))
    (data : ∀ b, SP E (fun i ↦ .rat (w i b))) (penalty : SP E (fun i ↦ .rat (H i)))
    (t : Bits) : SP E (fun i ↦ .rat (extend (D i) (w i) (H i) t)) := by
  let g := fun i b ↦ w i b - H i * hamming t b
  have entry (b) : SP E (fun i ↦ .rat (g i b)) :=
    ((data b).subQ (penalty.mulQ (OddPivot.constant E (hamming t b)))).congr
      fun _ ↦ by simp [g]
  let body := fun (S : Finset Bits) i ↦ Value.rat
    ((if h : S.Nonempty then S.sup' h (g i) else 0) : ℤ)
  refine Run.finiteBranch (key := fun i ↦ univ.filter (D i)) (body := body)
    (domain_code bits) ?_
  intro S
  by_cases h : S.Nonempty
  · exact (max_code entry S h).congr fun _ ↦ by simp [body, h]
  exact (Run.zeroQ E).congr fun _ ↦ by simp [body, h]

private def Known (E : Env Ω) (a : Ω → ℤ) := SP E (fun i ↦ .rat (a i))

variable {a b : Ω → ℤ}

private theorem Known.plus (ha : Known E a) (hb : Known E b) : Known E (fun i ↦ a i + b i) :=
  (Run.addQ ha hb).congr fun _ ↦ by simp

private theorem Known.minus (ha : Known E a) (hb : Known E b) : Known E (fun i ↦ a i - b i) :=
  (Run.subQ ha hb).congr fun _ ↦ by simp

private theorem Known.pos (ha : Known E a) : Known E (fun i ↦ max (a i) 0) :=
  (Run.maxQ ha (Run.zeroQ E)).congr fun _ ↦ by simp

private theorem Known.neg (ha : Known E a) : Known E (fun i ↦ max (-a i) 0) :=
  ((Run.negQ ha).maxQ (Run.zeroQ E)).congr fun _ ↦ by simp

theorem coeff_code {q : Ω → Bits → ℤ} (data : ∀ b, SP E (fun i ↦ .rat (q i b))) :
    SP E (fun i ↦ .rat (offset (q i))) ∧ ∀ j, SP E (fun i ↦ .rat (weights (q i) j)) := by
  have k (b) : Known E (fun i ↦ q i b) := data b
  have top : Known E (fun i ↦ triple (q i)) := by
    unfold triple
    repeat' first | apply Known.minus | apply Known.plus | apply k
  have low : Known E (fun i ↦ down (q i)) := top.neg
  have one (j : Fin 3) : Known E (fun i ↦ linear (q i) j) :=
    ((k _).minus (k _)).plus low
  have two (j l : Fin 3) : Known E (fun i ↦ pair (q i) j l) :=
    ((((k _).plus (k _)).minus (k _)).minus (k _)).minus low
  constructor
  · exact ((((k _).minus low).minus (one 0).neg).minus (one 1).neg).minus (one 2).neg
  intro j
  fin_cases j
  · exact (one 0).pos
  · exact (one 0).neg
  · exact (one 1).pos
  · exact (one 1).neg
  · exact (one 2).pos
  · exact (one 2).neg
  · exact two 0 1
  · exact two 0 2
  · exact two 1 2
  · exact top.pos
  · exact low

end GroupOptimization.DeltaModularIP.Shared.Terrain.Sorted.Cubic

/-! # Bonus representation of the penalized three-bit score -/

namespace GroupOptimization.DeltaModularIP.Shared.Terrain.Sorted

theorem cubicBonus :
    open Finset GroupSFM.Machine in
    open scoped Classical in
    open GroupOptimization.DeltaModularIP.Shared.Terrain.Sorted.Cubic in
    ∀ (D : Bits → Prop) (w : Bits → ℤ) (H : ℤ), (∃ t, D t) → 0 ≤ H →
      (∀ a b, D a → D b → D (a ⊓ b) ∧ D (a ⊔ b) ∧ w a + w b ≤ w (a ⊓ b) + w (a ⊔ b)) →
      let q := extend D w H
      (∀ a b, q a + q b ≤ q (a ⊓ b) + q (a ⊔ b)) ∧
      (∀ B : ℤ, (∀ t, D t → |w t| ≤ B) →
        (2 * B ≤ H → ∀ t, D t → q t = w t) ∧ (∀ t, ¬ D t → q t ≤ B - H)) ∧
      (∀ j, 0 ≤ weights q j) ∧ (∀ t, q t = table (offset q) (weights q) t) := by
  intro D w H ne nn sm
  have total := Cubic.extend_super ne nn sm
  exact ⟨total, Cubic.extend_bound ne nn, Cubic.nonneg _ total, Cubic.formula _⟩

theorem cubicBonusCode :
    open Finset GroupSFM.Machine in
    open scoped Classical in
    open GroupOptimization.DeltaModularIP.Shared.Terrain.Sorted.Cubic in
    ∀ {Ω : Type} {E : Env Ω} {D : Ω → Bits → Prop} {w : Ω → Bits → ℤ} {H : Ω → ℤ},
      (∀ b, SP E (fun i ↦ .bit (decide (D i b)))) →
      (∀ b, SP E (fun i ↦ .rat (w i b))) → SP E (fun i ↦ .rat (H i)) →
      let q := fun i ↦ extend (D i) (w i) (H i)
      SP E (fun i ↦ .rat (offset (q i))) ∧ ∀ j, SP E (fun i ↦ .rat (weights (q i) j)) := by
  intro Ω E D w H bits data penalty
  exact Cubic.coeff_code (Cubic.extend_code bits data penalty)

end GroupOptimization.DeltaModularIP.Shared.Terrain.Sorted

/-! # A single violated template outweighs every attainable price difference -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Terrain.Sorted.Cube

open Finset
open scoped Classical

open Stable Stable.Clause GroupOptimization.DeltaModularIP.Shared.Terrain.Sorted.Cubic Matrix GroupSFM GroupSFM.Machine

variable {n s p q k : ℕ} {F : Farm n s} {select : Site.Selector}
  {y : Fin n → ℤ} {H : Type} [AddCommGroup H] {γ : ∀ i, Fin (F.N i) → H} {a : H}

variable {i : Fin s} {t : Bits} {b : Fin n → Bool}

theorem fee_pos (F : Farm n s) : 0 ≤ fee F := by
  unfold fee budget
  positivity

theorem budget_le (F : Farm n s) (i : Fin s) :
    2 * budget (F.site i).w ≤ fee F := by
  have low := single_le_sum (f := fun i ↦ budget (F.site i).w)
    (fun j _ ↦ by unfold budget; positivity) (mem_univ i)
  unfold fee
  omega

theorem weights_nonneg (ok : F.Valid) (sel : SelGood select) (y : Fin n → ℤ)
    (i : Fin s) (j : Fin Cubic.h) : 0 ≤ weights (curve F select y i) j := by
  by_cases ex : ∃ t, live F select y i t
  · exact (cubicBonus _ _ _ ex (fee_pos F) (live_order ok sel)).2.2.1 j
  have empty : ¬ (univ.filter (live F select y i)).Nonempty :=
    fun ⟨t, ht⟩ ↦ ex ⟨t, (mem_filter.mp ht).2⟩
  have zero : curve F select y i = fun _ ↦ 0 := by
    funext t
    simp only [curve,Cubic.extend,dite_eq_right (fun h ↦ (empty h).elim)]
  rw [zero]
  unfold Cubic.h at j
  fin_cases j <;> simp [weights, linear, pair, down, triple]

theorem curve_bounds (ok : F.Valid) (sel : SelGood select) (legal : F.Legal y)
    (i : Fin s) :
    (∀ t, live F select y i t → curve F select y i t = raw F select y i t) ∧
    (∀ t, ¬ live F select y i t → curve F select y i t ≤ budget (F.site i).w - fee F) := by
  have ex := live_zero ok sel legal i
  have h := (cubicBonus _ _ _ ⟨_,ex⟩ (fee_pos F) (live_order ok sel)).2.1
    (budget (F.site i).w) (fun _ h ↦ raw_bound ok sel h)
  exact ⟨h.1 (budget_le F i), h.2⟩

theorem curve_le (ok : F.Valid) (sel : SelGood select) (legal : F.Legal y)
    (i : Fin s) (t : Bits) : curve F select y i t ≤ budget (F.site i).w := by
  obtain ⟨a,d⟩ := curve_bounds ok sel legal i
  by_cases ht : live F select y i t
  · rw [a t ht]
    exact (abs_le.mp (raw_bound ok sel ht)).2
  exact (d t ht).trans (sub_le_self _ (fee_pos F))

theorem price_eq (ok : F.Valid) (sel : SelGood select) (legal : F.Legal y)
    (hb : ready F select y b) : F.price (word F select y b) = total F select y b := by
  refine sum_congr rfl fun j _ ↦ ?_
  rw [word_eq, (curve_bounds ok sel legal j).1 _ (hb j)]
  rfl

theorem strict (ok : F.Valid) (sel : SelGood select) (legal : F.Legal y)
    {d : Fin n → Bool} (hb : ready F select y b) (hd : ¬ ready F select y d) :
    total F select y d < total F select y b := by
  obtain ⟨i, hi⟩ := not_forall.mp hd
  have lo : -(∑ j, budget (F.site j).w) ≤ total F select y b := by
    rw [← sum_neg_distrib]
    refine sum_le_sum fun j _ ↦ ?_
    rw [(curve_bounds ok sel legal j).1 _ (hb j)]
    exact (abs_le.mp (raw_bound ok sel (hb j))).1
  have bound : total F select y d ≤
      ∑ j, (budget (F.site j).w - if j = i then fee F else 0) := by
    refine sum_le_sum fun j _ ↦ ?_
    by_cases e : j = i
    · subst j
      rw [ite_eq_left (by simp)]
      exact (curve_bounds ok sel legal i).2 _ hi
    rw [ite_eq_right (by simp [e]), sub_zero]
    exact curve_le ok sel legal _ _
  rw [sum_sub_distrib, sum_ite_eq' _ i, ite_eq_left (by simp)] at bound
  unfold fee at bound
  omega

theorem total_eq (ok : F.Valid) (sel : SelGood select) (legal : F.Legal y)
    (pack : F.Packed q) (b : Fin n → Bool) :
    total F select y b = (∑ i, offset (curve F select y i)) + Bonus.score (scheme F select y) b := by
  unfold scheme
  rw [(layerBonus _ _ pack (weights_nonneg ok sel y)).2.2 b, ← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  have h := live_zero ok sel legal j
  exact (cubicBonus _ _ _ ⟨_,h⟩ (fee_pos F) (live_order ok sel)).2.2.2 _

end GroupOptimization.DeltaModularIP.Shared.Terrain.Sorted.Cube

end

/-! # Testing a selected label on sets of rounding coordinates -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Terrain.Sorted.Cube

open Finset
open scoped Classical

open Stable Stable.Clause GroupOptimization.DeltaModularIP.Shared.Terrain.Sorted.Cubic Matrix GroupSFM GroupSFM.Machine

variable {n s p q k : ℕ} {F : Farm n s} {select : Site.Selector}
  {y : Fin n → ℤ} {H : Type} [AddCommGroup H] {γ : ∀ i, Fin (F.N i) → H} {a : H}

variable {i : Fin s} {t : Bits} {b : Fin n → Bool}

def ones {m : ℕ} (x : Fin m → ℤ) : Finset (Fin m) := univ.filter (fun j ↦ x j = 1)

def readGain (F : Farm n s) (γ : ∀ i, Fin (F.N i) → H) (x : F.Word) : H :=
  ∑ j, ∑ u ∈ ones (x j), γ j u

def decideSet (S : Finset (Fin n)) : Fin n → Bool := fun j ↦ decide (j ∈ S)

theorem bits_decide (S : Finset (Fin n)) : Tested.bits (decideSet S) = S := by
  ext v
  simp [Tested.bits,decideSet]

theorem decide_bits (b : Fin n → Bool) : decideSet (Tested.bits b) = b := by
  funext v
  simp [Tested.bits,decideSet]

def passes (F : Farm n s) (select : Site.Selector) (y : Fin n → ℤ)
    (γ : ∀ i, Fin (F.N i) → H) (a : H) (S : Finset (Fin n)) :=
  readGain F γ (word F select y (decideSet S)) = a

theorem readGain_eq {z : Fin n → ℤ} {x : F.Word} (hx : F.accepts z x)
    (γ : ∀ i, Fin (F.N i) → H) : readGain F γ x = F.gain γ x := by
  refine sum_congr rfl fun j _ ↦ ?_
  unfold ones Gain.label
  rw [sum_filter]
  refine sum_congr rfl fun u _ ↦ ?_
  rcases (hx j).1.binary u with h | h <;> simp [h]

theorem checkable [Fintype H] (size : Fintype.card H ≤ k) :
    Stable.Polynomial.Checkable k 3 (passes F select y γ a) := by
  refine .test (fun S ↦ readGain F γ (word F select y (decideSet S))) a size ?_ (fun _ ↦ Iff.rfl)
  apply PolyHit.Degree.sum (s := univ)
    (f := fun j S ↦ ∑ u ∈ ones (word F select y (decideSet S) j), γ j u)
  intro j _
  let U := fun k ↦ match F.path j k with
    | none => (∅ : Finset (Fin n))
    | some (i, _) => {i}
  apply PolyHit.localDegree (univ.biUnion U)
  · have small (k) : (U k).card ≤ 1 := by unfold U; split <;> simp
    exact card_biUnion_le.trans ((sum_le_sum fun k _ ↦ small k).trans (by simp))
  intro P Q same
  simp only [word_eq]
  suffices localBits (F.path j) (decideSet P) = localBits (F.path j) (decideSet Q)
    by rw [this]
  funext k
  cases h : F.path j k with
  | none => simp [localBits, h]
  | some a =>
    obtain ⟨i, b⟩ := a
    have mem : i ∈ univ.biUnion U := mem_biUnion.mpr ⟨k, mem_univ _, by simp [U, h]⟩
    simp [localBits, decideSet, h, same i mem]

def decode (F : Farm n s) (select : Site.Selector) (y : Fin n → ℤ)
    (r : Reply (Fin n)) : F.Bid :=
  ⟨r.ok ∧ ready F select y (decideSet r.chosen), word F select y (decideSet r.chosen)⟩

theorem decode_answer (ok : F.Valid) (sel : SelGood select) (pack : F.Packed q)
    {r : Reply (Fin n)}
    (ans : Bonus.answer (scheme F select y) (passes F select y γ a) r) :
    F.RoundAnswer select y γ a (decode F select y r) := by
  constructor
  · rintro ⟨h,good⟩
    have acc := (ready_iff ok sel).mp good
    exact ⟨⟨_,acc⟩,(readGain_eq acc γ).symm.trans (ans.1 h)⟩
  intro leg d hd
  have acc : F.accepts (roundAt y d) (word F select y d) := hd.1
  have h := (ready_iff ok sel).mpr acc
  have pass : passes F select y γ a (Tested.bits d) := by
    unfold passes
    rw [decide_bits,readGain_eq acc]
    exact hd.2
  obtain ⟨yes,hi⟩ := ans.2 _ pass
  have ge : total F select y d ≤ total F select y (decideSet r.chosen) := by
    rw [total_eq ok sel leg pack, total_eq ok sel leg pack]
    exact add_le_add_right hi _
  have good : ready F select y (decideSet r.chosen) := by
    by_contra bad
    exact (strict ok sel leg h bad).not_ge ge
  refine ⟨⟨yes,good⟩,?_⟩
  exact (price_eq ok sel leg h).le.trans (ge.trans (price_eq ok sel leg good).ge)

end GroupOptimization.DeltaModularIP.Shared.Terrain.Sorted.Cube

end

/-! # Building the eight selection results for a site and pricing its cubic table -/

namespace GroupOptimization.DeltaModularIP.Shared.Terrain.Sorted.Cube

open Matrix GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates
open TrimodularIP.Program TrimodularIP.Margin Stable
open scoped Classical

variable {select : Site.Selector} {Ω : Type} {src : Ω → Value} {n s : Ω → ℕ}
  {F : ∀ i, Farm (n i) (s i)} {y : ∀ i, Fin (n i) → ℤ} {j : ∀ i, Fin (s i)}

private theorem bundle {α : Type} (S : Finset α) {v : α → Ω → Value}
    (seed : Binary src (fun _ ↦ Seed.seed true)) (all : ∀ b, Binary src (v b)) :
    ∃ z : Ω → Value, Binary src z ∧ ∀ {E : Env Ω}, SP E z → ∀ b ∈ S, SP E (v b) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨_,seed,fun _ b h ↦ False.elim (Finset.notMem_empty b h)⟩
  | @insert a S _ ih =>
    obtain ⟨z,code,read⟩ := ih
    refine ⟨_,(all a).pair code,?_⟩
    intro E h b hb
    rcases Finset.mem_insert.mp hb with rfl | mem
    · exact h.fst
    exact read h.snd _ mem

theorem feeCode {E : Env Ω} (data : SP E (fun i ↦ (F i).input)) :
    SP E (fun i ↦ .rat (fee (F i))) := by
  have w : SP E (fun i ↦ .rats fun j ↦ (budget ((F i).site j).w : ℚ)) := by
    refine data.snd.fst.len.vector fun _ l j ↦ ?_
    have site := (data.snd.fst.pull l).get (i := fun i ↦ i.2) j
    exact Bid.budgetCode (w := fun i : Steps s ↦ ((F i.1).site i.2).w)
      site.snd.snd.snd.snd.snd
  have sum := w.sumQArray
  exact ((sum.addQ sum).addQ (Run.oneQ E)).congr fun _ ↦ by simp [fee,two_mul]

private theorem entryCode (sel : SelCode select)
    (seed : Binary src (fun _ ↦ Seed.seed true))
    (data : Binary src (fun i ↦ (F i).input))
    (ok : ∀ i, (F i).Valid) (v : Binary src (fun i ↦ .integerVector (y i)))
    (key : Binary src (fun i ↦ .idx (j i).val)) (b : Cubic.Bits) :
    Binary src (fun i ↦ (entry (F i) select (y i) (j i) b).input) := by
  obtain ⟨site,path⟩ := fetch (F := F) seed data key
  have placed := placeCode (A := fun i ↦ (F i).path (j i)) seed path v
  have bits : Binary src (fun _ ↦ .mask (Clause.Tested.bits b)) := by
    refine Binary.map seed seed fun E _ ↦ Run.fixedVector fun i ↦ ?_
    by_cases h : i ∈ Clause.Tested.bits b
    · exact (Run.yes E).congr fun _ ↦ by simp [h]
    exact (Run.no E).congr fun _ ↦ by simp [h]
  have h := roundCode (b := fun _ ↦ b) seed placed bits
  exact bitData_iff.mp (sel (D := fun i ↦ (F i).site (j i))
    (h := fun i ↦ choice ((F i).path (j i)) (y i) b)
    (bitData_iff.mpr seed) (bitData_iff.mpr site) (bitData_iff.mpr h) (fun i ↦ ok i (j i)))

theorem weightsCode (sel : SelCode select)
    (seed : Binary src (fun _ ↦ Seed.seed true))
    (data : Binary src (fun i ↦ (F i).input))
    (ok : ∀ i, (F i).Valid) (v : Binary src (fun i ↦ .integerVector (y i)))
    (key : Binary src (fun i ↦ .idx (j i).val)) :
    Binary src (fun i ↦ .integerVector (Cubic.weights (curve (F i) select (y i) (j i)))) := by
  obtain ⟨z,code,read⟩ := bundle Finset.univ seed (entryCode (F := F) sel seed data ok v key)
  refine Binary.map seed (data.pair (key.pair code)) fun E h ↦ ?_
  have site := h.fst.snd.fst.get (i := j) h.snd.fst
  have w := site.snd.snd.snd.snd.snd
  have results (b) := read h.snd.snd b (Finset.mem_univ _)
  have scores : ∀ b, SP E (fun i ↦ .rat (raw (F i) select (y i) (j i) b)) :=
    fun b ↦ (w.dot (results b).snd).congr fun _ ↦ by simp [raw,dotProduct]
  have bonus := cubicBonusCode (D := fun i ↦ live (F i) select (y i) (j i))
    (fun b ↦ (results b).fst.holds.iff fun _ ↦ Iff.rfl) scores (feeCode (F := F) h.fst)
  exact Run.fixedVector bonus.2

end GroupOptimization.DeltaModularIP.Shared.Terrain.Sorted.Cube

/-! # Compiling the joint rounding scheme from site data and doubled heights -/

namespace GroupOptimization.DeltaModularIP.Shared.Terrain.Sorted.Cube

open GroupSFM GroupSFM.Machine TrimodularIP.Margin

theorem schemeCode {select : Site.Selector} {Ω : Type} {src : Ω → Value} {n s : Ω → ℕ}
    {F : ∀ i, Farm (n i) (s i)} {y : ∀ i, Fin (n i) → ℤ} (sel : SelCode select)
    (seed : BitData src (fun _ ↦ .pair (.idx 1) (.rat 1)))
    (data : BitData src (fun i ↦ (F i).input))
    (ok : ∀ i, (F i).Valid) (v : BitData src (fun i ↦ .integerVector (y i))) :
    BitData src (fun i ↦ (scheme (F i) select (y i)).input) := by
  rw [bitData_iff] at seed data v ⊢
  have count : Binary src (fun i ↦ .idx (s i)) := Binary.map seed data.snd.fst fun _ h ↦ h.len
  let key := Binary.arg (fun i : Steps s ↦ src i.1) (fun i ↦ .idx i.2.val)
  have price := weightsCode (F := fun i : Steps s ↦ F i.1) (j := fun i ↦ i.2) sel
    (key.fst.seq (seed.pull Sigma.fst)) (key.fst.seq (data.pull Sigma.fst))
    (fun i ↦ ok i.1) (key.fst.seq (v.pull Sigma.fst)) key.snd
  let w := fun i j ↦ Cubic.weights (curve (F i) select (y i) j)
  have arr : Binary src (fun i ↦ .vec (s i) fun j ↦ .integerVector (w i j)) :=
    Binary.tab count price
  refine Binary.map seed (data.pair arr) fun _ h ↦ ?_
  exact layerBonusCode (A := fun i ↦ (F i).path) (w := w)
    h.fst.fst h.fst.snd.fst.len h.fst.snd.snd h.snd

end GroupOptimization.DeltaModularIP.Shared.Terrain.Sorted.Cube

/-! # Computing the label of every candidate, including failed trials -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Terrain.Sorted.Cube

open Finset
open scoped Classical

open Stable Stable.Clause GroupSFM GroupSFM.Machine TrimodularIP.Margin

variable {select : Site.Selector} {Ω : Type} {src : Ω → Value} {E : Env Ω} {n s p : Ω → ℕ}
    {F : ∀ i, Farm (n i) (s i)} {y : ∀ i, Fin (n i) → ℤ}
    {L : ∀ i, Labelling.{0} (p i)} {γ : ∀ i j, Fin ((F i).N j) → (L i).G}

theorem markCode {x : ∀ i, (F i).Word}
    (lab : SP E (fun i ↦ (L i).input))
    (labels : SP E (fun i ↦ .vec (s i) fun j ↦ .labels (L i).e (γ i j)))
    (vals : SP E (fun i ↦ (F i).encode (x i))) :
    SP E (fun i ↦ .bit (decide (readGain (F i) (γ i) (x i) = (L i).r))) := by
  let g := fun i j ↦ ∑ u ∈ ones (x i j), γ i j u
  have terms : SP E (fun i ↦ .labels (L i).e (g i)) := by
    refine labels.len.vec fun _ l j ↦ ?_
    have h := (labels.pull l).get (i := fun i ↦ i.2) j
    have v := (vals.pull l).get (i := fun i ↦ i.2) j
    refine (lab.pull l).labellingGroup.labelSum h (X := fun i ↦ ones (x i.1 i.2)) ?_
    refine v.len.mask fun D u k ↦ ?_
    exact (((v.pull u).entry k).eqQ (Run.oneQ D)).iff fun i ↦ by simp [ones]
  have all : SP E (fun i ↦ .mask (univ : Finset (Fin (s i)))) := by
    refine labels.len.mask fun D _ _ ↦ ?_
    exact ((Run.zeroQ D).eqQ (Run.zeroQ D)).iff fun i ↦ by simp
  have total := lab.labellingGroup.labelSum terms all
  have test := total.eqFin (i := fun i ↦ (L i).e.symm (readGain (F i) (γ i) (x i)))
    (j := fun i ↦ (L i).e.symm (L i).r) lab.snd.snd
  exact test.iff fun i ↦ by simp

theorem maskCode {S : ∀ i, Finset (Fin (n i))}
    (w : Binary src (fun i ↦ (Numbering.fin (n i)).bits (S i))) :
    BitData src (fun i ↦ .mask (Tested.bits (decideSet (S i)))) := by
  simp_rw [bits_decide]
  simp_rw [bits_mask] at w
  exact bitData_iff.mpr w

theorem tests (sel : SelCode select)
    (seed : BitData src (fun _ ↦ .pair (.idx 1) (.rat 1)))
    (data : BitData src (fun i ↦ (F i).input))
    (ok : ∀ i, (F i).Valid) (v : BitData src (fun i ↦ .integerVector (y i)))
    (lab : BitData src (fun i ↦ (L i).input))
    (labels : BitData src (fun i ↦ .vec (s i) fun j ↦ .labels (L i).e (γ i j))) :
    Stable.Polynomial.Tests src (fun i ↦ passes (F i) select (y i) (γ i) (L i).r) := by
  let U := Σ i, Finset (Fin (n i))
  have key := Binary.arg (fun i : U ↦ src i.1) (fun i ↦ (Numbering.fin (n i.1)).bits i.2)
  have base := key.fst.seq ((bitData_iff.mp seed).pull Sigma.fst)
  have x := (wordCode (F := fun i : U ↦ F i.1) (y := fun i ↦ y i.1)
    (b := fun i ↦ decideSet i.2) sel (bitData_iff.mpr base)
    (bitData_iff.mpr (key.fst.seq ((bitData_iff.mp data).pull Sigma.fst))) (fun i ↦ ok i.1)
    (bitData_iff.mpr (key.fst.seq ((bitData_iff.mp v).pull Sigma.fst))) (maskCode key.snd)).1
  have l := key.fst.seq ((bitData_iff.mp lab).pull Sigma.fst)
  have a := key.fst.seq ((bitData_iff.mp labels).pull Sigma.fst)
  refine bitData_iff.mpr (Binary.map base (l.pair (a.pair (bitData_iff.mp x))) fun _ h ↦ ?_)
  exact markCode (F := fun i : U ↦ F i.1) (L := fun i ↦ L i.1) (γ := fun i ↦ γ i.1)
    (x := fun i ↦ word (F i.1) select (y i.1) (decideSet i.2))
    h.fst h.snd.fst h.snd.snd

end GroupOptimization.DeltaModularIP.Shared.Terrain.Sorted.Cube

end

/-! # Opposite rounding on the two coherent sheets

Floor on the chosen sheet and take the negative floor after reversal on
the opposite sheet. Nonzero endpoints of any comparison use the same
rounding rule. A zero endpoint can use either rule.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Terrain

open Gain Finset
open scoped Classical
open private Terrain.floor_diff from GroupOptimization.DeltaModularIP.Shared.Terrain.SortedScore

private theorem floor_preserves (a b : ℝ) : Preserves (a-b) ((⌊a⌋ : ℝ) - ⌊b⌋) := by
  refine ⟨fun _ h ↦ Terrain.floor_diff h,?_⟩
  intro k h
  have low := Terrain.floor_diff (k := -k) (show b-a ≤ ((-k : ℤ) : ℝ) by push_cast; linarith)
  rw [Int.cast_neg] at low
  linarith

private theorem ceil_preserves (a b : ℝ) :
    Preserves (a-b) (-(⌊-a⌋ : ℝ) - -(⌊-b⌋ : ℝ)) := by
  rw [show a-b = -b - -a by ring,show -(⌊-a⌋ : ℝ) - -(⌊-b⌋ : ℝ) =
    (⌊-b⌋ : ℝ) - ⌊-a⌋ by ring]
  exact floor_preserves _ _

private theorem orient {n : ℕ} {D : Atlas n} (valid : D.Valid) {B : Finset D.V}
    (stable : D.G.Stable B) (good : ¬ D.G.Bad (univ \ B))
    {p : D.V → ℝ} (odd : D.Odd p) (zero : ∀ v ∈ B, p v = 0) :
    ∃ q, D.Odd q ∧ D.Integral q ∧ ∀ j, Preserves (D.value j p) (D.value j q) := by
  obtain ⟨X,_,coherent,cover,closed⟩ := balancedSheets D.G _
    ((Mirror.Stable.univ D.G).sdiff stable) good
  let q := fun v ↦ if v ∈ X then (⌊p v⌋ : ℝ) else -(⌊-p v⌋ : ℝ)
  have live (v) (h : p v ≠ 0) : v ∈ univ \ B ∧ D.G.rev v ≠ v := by
    refine ⟨mem_sdiff.mpr ⟨mem_univ _,fun hv ↦ h (zero v hv)⟩,?_⟩
    intro eq
    have sign := odd v
    rw [eq] at sign
    exact h (by linarith)
  refine ⟨q,?_,?_,?_⟩
  · intro v
    by_cases hz : p v = 0
    · simp [q,odd v,hz]
    obtain ⟨mem,ne⟩ := live v hz
    by_cases hx : v ∈ X
    · simp [q,hx,coherent.1 v hx ne,odd v]
    simp [q,hx,(cover v mem).resolve_left hx,odd v]
  · intro v
    unfold q
    split
    · exact ⟨_,rfl⟩
    exact ⟨-⌊-p v⌋,by simp⟩
  intro j
  have same : p (D.left j) ≠ 0 → p (D.right j) ≠ 0 → (D.left j ∈ X ↔ D.right j ∈ X) := by
    intro hl hr
    obtain ⟨ml,nl⟩ := live _ hl
    obtain ⟨mr,nr⟩ := live _ hr
    rcases valid.link j nl nr with eq|edge
    · rw [eq]
    exact ⟨fun h ↦ closed _ h _ mr edge,fun h ↦ closed _ h _ ml (D.G.symm edge)⟩
  have down (v) (h : p v = 0 ∨ v ∈ X) : q v = ⌊p v⌋ := by
    rcases h with h|h <;> simp [q,h]
  have up (v) (h : p v = 0 ∨ v ∉ X) : q v = -(⌊-p v⌋ : ℝ) := by
    rcases h with h|h <;> simp [q,h]
  unfold Atlas.value
  by_cases floor : (p (D.left j) = 0 ∨ D.left j ∈ X) ∧ (p (D.right j) = 0 ∨ D.right j ∈ X)
  · rw [down _ floor.1,down _ floor.2]
    exact floor_preserves _ _
  have ceil : (p (D.left j) = 0 ∨ D.left j ∉ X) ∧ (p (D.right j) = 0 ∨ D.right j ∉ X) := by
    tauto
  rw [up _ ceil.1,up _ ceil.2]
  exact ceil_preserves _ _

theorem balanced :
    ∀ {n k : ℕ} (D : Atlas n) (U : Matrix (Fin k) (Fin n) ℤ)
      (F S : Finset (Fin n)) (B : Finset D.V),
      D.Valid → D.Presents U F → S ⊆ F → D.G.Stable B → ¬ D.G.Bad (univ \ B) →
      (∀ v ∈ B, D.Killed S v) → ∀ y, On S y → Roundable U y := by
  intro n k D U F S B valid pres sub stable good killed y hy x within ker
  have onS : On S x := fun i hi ↦ within i (hy i hi)
  have onF : On F x := fun i hi ↦ onS i (fun mem ↦ hi (sub mem))
  obtain ⟨p,real⟩ := (pres x onF).mp ker
  obtain ⟨q,odd,integral,tests⟩ := orient valid stable good real.1
    (fun v hv ↦ killed v hv x p onS real)
  let l := fun i ↦ ⌊x i⌋
  let u := fun i ↦ ⌈x i⌉
  have box : Inside (realGain l) (realGain u) x :=
    fun i ↦ ⟨Int.floor_le _,Int.le_ceil _⟩
  have ok (i) : l i ≤ u i := by
    simpa [realGain] using (box i).1.trans (box i).2
  have pass : D.Passes (realGain l) (realGain u) q :=
    fun j ↦ move (D.z j) l u _ _ ⟨x,box,real.2 j⟩ (tests j)
  obtain ⟨z,bounds,rz⟩ := valid.lattice l u q ok odd integral pass
  refine ⟨z,?_,bounds⟩
  have keep : On F (realGain z) := by
    intro i hi
    have h := bounds i
    simp [l,u,onF i hi] at h
    simp [realGain,le_antisymm h.2 h.1]
  have hz := (pres _ keep).mpr ⟨q,rz⟩
  funext i
  apply Int.cast_injective (α := ℝ)
  exact ((Int.castRingHom ℝ).map_mulVec U z i).trans ((congrFun hz i).trans (Int.cast_zero).symm)

end GroupOptimization.DeltaModularIP.Shared.Terrain

/-! # Taking one of many balanced cuts with bounded overlap -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Terrain

open Finset Matrix Module Function
open Gain
open GroupOptimization.DeltaModularIP.Shared.Flow
open scoped Classical

variable {n N h k r a d : ℕ}

theorem anchor :
    ∀ {n H : ℕ} (D : Atlas n) (F : Finset (Fin n)), D.Valid → D.Clean F →
      D.Bounded F H → ∀ (B : Finset D.V), D.G.Stable B →
      ∀ v ∈ B, ∃ Z ⊆ D.zone B (2*H), Z.card ≤ 2*H ∧ D.Forced (F \ Z) v := anchorOf opposite
theorem shortDrop :
    ∀ {n k q K H : ℕ} (D : Atlas n) (U : Matrix (Fin k) (Fin n) ℤ)
      (F : Finset (Fin n)), D.Valid → D.Clean F → D.Presents U F → D.Bounded F H →
      D.G.Pack univ (q+1) → D.G.Short univ K →
        ∃ (Z : Finset (Fin n)) (E : Atlas n), Z.card ≤ 2*(K+1)*(2*H) ∧
          E.Valid ∧ E.Presents U (F \ Z) ∧ E.Bounded (F \ Z) H ∧ E.G.Pack univ q := shortDropOf anchor
theorem localChange :
    ∀ {n k H : ℕ} (D : Atlas n) (U : Matrix (Fin k) (Fin n) ℤ)
      (B : Finset D.V) (F : Finset (Fin n)) (δ : ℝ),
      D.Valid → D.Clean F → D.Presents U F → D.Bounded F H → D.G.Stable B → 0 < δ →
        Modify U F (F \ D.zone B (2*H)) (D.zone B (reach H δ)) δ (room H) := localChangeOf reset

private theorem clear {H : ℕ} {D : Atlas n} {F : Finset (Fin n)}
    (ok : D.Valid) (clean : D.Clean F) (height : D.Bounded F H)
    (B : Finset D.V) (st : D.G.Stable B) :
    ∀ v ∈ B, D.Killed (F \ D.zone B (2*H)) v := by
  intro v hv x p onS hp
  obtain ⟨Z,sub,_,forced⟩ := anchor _ _ ok clean height B st v hv
  apply forced p hp.1
  intro j hj
  rw [← hp.2,Atlas.reads,dotProduct]
  apply sum_eq_zero
  intro i _
  by_cases h : D.z j i = 0
  · simp [realGain,h]
  rw [onS i ?_,mul_zero]
  intro hi
  have active : i ∈ D.live (F \ Z) j :=
    mem_filter.mpr ⟨mem_sdiff.mpr ⟨(mem_sdiff.mp hi).1,
      fun mem ↦ (mem_sdiff.mp hi).2 (sub mem)⟩,h⟩
  simp [hj] at active

theorem longOptions :
    ∀ q H d : ℕ, ∃ b, ∀ t, ∃ K : ℕ,
      ∀ {n k : ℕ} (D : Atlas n) (U : Matrix (Fin k) (Fin n) ℤ)
        (F : Finset (Fin n)), D.Valid → D.Clean F → D.Presents U F → D.Bounded F H →
        D.G.Pack univ q → ¬ D.G.Short univ K →
        Options U F t b (margin d) (room H) := by
  intro q H d
  obtain ⟨b,cuts⟩ := mirrorCuts q (reach H (margin d) + 1)
  refine ⟨b,fun t ↦ ?_⟩
  obtain ⟨K,use⟩ := cuts t
  refine ⟨K,?_⟩
  intro n k D U F ok clean rep height pack long
  obtain ⟨B,good,overlap⟩ := use D.G pack long
  exact ⟨fun i ↦ F \ D.zone (B i) (2*H),fun i ↦ D.zone (B i) (reach H (margin d)),
    zoneOverlap _ _ _ ok.toLocal (fun i ↦ (good i).1) overlap,
    fun i ↦ localChange _ _ _ _ _ ok clean rep height (good i).1 (margin_pos d),
    fun i ↦ balanced _ _ _ _ _ ok rep sdiff_subset (good i).1 (good i).2
      (clear ok clean height _ (good i).1)⟩

end GroupOptimization.DeltaModularIP.Shared.Terrain

end

/-! # Eliminating a bounded number of disjoint unbalanced sets -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Terrain

open Finset Matrix Module Function
open Gain
open GroupOptimization.DeltaModularIP.Shared.Flow
open scoped Classical

variable {n N h k r a d : ℕ}

private theorem recluster {H q : ℕ} {D : Atlas n} {U : Matrix (Fin k) (Fin n) ℤ}
    {S F : Finset (Fin n)} (sub : S ⊆ F) (ok : D.Valid)
    (rep : D.Presents U F) (height : D.Bounded F H) (pack : D.G.Pack univ q) :
    ∃ E : Atlas n, E.Valid ∧ E.Clean S ∧ E.Presents U S ∧ E.Bounded S H ∧ E.G.Pack univ q := by
  have up {x : Fin n → ℝ} (onS : On S x) : On F x :=
    fun i hi ↦ onS i (fun mem ↦ hi (sub mem))
  obtain ⟨E,π,hE,clean,new,bound,c,_⟩ := contract D U S ok
    (fun x hx ↦ rep _ (up hx)) (fun x p hx ↦ height x p (up hx))
  exact ⟨E,hE,clean,new,bound,packingContraction _ _ π c q (pack.mono (subset_univ _))⟩

theorem choices :
    ∀ q H d, HasScheme (views q (some H)) q d := by
  intro q H d
  obtain ⟨b,many⟩ := longOptions q H d
  refine ⟨room H,b,by unfold room; simp,fun t ↦ ?_⟩
  obtain ⟨K,opts⟩ := many t
  let c := 2*(K+1)*(2*H)
  refine ⟨c,?_⟩
  intro n k U fit
  obtain ⟨D,ok,rep,pack,hD⟩ := view_of_fit fit
  have build (p : ℕ) (le : p ≤ q) (E : Atlas n) (F : Finset (Fin n)) (valid : E.Valid)
      (pres : E.Presents U F) (height : E.Bounded F H) (bound : E.G.Pack univ p) :
      Scheme U t b c (margin d) (room H) p F := by
    induction p generalizing E F with
    | zero =>
      rw [Scheme]
      intro S sub
      obtain ⟨J,hj,cj,pj,bj,hp⟩ := recluster sub valid pres height bound
      exact opts J U S hj cj pj bj (fun A hA dis ↦ (hp A hA dis).trans le)
        (fun bad ↦ hp.zero (Mirror.Stable.univ _) ⟨K,bad⟩)
    | succ p ih =>
      rw [Scheme]
      intro S sub
      obtain ⟨J,hj,cj,pj,bj,hp⟩ := recluster sub valid pres height bound
      by_cases short : J.G.Short univ K
      · obtain ⟨Z,L,size,good,after,small,less⟩ := shortDrop J U S hj cj pj bj hp short
        exact Or.inr ⟨Z,size,ih (by omega) L _ good after small less⟩
      exact Or.inl (opts J U S hj cj pj bj (fun A hA dis ↦ (hp A hA dis).trans le) short)
  exact build q le_rfl D _ ok rep (hD H rfl) pack

end GroupOptimization.DeltaModularIP.Shared.Terrain

end

/-! # Certified height layers in a binary word -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Terrain

open Finset Matrix Module Function
open Gain
open GroupOptimization.DeltaModularIP.Shared.Flow
open scoped Classical

open private peel clip clip_int from GroupOptimization.DeltaModularIP.Shared.Terrain.SortedScore

theorem layersOf (interp : (
    ∀ {n : ℕ} (z : Fin n → ℤ) (l u : Fin n → ℝ) (a b c : ℝ),
      Achieves z l u a → Achieves z l u b → a ≤ c → c ≤ b → Achieves z l u c)) :
    ∀ {n : ℕ} (D : Atlas n), D.Valid → ∀ (x : Fin n → ℤ) p,
      (∀ i, x i = 0 ∨ x i = 1) → D.Realizes (realGain x) p → D.Integral p →
      ∀ (v : D.V) (m : ℕ), (m : ℝ) ≤ |p v| →
        ∃ f : Fin m → Fin n → ℤ, (∀ j, (∀ i, f j i = 0 ∨ f j i = 1) ∧ f j ≠ 0 ∧
          ∃ q, D.Realizes (realGain (f j)) q) ∧ ∀ i, ∑ j, f j i ≤ x i := by
  intro n D ok x p bits hx ints v m
  induction m generalizing x p with
  | zero =>
    intro _
    refine ⟨fun _ ↦ 0,fun i ↦ Fin.elim0 i,fun i ↦ ?_⟩
    rcases bits i with h|h <;> simp [h]
  | succ m ih =>
    intro big
    rw [Nat.cast_succ] at big
    obtain ⟨y,by',hy⟩ := peel interp ok bits hx ints
    have nz : y ≠ 0 := by
      intro h
      have hz : realGain y = 0 := by ext; simp [realGain,h]
      rw [hz] at hy
      have c : clip (p v) = 0 := congrFun (ok.unique _ _ _ hy D.zero) v
      unfold clip at c
      have : (0 : ℝ) ≤ m := by positivity
      rcases le_total 0 (p v) with hv|hv
      · rw [abs_of_nonneg hv] at big
        grind
      rw [abs_of_nonpos hv] at big
      grind
    have diff : D.Realizes (realGain (x-y)) (p - clip ∘ p) := by
      rw [show realGain (x-y) = realGain x - realGain y by ext; simp [realGain]]
      exact Atlas.sub hx hy
    have rem (i) : (x-y) i = 0 ∨ (x-y) i = 1 := by
      rw [Pi.sub_apply]
      specialize bits i
      specialize by' i
      omega
    have ip : D.Integral (p - clip ∘ p) := by
      intro w
      obtain ⟨a,ha⟩ := ints w
      obtain ⟨b,hb⟩ := clip_int a
      exact ⟨a-b,by simp [ha,hb]⟩
    have room : (m : ℝ) ≤ |(p - clip ∘ p) v| := by
      have le : |clip (p v)| ≤ 1 := by rw [abs_le]; unfold clip; grind
      simpa only [Pi.sub_apply,Function.comp_apply] using
        (show (m : ℝ) ≤ |p v - clip (p v)| by linarith [abs_sub_abs_le_abs_sub (p v) (clip (p v))])
    obtain ⟨f,hf,count⟩ := ih (x-y) _ rem diff ip room
    refine ⟨Fin.cons y f,?_,?_⟩
    · intro j
      cases j using Fin.cases with
      | zero =>
        rw [Fin.cons_zero]
        exact ⟨fun i ↦ by specialize bits i; specialize by' i; omega,nz,_,hy⟩
      | succ j => simpa only [Fin.cons_succ] using hf j
    intro i
    simp only [Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ]
    specialize count i
    rw [Pi.sub_apply] at count
    omega

theorem layers :
    ∀ {n : ℕ} (D : Atlas n), D.Valid → ∀ (x : Fin n → ℤ) p,
      (∀ i, x i = 0 ∨ x i = 1) → D.Realizes (realGain x) p → D.Integral p →
      ∀ (v : D.V) (m : ℕ), (m : ℝ) ≤ |p v| →
        ∃ f : Fin m → Fin n → ℤ, (∀ j, (∀ i, f j i = 0 ∨ f j i = 1) ∧ f j ≠ 0 ∧
          ∃ q, D.Realizes (realGain (f j)) q) ∧ ∀ i, ∑ j, f j i ≤ x i := layersOf interpolate

end GroupOptimization.DeltaModularIP.Shared.Terrain

end

/-! # A symmetric height bound from the packing of binary words -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Terrain

open Finset Matrix Module Function
open Gain
open GroupOptimization.DeltaModularIP.Shared.Flow
open scoped Classical

variable {n N h k r a d : ℕ}

private theorem castKernel (U : Matrix (Fin k) (Fin n) ℤ) (x : Fin n → ℤ) :
    realMatrix U *ᵥ realGain x = 0 ↔ U *ᵥ x = 0 := by
  have eq : realMatrix U *ᵥ realGain x = realGain (U *ᵥ x) :=
    funext fun i ↦ ((Int.castRingHom ℝ).map_mulVec U x i).symm
  rw [eq]
  simp [realGain,funext_iff]

private theorem truncError (x : ℝ) : |x| ≤ |(truncate x : ℝ)| + 1 := by
  unfold truncate
  split
  · rename_i h
    rw [abs_of_nonneg h]
    linarith [Int.lt_floor_add_one x,le_abs_self (⌊x⌋ : ℝ)]
  rename_i h
  rw [abs_of_neg (lt_of_not_ge h),Int.cast_neg,abs_neg]
  linarith [Int.lt_floor_add_one (-x),le_abs_self (⌊-x⌋ : ℝ)]

private theorem positive (tr : (
    ∀ {n : ℕ} (D : Atlas n), D.Valid → ∀ (x : Fin n → ℝ) p, Inside 0 1 x →
      D.Realizes x p → ∃ y : Fin n → ℤ, (∀ i, y i = 0 ∨ y i = 1) ∧
        D.Realizes (realGain y) (fun v ↦ (truncate (p v) : ℝ)))) {c : ℕ} (U : Matrix (Fin k) (Fin n) ℤ)
    (D : Atlas n) (ok : D.Valid) (rep : D.Presents U univ)
    (lim : PackLimit U univ c) {x : Fin n → ℝ} {p : D.V → ℝ}
    (box : Inside 0 1 x) (hx : D.Realizes x p) (v : D.V) :
    |p v| ≤ (c : ℝ) + 1 := by
  obtain ⟨y,bits,hy⟩ := tr D ok x p box hx
  let q := fun v ↦ (truncate (p v) : ℝ)
  obtain ⟨f,words,load⟩ := layers D ok y q bits hy (fun j ↦ ⟨_,rfl⟩)
    v (truncate (p v)).natAbs (by simp [q])
  have size : (truncate (p v)).natAbs ≤ c := by
    apply lim _ f
    · intro j
      obtain ⟨bin,nz,reads⟩ := words j
      have supp : On univ (realGain (f j)) := fun i hi ↦ (hi (mem_univ _)).elim
      exact ⟨fun i hi ↦ (hi (mem_univ _)).elim,bin,
        (castKernel U _).mp ((rep _ supp).mpr reads),nz⟩
    intro i
    apply (load i).trans
    rcases bits i with e|e <;> simp [e]
  have le : |(truncate (p v) : ℝ)| ≤ (c : ℝ) := by
    simpa using (show ((truncate (p v)).natAbs : ℝ) ≤ (c : ℝ) from Nat.cast_le.mpr size)
  exact (truncError _).trans (add_le_add_left le _)

theorem heightBound :
    ∀ {n k c : ℕ} (U : Matrix (Fin k) (Fin n) ℤ) (D : Atlas n),
      D.Valid → D.Presents U univ → U *ᵥ (1 : Fin n → ℤ) = 0 → PackLimit U univ c →
        D.Bounded univ (3*c+3) := by
  intro n k c U D ok rep one lim x p _ box hx v
  have u : realMatrix U *ᵥ (1 : Fin n → ℝ) = 0 := by
    rw [show (1 : Fin n → ℝ) = realGain 1 by ext; simp [realGain]]
    exact (castKernel U _).mpr one
  obtain ⟨q,hq⟩ := (rep _ (fun i hi ↦ (hi (mem_univ _)).elim)).mp u
  have bq := positive truncateHeights U D ok rep lim (fun i ↦ ⟨by simp,le_rfl⟩) hq v
  let y := (1/2 : ℝ) • (1+x)
  let s := (1/2 : ℝ) • (q+p)
  have bs : Inside 0 1 y := by
    intro i
    obtain ⟨lo,up⟩ := abs_le.mp (box i)
    simp only [y,Pi.smul_apply,Pi.zero_apply,Pi.add_apply,Pi.one_apply,smul_eq_mul]
    constructor <;> linarith
  have hs : D.Realizes y s := by
    constructor
    · intro w
      simp only [s,Pi.smul_apply,Pi.add_apply,hq.1 w,hx.1 w,smul_eq_mul]
      ring
    intro j
    unfold y
    rw [Atlas.reads,dotProduct_smul,dotProduct_add,← Atlas.reads,← Atlas.reads,hq.2 j,hx.2 j]
    simp only [s,Atlas.value,Pi.smul_apply,Pi.add_apply,smul_eq_mul]
    ring
  have bd := positive truncateHeights U D ok rep lim bs hs v
  simp only [s,Pi.smul_apply,Pi.add_apply,smul_eq_mul] at bd
  rw [abs_le] at bd bq ⊢
  push_cast
  constructor <;> linarith

end GroupOptimization.DeltaModularIP.Shared.Terrain

end

/-! # Bounded height on an unsigned union of words -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Terrain

open Finset Matrix Module Function
open Gain
open GroupOptimization.DeltaModularIP.Shared.Flow
open scoped Classical

private theorem full {n k : ℕ} {P : Gain.Family} {T : Matrix (Fin k) (Fin n) ℤ}
    (fit : Fits P T) : Fits P (restrictCols univ T) := by
  suffices aux : ∀ m (h : (univ : Finset (Fin n)).card = m),
      Fits P (T.submatrix id (univ.orderEmbOfFin h)) from aux _ rfl
  intro m h
  have eq : n = m := by simpa using h
  cases eq
  have ident : (OrderIso.refl (Fin n)).toOrderEmbedding = univ.orderEmbOfFin h :=
    orderEmbOfFin_unique' h (fun _ ↦ mem_univ _)
  rw [← ident]
  exact fit

theorem heights :
    ∀ q c, ∃ H, Pass (views q none) (views q (some H)) c := by
  intro q c
  refine ⟨3*c+3,0,?_⟩
  intro n k T fit one lim
  obtain ⟨D,ok,pres,pack,_⟩ := view_of_fit fit
  refine ⟨∅,by simp,?_⟩
  rw [sdiff_empty]
  apply full
  refine ⟨_,T,D,rfl,ok,pres,pack,?_⟩
  intro h eq
  cases eq
  exact heightBound T D ok pres one lim

end GroupOptimization.DeltaModularIP.Shared.Terrain

end

/-! # Transporting gains and prices between ordinary and doubled heights -/

namespace GroupOptimization.DeltaModularIP.Shared.Terrain.Sorted.Farm

open Finset Matrix

variable {n s m g : ℕ} {H : Type} [AddCommGroup H]
  {F : Farm n s} {select : Site.Selector} {γ : ∀ i, Fin (F.N i) → H} {a : H}

private theorem layers (A : Placement n) (h : Fin n → ℤ) (k : Fin 2) :
    layer 2 (place A (fun i ↦ 2 * h i)) k = place A h := by
  funext j
  rcases e : A j with _ | ⟨i, b⟩
  · simp [layer, place, e]
    omega
  cases b <;> simp [layer, place, e, Stable.Box.act] <;> omega

private theorem legal_double {h : Fin n → ℤ} {x : F.Word} (ok : F.accepts h x) :
    F.Legal (fun i ↦ 2 * h i) := by
  intro j
  rw [Site.doubled, layers, layers]
  exact ⟨⟨_, ok j⟩, ⟨_, ok j⟩⟩

private theorem baseline_optimal (good : SelGood select) (valid : F.Valid) (h : Fin n → ℤ)
    (legal : F.Legal (fun i ↦ 2 * h i)) :
    F.accepts h (F.baseline select h) ∧
    F.score (fun i ↦ 2 * h i) = 2 * F.price (F.baseline select h) := by
  have opt (j) := good (F.site j) (place (F.path j) h) (valid j)
  have feasible j : (F.site j).feasible (place (F.path j) h) := by
    have low := (legal j).1
    rwa [layers] at low
  have ok : F.accepts h (F.baseline select h) := by
    intro j
    obtain ⟨x, hx⟩ := feasible j
    exact (opt j).accepts ((opt j).iff_exists.mpr ⟨x, hx, trivial⟩)
  refine ⟨ok, ?_⟩
  rw [score, price, mul_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  obtain ⟨x, hx, attained⟩ := Site.attained (feasible j)
  have eq := (Site.accepts.le_score (ok j)).antisymm
    (attained.symm.trans_le ((opt j).best x hx trivial))
  rw [Site.doubleScore, layers, layers, eq, two_mul]

private theorem baseline_mark (select : Site.Selector) (γ : ∀ i, Fin (F.N i) → H)
    (h : Fin n → ℤ) :
    mark F.path (fun j u ↦ Gain.label (γ j) (select (F.site j) u).x) (fun i ↦ 2 * h i) =
      F.gain γ (F.baseline select h) := by
  simp only [mark, gain, baseline, lower, layers]

def BaselineAnswer (F : Farm n s) (select : Site.Selector) (γ : ∀ i, Fin (F.N i) → H)
    (a : H) (r : F.Bid) : Prop :=
  F.ValidBid γ a r ∧ ∀ h, F.Starts select γ a h → F.beats r (F.baseline select h)

theorem cover_baseline [Fintype H] (good : SelGood select) (valid : F.Valid)
    (small : Fintype.card H ≤ g) {y : Fin m → Fin n → ℤ} (cover : F.Covers g y)
    {r : Fin m → F.Bid} (answers : ∀ j, F.RoundAnswer select (y j) γ a (r j))
    (h : Fin n → ℤ) (start : F.Starts select γ a h) :
    ∃ j, F.beats (r j) (F.baseline select h) := by
  let l := fun j u ↦ Gain.label (γ j) (select (F.site j) u).x
  have live := legal_double start.1
  obtain ⟨j, ok, b, next, same, le⟩ := cover H small l _ live (fun i ↦ by omega)
  have old := (baseline_optimal good valid h live).2
  obtain ⟨accepts, price⟩ := baseline_optimal good valid _ next
  have eq := (baseline_mark (F := F) select γ (roundAt (y j) b)).symm.trans
    (same.trans ((baseline_mark (F := F) select γ h).trans start.2))
  obtain ⟨yes, bound⟩ := (answers j).2 ok b ⟨accepts, eq⟩
  have better : F.price (F.baseline select h) ≤ F.price (F.baseline select (roundAt (y j) b)) :=
    by omega
  exact ⟨j, yes, better.trans bound⟩

end GroupOptimization.DeltaModularIP.Shared.Terrain.Sorted.Farm

/-! # Pricing by nested maximization over exceptions and trial centres -/

namespace GroupOptimization.DeltaModularIP.Shared.Terrain.Sorted

open GroupSFM GroupSFM.Machine TrimodularIP.Margin

private theorem through {Ω : Type} {src x : Ω → Value} (m : Ω → ℕ) (h : BitData src x) :
    BitData (fun u : Steps m ↦ .pair (src u.1) (.idx u.2.val)) (fun u ↦ x u.1) := by
  let key := Binary.arg (fun i : Steps m ↦ src i.1) (fun i ↦ .idx i.2.val)
  exact bitData_iff.mpr (key.fst.seq ((bitData_iff.mp h).pull Sigma.fst))

private theorem entry {Ω : Type} {src : Ω → Value} {m : Ω → ℕ}
    {x : ∀ i, Fin (m i) → Value} (seed : BitData src (fun _ ↦ .pair (.idx 1) (.rat 1)))
    (h : BitData src (fun i ↦ .vec (m i) (x i))) :
    BitData (fun u : Steps m ↦ .pair (src u.1) (.idx u.2.val)) (fun u ↦ x u.1 u.2) := by
  let key := Binary.arg (fun i : Steps m ↦ src i.1) (fun i ↦ .idx i.2.val)
  have data := bitData_iff.mp (through m h)
  exact bitData_iff.mpr (Binary.map (bitData_iff.mp (through m seed)) (data.pair key.snd)
    fun _ u ↦ u.fst.get (i := fun i ↦ i.2) u.snd)

private def BranchPricing (select : Site.Selector) : Prop :=
  ∀ {Ω : Type} {src : Ω → Value} {q g : ℕ} {n s p : Ω → ℕ}
    {F : ∀ i, Farm (n i) (s i)} {L : ∀ i, Labelling.{0} (p i)}
    {γ : ∀ i j, Fin ((F i).N j) → (L i).G} {B : Ω → ℕ},
    BitData src (fun _ ↦ .pair (.idx 1) (.rat 1)) →
    BitData src (fun i ↦ (F i).input) →
    BitData src (fun i ↦ (L i).input) →
    BitData src (fun i ↦ .vec (s i) fun j ↦ .labels (L i).e (γ i j)) →
    (∀ i, (F i).Valid) → (∀ i, (F i).Packed q) → (∀ i, (L i).m ≤ g) →
    BitData src (fun i ↦ .idx (B i)) → (∀ i, (F i).Limits (B i)) →
    ∃ r : ∀ i, (F i).Bid, BitData src (fun i ↦ (r i).input) ∧
      ∀ i, (F i).BaselineAnswer select (γ i) (L i).r (r i)

private theorem branches (trials : FarmTrials) (rounds : FarmRound) :
    ∃ select, SelGood select ∧ BranchPricing select := by
  obtain ⟨select, good, solve⟩ := rounds
  refine ⟨select, good, ?_⟩
  intro Ω src q g n s p F L γ B seed farm labels tags valid packed small radius limits
  obtain ⟨m,y,list,cover⟩ := trials g seed farm radius valid limits
  have count : BitData src (fun i ↦ .idx (m i)) :=
    bitData_iff.mpr (Binary.map (bitData_iff.mp seed) (bitData_iff.mp list) fun _ u ↦ u.len)
  obtain ⟨v,code,ok⟩ := solve (F := fun i : Steps m ↦ F i.1) (L := fun i ↦ L i.1)
    (γ := fun i ↦ γ i.1) (y := fun i ↦ y i.1 i.2)
    (through m seed) (through m farm) (through m labels) (through m tags)
    (fun i ↦ valid i.1) (fun i ↦ packed i.1) (fun i ↦ small i.1) (entry seed list)
  obtain ⟨a,out,win⟩ := Farm.mergeTable (b := v) seed farm count code
  refine ⟨a,out,fun i ↦ ⟨?_,?_⟩⟩
  · intro yes
    obtain ⟨j,eq⟩ := (win i).1 yes
    rw [← eq] at yes ⊢
    exact (ok ⟨i,j⟩).1 yes
  · intro h start
    have card : Fintype.card (L i).G ≤ g := by
      rw [Fintype.card_congr (L i).e.symm, Fintype.card_fin]
      exact small i
    obtain ⟨j,better⟩ := Farm.cover_baseline (r := fun j ↦ v ⟨i,j⟩) (γ := γ i) (a := (L i).r)
      good (valid i) card (cover i) (fun j ↦ ok ⟨i,j⟩) h start
    exact (win i).2 j _ better

theorem farmJoin :
    FarmExceptions → FarmTrials → FarmRound → FarmPricing := by
  intro exceptions trials rounds
  obtain ⟨select,good,solve⟩ := branches trials rounds
  intro Ω src q g n s p F L γ B seed farm labels tags valid packed small radius limits
  obtain ⟨m,I,count,list,narrow,cover⟩ := exceptions (γ := γ)
    seed farm radius labels tags valid limits small
  let R := fun i : Steps m ↦ (F i.1).restrict (I i.1 i.2)
  obtain ⟨v,code,ok⟩ := solve (F := R) (L := fun i ↦ L i.1) (γ := fun i ↦ γ i.1)
    (through m seed) (entry seed list) (through m labels) (through m tags)
    (fun i ↦ (narrow i.1 i.2).valid (valid i.1)) (fun i ↦ (narrow i.1 i.2).packed (packed i.1))
    (fun i ↦ small i.1) (through m radius) (fun i ↦ (narrow i.1 i.2).limits (limits i.1))
  let bids : ∀ i : Steps m, (F i.1).Bid := fun i ↦ ⟨(v i).yes, (v i).word⟩
  obtain ⟨a,out,win⟩ := Farm.mergeTable (b := bids) seed farm count code
  refine ⟨a,out,fun i ↦ ⟨?_,?_⟩⟩
  · intro yes
    obtain ⟨j,eq⟩ := (win i).1 yes
    rw [← eq] at yes ⊢
    obtain ⟨⟨h,ha⟩,same⟩ := (ok ⟨i,j⟩).1 yes
    exact ⟨⟨h,(narrow i j).accepts ha⟩,same⟩
  · intro h x accepts goal
    obtain ⟨j,hb,same,le⟩ := cover i select good h x accepts
    obtain ⟨yes,better⟩ := (ok ⟨i,j⟩).2 h ⟨hb,same.trans goal⟩
    exact (win i).2 j x ⟨yes, le.trans better⟩

end GroupOptimization.DeltaModularIP.Shared.Terrain.Sorted
