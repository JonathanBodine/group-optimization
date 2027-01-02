import GroupOptimization.DeltaModularIP.Shared.Shore.Related
import GroupOptimization.DeltaModularIP.Shared.Terminals.TrioPath
import GroupOptimization.DeltaModularIP.Shared.DisplayTree.DisplayUnit

/-! # The private and public matrices in physical coordinates

Each numbered public column on a block is a linear combination of that
block's two channels. Pull a private circuit back to the original labels
to apply the local export theorem.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Terminals

open Matrix Module Function PortMinor PortMap PortLinks Shore Circuits
open scoped Classical

open private back_eq from GroupOptimization.DeltaModularIP.Shared.PortMap.PortPanelCode
open private plus from GroupOptimization.DeltaModularIP.Shared.PortLinks.Place
open private unnumber from GroupOptimization.DeltaModularIP.Shared.PortLinks.PortPolarity

variable {n t f : ℕ} {S : Family n} {p : Fin n → ℕ}
    {e : Fin n ≃ Cells S} {P : Parts (Domain S) p t} {C : Matrix (Fin t) Empty ℚ}
    {B : Matrix (Fin t) (Cells S) ℤ}

private theorem coordinate (he : ⇑e.symm = Shore.physical S) (i j) (hj : j ∈ S i) :
    ∃ a : Domain S i, e j = .inl ⟨i,a⟩ := by
  obtain ⟨a,rfl⟩ := label_surj S i j hj
  refine ⟨a,?_⟩
  have eq := e.apply_symm_apply (.inl ⟨i,a⟩)
  rw [he] at eq
  exact eq

private theorem channelRank (he : ⇑e.symm = Shore.physical S)
    (reading : B.map (Int.castRingHom ℚ) = readingMat P C) (i : Fin n) :
    localRank (B.submatrix id e) (S i) ≤ 2 := by
  have sub : Submodule.span ℚ ((overQ (B.submatrix id e)).col '' (↑(S i) : Set (Fin n))) ≤
      Submodule.span ℚ {(P i).u,(P i).v} := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,hj,rfl⟩
    obtain ⟨a,eq⟩ := coordinate he i j hj
    apply Submodule.mem_span_pair.mpr
    refine ⟨((P i).a a : ℚ),((P i).b a : ℚ),?_⟩
    funext r
    change _ = B.map (Int.castRingHom ℚ) r (e j)
    rw [reading,eq]
    simp [readingMat,readings,inject,mul_comm]
  refine (Submodule.finrank_mono sub).trans ((finrank_span_le_ncard _ (Set.toFinite _)).trans ?_)
  exact (Set.ncard_insert_le _ _).trans (by simp)

private theorem numberedLayout (part : Partition S) (he : ⇑e.symm = Shore.physical S)
    (ρ : Fin f ≃ Rows p) (good : ∀ i, (P i).Good)
    (reading : B.map (Int.castRingHom ℚ) = readingMat P C)
    (A : Matrix (Fin (n*3)) (Fin t) ℤ) (simple : ∀ j, Gain.Reading.Simple (A j))
    (showing : shows P C A (Shore.ports n).symm) :
    Layout S ((privateMat P Empty).submatrix ρ e) (B.submatrix id e) (rows A) := by
  refine ⟨(integralTU P good).submatrix ρ e,?_,?_,?_⟩
  · intro r
    refine ⟨(ρ r).1,fun j hj ↦ ?_⟩
    obtain ⟨i,mem,_⟩ := part j
    obtain ⟨a,eq⟩ := coordinate he i j mem
    have ne : (ρ r).1 ≠ i := fun h ↦ hj (h.symm ▸ mem)
    simp [privateMat,eq,ne]
  · intro i
    exact ⟨⟨fun j ↦ simple ((Shore.ports n).symm (.inl (i,j))),plus showing i⟩,
      channelRank he reading i⟩
  intro i z circ supp
  have owned : ∀ j, (z ∘ e.symm) j ≠ 0 → own j = .inl i := by
    intro j nz
    obtain ⟨l,rfl⟩ := e.surjective j
    have mem : l ∈ S i := by
      by_contra miss
      exact nz (by simp [supp l miss])
    obtain ⟨a,eq⟩ := coordinate he i l mem
    rw [eq]
    rfl
  have exported := localExport P C good _ (unnumber circ) (.inl i) owned
  rw [submatrix_mulVec_equiv,comp_id]
  have cast : (fun r ↦ ((B *ᵥ (z ∘ e.symm)) r : ℚ)) =
      readingMat P C *ᵥ (fun j ↦ ((z ∘ e.symm) j : ℚ)) := by
    rw [← reading]
    exact funext ((Int.castRingHom ℚ).map_mulVec _ _)
  rw [carried,cast]
  refine permits.mono exported ?_
  rintro _ ⟨j,rfl⟩
  exact ⟨j,funext fun r ↦ (showing r (.inl (i,j))).symm⟩

theorem layoutOf :
    open Finset in
    open Binary DisplayTree Gain.Reading GroupOptimization.DeltaModularIP.Shared.Flow in
    ∀ {n f t : ℕ} (S : Shore.Family n) {p : Fin n → ℕ} (D : Boards (Domain S) p)
      (e : Fin n ≃ Cells S) (F : PortMap.Panel n (n*3) f) (A : Matrix (Fin (n*3)) (Fin t) ℤ),
      Partition S → (∀ i, (D i).Valid) → ⇑e.symm = Shore.physical S →
      panelMatches D (Shore.ports n) e F → (∀ j, Simple (A j)) →
      allowed ℚ D (Replication.copies (Actual.readings ℚ A) (Shore.ports n).symm) →
      Layout S F.M (F.back A) (rows A) := by
  intro n f t S p D e F A part valid he ok simple allowedA
  let M := (A.map (Int.castRingHom ℚ))ᵀ.submatrix id (Shore.ports n).symm
  have space : Replication.copies (Actual.readings ℚ A) (Shore.ports n).symm = Display.space M := by
    rw [Replication.copies,Actual.readings,Submodule.map_span,← Set.range_comp]
    rfl
  rw [space] at allowedA
  obtain ⟨good,compact_eq⟩ := PortMap.assemble valid M allowedA
  have showing : shows (parts D M) (plain M) A (Shore.ports n).symm := by
    intro i j
    rw [compact_eq]
    rfl
  obtain ⟨ρ,hρ⟩ := ok.1
  have priv : F.M = (privateMat (parts D M) Empty).submatrix ρ e := hρ
  rw [priv,back_eq ok A M]
  exact numberedLayout part he ρ good (expand_ok showing) A simple showing

end GroupOptimization.DeltaModularIP.Shared.Terminals

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Terminals.Product

open Finset Matrix Module GroupConstrainedIP Gain DisplayTree Binary Replication
open scoped Classical

variable {n D : ℕ}

def side (X : Finset (Fin n)) (i : Fin n) := decide (i ∉ X)

theorem left_side (X : Finset (Fin n)) : Cut.shore (side X) false = ↑X := by
  ext i
  simp [Cut.shore,side]

theorem right_side (X : Finset (Fin n)) :
    Cut.shore (side X) true = (↑X : Set (Fin n))ᶜ := by
  ext i
  simp [Cut.shore,side]

private theorem both (S : Set (Fin n)) (U : Submodule ℚ (S → ℚ))
    (V : Submodule ℚ (↥(Sᶜ : Set (Fin n)) → ℚ)) :
    project (cutSum S U V) S = U ∧ project (cutSum S U V) Sᶜ = V := by
  constructor
  · refine le_antisymm ?_ ?_
    · rintro _ ⟨x,hx,rfl⟩
      exact (mem_cutSum.mp hx).1
    intro w hw
    obtain ⟨x,zero,eq⟩ := exists_zero_extension S w
    exact ⟨x,mem_cutSum.mpr ⟨eq.symm ▸ hw,zero.symm ▸ V.zero_mem⟩,eq⟩
  refine le_antisymm ?_ ?_
  · rintro _ ⟨x,hx,rfl⟩
    exact (mem_cutSum.mp hx).2
  intro w hw
  obtain ⟨x,zero,eq⟩ := exists_zero_extension Sᶜ w
  rw [compl_compl] at zero
  exact ⟨x,mem_cutSum.mpr ⟨zero.symm ▸ U.zero_mem,eq.symm ▸ hw⟩,eq⟩

structure Fits (E : Encoding) (D : ℕ) (X : Finset (Fin n)) (B : Block n) : Prop where
  full : LinearIndependent ℚ (overQ (restrictCols X B.T)).row
  cap : Cap.rho (Cap.rowSpace (restrictCols X B.T)) ≤ D
  data : E X.card (Cap.rowSpace (restrictCols X B.T)) B.extra

private theorem fits {E : Encoding} {X : Finset (Fin n)} {B : Block n}
    {L : Rational n} {s : Fin n → Bool} {d : Bool} {S : Set (Fin n)}
    (proj : Cut.Projects L s d B) (side_eq : Cut.shore s d = S)
    (e : Fin X.card ≃ S) (enum : Subtype.val ∘ e = X.orderEmbOfFin rfl)
    {V : Rational X.card} (space : project L S = copies V e.symm)
    (cap : Cap.rho V ≤ D) (data : E X.card V B.extra) : Fits E D X B := by
  have pad := proj.space
  rw [side_eq,space] at pad
  have eq : Cap.rowSpace (restrictCols X B.T) = V := by
    refine (show Cap.rowSpace (restrictCols X B.T) =
      copies (Cap.rowSpace B.T) (X.orderEmbOfFin rfl) from span_read _ _).trans ?_
    rw [← enum,← copies_comp,pad]
    change copies (project (padded S (copies V e.symm)) S) e = V
    rw [project_padded]
    exact copies_leftInverse V (show Function.RightInverse e e.symm from e.symm_apply_apply)
  refine ⟨?_,eq.symm ▸ cap,eq.symm ▸ data⟩
  have li := proj.full
  rw [linearIndependent_iff_card_eq_finrank_span,Set.finrank] at li ⊢
  change _ = finrank ℚ (Cap.rowSpace B.T) at li
  change _ = finrank ℚ (Cap.rowSpace (restrictCols X B.T))
  rw [eq,li,pad,padded,finrank_cutSum,finrank_copies_equiv]
  simp

structure Pair (E : Encoding) (D : ℕ) (X : Finset (Fin n)) (T : Rational n)
    (A : Duo n) : Prop where
  split : T = A.space
  support : A.Supported
  side_eq : A.side = side X
  left : Fits E D X (A.part false)
  right : Fits E D Xᶜ (A.part true)

theorem pair {E : Encoding} {X : Finset (Fin n)} {L R : Block n} {T : Rational n}
    {V : Rational X.card} {Y : Rational Xᶜ.card}
    (l : Cut.Projects T (side X) false L) (r : Cut.Projects T (side X) true R)
    (whole : T = assemble X V Y) (cap : Cap.rho T ≤ D)
    (left : E X.card V L.extra) (right : E Xᶜ.card Y R.extra) :
    Pair E D X T (Cut.glued (side X) L R) := by
  subst T
  rw [joinCap] at cap
  obtain ⟨a,b⟩ := both (↑X : Set (Fin n)) (copies V (X.orderIsoOfFin rfl).symm)
    (copies Y (outside X).symm)
  refine ⟨?_,?_,rfl,?_,?_⟩
  · rw [Cut.glued_space l r,Cut.separate,left_side,assemble,a,b]
  · intro d
    cases d
    · exact l.support
    exact r.support
  · exact fits l (left_side X) (X.orderIsoOfFin rfl).toEquiv rfl a
      ((Nat.le_mul_of_pos_right _ (Cap.rho_pos Y)).trans cap) left
  exact fits r (right_side X) (outside X) rfl b
    ((Nat.le_mul_of_pos_left _ (Cap.rho_pos V)).trans cap) right

end GroupOptimization.DeltaModularIP.Shared.Terminals.Product

end

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Terminals.Product

open Finset Matrix GroupConstrainedIP Gain Gain.Duo Cap
open GroupSFM GroupSFM.Machine Certificates TrimodularIP.Margin
open scoped Classical

variable {Ω : Type} {src : Ω → Value} {J : Ω → Base} {A : ∀ i, Duo (J i).n}
  {I : ∀ i, Box (J i).n} {c : ∀ i, Fin (J i).n → ℤ} {X : ∀ i, Finset (Fin (J i).n)}
  {u : ∀ i d, Fin ((A i).part d).h → ℤ} {j : ∀ i, Fin (J i).L.m}
  {E : Encoding} {D g : ℕ}

private def keepSet {n : ℕ} (X : Finset (Fin n)) (d : Bool) := if d then Xᶜ else X

private theorem callPart (d : Bool) (solve : BasePricingAt E D g)
    (ready : ∀ i, Pair E D (X i) (rowSpace (J i).T) (A i))
    (order : ∀ i, (J i).L.m ≤ g)
    (arg : Binary src (fun i ↦ (J i).input (I i) (c i)))
    (mask : Binary src (fun i ↦ .mask (X i)))
    (parts : Binary src (fun i ↦ (A i).input))
    (target : ∀ d, Binary src (fun i ↦ .integerVector (u i d)))
    (idx : Binary src (fun i ↦ .idx (j i).val)) :
    Procedure src (fun i ↦ (request (J i) (A i) (u i) (j i) d).optimal
      ((A i).box d (I i)) (c i)) := by
  have sel : Binary src (fun i ↦ .mask (keepSet (X i) d)) := by
    cases d
    · exact mask
    change Binary src (fun i ↦ .mask (X i)ᶜ)
    refine Binary.map arg.fst mask fun _ h ↦ h.len.mask fun _ t v ↦ ?_
    exact ((h.pull t).mem v).neg.iff fun _ ↦ Finset.mem_compl.symm
  refine call solve ?_ ?_ (requestCode arg parts target idx d) sel
  · intro i
    have ok : Fits E D (keepSet (X i) d) ((A i).part d) := by
      cases d
      · exact (ready i).left
      exact (ready i).right
    exact ⟨ok.full,ok.cap,order i,ok.data⟩
  intro i
  have off (v : Fin (J i).n → ℤ) : On (keepSet (X i) d) ((A i).keep d v) := by
    intro a ha
    cases d <;> simp [keepSet] at ha <;> simp [Duo.keep,(ready i).side_eq,side,ha]
  exact ⟨off _,off _⟩

private theorem offers (solve : BasePricingAt E D g)
    (ready : ∀ i, Pair E D (X i) (rowSpace (J i).T) (A i))
    (order : ∀ i, (J i).L.m ≤ g) (read : ∀ i, Reads (J i) (A i) (u i))
    (arg : Binary src (fun i ↦ (J i).input (I i) (c i)))
    (mask : Binary src (fun i ↦ .mask (X i)))
    (parts : Binary src (fun i ↦ (A i).input))
    (target : ∀ d, Binary src (fun i ↦ .integerVector (u i d)))
    (idx : Binary src (fun i ↦ .idx (j i).val)) :
    Procedure src (fun i ↦ Offer (J i) (A i) (I i) (c i) (j i)) := by
  have no : Binary src (fun _ ↦ .bit false) := Act.bool arg.fst.fst false
  have empty : Binary src (fun _ ↦ noResult) := no.pair no
  have left := callPart false solve ready order arg mask parts target idx
  have right := callPart true solve ready order arg mask parts target idx
  refine StepCode.dispatch (Y := fun i ↦ Fin (J i).n → ℤ)
    (pack := fun _ ↦ Value.integerVector) left ?_ ?_
  · intro Ξ π v hv good
    refine StepCode.dispatch (Y := fun i ↦ Fin (J (π i)).n → ℤ)
      (pack := fun _ ↦ Value.integerVector) (right.pull π) ?_ ?_
    · intro Λ σ w hw ok
      exact Duo.check (J := fun i ↦ J (π (σ i))) (A := fun i ↦ A (π (σ i)))
        (j := fun i ↦ j (π (σ i))) (u := fun i ↦ u (π (σ i)))
        (fun i ↦ (ready (π (σ i))).support) (fun i ↦ read (π (σ i)))
        (fun i ↦ (ready (π (σ i))).split) ((arg.pull π).pull σ) (hv.pull σ) hw
        (fun i ↦ good (σ i)) ok
    exact fun σ miss ↦ ((empty.pull π).pull σ).result fun i ↦
      (read _).missing (ready _).support true (miss i)
  exact fun π miss ↦ (empty.pull π).result fun i ↦
    (read _).missing (ready _).support false (miss i)

theorem optimize (solve : BasePricingAt E D g)
    (ready : ∀ i, Pair E D (X i) (rowSpace (J i).T) (A i))
    (full : ∀ i, LinearIndependent ℚ (overQ (J i).T).row)
    (order : ∀ i, (J i).L.m ≤ g)
    (arg : Binary src (fun i ↦ (J i).input (I i) (c i)))
    (mask : Binary src (fun i ↦ .mask (X i)))
    (parts : Binary src (fun i ↦ (A i).input)) :
    Procedure src (fun i ↦ (J i).optimal (I i) (c i)) := by
  obtain ⟨u,code,read⟩ := Duo.targets full (fun i ↦ (ready i).split) arg parts
  let m := fun i ↦ (J i).L.m
  have a := Binary.arg (fun i : Steps m ↦ src i.1) (fun i ↦ .idx i.2.val)
  have run := offers (J := fun i : Steps m ↦ J i.1) (A := fun i ↦ A i.1)
    (X := fun i ↦ X i.1) (u := fun i ↦ u i.1) (j := fun i ↦ i.2)
    (I := fun i ↦ I i.1) (c := fun i ↦ c i.1)
    solve (fun i ↦ ready i.1) (fun i ↦ order i.1) (fun i ↦ read i.1)
    (a.fst.seq (arg.pull Sigma.fst)) (a.fst.seq (mask.pull Sigma.fst))
    (a.fst.seq (parts.pull Sigma.fst)) (fun d ↦ a.fst.seq ((code d).pull Sigma.fst)) a.snd
  have size : Binary src (fun i ↦ .idx (m i)) := Act.len arg.snd.snd.snd.fst.fst
  obtain ⟨ys,items,hy⟩ := Procedure.tab
    (p := fun i j ↦ Duo.Offer (J i) (A i) (I i) (c i) j) size run
  have best := Panel.bestCode (c := c) (v := ys) arg.fst arg.snd.snd.snd.snd.snd items
    fun i j ↦ (hy i j).candidate
  exact best.mono fun i _ hb ↦ Duo.combine (hy i) hb

end GroupOptimization.DeltaModularIP.Shared.Terminals.Product

end

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Terminals

open Finset Matrix GroupConstrainedIP Gain Cap DisplayTree
open GroupSFM GroupSFM.Machine Certificates TrimodularIP.Margin
open scoped Classical

namespace Product

variable {E : Encoding} {D g : ℕ}

private def node (E : Encoding) : Encoding := fun n T z ↦
  ∃ (X : Finset (Fin n)) (V : Rational X.card) (Y : Rational Xᶜ.card) (l r : Value),
    T = assemble X V Y ∧ E _ V l ∧ E _ Y r ∧ z = .pair (.mask X) (.pair l r)

private theorem nodePricing (solve : BasePricingAt E D g) : BasePricingAt (node E) D g := by
  apply Base.compile
  intro Ω J ready I c
  let src := fun i ↦ (J i).input (I i) (c i)
  have arg : Binary src src := Binary.arg _ _
  choose X V Y l r eq left right enc using fun i ↦ (ready i).display
  have payload := arg.snd.snd.fst.congr enc
  have bits : Binary src (fun i ↦ Cut.mask (side (X i))) := by
    refine Binary.map arg.fst payload.fst fun _ s ↦ s.len.vec fun _ t j ↦ ?_
    exact ((s.pull t).mem j).neg
  have mat : Binary src (fun i ↦ .integerMatrix (J i).T) := arg.snd.fst.fst
  obtain ⟨L,lc,hl⟩ := Cut.shoreCode false arg.fst mat bits
  obtain ⟨R,rc,hr⟩ := Cut.shoreCode true arg.fst mat bits
  let A := fun i ↦ Cut.glued (side (X i)) {L i with extra := l i} {R i with extra := r i}
  have parts : Binary src (fun i ↦ (A i).input) :=
    bits.pair ((lc.fst.pair payload.snd.fst).pair (rc.fst.pair payload.snd.snd))
  refine optimize (J := J) (A := A) (X := X) solve ?_ (fun i ↦ (ready i).full)
    (fun i ↦ (ready i).order) arg payload.fst parts
  intro i
  exact pair ⟨(hl i).1,(hl i).2.1,(hl i).2.2⟩ ⟨(hr i).1,(hr i).2.1,(hr i).2.2⟩
    (eq i) (ready i).cap (left i) (right i)

private def terminal (E : Encoding) : Encoding := fun n L z ↦ n = 0 ∨ E n L z

private theorem terminalPricing (solve : BasePricingAt E D g) :
    BasePricingAt (terminal E) D g := by
  apply Base.compile
  intro Ω J ready I c
  let src := fun i ↦ (J i).input (I i) (c i)
  have arg : Binary src src := Binary.arg _ _
  have dim : Binary src (fun i ↦ .idx (J i).n) := arg.snd.snd.snd.snd.snd.len
  have pos : Binary src (fun i ↦ .bit (decide (0 < (J i).n))) :=
    Binary.map arg.fst dim fun F n ↦ (Run.zero F).lt n
  refine Procedure.branch pos ?_ ?_
  · obtain ⟨q,d,e,run⟩ := solve
    exact ⟨q,d,e,fun i ↦ run (J i.val) ⟨(ready _).full,(ready _).cap,(ready _).order,
      (ready i.val).display.resolve_left (Nat.ne_of_gt i.property)⟩ (I i.val) (c i.val)⟩
  obtain ⟨q,d,e,run⟩ := regularBase D g
  refine ⟨q,d,e,fun i ↦ run (J i.val)
    ⟨(ready _).full,(ready _).cap,(ready _).order,?_⟩ (I i.val) (c i.val)⟩
  have zero := Nat.eq_zero_of_not_pos i.property
  have eq : rowSpace (J i.val).T = ⊥ := by
    apply eq_bot_iff.mpr
    intro x _
    rw [Submodule.mem_bot]
    funext j
    have hj := j.isLt
    omega
  change rho (rowSpace (J i.val).T) ≤ 1
  rw [eq,rho_bot]

private theorem leaf_choice {F : Encoding} {n : ℕ} {L : Rational n} {z : Value}
    (h : leaf E n L z) : Cut.choice (terminal E) F n L z := by
  rcases h with ⟨zero,eq⟩ | ⟨v,hv,eq⟩
  · exact .inl ⟨.bit false,eq,.inl zero⟩
  exact .inl ⟨v,eq,.inr hv⟩

theorem price (solve : BasePricingAt E D g) (h : ℕ) :
    BasePricingAt (products E h) D g := by
  have stop := terminalPricing solve
  induction h with
  | zero =>
    exact Cut.weaken (fun _ _ _ cap data ↦ ⟨cap,leaf_choice data⟩)
      (Cut.choicePrice _ _ D g stop solve)
  | succ h ih =>
    refine Cut.weaken ?_ (Cut.choicePrice _ _ D g stop (nodePricing ih))
    intro n L z cap data
    refine ⟨cap,?_⟩
    rcases data with one | ⟨X,V,Y,l,r,eq,left,right,enc⟩
    · exact leaf_choice one
    exact .inr ⟨_,enc,X,V,Y,l,r,eq,left,right,rfl⟩

end Product

theorem priceProducts :
    ∀ (E : Gain.Encoding) (h D g : ℕ), 0 < D → Gain.BasePricingAt E D g →
      Gain.BasePricingAt (DisplayTree.products E h) D g := fun _ h _ _ _ solve ↦ Product.price solve h

end GroupOptimization.DeltaModularIP.Shared.Terminals

end

namespace GroupOptimization.DeltaModularIP.Shared.Terminals

open Finset Matrix
open Gain.Reading GroupOptimization.DeltaModularIP.Shared.Flow PortLinks
open scoped Classical

variable {n t f : ℕ}

open private pair from GroupOptimization.DeltaModularIP.Shared.Terminals.TrioPath

private theorem export_row (F : Frame n) (i : Fin n) (z : Fin F.t → ℤ)
    (hz : Simple z) (ok : place (F.sites i) (F.signs i) z) :
    ∃ x ∈ F.terminals i, ∃ y ∈ F.terminals i, z = x - y := by
  have zero : (0 : Fin F.t → ℤ) ∈ F.terminals i := Set.mem_insert _ _
  have sg : Signs (F.signs i) := by
    intro j
    unfold Frame.signs
    split <;> simp
  have mem (j) (h : z j ≠ 0) : F.site i j ∈ F.terminals i := by
    have hj : j ∈ F.sites i := by_contra fun e ↦ h (ok.1 j e)
    exact Set.mem_insert_of_mem _ ⟨j,hj,rfl⟩
  by_cases e : z = 0
  · exact ⟨0,zero,0,zero,by simp [e]⟩
  obtain ⟨v,hv⟩ := Function.ne_iff.mp e
  change z v ≠ 0 at hv
  by_cases two : ∃ w, v ≠ w ∧ z w ≠ 0
  · obtain ⟨w,ne,hw⟩ := two
    rcases pair hz sg ok ne hv hw with eq|eq
    · exact ⟨_,mem v hv,_,mem w hw,eq⟩
    exact ⟨_,mem w hw,_,mem v hv,eq.trans (neg_sub _ _)⟩
  have only (j) (ne : j ≠ v) : z j = 0 := by_contra fun h ↦ two ⟨j,ne.symm,h⟩
  have s := sg v
  have b := (ternary hz).2 v
  rw [abs_eq_max_neg] at s b
  have alt : z v = F.signs i v ∨ z v = -F.signs i v := by omega
  rcases alt with eq|eq
  · refine ⟨_,mem v hv,0,zero,?_⟩
    rw [sub_zero]
    funext j
    by_cases jv : j = v
    · simp [Frame.site,jv,eq]
    simp [Frame.site,jv,only j jv]
  refine ⟨0,zero,_,mem v hv,?_⟩
  rw [zero_sub]
  funext j
  by_cases jv : j = v
  · simp [Frame.site,jv,eq]
  simp [Frame.site,jv,only j jv]

private theorem sign_eq (S : Shore.Family n) (M : Matrix (Fin f) (Fin n) ℤ)
    (P : Matrix (Fin t) (Fin n) ℤ) (B : Fin n → Trio t) (i : Fin n) :
    (make S M P B).signs i = orientation (B i) := by
  funext v
  change Fin t at v
  change (if v ∈ univ.filter (negative (B i)) then (-1 : ℤ) else 1) = orientation (B i) v
  simp [orientation]

theorem describe :
    open Module Function in
    open Binary PortMinor PortMap DisplayTree in
    open Shore in
    open Circuits GroupSFM GroupSFM.Machine GroupConstrainedIP in
    ∀ {n f t q : ℕ} (S : Shore.Family n) (M : Matrix (Fin f) (Fin n) ℤ)
      (P : Matrix (Fin t) (Fin n) ℤ) (B : Fin n → Trio t), Partition S → Layout S M P B →
      LinearIndependent ℚ ((overQ P).fromRows (overQ M)).row →
      bounded B q → (make S M P B).Valid q := by
  intro n f t q S M P B part layout lin bound
  obtain ⟨tu,rows,localData,exports⟩ := layout
  have sg := sign_eq S M P B
  refine ⟨part,rows,tu,lin,fun i ↦ (assign (localData i).1).1,
    fun i ↦ (localData i).2,?_,?_⟩
  · intro i z hz support
    have row (j) := export_row (make S M P B) i (B i j) ((localData i).1.1 j)
      (by rw [sg]; exact (assign (localData i).1).2.2 j)
    rcases exports i z hz support with h|⟨j,h⟩|⟨j,h⟩
    · have e : P *ᵥ z = 0 := funext fun k ↦ Int.cast_eq_zero.mp (congrFun h k)
      exact ⟨0,Set.mem_insert _ _,0,Set.mem_insert _ _,e.trans (sub_self _).symm⟩
    · have e : P *ᵥ z = B i j :=
        funext fun k ↦ Int.cast_injective (α := ℚ) (congrFun h k).symm
      obtain ⟨x,hx,y,hy,d⟩ := row j
      exact ⟨x,hx,y,hy,e.trans d⟩
    have e : P *ᵥ z = -B i j := by
      funext k
      have h' : (B i j k : ℚ) = -((P *ᵥ z) k : ℚ) := congrFun h k
      change (P *ᵥ z) k = -B i j k
      exact_mod_cast (show ((P *ᵥ z) k : ℚ) = -(B i j k : ℚ) by rw [h',neg_neg])
    obtain ⟨x,hx,y,hy,d⟩ := row j
    exact ⟨y,hy,x,hx,e.trans ((congrArg Neg.neg d).trans (neg_sub x y))⟩
  intro m V disj fail
  apply bound V disj
  rintro k ⟨η,sign,ok⟩
  apply fail k
  refine ⟨η,sign,fun i v hv w hw u d ↦ ?_⟩
  rw [sg]
  exact ok i v hv w hw u d

end GroupOptimization.DeltaModularIP.Shared.Terminals

/-! # Returning the explicit private partition, matrices and terminal masks -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Terminals

open Finset Matrix Module Function
open Binary PortMinor PortMap DisplayTree Gain.Reading GroupOptimization.DeltaModularIP.Shared.Flow
open PortLinks Shore
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP
open TrimodularIP.Margin TrimodularIP.Program Certificates

theorem report :
    ∀ q, Process (Shore.signed q) (reported q) := by
  intro q Ω src z n L units dim data ok
  choose side y rep eq using ok
  have again := rep
  choose S p D e f t F A part valid numbered panel simple root pack allowed stack space wing cap dyad input
    using rep
  have arg := (bitData_iff.mp data).congr eq
  have raw := arg.snd.congr input
  have names : Binary src (fun i ↦ lists (A i)) :=
    Binary.map (bitData_iff.mp units) ((bitData_iff.mp dim).pair raw.snd.snd.snd.fst)
      fun _ w ↦ listsCode (A := A) w.fst w.snd
  let frame i := make (S i) (F i).M ((F i).back (A i)) (rows (A i))
  have code : Binary src (fun i ↦ (frame i).encode) :=
    raw.fst.pair (names.pair raw.snd.snd.snd.snd)
  refine bitRun_iff.mpr ((arg.fst.pair (code.pair arg.snd)).result fun i ↦ ?_)
  have layout := layoutOf (S i) (D i) (e i) (F i) (A i) (part i) (valid i) (numbered i)
    (panel i) (simple i) (allowed i)
  have bound : bounded (rows (A i)) q := pairBound (A i) (pack i) fun j ↦ (layout.2.2.1 j).1
  have fr : (frame i).Valid q := describe _ _ _ _ (part i) layout (stack i).1 bound
  have eL : polar (side i) (L i) = (frame i).space := space i
  exact ⟨side i,frame i,y i,fr,eL,by rw [← eL]; exact again i,rfl⟩

end GroupOptimization.DeltaModularIP.Shared.Terminals

end
