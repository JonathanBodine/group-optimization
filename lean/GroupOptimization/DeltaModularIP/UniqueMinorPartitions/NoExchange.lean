import GroupOptimization.DeltaModularIP.Shared.Console.Program
import GroupOptimization.DeltaModularIP.UniqueMinorPartitions.PathsAcrossStrandCutHelpers

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Function Matrix Module
open scoped Classical
open UniqueMinor

namespace UniqueMinor

open Shared

section

variable {R C S T X : Type} [Fintype R] [Fintype X] [Fintype T]
    (P : Data R C S T) (p : BottomEnds R T) (e : X ≃ R)

/-- Relabel the potential, keeping the output and input parameters fixed. -/
private def offsetOn : Signal.Offset X T :=
  fun x z i ↦ p (x ∘ e.symm, z) (e i)

private theorem readOn (A : Matrix R C (ZMod 2)) (x : X → ZMod 2) (c : C) :
    Border.evaluate (fun i ↦ A (e i)) x c = ((x ∘ e.symm) ᵥ* A) c := by
  change (∑ i, x i * A (e i) c) = ∑ j, x (e.symm j) * A j c
  exact Fintype.sum_equiv e _ _ fun i ↦ by rw [e.symm_apply_apply]

private theorem valueOn (x : X → ZMod 2) (z : T → ZMod 2) (a : X → ZMod 2) (c : C) :
    Signal.value (Timed.sub (asTimed P) e id) (offsetOn p e) x z a c =
      ϑ P p (x ∘ e.symm) z c + ((a ∘ e.symm) ᵥ* P.jump) c := by
  change Border.evaluate (fun i ↦ P.A₀ (e i)) x c + (z ᵥ* P.YOut) c +
    Border.evaluate (fun i ↦ P.jump (e i)) (a + offsetOn p e x z) c = _
  rw [readOn, readOn]
  have eq : (a + offsetOn p e x z) ∘ e.symm = a ∘ e.symm + p (x ∘ e.symm, z) := by
    ext i
    simp [offsetOn]
  rw [eq, add_vecMul, Pi.add_apply]
  simp only [ϑ, Pi.add_apply, add_assoc, add_comm, add_left_comm]

/-- The determining equations give a command on the numbered board. It can
be imposed from either end of a schedule. -/
private theorem commandOn [Fintype C] (s : Step P p) :
    Console.action (Timed.sub (asTimed P) e id) (offsetOn p e)
      (fun x z a ↦ s.next (x ∘ e.symm) z (a ∘ e.symm) ∘ e) := by
  apply Console.simultaneous _ _ {i | Sum.inl (e i) ∉ s.determining}
    {c | Sum.inr c ∈ s.determining} _ (Set.toFinite _)
  intro x z a b
  have ok := Classical.choose_spec (s.unique (x ∘ e.symm) z (a ∘ e.symm)).exists
  constructor
  · rintro ⟨hold, read⟩
    have good : StepEquations P p s.determining (x ∘ e.symm) z (a ∘ e.symm) (b ∘ e.symm) := by
      rintro (i|c) hi
      · exact hold (e.symm i) (by simpa using hi)
      · exact (valueOn P p e x z b c).symm.trans (read c hi)
    have eq : b ∘ e.symm = s.next (x ∘ e.symm) z (a ∘ e.symm) :=
      (s.unique _ _ _).unique good ok
    dsimp only
    rw [← eq, Function.comp_assoc, e.symm_comp_self, Function.comp_id]
  · rintro rfl
    constructor
    · intro i hi
      have mem : Sum.inl (e i) ∈ s.determining := by simpa using hi
      have h := ok _ mem
      change s.next _ _ _ (e i) = a (e.symm (e i)) at h
      rwa [e.symm_apply_apply] at h
    · intro c hc
      rw [valueOn, Function.comp_assoc, e.self_comp_symm, Function.comp_id]
      exact ok (.inr c) hc

private theorem actionsOn [Fintype C] (ops : List (Step P p)) :
    Console.action (Timed.sub (asTimed P) e id) (offsetOn p e)
      (fun x z a ↦ runSteps ops (x ∘ e.symm) z (a ∘ e.symm) ∘ e) := by
  induction ops with
  | nil =>
    apply Console.simultaneous _ _ ∅ ∅ _ Set.finite_empty
    intro x z a b
    simp [runSteps, Function.comp_assoc, funext_iff]
  | cons s rest ih =>
    have comp := Console.chain _ _ _ _ (commandOn P p e s) ih
    convert comp using 1
    funext x z a
    simp [Console.thenDo, runSteps, Function.comp_def]

end

private theorem fixedOff {R C S T : Type} [Fintype R] [Fintype T]
    {P : Data R C S T} {p : BottomEnds R T} (ops : List (Step P p)) (i : R)
    (hold : ∀ s ∈ ops, Sum.inl i ∈ s.determining) (x z a) :
    runSteps ops x z a i = a i := by
  induction ops generalizing a with
  | nil => rfl
  | cons s rest ih =>
    exact (ih (fun t ht ↦ hold t (List.mem_cons_of_mem _ ht)) (s.next x z a)).trans
      ((Classical.choose_spec (s.unique x z a).exists) _ (hold s List.mem_cons_self))

/-- Number the sites of a segment consecutively, followed by the optional extra row. -/
private theorem segmentNumbering {R C S T : Type} {P : Data R C S T} (L : InducedPath P)
    (r₀ : Option R) (outside : ∀ r, r₀ = some r → r ∉ Set.range L.site) (a : ℤ) (n : ℕ) :
    ∃ e : Console.Rows (n+1) (↥r₀.toFinset) ≃ ↥(segmentRows L a (a+n) r₀),
      (∀ i, (e (.inl i)).val = L.site (a + i.val)) ∧
      ∀ r, some (e (.inr r)).val = r₀ := by
  let f : Console.Rows (n+1) (↥r₀.toFinset) → ↥(segmentRows L a (a+n) r₀) :=
    Sum.elim (fun i ↦ ⟨L.site (a+i.val), Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨_, Finset.mem_Icc.mpr (by omega), rfl⟩)⟩)
      (fun r ↦ ⟨r.val, Finset.mem_union_right _ r.property⟩)
  have dis (r : ↥r₀.toFinset) : r.val ∉ Set.range L.site :=
    outside _ (Option.mem_toFinset.mp r.property)
  have bij : Bijective f := by
    constructor
    · rintro (i|r) (j|s) eq
      · have h : L.site (a+i.val) = L.site (a+j.val) := congrArg Subtype.val eq
        have := L.sites h
        exact congrArg Sum.inl (Fin.ext (by omega))
      · exact (dis s ⟨_,congrArg Subtype.val eq⟩).elim
      · exact (dis r ⟨_,congrArg Subtype.val eq.symm⟩).elim
      · have h := congrArg Subtype.val eq
        exact congrArg Sum.inr (Subtype.ext h)
    · rintro ⟨x,hx⟩
      rcases Finset.mem_union.mp hx with h|h
      · obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp h
        obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp hj
        refine ⟨.inl ⟨(j-a).toNat,by omega⟩, Subtype.ext ?_⟩
        exact congrArg L.site (show a + ((j-a).toNat : ℤ) = j by omega)
      exact ⟨.inr ⟨x,h⟩,rfl⟩
  refine ⟨Equiv.ofBijective f bij,fun _ ↦ rfl,fun r ↦ ?_⟩
  change some r.val = r₀
  symm
  exact Option.mem_toFinset.mp r.property

end UniqueMinor

/-- Claim D.40 (No exchange). In the proof of Lemma D.39 assume admissible data,
an induced two-way infinite path, a column outside it and optionally an outside row.
No finite interval supports an exchange on all containing segments. -/
theorem noExchange {R C S T : Type} [Fintype S] [Fintype T] (P : Data R C S T)
    (hP : Admissible P) (L : InducedPath P) (b : C) (_outside : b ∉ Set.range L.tie)
    (r₀ : Option R) (_extra : ∀ r, r₀ = some r → r ∉ Set.range L.site) (l r : ℤ) :
    ¬ Exchange L b r₀ (Finset.Icc l r) := by
  obtain ⟨k, no⟩ := Shared.Console.noSwap S T
  rintro ⟨i,hi,j,hj,u,hu,v,hv,ij,uv,exchange⟩
  simp only [Finset.mem_Icc] at hi hj hu hv
  let a := l - k
  let n := (r-l).toNat + 2*k
  have sub : Finset.Icc l r ⊆ Finset.Icc a (a+n) := by
    intro x hx
    simp only [Finset.mem_Icc] at hx ⊢
    unfold a n
    omega
  obtain ⟨p,bottom,ops,fixed,swap⟩ := exchange _ _ sub
  obtain ⟨e,site,extra⟩ := segmentNumbering L r₀ _extra a n
  let Q := P.restrict (segmentRows L a (a+n) r₀) (segmentCols L a (a+n) b)
  let B := Shared.Timed.sub (asTimed Q) e id
  let q : Fin n → ↥(segmentCols L a (a+n) b) := fun t ↦
    ⟨L.tie (a+t.val), Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨_,Finset.mem_Ico.mpr (by omega),rfl⟩)⟩
  have valid : Shared.Timed.admissible B :=
    Shared.Timed.restrict (asTimed P) (Subtype.val ∘ e) Subtype.val
      (admissibleTimed P hP)
  have road : Shared.Timed.path (Shared.Console.road B q) := by
    intro x y
    change P.jump (e (.inl x)).val (L.tie (a+y.val)) = _
    rw [site]
    have edge := L.induced (a+x.val) (a+y.val)
    simp only [Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
    split
    · exact edge.mpr (by omega)
    · exact (show ∀ z : ZMod 2, z ≠ 1 → z = 0 by decide) _ (fun h ↦ by
        have := edge.mp h
        omega)
  have start : Shared.Console.start B q = offsetOn p e := by
    funext x z t
    have h := bottom (x ∘ e.symm) z
    rcases t with t | t
    · let w := fun j ↦ Shared.Border.evaluate B.base x (q j) + (z ⬝ᵥ B.feed (q j))
      change Shared.Signal.integrate w t = p (x ∘ e.symm,z) (e (.inl t))
      induction t using Fin.induction with
      | zero =>
        rw [(Shared.Signal.integrateStep w).1]
        exact (h.1 _ (by simp [site])).symm
      | succ t ih =>
        have diff := h.2.2 (a+t.val) (Finset.mem_Ico.mpr (by omega))
          (e (.inl t.castSucc)) (e (.inl t.succ)) (by simp [site]) (by simp [site,add_assoc])
        have next := (Shared.Signal.integrateStep w).2 t
        rw [ih] at next
        apply add_left_cancel (a := p (x ∘ e.symm,z) (e (.inl t.castSucc)))
        rw [next,diff]
        change Shared.Border.evaluate (fun r ↦ Q.A₀ (e r)) x (q t) + _ = _
        rw [readOn]
        rfl
    · exact (h.2.1 _ (extra t)).symm
  let pos (x : ℤ) (lo : l ≤ x) (hi : x ≤ r) : Fin (n+1) :=
    ⟨(x-a).toNat, by unfold a n; omega⟩
  have atPos (x : ℤ) (lo : l ≤ x) (hi : x ≤ r) :
      (e (.inl (pos x lo hi))).val = L.site x := by
    rw [site]
    congr 1
    simp only [pos,a]
    omega
  apply no B q valid road (pos l le_rfl (hi.1.trans hi.2)) (pos r (hi.1.trans hi.2) le_rfl)
    (pos i hi.1 hi.2) (pos j hj.1 hj.2) (pos u hu.1 hu.2) (pos v hv.1 hv.2)
  · unfold Shared.Console.room
    simp only [pos,a,n]
    omega
  · unfold Shared.Console.occupied
    simp only [Fin.le_def,Fin.lt_def,pos,a]
    omega
  · unfold Shared.Console.occupied
    simp only [Fin.le_def,Fin.lt_def,pos,a]
    omega
  rw [start]
  refine ⟨_,actionsOn Q p e ops,?_⟩
  intro x z old
  obtain ⟨keep,left,right⟩ := swap (x ∘ e.symm) z (old ∘ e.symm)
  constructor
  · funext t
    exact (keep _ (extra t)).trans (congrArg old (e.symm_apply_apply _))
  intro _
  refine ⟨(left _ _ (atPos u hu.1 hu.2) (atPos j hj.1 hj.2)).trans
    (congrArg old (e.symm_apply_apply _)), (right _ _ (atPos v hv.1 hv.2) (atPos i hi.1 hi.2)).trans
    (congrArg old (e.symm_apply_apply _)), ?_⟩
  intro t out
  refine (fixedOff ops (e (.inl t)) ?_ (x ∘ e.symm) z (old ∘ e.symm)).trans
    (congrArg old (e.symm_apply_apply _))
  intro s hs
  apply (fixed s hs).2
  · rintro ⟨w,hw,eq⟩
    rw [site] at eq
    have := L.sites eq
    simp only [Finset.mem_coe,Finset.mem_Icc] at hw
    simp only [Fin.lt_def,pos,a] at out
    unfold a at this
    omega
  · intro eq
    exact _extra _ eq.symm ⟨_,(site _).symm⟩

end GroupOptimization.DeltaModularIP
end
