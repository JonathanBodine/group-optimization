import GeneralDeltaChallenges.AstraDiskContract
import GeneralDeltaIP.GridRead.Results
import GeneralDeltaIP.TrackPull.Results
import GeneralDeltaIP.TrackLift.Results

/-! # D.5. Contraction and lifting a partial partition through subdivision -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Relations Subdivision Tracks Function
open scoped Classical

variable {K E I H V W : Type} [Field K]
  {a z : E → V} {l r : I → W} {q : V → Option W} {D : E → ℕ}
  {c : (e : E) → Fin (D e + 1)}


open Matrix Finset

lemma tiedConstant {S : Set V} (hs : BoxGrid.Tied a z S) {X : Type} (x : V → X)
    (he : ∀ e, a e ∈ S → z e ∈ S → x (a e) = x (z e)) :
    ∀ u ∈ S, ∀ v ∈ S, x u = x v := by
  intro u hu v hv
  have h := hs (fun i ↦ if x i = x u then 1 else 0)
    (fun e ha hz ↦ by rw [he e ha hz]) u hu v hv
  by_contra hn
  simp [Ne.symm hn] at h

lemma sumAggregate [Fintype V] [Fintype W] (p : V → W) (N : Matrix H V K) (u : W → K) :
    aggregate p N *ᵥ u = N *ᵥ (u ∘ p) := by
  ext i
  change aggregate p N i ⬝ᵥ u = N i ⬝ᵥ (u ∘ p)
  simp only [dotProduct, aggregate,Matrix.of_apply,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun v _ ↦ ?_
  rw [sum_eq_single_of_mem (p v) (mem_univ _)]
  · simp
  intro w _ ne
  simp [ne.symm]

/-- The general-field version of Switch.contract. Instead of reversing an
edge using characteristic two, record the actual orientation chosen. -/
theorem contractReadings : ContractReadings := by
  intro K E I H V W _ _ _ a z l r p N h
  constructor
  · intro i
    simpa [Matrix.mulVec,dotProduct] using congrFun (sumAggregate p N (fun _ ↦ 1)) i
  have edges (i) : ∃ e, (p (a e) = l i ∧ p (z e) = r i) ∨
      (p (a e) = r i ∧ p (z e) = l i) := h.edges i
  choose f hf using edges
  have hinj : Injective f := by
    intro i j eq
    apply h.simple.2
    have hi := hf i
    rw [eq] at hi
    rcases hi with ⟨s,t⟩|⟨s,t⟩ <;> rcases hf j with ⟨u,v⟩|⟨u,v⟩
    · exact .inl ⟨s.symm.trans u,t.symm.trans v⟩
    · exact .inr ⟨s.symm.trans u,t.symm.trans v⟩
    · exact .inr ⟨t.symm.trans v,s.symm.trans u⟩
    · exact .inl ⟨t.symm.trans v,s.symm.trans u⟩
  refine ⟨f,hinj,hf,?_⟩
  intro U X
  let P : Set (E ⊕ H) := Sum.inl '' {e | p (a e) = p (z e)}
  let g : I ⊕ H → E ⊕ H := Sum.map f id
  have off (k) : g k ∉ P := by
    rintro ⟨e,he,eq⟩
    cases k with
    | inr i => exact Sum.inl_ne_inr eq
    | inl j =>
      have same : e = f j := Sum.inl.inj eq
      subst e
      apply h.simple.1 j
      rcases hf j with ⟨s,t⟩|⟨s,t⟩
      · exact s.symm.trans (Eq.trans he t)
      · exact t.symm.trans (Eq.trans (Eq.symm he) s)
  have eval (u : W → K) :
      Sum.elim (diff K a z (u ∘ p)) (N *ᵥ (u ∘ p)) ∘ g =
      Sum.elim (diff K (p ∘ a ∘ f) (p ∘ z ∘ f) u) (aggregate p N *ᵥ u) := by
    rw [sumAggregate]
    funext k
    cases k <;> rfl
  suffices he : Grid.pinRead U P g = X from
    ⟨he,(Grid.readMinor _ _).mpr ⟨P,g,hinj.sumMap injective_id,off,he⟩⟩
  ext w
  rw [Grid.mem_pinRead]
  constructor
  · rintro ⟨_,⟨x,rfl⟩,pin,rfl⟩
    choose v back using h.onto
    let u := x ∘ v
    have eq : x = u ∘ p := by
      funext b
      refine tiedConstant (h.cells (p b)) x ?_ b rfl _ (back _)
      intro e ha hz
      have same : p (a e) = p (z e) := (show p (a e) = p b from ha).trans
        (show p (z e) = p b from hz).symm
      exact (sub_eq_zero.mp (show x (z e) - x (a e) = 0 from pin _ ⟨e,same,rfl⟩)).symm
    exact ⟨u,by rw [eq]; exact (eval u).symm⟩
  · rintro ⟨u,rfl⟩
    refine ⟨_,⟨u ∘ p,rfl⟩,?_,eval u⟩
    rintro _ ⟨e,he,rfl⟩
    exact sub_eq_zero.mpr (congrArg u (Eq.symm he))


private lemma pulledEnds (a z : E → V) (D : E → ℕ) (c : (e : E) → Fin (D e + 1))
    (e : E) (j : Fin (D e + 1)) :
    pull a z D c (source a D ⟨e,j⟩) = (if j ≤ c e then a e else z e) ∧
    pull a z D c (target z D ⟨e,j⟩) = (if j < c e then a e else z e) := by
  constructor
  · cases j using Fin.cases with
    | zero => simp [source,pull]
    | succ j => simp [source,pull,Fin.le_def]
  · cases j using Fin.lastCases with
    | last => simp [target,pull,not_lt_of_ge (Fin.le_last (c e))]
    | cast j => simp [target,pull,Fin.lt_def]

private lemma covEnds (a z : E → V) (D : E → ℕ) (q : V → Option W) (e : E)
    (j : Fin (D e + 1)) (h : q (a e) ≠ none ∧ q (z e) ≠ none) :
    Covered a z D q (source a D ⟨e,j⟩) ∧ Covered a z D q (target z D ⟨e,j⟩) := by
  constructor
  · cases j using Fin.cases <;> simp [source,Covered,h]
  · cases j using Fin.lastCases <;> simp [target,Covered,h]

private lemma liftTiedPartial (w : W) (h : BoxGrid.Tied a z (q ⁻¹' {some w})) :
    BoxGrid.Tied (source a D) (target z D) (assign a z D q c ⁻¹' {some w}) := by
  let p := pull a z D c
  let S := assign a z D q c ⁻¹' {some w}
  let B := p ⁻¹' (q ⁻¹' {some w})
  have spec (v : Nodes V D) : v ∈ S ↔ Covered a z D q v ∧ v ∈ B := by
    change assign _ _ _ _ _ _ = some w ↔ _ ∧ q (p v) = some w
    unfold assign
    by_cases h : Covered a z D q v <;> simp [h,p]
  have ht : BoxGrid.Tied (source a D) (target z D) B :=
    (liftParts _ _ _ _ _ (pullCollapse a z D c)).1 _ h
  intro u hu
  let f : Nodes V D → Nodes V D := fun x ↦ if Covered a z D q x then x else Sum.inl (p x)
  have fix (x) (hx : Covered a z D q x) : f x = x := ite_eq_left hx
  have agree (e : Steps D) (hs : source a D e ∈ B) (ht : target z D e ∈ B) :
      (u ∘ f) (source a D e) = (u ∘ f) (target z D e) := by
    obtain ⟨e,j⟩ := e
    by_cases he : q (a e) ≠ none ∧ q (z e) ≠ none
    · obtain ⟨h₁,h₂⟩ := covEnds a z D q e j he
      rw [Function.comp_apply, Function.comp_apply, fix _ h₁, fix _ h₂]
      exact hu _ ((spec _).mpr ⟨h₁,hs⟩) ((spec _).mpr ⟨h₂,ht⟩)
    · have h₁ : f (source a D ⟨e,j⟩) = Sum.inl (p (source a D ⟨e,j⟩)) := by
        cases j using Fin.cases <;> simp [f,source,Covered,he,p,pull]
      have h₂ : f (target z D ⟨e,j⟩) = Sum.inl (p (target z D ⟨e,j⟩)) := by
        cases j using Fin.lastCases <;> simp [f,target,Covered,he,p,pull]
      rw [Function.comp_apply, Function.comp_apply, h₁,h₂]
      have hsame : p (source a D ⟨e,j⟩) = p (target z D ⟨e,j⟩) := by
        change q (p _) = some w at hs ht
        unfold p at hs ht ⊢
        rw [(pulledEnds a z D c e j).1] at hs ⊢
        rw [(pulledEnds a z D c e j).2] at ht ⊢
        split_ifs at hs ht ⊢ <;> first | rfl | exact (he ⟨by simp_all,by simp_all⟩).elim
      rw [hsame]
  intro x hx y hy
  obtain ⟨cx,bx⟩ := (spec x).mp hx
  obtain ⟨cy,by'⟩ := (spec y).mp hy
  simpa only [Function.comp_apply,fix x cx,fix y cy] using ht (u ∘ f) agree x bx y by'

theorem contractPaths : ContractPaths := by
  intro E I V W a z l r D q c h
  have bridge (e : E) (v w : W) (ha : q (a e) = some v) (hz : q (z e) = some w) :
      let s := (⟨e,c e⟩ : Steps D)
      assign a z D q c (source a D s) = some v ∧ assign a z D q c (target z D s) = some w := by
    obtain ⟨h₁,h₂⟩ := covEnds a z D q e (c e) (by simp [ha,hz])
    obtain ⟨h₃,h₄⟩ := pulledEnds a z D c e (c e)
    simp [assign,h₁,h₂,h₃,h₄,ha,hz]
  have hs : Admissible (source a D) (target z D) l r (assign a z D q c) := by
    refine ⟨fun w ↦ ?_,fun w ↦ liftTiedPartial w (h.2.1 w),fun i ↦ ?_⟩
    · obtain ⟨v,hv⟩ := h.1 w
      exact ⟨.inl v, by simp [assign,Covered,pull,hv]⟩
    · obtain ⟨e,⟨ha,hz⟩|⟨ha,hz⟩⟩ := h.2.2 i
      · exact ⟨⟨e,c e⟩,Or.inl (bridge e _ _ ha hz)⟩
      · exact ⟨⟨e,c e⟩,Or.inr (bridge e _ _ ha hz)⟩
  refine ⟨hs,fun ht hd ↦ ?_⟩
  have he (x) : ∃ w, assign a z D q c x = some w := by
    have hc : Covered a z D q x := by
      cases x <;> simp [Covered,ht]
    rw [assign,ite_eq_left hc]
    exact Option.ne_none_iff_exists'.mp (ht _)
  choose u hu using he
  have hp (w) : u ⁻¹' {w} = assign a z D q c ⁻¹' {some w} := by
    ext i; simp [hu]
  refine ⟨u,⟨fun w ↦ ?_,fun w ↦ ?_,hd,fun i ↦ ?_⟩,hu⟩
  · obtain ⟨x,hx⟩ := hs.1 w
    exact ⟨x,Option.some.inj ((hu x).symm.trans hx)⟩
  · rw [hp]; exact hs.2.1 w
  · rw [hp,hp]; exact hs.2.2 i

theorem contractGrid : ContractGrid := ⟨contractReadings,contractPaths⟩

end GroupOptimization.GeneralDeltaIP.Astra.Disk
