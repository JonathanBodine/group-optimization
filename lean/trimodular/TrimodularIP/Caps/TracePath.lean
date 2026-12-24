import TrimodularIP.Caps.Support
import TrimodularIP.Linkage.PathSelection
import TrimodularIP.Linkage.CostEndpoint

/-! # Persistence along generic cost segments, Appendix C.5, Step 2

A change of lift loses some position. At a simple tie all simultaneous
changes have identical displacement, so two changing lifts would have
shared that position before the crossing.
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.Caps

open Circuits Sites Sites.Projection Linkage Matrix Finset Function
open scoped Classical

variable {ι κ τ : Type} [Fintype ι] {n : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ : Fin n → ℤ} {I : Finset ι}
  {p : τ → ι} {u v : τ → Fin n → ℝ} {a b : Form n}

theorem Separate.oneMove (hs : Separate D u) (h : LocalData D F γ I)
    (hu : LiftFamily D I p u) (hv : LiftFamily D I p v)
    (same : ∀ s t, u s ≠ v s → u t ≠ v t → v s - u s = v t - u t)
    {t : τ} (ht : u t ≠ v t) : ∀ s, s ≠ t → v s = u s := by
  have best {i : ι} {x} (hx : x ∈ Lifts D I i) : Best D I 0 i x :=
    ⟨hx,fun _ _ ↦ le_rfl⟩
  obtain ⟨r,hr,hr'⟩ := (best (hv.lifts t)).unit_change (best (hu.lifts t)) h
    (hu.inside t) ht.symm
  intro s hst
  by_contra he
  have eq := congrArg (position D r) (same s t (Ne.symm he) ht)
  rw [map_sub,map_sub,hr,hr'] at eq
  have hn : 0 ≤ position D r (v s) := ((best (hv.lifts s)).mem h).1 r
  exact hs r s t hst ((hu.binary h s r).resolve_left (by linarith)) hr'

/-- Re-establish separation at each interval before invoking the
one-coordinate propagation rule. Ties with no change need no rule. -/
theorem traceSegment (h : LocalData D F γ I) (route : LiftRoute h a b)
    (hu : Selected D I p u a) (hv : Selected D I p v b)
    (Good : (τ → Fin n → ℝ) → Prop) (start : Good u)
    (disjoint : ∀ w f, Generic D f → Selected D I p w f → Good w → Separate D w)
    (propagate : ∀ w z f, Generic D f → Selected D I p z f → Good w →
      ∀ t, (∀ s, s ≠ t → z s = w s) → Good z) : Good v := by
  obtain ⟨k,hk,f,w,c,first,last,cross⟩ := route
  let q (t : τ) : I := ⟨p t,hu.1.inside t⟩
  let z (i : Fin k) (t : τ) := w i (q t)
  have sel (i) : ∃ g, Generic D g ∧ Selected D I p (z i) g :=
    (c.simultaneous hu.1.inside hu.1.distinct (P := 0) (fun _ _ ↦ le_rfl)
      (fun _ _ _ _ _ hx ↦ ⟨hx.1,fun _ _ ↦ le_rfl⟩) i).2
  have next (i j : Fin k) (hij : i.succ = j.castSucc) (hi : Good (z i)) : Good (z j) := by
    by_cases he : z i = z j
    · exact he ▸ hi
    obtain ⟨t,ht⟩ := Function.ne_iff.mp he
    obtain ⟨g,hg,hg'⟩ := sel i
    obtain ⟨l,hl,hl'⟩ := sel j
    have sep := disjoint _ g hg hg' hi
    exact propagate _ _ l hl hl' hi t (sep.oneMove h hg'.1 hl'.1
      (fun s t ↦ (cross i j hij).same (q s) (q t)) ht)
  have all (d : ℕ) (hd : d < k) : Good (z ⟨d,hd⟩) := by
    induction d with
    | zero =>
      have eq : u = z ⟨0,hk⟩ := funext fun t ↦ (first (q t) _).mp (hu.best t)
      exact eq ▸ start
    | succ d ih => exact next ⟨d,by omega⟩ _ rfl (ih (by omega))
  have eq : v = z ⟨k-1,by omega⟩ := funext fun t ↦ (last (q t) _).mp (hv.best t)
  rw [eq]
  exact all _ _

/-- Apply the ordered path construction to the zero objective so that
both endpoint selections can be prescribed without restricting the path. -/
theorem tracePath (h : LocalData D F γ I) (hg : Generic D a) (hu : Selected D I p u a)
    (Good : (τ → Fin n → ℝ) → Prop) (start : Good u)
    (disjoint : ∀ w f, Generic D f → Selected D I p w f → Good w → Separate D w)
    (propagate : ∀ w z f, Generic D f → Selected D I p z f → Good w →
      ∀ t, (∀ s, s ≠ t → z s = w s) → Good z)
    (hg' : Generic D b) (hv : Selected D I p v b) : Good v := by
  have free : Free D I 0 := fun _ _ ↦ le_rfl
  have sim {w : τ → Fin n → ℝ} {g} (gg : Generic D g) (hw : Selected D I p w g) :
      Linkage.Simultaneous D I p w 0 :=
    ⟨⟨hw.1,free,fun _ _ _ ↦ le_rfl⟩,g,gg,hw⟩
  obtain ⟨x,gx,px,hx,ox,ux⟩ := (sim hg hu).endpoint h
  obtain ⟨y,gy,py,hy,oy,vy⟩ := (sim hg' hv).endpoint h
  obtain ⟨c,_,hc,hc',_⟩ := orderedPath h _ x y free gx gy px py hx hy ox oy
  have hf : Free D I c := by
    simpa [Mix] using (hc.2.2.2 1 ⟨zero_le_one,le_rfl⟩).1.free
  obtain ⟨w,hw⟩ := selectLifts h hu.1.inside hu.1.distinct hf
  have z := traceSegment h hc.route ux hw Good start disjoint propagate
  exact traceSegment h hc'.route hw vy Good z disjoint propagate

end GroupOptimization.TrimodularIP.Caps
