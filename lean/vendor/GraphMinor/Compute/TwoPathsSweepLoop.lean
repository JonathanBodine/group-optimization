-- Trimmed from upstream commit 6b9cb9dd for this release.
module

public import GraphMinor.Compute.TwoPathsSweep
public import GraphMinor.HP25.Web

/-!
# The sweep over all components of `H - C`

`sweepProg` runs, for each vertex `v` in turn, the search of `TwoPathsSearch.lean` from `v` (when
`v` is free and not yet reached) and then the scan of the new segment of the queue
(`TwoPathsSweep.lean`). Each segment is one component of `H - C` (`seg_reach`), so at the end
either a pair was found (`PairOK`), or no component has two attachments that are apart
(`NoComp`).

The time of one round depends on the size of the component, so the rounds are counted with a
potential (`forUp_pot`): `38` per vertex in the queue and `119` per adjacency entry of a vertex in
the queue. The whole sweep takes `O(n + m)` steps.
-/

@[expose] public section

namespace GraphMinor.Compute.TwoPaths

open SimpleGraph GraphMinor.HP25

variable {n : ℕ}

/-! ### A counting loop with a potential -/

/-- **A counting loop with a potential.** Each round costs at most `B` plus the rise of the
potential `Φ`. -/
theorem forUp_pot {w : ℕ} (I : ℕ → State → Prop) (Φ : State → ℕ) (N B : ℕ) {r_i : Reg}
    {hi : Expr} {body : Cmd} (hw : 1 < 2 ^ w) (hN : N < 2 ^ w)
    (hhi : ∀ i ≤ N, ∀ s, I i s → s.regs r_i = i ∧ hi.eval w s = some N)
    (hbody : ∀ i < N, ∀ s, I i s → ∃ s' t, Exec w body s s' t ∧
      t + Φ s ≤ B + Φ (s'.setReg r_i (i + 1)) ∧ I (i + 1) (s'.setReg r_i (i + 1)) ∧
      s'.regs r_i = i) :
    ∀ i₀ ≤ N, ∀ s, I i₀ s → ∃ s' t, Exec w (forUp r_i hi body) s s' t ∧
      t + Φ s ≤ (hi.cost + 2) + (N - i₀) * (hi.cost + 6 + B) + Φ s' ∧ I N s' := by
  intro i₀ hi₀
  induction hd : N - i₀ generalizing i₀ with
  | zero =>
    have : i₀ = N := by omega
    subst this
    intro s hs
    obtain ⟨hreg, hev⟩ := hhi i₀ le_rfl s hs
    have hcond : (Expr.op .lt (.reg r_i) hi).eval w s = some 0 := by
      simp [Expr.eval, BinOp.eval, BinOp.raw, checkWord, hreg, hev, hN, show 0 < 2 ^ w by omega]
    refine ⟨s, _, .while_false hcond, ?_, hs⟩
    simp only [Expr.cost]; omega
  | succ d ih =>
    intro s hs
    obtain ⟨hreg, hev⟩ := hhi i₀ hi₀ s hs
    have hlt : i₀ < N := by omega
    have hcond : (Expr.op .lt (.reg r_i) hi).eval w s = some 1 := by
      simp [Expr.eval, BinOp.eval, BinOp.raw, checkWord, hreg, hev, hN, hlt,
        show i₀ < 2 ^ w by omega, hw]
    obtain ⟨s₁, t₁, hex₁, ht₁, hI₁, hreg₁⟩ := hbody i₀ hlt s hs
    have hinc : (Expr.op .add (.reg r_i) (.const 1)).eval w s₁ = some (i₀ + 1) := by
      simp [Expr.eval, BinOp.eval, BinOp.raw, checkWord, hreg₁, show i₀ < 2 ^ w by omega, hw,
        show i₀ + 1 < 2 ^ w by omega]
    have hstep : Exec w (.seq body (.assign r_i (.op .add (.reg r_i) (.const 1)))) s
        (s₁.setReg r_i (i₀ + 1)) (t₁ + 4) := .seq hex₁ (.assign hinc)
    obtain ⟨s₂, t₂, hex₂, ht₂, hI₂⟩ := ih (i₀ + 1) (by omega) (by omega) _ hI₁
    refine ⟨s₂, _, .while_true hcond (by omega) hstep hex₂, ?_, hI₂⟩
    rw [Nat.add_mul, Nat.one_mul]
    simp only [Expr.cost] at ht₂ ⊢
    omega

/-! ### Walks off the cycle -/

theorem reachable_restrict_of_walk {H : SimpleGraph (Fin n)} {S : Set (Fin n)} :
    ∀ {a b : Fin n} (W : H.Walk a b), (∀ z ∈ W.support, z ∈ S) → (restrict H S).Reachable a b
  | _, _, .nil, _ => Reachable.refl _
  | _, _, .cons h W, hW => by
    refine Reachable.trans ?_ (reachable_restrict_of_walk W fun z hz =>
      hW z (List.mem_cons_of_mem _ hz))
    exact Adj.reachable ⟨h, hW _ (List.mem_cons_self), hW _ (List.mem_cons_of_mem _
      W.start_mem_support)⟩

theorem exists_walk_of_reachable_restrict {H : SimpleGraph (Fin n)} {S : Set (Fin n)} {a b : Fin n}
    (h : (restrict H S).Reachable a b) (ha : a ∈ S) :
    ∃ W : H.Walk a b, ∀ z ∈ W.support, z ∈ S := by
  obtain ⟨W⟩ := h
  induction W with
  | nil => exact ⟨.nil, by simpa using ha⟩
  | cons hadj W ih =>
    obtain ⟨W', hW'⟩ := ih hadj.2.2
    refine ⟨.cons hadj.1 W', fun z hz => ?_⟩
    rcases List.mem_cons.mp hz with rfl | hz
    · exact ha
    · exact hW' z hz


/-! ### Facts about the search state -/

/-- The invariant of the search only looks at registers `60..70` and arrays `60, 61, 62`. -/
theorem SInv.transfer {G : SimpleGraph (Fin n)} {L0 : Fin n → ℕ} {src : List ℕ} {s₀ s s' : State}
    {items : List ℕ} {h : ℕ} (hs : SInv G L0 src s₀ items h s)
    (hr : ∀ r, 60 ≤ r → r < 71 → s'.regs r = s.regs r)
    (ha : ∀ a, a = aLab ∨ a = aPar ∨ a = aQue → s'.arrs a = s.arrs a) :
    SInv G L0 src s' items h s' := by
  obtain ⟨-, hq, hnd, hlt, hfree, hlab, ⟨p, hpar, hpok⟩, hcl, hhit, hsrcs⟩ := hs
  refine ⟨⟨fun _ _ => rfl, fun _ _ _ _ => rfl⟩, ?_, hnd, hlt, hfree,
    by rw [ha _ (Or.inl rfl)]; exact hlab, ⟨p, by rw [ha _ (Or.inr (Or.inl rfl))]; exact hpar,
      hpok⟩, hcl, by rw [hr _ (by decide) (by decide), hr _ (by decide) (by decide)]; exact hhit,
    hsrcs⟩
  exact hq.of_eq (ha _ (Or.inr (Or.inr rfl))) (hr _ (by decide) (by decide))
    (hr _ (by decide) (by decide))

/-- The labels of the sweep: `2` on the cycle, `0` elsewhere. -/
def labT (T : List (Fin n)) (x : Fin n) : ℕ := if x ∈ T then 2 else 0

theorem labT_eq_zero {T : List (Fin n)} {x : Fin n} : labT T x = 0 ↔ x ∉ T := by
  unfold labT; split_ifs with h <;> simp [h]

/-- **The root of a new vertex.** A vertex that the search reached after the old reached set
`items` (closed, and containing every old source) was reached from a new source, through vertices
off `T`. -/
theorem seg_root {H : SimpleGraph (Fin n)} {T : List (Fin n)} {src src' items extra : List ℕ}
    {p : Fin n → ℕ} (hp : ParentOK H src' (items ++ extra) p)
    (hfree : ∀ x : Fin n, x.1 ∈ items ++ extra → labT T x = 0)
    (hcl : ∀ u : Fin n, u.1 ∈ items → ∀ v, H.Adj u v → labT T v ≠ 0 ∨ v.1 ∈ items)
    (hsrcs : ∀ x : Fin n, x.1 ∈ src → labT T x = 0 → x.1 ∈ items)
    (hnd : (items ++ extra).Nodup) (x : Fin n) (hx : x.1 ∈ extra) :
    ∃ r : Fin n, r.1 ∈ src' ∧ r.1 ∉ src ∧ (restrict H {v | v ∉ T}).Reachable r x := by
  have hxm : x.1 ∈ items ++ extra := List.mem_append_right _ hx
  obtain ⟨r, W, -, hr, hsupp, -, -⟩ :=
    exists_walk_of_parentOK hp ((items ++ extra).idxOf x.1 + 1) x hxm (by omega)
  have hoffW : ∀ z ∈ W.support, z ∈ {v : Fin n | v ∉ T} := fun z hz =>
    labT_eq_zero.1 (hfree z (hsupp z hz).1)
  refine ⟨r, hr, fun hrs => ?_, reachable_restrict_of_walk W hoffW⟩
  have hri : r.1 ∈ items := hsrcs r hrs (hfree r (hsupp r W.start_mem_support).1)
  have hxi : x.1 ∈ items := mem_of_walk_closed hcl W hri (fun z hz => hfree z (hsupp z hz).1)
  exact List.disjoint_of_nodup_append hnd hxi hx

theorem popDeg_queue {lists : Fin n → List ℕ} {items : List ℕ} {h : ℕ} {s : State}
    (hq : IsQueueHistory aQue rHead rTail n items h s) :
    popDeg lists (s.arrs aQue) items.length = popDeg lists items items.length := by
  obtain ⟨hlen, hle, -, -, -, hel⟩ := hq
  unfold popDeg
  congr 2
  apply List.ext_getElem (by simp; omega)
  intro i h₁ h₂
  simp only [List.getElem_take]
  exact hel i (by simpa using h₂)


theorem popDeg_append_length (lists : Fin n → List ℕ) (items e : List ℕ) :
    popDeg lists (items ++ e) items.length = popDeg lists items items.length := by
  simp [popDeg]

theorem SFrame.keeps {s₀ s : State} (h : SFrame s₀ s) :
    Keeps [60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70] [aLab, aPar, aQue] s₀ s := by
  refine ⟨fun r hr => h.1 r ?_, fun a ha => h.2 a (fun e => ha (by simp [e]))
    (fun e => ha (by simp [e])) (fun e => ha (by simp [e]))⟩
  by_contra hc
  simp only [not_or, not_lt, not_le] at hc
  obtain ⟨h1, h2⟩ := hc
  apply hr
  interval_cases r <;> simp

/-! ### One round of the sweep -/



/-! ### The sweep -/

end GraphMinor.Compute.TwoPaths
