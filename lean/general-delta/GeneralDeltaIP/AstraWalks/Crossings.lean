import GeneralDeltaIP.AstraWalks.TrackFrame

/-! # Consecutive chains implement all endpoint permutations -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Trails
open GeneralDeltaIP.Flow Finset
open scoped Classical

variable {V I U E : Type} {f : I → Dart V} {g : E → Dart U} {a b q : ℕ}


namespace Tour

variable {S : Finset I} {T : Tour f S} {L : Tracks} {m : ℕ}

structure Crossings (D : Frame T (Fin m)) where
  band : ℕ → Fin m → Finset ℕ
  inside : ∀ d ≤ m.choose 2, ∀ i, (band d i).Nonempty ∧ band d i ⊆ D.track i
  sequence : ∀ d < m.choose 2, ∀ i, Precedes (D.read i) (band d i) (band (d+1) i)
  cross : ∀ d ≤ m.choose 2, ∀ i j : Fin m, j.val = i.val+1 →
    ∃ x : Fin m → ℕ, (∀ k, x k ∈ band d k) ∧ T.potential (D.read i) (x i) = T.potential (D.read j) (x j)

namespace Crossings

variable {D : Frame T (Fin m)} (B : Crossings D)
include B

theorem perform {π : Equiv.Perm (Fin m)} {d : ℕ} (h : Wiring.Program π d) (le : d ≤ m.choose 2) :
    ∃ x : Fin m → ℕ, (∀ k, x k ∈ B.band d k) ∧ D.Route π x := by
  induction h with
  | empty =>
    choose x hx using fun i ↦ (B.inside 0 le i).1
    exact ⟨x,hx,Frame.straight (fun i ↦ (B.inside _ le i).2 (hx i))⟩
  | @swap π d _ i j adj ih =>
    obtain ⟨x,hx,p⟩ := ih (by omega)
    obtain ⟨y,hy,e⟩ := B.cross _ le i j adj
    refine ⟨y,hy,(p.extend ?_ ?_ ?_).exchange i j e⟩
    · exact fun k ↦ (B.inside d (by omega) k).2 (hx k)
    · exact fun k ↦ (B.inside _ le k).2 (hy k)
    exact fun k ↦ (B.sequence d le k _ (hx k) _ (hy k)).weak

theorem all_routes (π : Equiv.Perm (Fin m)) : D.Route π D.endAt := by
  obtain ⟨d,u,h⟩ := Wiring.compile π
  have le := u.trans (Wiring.initial π)
  obtain ⟨x,hx,p⟩ := B.perform h le
  have v : D.Valid x := fun i ↦ (B.inside _ le i).2 (hx i)
  exact p.extend v D.right (fun i ↦ (limits (v i) (D.read i)).2)

end Crossings

theorem makeFrame (o : T.Orderly L) (C : Series) (u : Distinct L C m)
    {J : Type} [Fintype J] (t : J → Thread) (p : T.Parallel C m t)
    (many : m.choose 2+2 ≤ Fintype.card J) (pos : 0 < m) :
    ∃ D : Frame T (Fin m), Nonempty (Crossings D) := by
  obtain ⟨R,h₀,h⟩ := reading o C m (fun i lt ↦
    ⟨u.1 i (by omega),u.1 _ lt,u.2.ne (show i < m from by omega) lt (Nat.ne_of_lt (by omega))⟩)
  let D : Frame T (Fin m) := ⟨fun i ↦ C i,fun i ↦ R i,fun i ↦ o.layout.ok _ (u.1 i i.isLt),
    fun i j ne ↦ o.layout.sep _ (u.1 i i.isLt) _ (u.1 j j.isLt)
      (fun e ↦ ne (Fin.ext (u.2 i.isLt j.isLt e)))⟩
  obtain ⟨z,hz⟩ := orderBy rfl _ (p.start_inj pos)
  let index (d : ℕ) := z ⟨d % Fintype.card J,Nat.mod_lt _ (by omega)⟩
  let band (d : ℕ) (i : Fin m) := (t (index d)).span i
  refine ⟨D,⟨⟨band,?_,?_,?_⟩⟩⟩
  · exact fun d _ i ↦ ⟨⟨_,(t (index d)).arr i⟩,(p.valid _).span_inside (D.basic i).2.2 i.isLt⟩
  · intro d lt i
    refine p.order h h₀ (hz ?_) i.isLt
    change d % Fintype.card J < (d+1) % Fintype.card J
    rw [Nat.mod_eq_of_lt (by omega : d < Fintype.card J),
      Nat.mod_eq_of_lt (by omega : d+1 < Fintype.card J)]
    omega
  intro d _ i j adj
  let w := t (index d)
  let x (k : Fin m) := if k = i then w.leave i else w.arrive k
  have diff : j ≠ i := by omega
  have lt : i.val+1 < m := adj ▸ j.isLt
  have link : T.Contact (w.leave i) (w.arrive j) := by
    rw [adj]
    exact (p.valid _).link _ lt
  refine ⟨x,?_,?_⟩
  · intro k
    unfold x
    split
    next e => subst k; exact w.dep _
    exact w.arr _
  have hh : T.Compatible (C i) (C j) (R i) (R j) := by rw [adj]; exact h _ lt
  have eq := hh.1 _ ((p.valid (index d)).points i i.isLt).2 _
    ((p.valid (index d)).points j j.isLt).1 link
  simp only [potential,x,ite_true,ite_eq_right_iff.mpr (fun h ↦ (diff h).elim)]
  exact congrArg atom eq

end Tour
end GroupOptimization.GeneralDeltaIP.AstraWalks.Trails
