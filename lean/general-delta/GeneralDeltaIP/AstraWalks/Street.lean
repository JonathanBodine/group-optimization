import GeneralDeltaIP.AstraWalks.Shortcut

/-! # Turning excursion supports into returns on an injective track list -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Trails
open GeneralDeltaIP.Flow Finset
open scoped Classical

variable {V I U E : Type} {f : I → Dart V} {g : E → Dart U} {a b q : ℕ}

namespace Tour

variable {S : Finset I} {T : Tour f S} {C : Series} {m i j k : ℕ} {R : ℕ → Bool}
  {L : Tracks} {X Y : Finset ℕ}

open Relation

variable {M : Tracks} {D E : Set ℕ} {z : ℕ}


structure Street (T : Tour f S) (M : Tracks) (X : Finset ℕ) (z : ℕ) (D : Set ℕ)
    (C : Series) (m : ℕ) (t : Thread) : Prop where
  valid : ClosedList M C m
  chain : T.Chain C (m+1) t
  start : t.leave 0 ∈ D ∧ t.leave 0 < z
  stop : t.arrive m ∈ D ∧ z ≤ t.arrive m
  runs : ∀ i, 0 < i → i < m → t.arrive i ∈ D ∧ t.leave i ∈ D ∧
    T.Path (M.erase X) D (t.arrive i) (t.leave i)
  root : C 0 = X

private theorem strand {i j : ℕ} (n : 2 ≤ m) (x : ClosedList M C m) (eq : C 0 = X)
    (good : ∀ k < m, ∃ a ∈ C k, ∃ b ∈ C (k+1), T.Contact a b ∧
      (if k = 0 then a = i else a ∈ E) ∧ (if k+1 = m then b = j else b ∈ E))
    (u : i ∈ D ∧ i < z) (v : j ∈ D ∧ z ≤ j) (sub : E ⊆ D)
    (conn : ∀ a ∈ E, ∀ b ∈ E, T.Path (M.erase X) D a b) :
    ∃ t, T.Street M X z D C m t := by
  choose a ha b hb h using good
  let L k := if u : k < m then a k u else b (m-1) (by omega)
  let A k := if u : 0 < k ∧ k ≤ m then b (k-1) (by omega) else a 0 (by omega)
  let t : Thread := ⟨A,L⟩
  have leave (k) (lt : k < m) : t.leave k = a k lt := dite_eq_left lt
  have arr (k) (lt : k < m) : t.arrive (k+1) = b k lt := dite_eq_left ⟨by omega,lt⟩
  have last : t.arrive m = b (m-1) (by omega) := dite_eq_left ⟨by omega,le_rfl⟩
  refine ⟨t,x,⟨?_,?_,?_,?_⟩,?_,?_,?_,eq⟩
  · intro k hk
    constructor
    · cases k with
      | zero => simpa [t,A] using ha 0 (by omega)
      | succ k => rw [arr _ (by omega)]; exact hb _ _
    rcases Nat.le_of_lt_succ hk |>.eq_or_lt with e|e
    · subst k
      have h' := hb (m-1) (by omega)
      rw [Nat.sub_add_cancel (by omega)] at h'
      simpa [t,L] using h'
    rw [leave k e]
    exact ha _ _
  · intro k hk
    rw [leave k (by omega),arr k (by omega)]
    exact (h _ _).1
  · simp [t,A,L,show 0 < m from by omega]
  · rw [Nat.add_sub_cancel,last]
    simp [t,L]
  · have e := (h 0 (by omega)).2.1
    simp only [ite_true] at e
    rwa [leave 0 (by omega),e]
  · have e := (h (m-1) (by omega)).2.2
    rw [ite_eq_left (Nat.sub_add_cancel (by omega))] at e
    rwa [last,e]
  intro k hk km
  have l : t.leave k ∈ E := by
    rw [leave k km]
    simpa only [ite_eq_right hk.ne'] using (h k km).2.1
  have a' : t.arrive k ∈ E := by
    cases k with
    | zero => omega
    | succ k =>
      rw [arr _ (by omega)]
      simpa only [ite_eq_right km.ne] using (h k (by omega)).2.2
  exact ⟨sub a',sub l,conn _ a' _ l⟩

theorem street (o : T.Orderly L) (s : M ⊆ L) (x : X ∈ M) (p : T.Excursion M D X z) :
    ∃ C m t, T.Street M X z D C m t := by
  obtain ⟨b,bx,bz,bd,j,jd,⟨B,y,jb⟩,bc,a,ax,az,ad,i,id,⟨A,w,ia⟩,ac,r⟩ := p
  let E := T.component (M.erase X) D i
  have pre : i ∈ E := ⟨id,ReflTransGen.refl⟩
  have post : j ∈ E := ⟨jd,r⟩
  obtain ⟨C,m,u,first,last,h⟩ := shortcut o ((erase_subset ..).trans s) r w ia y jb
  refine ⟨wrap X C m,m+2,strand (E := E) (by omega) (wrap_valid x u) (wrap_zero ..) ?_
    ⟨ad,az⟩ ⟨bd,bz⟩ (fun _ h ↦ h.1) ?_⟩
  · rintro (_|k) hk
    · rw [wrap_zero,wrap_inner _ _ (Nat.zero_le _),first]
      exact ⟨a,ax,i,ia,ac,by simp,by simpa using pre⟩
    rcases Nat.le_of_lt_succ (Nat.lt_of_succ_lt_succ hk) |>.eq_or_lt with e|e
    · subst k
      rw [wrap_inner _ _ le_rfl,last,show wrap X C m (m+1+1) = X by simp [wrap]]
      exact ⟨j,jb,b,bx,bc.flip,by simpa using post,by simp⟩
    rw [wrap_inner _ _ e.le,wrap_inner _ _ e]
    obtain ⟨a,u,v,b,t,d,c⟩ := h k e
    exact ⟨a,u,b,t,c,by simpa using v,by simpa [show k ≠ m from e.ne] using d⟩
  exact fun _ h _ k ↦ ReflTransGen.trans (Path.reverse h.2) k.2

end Tour
end GroupOptimization.GeneralDeltaIP.AstraWalks.Trails
