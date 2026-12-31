import GeneralDeltaChallenges.LaminarSplits

/-! # Two incident groups cannot both distinguish the same triple -/

namespace GroupOptimization.GeneralDeltaIP.Laminar

open Relations
open scoped Classical

namespace IncidentProof

variable {I J : Type} {A B C : Set I} {R S T : Set J} {P : Set (Set I)}
    {f g : J → Bits I} {i j : J} {x y z : I}

private theorem eitherBit {a b : ZMod 2} (h : a ≠ b) (t : ZMod 2) :
    a = t ∨ b = t :=
  (by decide : ∀ a b t : ZMod 2, a ≠ b → a = t ∨ b = t) a b t h

private def isolates (f : J → Bits I) (S : Set J) (x y z : I) :=
  ∃ i ∈ S, f i x ≠ f i y ∧ f i y = f i z

private theorem reverse (h : isolates f S x y z) : isolates f S x z y := by
  obtain ⟨i, hi, diff, eq⟩ := h
  exact ⟨i, hi, eq ▸ diff, eq.symm⟩

private theorem isolate_pair (h : distinguish f S x y) (z : I) :
    isolates f S x y z ∨ isolates f S y x z := by
  obtain ⟨i, hi, diff⟩ := h
  rcases eitherBit diff (f i z) with eq | eq
  · exact .inr ⟨i, hi, diff.symm, eq⟩
  exact .inl ⟨i, hi, diff, eq⟩

private theorem common_slot
    (sxy : distinguish f S x y) (sxz : distinguish f S x z) (syz : distinguish f S y z)
    (txy : distinguish f T x y) (txz : distinguish f T x z) (tyz : distinguish f T y z) :
    (isolates f S x y z ∧ isolates f T x y z) ∨
    (isolates f S y x z ∧ isolates f T y x z) ∨
    (isolates f S z x y ∧ isolates f T z x y) := by
  have s₁ := isolate_pair sxy z
  have s₂ := (isolate_pair sxz y).imp_left reverse
  have s₃ := (isolate_pair syz x).imp reverse reverse
  have t₁ := isolate_pair txy z
  have t₂ := (isolate_pair txz y).imp_left reverse
  have t₃ := (isolate_pair tyz x).imp reverse reverse
  tauto

private theorem same (h : flips f g S P) (hi : i ∈ S) (ha : A ∈ P)
    (hx : x ∈ A) (hy : y ∈ A) : g i x = g i y ↔ f i x = f i y := by
  have eq := h i hi A ha x hx y hy
  rw [Pi.sub_apply, Pi.sub_apply] at eq
  constructor
  · intro e
    rw [e] at eq
    exact sub_left_inj.mp eq
  intro e
  rw [e] at eq
  exact sub_right_inj.mp eq

private theorem flipped (h : flips f g S P) (hi : i ∈ S) (ha : A ∈ P) :
    constant (g i) A ↔ constant (f i) A :=
  ⟨fun c x hx y hy ↦ (same h hi ha hx hy).mp (c x hx y hy),
   fun c x hx y hy ↦ (same h hi ha hx hy).mpr (c x hx y hy)⟩

private theorem takes (h : active g i B) (t : ZMod 2) : ∃ b ∈ B, g i b = t := by
  unfold active constant at h
  push Not at h
  obtain ⟨u, hu, v, hv, diff⟩ := h
  rcases eitherBit diff t with eq | eq
  · exact ⟨u, hu, eq⟩
  exact ⟨v, hv, eq⟩

/-- If the second row varies both on a pair and on another part, the
first row must take the same constant on the pair and the part. -/
private theorem forced (ok : compatible g S (⋃₀ P)) (hi : i ∈ S) (hj : j ∈ S)
    (ha : A ∈ P) (hb : B ∈ P) (hy : y ∈ A) (hz : z ∈ A)
    (eq : g i y = g i z) (diff : g j y ≠ g j z)
    (fixed : constant (g i) B) (varies : active g j B) :
    ∀ b ∈ B, g i b = g i y := by
  intro b hit
  by_contra ne
  apply ok i hi j hj
  intro u v
  rcases eitherBit ne u with h | h
  · obtain ⟨c, hc, read⟩ := takes varies v
    exact ⟨c, ⟨B, hb, hc⟩, (fixed c hc b hit).trans h, read⟩
  rcases eitherBit diff v with e | e
  · exact ⟨y, ⟨A, ha, hy⟩, h, e⟩
  exact ⟨z, ⟨A, ha, hz⟩, eq.symm.trans h, e⟩

private theorem conflict [Fintype J] (two : twice f R P) (fit : localFit f R P)
    (ha : A ∈ P) (hb : B ∈ P) (hc : C ∈ P) (ab : A ≠ B) (ac : A ≠ C) (bc : B ≠ C)
    (hx : x ∈ A) (hy : y ∈ A) (hz : z ∈ A)
    (s : isolates f (group f R A B) x y z) (t : isolates f (group f R A C) x y z)
    (d : distinguish f (group f R A B) y z) (e : distinguish f (group f R A C) y z) :
    False := by
  obtain ⟨i, hi, ix, iy⟩ := s
  obtain ⟨j, hj, jx, jy⟩ := t
  obtain ⟨k, hk, kd⟩ := d
  obtain ⟨l, hl, ld⟩ := e
  let S : Set J := {i,j,k,l}
  have sub : S ⊆ R := by
    rintro m (rfl | rfl | rfl | rfl)
    · exact hi.1
    · exact hj.1
    · exact hk.1
    exact hl.1
  have size : S.ncard ≤ 4 := by
    have a := Set.ncard_insert_le i ({j,k,l} : Set J)
    have b := Set.ncard_insert_le j ({k,l} : Set J)
    have c := Set.ncard_insert_le k ({l} : Set J)
    rw [Set.ncard_singleton] at c
    unfold S
    omega
  obtain ⟨g, flip, ok⟩ := fit S sub size
  have si : i ∈ S := by simp [S]
  have sj : j ∈ S := by simp [S]
  have sk : k ∈ S := by simp [S]
  have sl : l ∈ S := by simp [S]
  have fixedI : constant (g i) C := by
    apply (flipped flip si hc).mpr
    by_contra h
    exact (two i hi.1 A ha B hb C hc hi.2.1 hi.2.2 h).elim ab (fun q ↦ q.elim ac bc)
  have fixedJ : constant (g j) B := by
    apply (flipped flip sj hb).mpr
    by_contra h
    exact (two j hj.1 A ha B hb C hc hj.2.1 h hj.2.2).elim ab (fun q ↦ q.elim ac bc)
  have onC := forced ok si sl ha hc hy hz ((same flip si ha hy hz).mpr iy)
    (mt (same flip sl ha hy hz).mp ld) fixedI (mt (flipped flip sl hc).mp hl.2.2)
  have onB := forced ok sj sk ha hb hy hz ((same flip sj ha hy hz).mpr jy)
    (mt (same flip sk ha hy hz).mp kd) fixedJ (mt (flipped flip sk hb).mp hk.2.2)
  apply ok i si j sj
  intro u v
  rcases eitherBit (mt (same flip si ha hx hy).mp ix) u with u' | u'
  · rcases eitherBit (mt (same flip sj ha hx hy).mp jx) v with v' | v'
    · exact ⟨x, ⟨A, ha, hx⟩, u', v'⟩
    obtain ⟨b, hit, eq⟩ := takes (g := g) (i := i) (B := B)
      (mt (flipped flip si hb).mp hi.2.2) u
    exact ⟨b, ⟨B, hb, hit⟩, eq, (onB b hit).trans v'⟩
  obtain ⟨c, hit, eq⟩ := takes (g := g) (i := j) (B := C)
    (mt (flipped flip sj hc).mp hj.2.2) v
  exact ⟨c, ⟨C, hc, hit⟩, (onC c hit).trans u', eq⟩

end IncidentProof

open IncidentProof in
theorem incident : Incident := by
  intro I J _ _ f R P two fit A ha B hb C hc ab ac bc u inside s t
  have bad {x y z : I} := conflict (x := x) (y := y) (z := z) two fit ha hb hc ab ac bc
  rcases common_slot (@s 0 1 (by decide)) (@s 0 2 (by decide)) (@s 1 2 (by decide))
      (@t 0 1 (by decide)) (@t 0 2 (by decide)) (@t 1 2 (by decide)) with h | h | h
  · exact bad (inside 0) (inside 1) (inside 2) h.1 h.2 (s (by decide)) (t (by decide))
  · exact bad (inside 1) (inside 0) (inside 2) h.1 h.2 (s (by decide)) (t (by decide))
  exact bad (inside 2) (inside 0) (inside 1) h.1 h.2 (s (by decide)) (t (by decide))

end GroupOptimization.GeneralDeltaIP.Laminar
