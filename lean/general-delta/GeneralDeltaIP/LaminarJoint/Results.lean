import GeneralDeltaChallenges.LaminarSplits

/-! # Simultaneous row complements on two linked parts -/

namespace GroupOptimization.GeneralDeltaIP.Laminar

open Relations
open scoped Classical

namespace Joint

variable {I J : Type} {A B : Set I} {S R : Set J} {f g h : J → Bits I} {i j : J}

theorem common_offset {x y z : Bits I} (p : constant (x-y) A)
    (q : constant (x-z) A) : constant (y-z) A := by
  intro a ha b hb
  rw [show y-z = (x-z)-(x-y) by abel]
  exact congrArg₂ (· - ·) (q a ha b hb) (p a ha b hb)

/-- At most one of the three witnesses can agree up to complement on
each part, so there is a witness different on both. -/
theorem witness (u : Fin 3 → J)
    (apart : Pairwise (fun a b ↦ separated f A B (u a) (u b))) (i : J) :
    ∃ a, separated f A B i (u a) := by
  have left (a b) (ne : a ≠ b) :
      ¬(constant (f i - f (u a)) A ∧ constant (f i - f (u b)) A) :=
    fun ab ↦ (apart ne).1 (common_offset ab.1 ab.2)
  have right (a b) (ne : a ≠ b) :
      ¬(constant (f i - f (u a)) B ∧ constant (f i - f (u b)) B) :=
    fun ab ↦ (apart ne).2 (common_offset ab.1 ab.2)
  by_contra none
  have either (a) : constant (f i - f (u a)) A ∨ constant (f i - f (u a)) B := by
    by_contra! bad
    exact none ⟨a,bad⟩
  rcases either 0 with l|r
  · have b := (either 1).resolve_left (fun h ↦ left 0 1 (by decide) ⟨l,h⟩)
    have c := (either 2).resolve_left (fun h ↦ left 0 2 (by decide) ⟨l,h⟩)
    exact right 1 2 (by decide) ⟨b,c⟩
  have b := (either 1).resolve_right (fun h ↦ right 0 1 (by decide) ⟨r,h⟩)
  have c := (either 2).resolve_right (fun h ↦ right 0 2 (by decide) ⟨r,h⟩)
  exact left 1 2 (by decide) ⟨b,c⟩

/-- The witness varies on at least one bit class of the given row. -/
theorem split (act : active f j A) (diff : ¬ constant (f i - f j) A) :
    ∃ x ∈ A, ∃ y ∈ A, f i x = f i y ∧ f j x ≠ f j y := by
  by_contra fail
  have eq (x) (hx : x ∈ A) (y) (hy : y ∈ A) (ne : f j x ≠ f j y) :
      (f i - f j) x = (f i - f j) y := by
    have other : f i x ≠ f i y := fun same ↦ fail ⟨x,hx,y,hy,same,ne⟩
    exact (by decide : ∀ a b c d : ZMod 2, a ≠ b → c ≠ d → a-c = b-d) _ _ _ _ other ne
  apply diff
  intro x hx y hy
  by_cases same : f j x = f j y
  · obtain ⟨z,hz,ne⟩ : ∃ z ∈ A, f j x ≠ f j z := by
      by_contra! flat
      exact act (fun a ha b hb ↦ (flat a ha).symm.trans (flat b hb))
    exact (eq x hx z hz ne).trans (eq y hy z hz (same ▸ ne)).symm
  exact eq x hx y hy same

theorem both {x y : I} (hx : x ∈ A) (hy : y ∈ A) (eq : f i x = f i y)
    (ne : f j x ≠ f j y) (ci : constant (f i - g i) A) (cj : constant (f j - g j) A)
    (b : ZMod 2) : ∃ z ∈ A, g i z = g i x ∧ g j z = b := by
  have same := ci x hx y hy
  rw [Pi.sub_apply,Pi.sub_apply,eq,sub_right_inj] at same
  have diff : g j x ≠ g j y := by
    intro h
    have t := cj x hx y hy
    rw [Pi.sub_apply,Pi.sub_apply,h,sub_left_inj] at t
    exact ne t
  rcases (by decide : ∀ a b c : ZMod 2, a ≠ b → a = c ∨ b = c) _ _ b diff with t|t
  · exact ⟨x,hx,rfl,t⟩
  exact ⟨y,hy,same.symm,t⟩

/-- In any compatible local solution the two varying classes have
the same row bit. Otherwise all four pairs occur. -/
theorem forced {x y z w : I}
    (hx : x ∈ A) (hy : y ∈ A) (xy : f i x = f i y) (dx : f j x ≠ f j y)
    (hz : z ∈ B) (hw : w ∈ B) (zw : f i z = f i w) (dz : f j z ≠ f j w)
    (flip : flips f g S {A,B}) (ok : compatible g S (⋃₀ ({A,B} : Set (Set I))))
    (hi : i ∈ S) (hj : j ∈ S) : g i x = g i z := by
  by_contra ne
  apply ok i hi j hj
  intro a b
  rcases (by decide : ∀ a b c : ZMod 2, a ≠ b → a = c ∨ b = c) _ _ a ne with t|t
  · obtain ⟨v,hv,e,l⟩ := both hx hy xy dx (flip i hi A (by simp)) (flip j hj A (by simp)) b
    exact ⟨v,Set.mem_sUnion.mpr ⟨A,by simp,hv⟩,e.trans t,l⟩
  obtain ⟨v,hv,e,l⟩ := both hz hw zw dz (flip i hi B (by simp)) (flip j hj B (by simp)) b
  exact ⟨v,Set.mem_sUnion.mpr ⟨B,by simp,hv⟩,e.trans t,l⟩

theorem agreement (actA : active f j A) (actB : active f j B) (diff : separated f A B i j)
    (fg : flips f g R {A,B}) (cg : compatible g R (⋃₀ ({A,B} : Set (Set I))))
    (ir : i ∈ R) (jr : j ∈ R)
    (fh : flips f h S {A,B}) (ch : compatible h S (⋃₀ ({A,B} : Set (Set I))))
    (is : i ∈ S) (js : j ∈ S) :
    ∃ c, ∀ a ∈ ⋃₀ ({A,B} : Set (Set I)), g i a - h i a = c := by
  obtain ⟨x,hx,y,hy,xy,dx⟩ := split actA diff.1
  obtain ⟨z,hz,w,hw,zw,dz⟩ := split actB diff.2
  have eg := forced hx hy xy dx hz hw zw dz fg cg ir jr
  have eh := forced hx hy xy dx hz hw zw dz fh ch is js
  refine ⟨g i x - h i x,?_⟩
  rw [Set.sUnion_insert,Set.sUnion_singleton]
  rintro a (ha|ha)
  · exact common_offset (fg i ir A (by simp)) (fh i is A (by simp)) a ha x hx
  rw [eg,eh]
  exact common_offset (fg i ir B (by simp)) (fh i is B (by simp)) a ha z hz

end Joint

theorem jointFlips : JointFlips := by
  rintro I J _ _ f R A B _ ⟨u,inGroup,apart⟩ loc
  choose t diff using Joint.witness u apart
  let P (i) : Set J := {i,u (t i)}
  have sub (i) (hi : i ∈ R) : P i ⊆ R :=
    Set.insert_subset hi (Set.singleton_subset_iff.mpr (inGroup _).1)
  have small (i) : (P i).ncard ≤ 2 :=
    (Set.ncard_insert_le _ _).trans (by rw [Set.ncard_singleton])
  choose! g flip good using fun i hi ↦ loc (P i) (sub i hi) ((small i).trans (by decide))
  refine ⟨fun i ↦ g i i,fun i hi ↦ flip i hi i (Set.mem_insert _ _),?_⟩
  intro i hi j hj bad
  let S := P i ∪ P j
  have few : S.ncard ≤ 4 := (Set.ncard_union_le _ _).trans (Nat.add_le_add (small i) (small j))
  obtain ⟨h,fh,ch⟩ := loc S (Set.union_subset (sub i hi) (sub j hj)) few
  have agree (k) (hk : k ∈ R) (inc : P k ⊆ S) :=
    Joint.agreement (inGroup (t k)).2.1 (inGroup (t k)).2.2 (diff k)
      (flip k hk) (good k hk) (Set.mem_insert _ _) (by simp [P]) fh ch
      (inc (Set.mem_insert _ _)) (inc (by simp [P]))
  obtain ⟨c,ci⟩ := agree i hi Set.subset_union_left
  obtain ⟨d,dj⟩ := agree j hj Set.subset_union_right
  apply ch i (.inl (Set.mem_insert _ _)) j (.inr (Set.mem_insert _ _))
  intro a b
  obtain ⟨v,hv,l,r⟩ := bad (c+a) (d+b)
  change g i i v = c + a at l
  change g j j v = d + b at r
  have left := ci v hv
  have right := dj v hv
  rw [l,add_sub_assoc,add_eq_left,sub_eq_zero] at left
  rw [r,add_sub_assoc,add_eq_left,sub_eq_zero] at right
  exact ⟨v,hv,left.symm,right.symm⟩

end GroupOptimization.GeneralDeltaIP.Laminar
