import GeneralDeltaIP.AstraRegular.GridBundle

/-! # Joining disjoint circuits and forcing a long circuit -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Regular.FiniteGrid

open Binary Function Module
open Grid (Edge Vertex)
open scoped Classical

open Finset Matrix
open Grid (FullyLinked)

variable {𝕜 : Type} [Field 𝕜]

section

theorem Dep.cancel_label {E : Type} [Fintype E] {U : Space 𝕜 E} {S T : Set E} {i : E}
    (s : Dep U S) (t : Dep U T) (hs : i ∈ S) (ht : i ∈ T) :
    ∃ R, Dep U R ∧ R ⊆ S ∪ T ∧ i ∉ R ∧ (S \ T) ∪ (T \ S) ⊆ R := by
  obtain ⟨x,hx,ex⟩ := s.word
  obtain ⟨y,hy,ey⟩ := t.word
  let c := x i / y i
  have nz : c ≠ 0 := div_ne_zero ((ex i).mpr hs) ((ey i).mpr ht)
  refine ⟨activeOn Set.univ (x - c • y),⟨_,(dual U).sub_mem hx ((dual U).smul_mem c hy),rfl⟩,?_,?_,?_⟩
  · rintro j ⟨_,h⟩
    by_contra bad
    rw [Set.mem_union,← ex,← ey,not_or,not_not,not_not] at bad
    simp [bad] at h
  · intro h
    exact h.2 (sub_eq_zero.mpr (div_mul_cancel₀ _ ((ey i).mpr ht)).symm)
  intro j h
  simp only [activeOn,Set.mem_ofPred_eq,Set.mem_univ,true_and,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  simp only [Set.mem_union,Set.mem_sdiff,← ex,← ey,not_not] at h
  rcases h with ⟨h,z⟩ | ⟨h,z⟩ <;> simp [h,z,nz]

end

section

namespace Join


variable {E : Type} [Fintype E] {U : Space 𝕜 E} {J D A S : Set E}

theorem minimal (low : rk U A < A.ncard) : ∃ J ⊆ A, Circuit U J := by
  let choices := {J : Set E | J ⊆ A ∧ rk U J < J.ncard}
  obtain ⟨J,⟨sub,dep⟩,least⟩ := Set.exists_min_image choices Set.ncard choices.toFinite
    ⟨A,Set.Subset.rfl,low⟩
  refine ⟨J,sub,dep,fun S strict ↦ le_antisymm (Capacity.card U S) ?_⟩
  by_contra! bad
  exact (Set.ncard_lt_ncard strict).not_ge (least S ⟨strict.1.trans sub,bad⟩)

theorem no_dep (ind : rk U D = D.ncard) (sub : S ⊆ D) (dep : Dep U S) : S = ∅ := by
  rcases S.eq_empty_or_nonempty with rfl|ne
  · rfl
  obtain ⟨C,cs,circ⟩ := dep.exists_circuit ne
  exact (circ.dep.ne (Capacity.sub_ind ind (cs.trans sub))).elim

/-- A dependent lift of a circuit is minimal when it uses an independent
subset of the pins. -/
theorem lift (circ : Circuit (center U A) J) (off : Disjoint J A)
    (sub : D ⊆ A) (ind : rk U D = D.ncard) (dep : Dep U (J ∪ D)) :
    Circuit U (J ∪ D) := by
  obtain ⟨C,cs,c⟩ := dep.exists_circuit (circ.nonempty.mono Set.subset_union_left)
  have out : C \ A ⊆ J := by
    rintro i ⟨hi,miss⟩
    exact (cs hi).resolve_right fun hd ↦ miss (sub hd)
  have ne : (C \ A).Nonempty := by
    by_contra empty
    have cd : C ⊆ D := fun i hi ↦ (cs hi).resolve_left fun hj ↦
      empty ⟨i,hi,Set.disjoint_left.mp off hj⟩
    exact c.dep.ne (Capacity.sub_ind ind cd)
  obtain ⟨B,bs,b⟩ := (c.dependency.pin A).exists_circuit ne
  have jc : J ⊆ C := by
    have jb : J ⊆ B := by
      by_contra miss
      exact b.dep.ne (circ.minimal _ ⟨bs.trans out,miss⟩)
    exact jb.trans (bs.trans Set.sdiff_subset)
  obtain ⟨i,hi⟩ := circ.nonempty
  obtain ⟨R,r,within,miss,cover⟩ := dep.cancel_label c.dependency (Or.inl hi) (jc hi)
  have incl := within.trans (Set.union_subset Set.Subset.rfl cs)
  have none : R \ A = ∅ := by
    have proper : R \ A ⊂ J :=
      ⟨fun j hj ↦ (incl hj.1).resolve_right (fun hd ↦ hj.2 (sub hd)),fun h ↦ miss (h hi).1⟩
    exact no_dep (circ.minimal _ proper) Set.Subset.rfl (r.pin A)
  have only : R ⊆ D := fun j hj ↦ (incl hj).resolve_left
    (fun h ↦ Set.disjoint_left.mp off h (Set.sdiff_eq_empty.mp none hj))
  have all : J ∪ D ⊆ C := by
    intro j hj
    by_contra out
    exact (no_dep ind only r).subset (cover (Or.inl ⟨hj,out⟩))
  rwa [Set.Subset.antisymm all cs]

end Join

end

section

namespace Join

variable {E : Type} [Fintype E] {U : Space 𝕜 E} {J D A C F : Set E}

/-- Within one terminal circuit, cancellation at a single label leaves a proper
support. Repeating this at a remaining label gives two proper supports whose
union covers the circuit, so one uses at least half of it. -/
theorem large (c : Circuit U C) (off : Disjoint J (C ∪ F)) (dis : Disjoint C F)
    (ne : J.Nonempty) (ind : rk U J = J.ncard) (skew : rk U (F ∪ J) = rk U F + J.ncard)
    (sub : D ⊆ C ∪ F) (dep : Dep U (J ∪ D)) :
    ∃ B ⊆ C ∪ F, Dep U (J ∪ B) ∧ B ∩ F = D ∩ F ∧ B ∩ C ⊂ C ∧
      C.ncard ≤ 2 * (B ∩ C).ncard := by
  have zero : overlap U J F = 0 := by
    rw [overlap_comm,overlap_zero_iff,skew,ind]
  have step (X : Set E) (xs : X ⊆ C ∪ F) (xd : Dep U (J ∪ X)) :
      ∃ B ⊆ C ∪ F, Dep U (J ∪ B) ∧ B ∩ F = X ∩ F ∧ B ∩ C ⊂ C ∧ C \ X ⊆ B := by
    obtain ⟨i,ic,ix⟩ : (C ∩ X).Nonempty := by
      by_contra bad
      have xf : X ⊆ F := fun j h ↦ (xs h).resolve_left fun hj ↦ bad ⟨j,hj,h⟩
      have small := Nat.eq_zero_of_le_zero
        ((overlap_mono U (show J ⊆ J from Set.Subset.rfl) xf).trans_eq zero)
      have impossible := (xd.split (off.mono_right xs) small).1
      exact ne.ne_empty (no_dep ind Set.Subset.rfl impossible)
    obtain ⟨R,r,within,miss,cover⟩ := xd.cancel_label c.dependency (Or.inr ix) ic
    have jr : J ⊆ R := fun j h ↦ cover (.inl ⟨.inl h,fun hc ↦ Set.disjoint_left.mp off h (.inl hc)⟩)
    have eq : J ∪ R ∩ (C ∪ F) = R := by
      refine Set.Subset.antisymm (Set.union_subset jr Set.inter_subset_left) ?_
      intro j hj
      rcases within hj with (h|h)|h
      · exact .inl h
      · exact .inr ⟨hj,xs h⟩
      exact .inr ⟨hj,.inl h⟩
    refine ⟨R ∩ (C ∪ F),Set.inter_subset_right,eq.symm ▸ r,?_,
      ⟨Set.inter_subset_right,fun sub ↦ miss (sub ic).1.1⟩,?_⟩
    · ext j
      constructor
      · rintro ⟨⟨hj,_⟩,hf⟩
        have n : j ∉ C := Set.disjoint_left.mp dis.symm hf
        exact ⟨((within hj).resolve_right n).resolve_left
          (fun h ↦ Set.disjoint_left.mp off h (.inr hf)),hf⟩
      rintro ⟨hx,hf⟩
      exact ⟨⟨cover (.inl ⟨.inr hx,Set.disjoint_left.mp dis.symm hf⟩),.inr hf⟩,hf⟩
    rintro j ⟨hc,hx⟩
    exact ⟨cover (.inr ⟨hc,fun h ↦ Set.disjoint_left.mp off (h.resolve_right hx) (.inl hc)⟩),.inl hc⟩
  obtain ⟨X,xs,xd,xf,xc,_⟩ := step D sub dep
  obtain ⟨B,bs,bd,bf,bc,cover⟩ := step X xs xd
  have covers : C ⊆ (B ∩ C) ∪ (X ∩ C) := by
    intro j hj
    by_cases h : j ∈ X
    · exact .inr ⟨h,hj⟩
    exact .inl ⟨cover ⟨hj,h⟩,hj⟩
  have bound := (Set.ncard_le_ncard covers).trans (Set.ncard_union_le _ _)
  by_cases many : C.ncard ≤ 2 * (B ∩ C).ncard
  · exact ⟨B,bs,bd,bf.trans xf,bc,many⟩
  exact ⟨X,xs,xd,xf,xc,by omega⟩

end Join

end

section

theorem joinCircuits : JoinCircuits 𝕜 := by
  intro E _ U C F c f dis zero con
  obtain ⟨H,link,cap⟩ := maximumLink U C F 1 dis con
  rw [link.formula,zero,nullity] at cap
  obtain ⟨J,jh,circ⟩ := Join.minimal
    (show rk (center U (C ∪ F)) H < H.ncard by omega)
  have links := link.subset jh
  obtain ⟨A,asub,depA⟩ := circ.dependency.unpin links.off.symm
  obtain ⟨B,bsub,depB,_,pc,first⟩ :=
    Join.large c links.off.symm dis circ.nonempty links.ind links.right asub depA
  obtain ⟨D,sd,dep,same,pf,second⟩ :=
    Join.large f (by rw [Set.union_comm]; exact links.off.symm) dis.symm circ.nonempty
      links.ind links.left (by rw [Set.union_comm]; exact bsub) depB
  have sub : D ⊆ C ∪ F := by rwa [Set.union_comm]
  rw [← same] at pc first
  have ind : rk U D = D.ncard := by
    have sep := (dis.mono_left pc.1).mono_right pf.1
    have smaller := Nat.eq_zero_of_le_zero ((overlap_mono U pc.1 pf.1).trans_eq zero)
    have eq := (overlap_zero_iff _ _ _).mp smaller
    rw [c.minimal _ pc,f.minimal _ pf,← Set.ncard_union_eq sep,
      ← Set.inter_union_distrib_left,Set.inter_eq_left.mpr sub] at eq
    exact eq
  have g := Join.lift circ links.off.symm sub ind dep
  have hit : (D ∩ C).Nonempty := by
    rcases (D ∩ C).eq_empty_or_nonempty with eq | ne
    · rw [eq,Set.ncard_empty] at first
      have := c.dep
      omega
    exact ne
  refine ⟨J ∪ D,g,hit.mono (Set.inter_subset_inter_left _ Set.subset_union_right),?_⟩
  have sep : Disjoint (D ∩ C) (D ∩ F) :=
    (dis.mono_left Set.inter_subset_right).mono_right Set.inter_subset_right
  have count := Set.ncard_union_eq sep
  rw [← Set.inter_union_distrib_left,Set.inter_eq_left.mpr sub] at count
  rw [Set.ncard_union_eq (links.off.symm.mono_right sub)]
  have := circ.dep
  omega

end

section

variable {E : Type} [Fintype E] {U : Space 𝕜 E} {A C : Set E}

theorem Circuit.inside (h : Circuit U C) (zero : cutOrder U A = 0)
    (hit : (C ∩ A).Nonempty) : C ⊆ A := by
  by_contra miss
  have both : overlap U A Aᶜ = 0 := by
    apply (overlap_zero_iff U _ _).mpr
    have cut : cutOrder U A + Module.finrank 𝕜 U = rk U A + rk U Aᶜ :=
      cutOrder_add_finrank U A
    rw [Set.union_compl_self, rank_univ, ← cut, zero, zero_add]
  have split : C ∩ A ∪ C \ A = C := Set.inter_union_sdiff _ _
  have add := (overlap_zero_iff U (C ∩ A) (C \ A)).mp
    (Nat.eq_zero_of_le_zero ((overlap_mono U Set.inter_subset_right
      (show C \ A ⊆ Aᶜ from fun _ m ↦ m.2)).trans_eq both))
  have ss : C ∩ A ⊂ C :=
    ⟨Set.inter_subset_left,fun sub ↦ miss (sub.trans Set.inter_subset_right)⟩
  obtain ⟨i,hi,ha⟩ := hit
  have st : C \ A ⊂ C := ⟨Set.sdiff_subset,fun sub ↦ (sub hi).2 ha⟩
  rw [split,h.minimal _ ss,h.minimal _ st,Set.ncard_inter_add_ncard_sdiff_eq_ncard] at add
  exact h.dep.ne add

theorem liftCircuit : LiftCircuit 𝕜 := by
  intro E _ U D F circ dis
  obtain ⟨B,sub,_,span,ind⟩ := rank_extend U ∅ D
  rw [Set.empty_union,Set.empty_union] at span
  rw [Set.empty_union,rank_empty,zero_add] at ind
  have eq (S : Set E) (sf : S ⊆ F) :
      nullity U (S ∪ B) = nullity (center U D) S := by
    have dim := Outside.pin_rank U D S
    have up := rank_gain U S sub
    rw [Set.union_comm D,Set.union_comm B] at up
    have lo := Linking.mono U (Set.union_subset_union_right S sub)
    unfold nullity
    rw [Set.ncard_union_eq (dis.symm.mono sf sub)]
    omega
  let family := {C | C ⊆ F ∪ B ∧ rk U C < C.ncard}
  have dep : F ∪ B ∈ family := by
    have loss := eq F Set.Subset.rfl
    rw [circ.nullity_eq,nullity] at loss
    exact ⟨Set.Subset.rfl,by omega⟩
  obtain ⟨C,⟨inc,lt⟩,least⟩ := Set.exists_min_image family Set.ncard family.toFinite ⟨_,dep⟩
  refine ⟨C,⟨lt,?_⟩,?_,inc.trans (Set.union_subset_union_right _ sub)⟩
  · intro S ss
    exact le_antisymm (Capacity.card U S) (le_of_not_gt fun bad ↦
      (Set.ncard_lt_ncard ss).not_ge (least S ⟨ss.1.trans inc,bad⟩))
  by_contra miss
  have ss : C ∩ F ⊂ F :=
    ⟨Set.inter_subset_right,fun incl ↦ miss (incl.trans Set.inter_subset_left)⟩
  have mono := nullity_mono U (show C ⊆ C ∩ F ∪ B from
    fun _ hc ↦ (inc hc).imp_left fun hf ↦ ⟨hc,hf⟩)
  rw [eq _ ss.1,nullity,nullity,circ.minimal _ ss] at mono
  omega

end

section

variable {E : Type} [Fintype E] {U : Space 𝕜 E} {A C F : Set E}

private theorem off_pins (circ : Circuit (center U C) F) (large : 2 ≤ F.ncard) :
    Disjoint C F := by
  apply Set.disjoint_left.mpr
  intro i hi hf
  have ss : {i} ⊂ F := by
    refine ⟨Set.singleton_subset_iff.mpr hf,fun sub ↦ ?_⟩
    have := Set.ncard_le_ncard sub
    rw [Set.ncard_singleton] at this
    omega
  have rank := circ.minimal _ ss
  have pin := Outside.pin_rank U C {i}
  rw [Set.union_eq_self_of_subset_left (Set.singleton_subset_iff.mpr hi),rank,
    Set.ncard_singleton] at pin
  omega

private theorem linked (part : ConnectedPart U A) (cs : C ⊆ A) (fs : F ⊆ A)
    (left : C.Nonempty) (right : F.Nonempty) : Connects U C F 1 := by
  intro S sub dis
  obtain ⟨i,hi⟩ := right
  have ss : S ∩ A ⊂ A :=
    ⟨Set.inter_subset_right,fun le ↦ Set.disjoint_left.mp dis (le (fs hi)).1 hi⟩
  have pos := part.2 _ ss (left.mono (Set.subset_inter sub cs))
  have bd := cutOrder_inter_le U S A
  rw [part.1] at bd
  omega

theorem shorter_of_join (join : JoinCircuits 𝕜) : Shorter 𝕜 := by
  intro E _ U C A part cs circ two longest F fs quo
  by_contra! large
  have dis := off_pins quo (two.trans large)
  obtain ⟨D,cycle,inc,sub⟩ := liftCircuit U C F quo dis
  have bound := longest D (sub.trans (Set.union_subset fs cs)) cycle
  have eq : F = D := Set.eq_of_subset_of_ncard_le inc (bound.trans large)
  have old : Circuit U F := eq.symm ▸ cycle
  have zero : overlap U C F = 0 := by
    apply (overlap_zero_iff _ _ _).mpr
    rw [Set.union_comm, ← Outside.pin_rank]
    have := old.card_eq
    have := quo.card_eq
    omega
  obtain ⟨G,g,hit,long⟩ := join U C F circ old dis zero
    (linked part cs fs circ.nonempty old.nonempty)
  have gs := g.inside part.1 (hit.mono (Set.inter_subset_inter_right G cs))
  have := longest G gs g
  omega

end

section

theorem shorter : Shorter 𝕜 := shorter_of_join joinCircuits

variable {E : Type} [Fintype E] {U : Space 𝕜 E} {W A : Set E} {p : ℕ}

theorem Balanced.long (hp : 1 ≤ p) (many : 3*p ≤ W.ncard) (a : ℕ)
    (bal : Balanced U W p (a^2 + 1)) (zero : cutOrder U A = 0)
    (large : p ≤ (W ∩ A).ncard) : ∃ C ⊆ A, Circuit U C ∧ a < C.ncard := by
  induction a generalizing U A with
  | zero =>
    obtain ⟨B,sub,conn,high⟩ := bal.component (by omega) many zero large
    have := Set.ncard_le_ncard (Set.inter_subset_right (s := W) (t := B))
    obtain ⟨C,c,circ,two,_⟩ := conn.longest (by omega)
    exact ⟨C,c.trans sub,circ,by omega⟩
  | succ a ih =>
    obtain ⟨B,sub,conn,high⟩ := bal.component (by omega) many zero large
    have := Set.ncard_le_ncard (Set.inter_subset_right (s := W) (t := B))
    obtain ⟨C,c,circ,two,best⟩ := conn.longest (by omega)
    by_cases gt : a+1 < C.ncard
    · exact ⟨C,c.trans sub,circ,gt⟩
    have next : Balanced (center U C) W p (a^2+1) := by
      intro S l r
      have loss := Padded.loss U C S
      have le := bal S l r
      rw [add_sq,one_pow,mul_one] at le
      omega
    have z := Nat.eq_zero_of_le_zero ((Capacity.cut_pin U C B).trans_eq conn.1)
    obtain ⟨F,f,cycle,long⟩ := ih next z (by omega)
    have := shorter U C B conn c circ two best F f cycle
    omega

theorem longCircuit : LongCircuit 𝕜 := by
  intro E _ U W p a hp many bal
  obtain ⟨C,_,circ,high⟩ := bal.long hp many a (cutOrder_univ _) (by rw [Set.inter_univ]; omega)
  exact ⟨C,circ,high⟩

end

end GroupOptimization.GeneralDeltaIP.Astra.Regular.FiniteGrid
