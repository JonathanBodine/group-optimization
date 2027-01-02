import GroupOptimization.DeltaModularIP.Shared.Grid.Count
import GroupOptimization.DeltaModularIP.Shared.Mark.Bond

/-! # Adding dependencies and pinning labels -/

namespace GroupOptimization.DeltaModularIP.Shared.Grid

open Binary Relations Mark Block
open scoped Classical

variable {E : Type} [Fintype E] {U : Space E} {S T : Set E}

theorem Dep.word (s : Dep U S) : ∃ x ∈ dual U, ∀ i, x i ≠ 0 ↔ i ∈ S := by
  obtain ⟨x,hx,rfl⟩ := s
  exact ⟨x,hx,fun i ↦ ⟨fun nz ↦ ⟨Set.mem_univ _,nz⟩,fun h ↦ h.2⟩⟩

theorem Dep.empty (U : Space E) : Dep U ∅ :=
  ⟨0,(dual U).zero_mem,by ext; simp [activeOn]⟩

theorem Dep.symmDiff (s : Dep U S) (t : Dep U T) : Dep U ((S \ T) ∪ (T \ S)) := by
  obtain ⟨x,hx,ex⟩ := s.word
  obtain ⟨y,hy,ey⟩ := t.word
  refine ⟨x+y,(dual U).add_mem hx hy,?_⟩
  ext i
  simp only [activeOn,Set.mem_ofPred_eq,Set.mem_univ,true_and,Pi.add_apply,
    Set.mem_union,Set.mem_sdiff,← ex,← ey]
  exact (by decide : ∀ a b : ZMod 2, a+b ≠ 0 ↔
    (a ≠ 0 ∧ ¬ b ≠ 0) ∨ (b ≠ 0 ∧ ¬ a ≠ 0)) _ _

theorem Dep.add (s : Dep U S) (t : Dep U T) (dis : Disjoint S T) : Dep U (S ∪ T) := by
  have l : S \ T = S := Set.Subset.antisymm Set.sdiff_subset fun i hi ↦
    ⟨hi,Set.disjoint_left.mp dis hi⟩
  have r : T \ S = T := Set.Subset.antisymm Set.sdiff_subset fun i hi ↦
    ⟨hi,Set.disjoint_left.mp dis.symm hi⟩
  simpa only [l,r] using s.symmDiff t

theorem Dep.sdiff (s : Dep U S) (t : Dep U T) (sub : T ⊆ S) : Dep U (S \ T) := by
  simpa only [Set.sdiff_eq_empty.mpr sub,Set.union_empty] using s.symmDiff t

theorem Dep.pin (s : Dep U S) (T : Set E) : Dep (center U T) (S \ T) := by
  obtain ⟨x,hx,ex⟩ := s.word
  refine ⟨Tᶜ.indicator x,PanelDuality.dual_center.mpr ⟨x,hx,fun i hi ↦
    (Set.indicator_of_mem (Set.mem_compl hi) x).symm⟩,?_⟩
  ext i
  by_cases hit : i ∈ T <;> simp [activeOn,hit,ex]

theorem Dep.unpin (s : Dep (center U T) S) (dis : Disjoint S T) :
    ∃ D ⊆ T, Dep U (S ∪ D) := by
  obtain ⟨x,hx,ex⟩ := s.word
  obtain ⟨y,hy,same⟩ := PanelDuality.dual_center.mp hx
  refine ⟨T ∩ activeOn Set.univ y,Set.inter_subset_left,y,hy,?_⟩
  ext i
  by_cases hit : i ∈ T
  · have miss : i ∉ S := fun hi ↦ Set.disjoint_left.mp dis hi hit
    simp [miss,hit]
  simp [activeOn,hit,same i hit,ex]

end GroupOptimization.DeltaModularIP.Shared.Grid

/-! # Circuit supports and splitting dependencies across zero overlap -/

namespace GroupOptimization.DeltaModularIP.Shared.Grid

open Binary Relations Mark Block
open scoped Classical

variable {E : Type} [Fintype E] {U : Space E} {S T : Set E}

theorem Circuit.dependency (h : Circuit U S) : Dep U S :=
  h.cocut.word (Set.Subset.antisymm (Set.subset_univ _) (sub_hull _ _))

theorem Dep.exists_circuit (s : Dep U S) (ne : S.Nonempty) : ∃ C ⊆ S, Circuit U C := by
  obtain ⟨x,hx,rfl⟩ := s
  have flat : Flat (dual U) Set.univ :=
    Set.Subset.antisymm (Set.subset_univ _) (sub_hull _ _)
  obtain ⟨C,sub,co⟩ := (coSupport _ _ flat).2.2 x hx ne
  exact ⟨C,sub,(circuitDual U C).mpr co⟩

/-- Zero overlap ensures that all readings on the first side survive pinning
the second side. -/
theorem project_center_of_overlap (zero : overlap U S T = 0) :
    project (center U T) S = project U S := by
  refine Submodule.eq_of_le_of_finrank_eq (project_mono inf_le_left _) ?_
  change rk (center U T) S = rk U S
  have := Outside.pin_rank U T S
  have := (overlap_zero_iff U S T).mp zero
  omega

theorem Dep.of_pin (s : Dep (center U T) S) (zero : overlap U S T = 0) : Dep U S := by
  obtain ⟨x,hx,eq⟩ := s
  refine ⟨x,mem_dual.mpr ?_,eq⟩
  intro y hy
  have mem : restrictCoords (ZMod 2) S y ∈ project (center U T) S :=
    (project_center_of_overlap zero).ge (mem_project.mpr ⟨y,hy,rfl⟩)
  obtain ⟨z,hz,same⟩ := mem_project.mp mem
  refine Eq.trans ?_ (mem_dual.mp hx z hz)
  apply Finset.sum_congr rfl
  intro i _
  by_cases hit : i ∈ S
  · have sameAt : z i = y i := congrFun same ⟨i,hit⟩
    rw [sameAt]
  have off : x i = 0 := by
    by_contra nz
    exact hit (eq.subset ⟨Set.mem_univ _,nz⟩)
  rw [off,mul_zero,mul_zero]

theorem Dep.split (s : Dep U (S ∪ T)) (dis : Disjoint S T) (zero : overlap U S T = 0) :
    Dep U S ∧ Dep U T := by
  have left : Dep U S := by
    apply Dep.of_pin _ zero
    have eq : (S ∪ T) \ T = S := by
      ext i
      have : i ∈ S → i ∉ T := fun hi ↦ Set.disjoint_left.mp dis hi
      simp only [Set.mem_sdiff,Set.mem_union]
      tauto
    rw [← eq]
    exact s.pin T
  refine ⟨left,?_⟩
  have eq : (S ∪ T) \ S = T := by
    ext i
    have : i ∈ S → i ∉ T := fun hi ↦ Set.disjoint_left.mp dis hi
    simp only [Set.mem_sdiff,Set.mem_union]
    tauto
  rw [← eq]
  exact s.sdiff left Set.subset_union_left

theorem circuitSupport :
    open Finset Matrix Module Function in
    ∀ {E : Type} [Fintype E] (U : Space E) (S : Set E),
      (Circuit U S → Dep U S) ∧
      (Dep U S → S.Nonempty → ∃ C ⊆ S, Circuit U C) ∧
      (∀ T, Disjoint S T → overlap U S T = 0 → Dep U (S ∪ T) → Dep U S ∧ Dep U T) := by
  intro E _ U S
  exact ⟨Circuit.dependency,Dep.exists_circuit,fun _ dis zero s ↦ s.split dis zero⟩

end GroupOptimization.DeltaModularIP.Shared.Grid

/-! # Dependencies obtained by lifting a circuit -/

namespace GroupOptimization.DeltaModularIP.Shared.Grid.Join

open Binary Relations Mark Block
open scoped Classical

variable {E : Type} [Fintype E] {U : Space E} {J D A S : Set E}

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
  have only : (J ∪ D) \ C ⊆ D := fun i hi ↦ hi.1.resolve_left fun j ↦ hi.2 (jc j)
  have all := Set.sdiff_eq_empty.mp (no_dep ind only (dep.sdiff c.dependency cs))
  rwa [Set.Subset.antisymm all cs]

end GroupOptimization.DeltaModularIP.Shared.Grid.Join

/-! # The two parts of a dependence across a linking set -/

namespace GroupOptimization.DeltaModularIP.Shared.Grid.Join

open Binary Relations Mark Block
open scoped Classical

variable {E : Type} [Fintype E] {U : Space E} {J D A C F : Set E}

/-- Maximize the number of labels used among the pins. Toggling any
dependency on those labels shows that at least half of it is used. -/
theorem large (circ : Circuit (center U A) J) (off : Disjoint J A) :
    ∃ D ⊆ A, Dep U (J ∪ D) ∧ ∀ C ⊆ A, Dep U C → C.ncard ≤ 2 * (D ∩ C).ncard := by
  let choices := {D : Set E | D ⊆ A ∧ Dep U (J ∪ D)}
  obtain ⟨D,⟨sub,dep⟩,best⟩ := Set.exists_max_image choices Set.ncard choices.toFinite
    (circ.dependency.unpin off)
  refine ⟨D,sub,dep,?_⟩
  intro C ca c
  have toggled := dep.symmDiff c
  have eq : (J ∪ D) \ C ∪ C \ (J ∪ D) = J ∪ (D \ C ∪ C \ D) := by
    ext i
    have dis : i ∈ J → i ∈ C → False := fun j h ↦ Set.disjoint_left.mp off j (ca h)
    simp only [Set.mem_union,Set.mem_sdiff]
    tauto
  rw [eq] at toggled
  have bound := best _ ⟨Set.union_subset (Set.sdiff_subset.trans sub) (Set.sdiff_subset.trans ca),
    toggled⟩
  have sep : Disjoint (D \ C) (C \ D) := Set.disjoint_left.mpr fun _ h k ↦ h.2 k.1
  rw [Set.ncard_union_eq sep] at bound
  have := Set.ncard_inter_add_ncard_sdiff_eq_ncard D C
  have count := Set.ncard_inter_add_ncard_sdiff_eq_ncard C D
  rw [Set.inter_comm] at count
  omega

/-- The part on a terminal circuit cannot be the whole circuit. Otherwise
subtracting it makes the linking labels dependent over the other terminal. -/
theorem proper (c : Circuit U C) (off : Disjoint J (C ∪ F)) (ne : J.Nonempty)
    (ind : rk U J = J.ncard) (skew : rk U (F ∪ J) = rk U F + J.ncard)
    (sub : D ⊆ C ∪ F) (dep : Dep U (J ∪ D)) : D ∩ C ⊂ C := by
  refine ⟨Set.inter_subset_right,?_⟩
  intro all
  have cd : C ⊆ D := all.trans Set.inter_subset_left
  have rem := dep.sdiff c.dependency (cd.trans Set.subset_union_right)
  have eq : (J ∪ D) \ C = J ∪ (D \ C) := by
    ext i
    have dis : i ∈ J → i ∈ C → False := fun j h ↦ Set.disjoint_left.mp off j (.inl h)
    simp only [Set.mem_union,Set.mem_sdiff]
    tauto
  rw [eq] at rem
  have df : D \ C ⊆ F := fun _ h ↦ (sub h.1).resolve_left h.2
  have zero : overlap U J F = 0 := by
    rw [overlap_comm,overlap_zero_iff,skew,ind]
  have smaller := Nat.eq_zero_of_le_zero
    ((overlap_mono U (show J ⊆ J from Set.Subset.rfl) df).trans_eq zero)
  have bad := (rem.split (off.mono_right (Set.sdiff_subset.trans sub)) smaller).1
  exact ne.ne_empty (no_dep ind Set.Subset.rfl bad)

theorem independent (c : Circuit U C) (f : Circuit U F) (dis : Disjoint C F)
    (zero : overlap U C F = 0) (links : LinkingSet U C F J) (ne : J.Nonempty)
    (sub : D ⊆ C ∪ F) (dep : Dep U (J ∪ D)) : rk U D = D.ncard := by
  have pc := proper c links.off.symm ne links.ind links.right sub dep
  have pf := proper f (by rw [Set.union_comm]; exact links.off.symm) ne links.ind links.left
    (by rw [Set.union_comm]; exact sub) dep
  have sep := (dis.mono_left pc.1).mono_right pf.1
  have smaller := Nat.eq_zero_of_le_zero ((overlap_mono U pc.1 pf.1).trans_eq zero)
  have eq := (overlap_zero_iff _ _ _).mp smaller
  rw [c.minimal _ pc,f.minimal _ pf,← Set.ncard_union_eq sep,
    ← Set.inter_union_distrib_left,Set.inter_eq_left.mpr sub] at eq
  exact eq

end GroupOptimization.DeltaModularIP.Shared.Grid.Join

/-! # Joining disjoint skew circuits across a positive-capacity link -/

namespace GroupOptimization.DeltaModularIP.Shared.Grid

open Binary Relations Mark Block
open scoped Classical

theorem joinCircuits :
    open Finset Matrix Module Function in
    ∀ {E : Type} [Fintype E] (U : Space E) (C F : Set E),
      Circuit U C → Circuit U F → Disjoint C F → overlap U C F = 0 →
      Connects U C F 1 →
      ∃ G : Set E, Circuit U G ∧ (G ∩ C).Nonempty ∧ C.ncard + F.ncard < 2 * G.ncard := by
  intro E _ U C F c f dis zero con
  obtain ⟨H,link,cap⟩ := maximumLink U C F 1 dis con
  rw [link.formula,zero,nullity] at cap
  obtain ⟨J,jh,circ⟩ := Join.minimal
    (show rk (center U (C ∪ F)) H < H.ncard by omega)
  have links := link.subset jh
  obtain ⟨D,sub,dep,large⟩ := Join.large circ links.off.symm
  have ind := Join.independent c f dis zero links circ.nonempty sub dep
  have g := Join.lift circ links.off.symm sub ind dep
  have first := large C Set.subset_union_left c.dependency
  have second := large F Set.subset_union_right f.dependency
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

end GroupOptimization.DeltaModularIP.Shared.Grid

/-! # Lifting a circuit of a contraction

Take a basis of the pinned labels. Adjoining that basis to the circuit
gives a dependent set, and removing any unpinned label leaves an
independent set. Thus every circuit in the extension is a lift.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Grid

open Binary Relations Mark Block
open scoped Classical

variable {E : Type} [Fintype E] {U : Space E} {A C : Set E}

theorem Circuit.inside (h : Circuit U C) (zero : cutOrder U A = 0)
    (hit : (C ∩ A).Nonempty) : C ⊆ A := by
  by_contra miss
  have both : overlap U A Aᶜ = 0 := by
    apply (overlap_zero_iff U _ _).mpr
    have cut : cutOrder U A + Module.finrank (ZMod 2) U = rk U A + rk U Aᶜ :=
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

theorem liftCircuit :
    open Finset Matrix Module Function in
    ∀ {E : Type} [Fintype E] (U : Space E) (D F : Set E),
      Circuit (center U D) F → Disjoint D F →
      ∃ C : Set E, Circuit U C ∧ F ⊆ C ∧ C ⊆ F ∪ D := by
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

end GroupOptimization.DeltaModularIP.Shared.Grid

/-! # Contracting a longest circuit

A circuit at least as long in the quotient must lift unchanged. Hence
the two circuits have zero overlap. In a connected part a positive link
then produces a strictly longer circuit of that same part.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Grid

open Binary Relations Mark Block

variable {E : Type} [Fintype E] {U : Space E} {A C F : Set E}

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

theorem shorter_of_join (join : (
    open Finset Matrix Module Function in
    open scoped Classical in
    ∀ {E : Type} [Fintype E] (U : Space E) (C F : Set E),
      Circuit U C → Circuit U F → Disjoint C F → overlap U C F = 0 →
      Connects U C F 1 →
      ∃ G : Set E, Circuit U G ∧ (G ∩ C).Nonempty ∧ C.ncard + F.ncard < 2 * G.ncard)) :
    open Finset Matrix Module Function in
    open scoped Classical in
    ∀ {E : Type} [Fintype E] (U : Space E) (C A : Set E),
      ConnectedPart U A → C ⊆ A → Circuit U C → 2 ≤ C.ncard →
      (∀ D ⊆ A, Circuit U D → D.ncard ≤ C.ncard) →
      ∀ F ⊆ A, Circuit (center U C) F → F.ncard < C.ncard := by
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

end GroupOptimization.DeltaModularIP.Shared.Grid

/-! # Retaining the surviving strands after contraction and deletion -/

namespace GroupOptimization.DeltaModularIP.Shared.Grid

open Binary Relations Mark Block
open scoped Classical

variable {E : Type} {P : Set (Set E)} {J S : Set E} {U : Space E}

theorem Pieces.shorten_inj (h : Pieces P) (J : Set E) :
    Set.InjOn (fun C ↦ C \ J) {C ∈ P | ¬ C ⊆ J} := by
  rintro C ⟨c,live⟩ D ⟨d,_⟩ same
  by_contra ne
  obtain ⟨x,xc,xj⟩ := Set.not_subset.mp live
  have xd : x ∈ D \ J := (show C \ J = D \ J from same).subset ⟨xc,xj⟩
  exact Set.disjoint_left.mp (h.apart C c D d ne) xc xd.1

theorem Pieces.shortened (h : Pieces P) (J : Set E) : Pieces (shorten P J) := by
  constructor
  · rintro _ ⟨C,⟨_,live⟩,rfl⟩
    obtain ⟨x,xc,xj⟩ := Set.not_subset.mp live
    exact ⟨x,xc,xj⟩
  rintro _ ⟨C,⟨c,_⟩,rfl⟩ _ ⟨D,⟨d,_⟩,rfl⟩ ne
  exact (h.apart C c D d (fun eq ↦ ne (congrArg (fun X ↦ X \ J) eq))).mono
    Set.sdiff_subset Set.sdiff_subset

theorem sUnion_shorten (P : Set (Set E)) (J : Set E) :
    ⋃₀ (shorten P J) = (⋃₀ P) \ J := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro x ⟨_,⟨C,⟨c,_⟩,rfl⟩,xc,xj⟩
    exact ⟨⟨C,c,xc⟩,xj⟩
  rintro x ⟨⟨C,c,xc⟩,xj⟩
  exact ⟨C \ J,⟨C,⟨c,fun sub ↦ xj (sub xc)⟩,rfl⟩,xc,xj⟩

variable [Fintype E]

theorem Pieces.ncard_shorten (h : Pieces P) (J : Set E) :
    (shorten P J).ncard + {C ∈ P | C ⊆ J}.ncard = P.ncard := by
  rw [shorten,(h.shorten_inj J).ncard_image,add_comm]
  exact Set.ncard_inter_add_ncard_sdiff_eq_ncard P {C | C ⊆ J}

theorem pinBundle :
    open Finset Matrix Module Function in
    ∀ {E : Type} [Fintype E] (U : Space E) (P : Set (Set E)) (J : Set E),
      Bundle U P → J ⊆ ⋃₀ P →
      Bundle (center U J) (shorten P J) ∧ ⋃₀ (shorten P J) = (⋃₀ P) \ J ∧
        (shorten P J).ncard + {C ∈ P | C ⊆ J}.ncard = P.ncard := by
  intro E _ U P J h sub
  refine ⟨⟨h.toPieces.shortened J,?_,?_⟩,sUnion_shorten P J,h.toPieces.ncard_shorten J⟩
  · rintro S inside dep _ ⟨C,⟨c,_⟩,rfl⟩
    rw [sUnion_shorten] at inside
    have dis := Set.disjoint_left.mpr (show ∀ ⦃x⦄, x ∈ S → x ∉ J from
      fun _ hx ↦ (inside hx).2)
    obtain ⟨D,ds,lift⟩ := dep.unpin dis
    have inc := Set.union_subset (inside.trans Set.sdiff_subset) (ds.trans sub)
    rcases h.whole _ inc lift C c with empty|full
    · left
      exact Set.eq_empty_of_subset_empty ((Set.inter_subset_inter
        Set.subset_union_left Set.sdiff_subset).trans empty.subset)
    right
    rintro x ⟨xc,xj⟩
    exact (full xc).resolve_right (fun xd ↦ xj (ds xd))
  rintro _ ⟨C,⟨c,_⟩,rfl⟩ _ ⟨D,⟨d,_⟩,rfl⟩ ne
  have diff : C ≠ D := fun eq ↦ ne (congrArg (fun X ↦ X \ J) eq)
  have eq : (C ∪ D) \ J = (C \ J) ∪ (D \ J) := by
    ext x
    simp only [Set.mem_sdiff,Set.mem_union]
    tauto
  rw [← eq]
  exact (h.pair C c D d diff).pin J

theorem Dep.free_iff (dis : Disjoint S J) : Dep (free U J) S ↔ Dep U S := by
  rw [Dep,free,dual_dual]
  constructor
  · rintro ⟨x,hx,eq⟩
    exact ⟨x,hx.1,eq⟩
  rintro ⟨x,hx,eq⟩
  refine ⟨x,⟨hx,LinearMap.mem_ker.mpr ?_⟩,eq⟩
  funext i
  change x i = 0
  by_contra nz
  exact Set.disjoint_left.mp dis (eq.subset ⟨Set.mem_univ _,nz⟩) i.property

theorem deleteBundle :
    open Finset Matrix Module Function in
    ∀ {E : Type} [Fintype E] (U : Space E) (P : Set (Set E)) (J : Set E),
      Bundle U P → Disjoint (⋃₀ P) J → (Bundle (free U J) P) := by
  intro E _ U P J h dis
  refine ⟨h.toPieces,fun S sub dep ↦ h.whole S sub ((Dep.free_iff
    (dis.mono_left sub)).mp dep),?_⟩
  intro C c D d ne
  exact (Dep.free_iff (dis.mono_left (Set.union_subset (Set.subset_sUnion_of_mem c)
    (Set.subset_sUnion_of_mem d)))).mpr (h.pair C c D d ne)

end GroupOptimization.DeltaModularIP.Shared.Grid

/-! # Bounding the number of strands crossing a cut -/

namespace GroupOptimization.DeltaModularIP.Shared.Grid

open Binary Relations Mark Block
open scoped Classical

variable {E : Type} [Fintype E] {U : Space E} {P : Set (Set E)} {S : Set E}

theorem Bundle.independent (h : Bundle U P) (sub : S ⊆ ⋃₀ P) (miss : ∀ C ∈ P, ¬ C ⊆ S) :
    rk U S = S.ncard := by
  refine le_antisymm (Capacity.card U S) (le_of_not_gt ?_)
  intro dep
  obtain ⟨T,ts,circ⟩ := find_circuit dep
  obtain ⟨i,hi⟩ := circ.nonempty
  obtain ⟨C,c,ic⟩ := sub (ts hi)
  rcases h.whole T (ts.trans sub) circ.dependency C c with empty|full
  · exact empty.subset ⟨hi,ic⟩
  exact miss C c (full.trans ts)

/-- After one strand is present, each additional strand supplies a new
dependency, witnessed by pinning the earlier strands. -/
theorem Bundle.size (h : Bundle U P) : P.ncard ≤ nullity U (⋃₀ P) + 1 := by
  induction P, P.toFinite using Set.Finite.induction_on with
  | empty => simp
  | @insert C P fresh _ ih =>
    rw [Set.ncard_insert_of_notMem fresh,Set.sUnion_insert]
    rcases P.eq_empty_or_nonempty with rfl | ⟨D,d⟩
    · simp
    have rest := ih (h.subset (Set.subset_insert _ _))
    have c : C ∈ insert C P := Set.mem_insert _ _
    have apart : Disjoint C (⋃₀ P) := by
      apply Set.disjoint_left.mpr
      rintro i ic ⟨T,t,it⟩
      exact Set.disjoint_left.mp (h.apart C c T (Set.mem_insert_of_mem _ t)
        (fun eq ↦ fresh (eq ▸ t))) ic it
    have dep := (h.pair C c D (Set.mem_insert_of_mem _ d)
      (fun eq ↦ fresh (eq ▸ d))).pin (⋃₀ P)
    have eq : (C ∪ D) \ (⋃₀ P) = C := by
      refine Set.Subset.antisymm ?_ (fun i hi ↦ ⟨.inl hi,Set.disjoint_left.mp apart hi⟩)
      rintro i ⟨mem,out⟩
      exact mem.resolve_right (fun id ↦ out (Set.subset_sUnion_of_mem d id))
    rw [eq] at dep
    obtain ⟨T,sub,circ⟩ := dep.exists_circuit (h.nonempty C c)
    have pos := nullity_mono (center U (⋃₀ P)) sub
    rw [circ.nullity_eq] at pos
    have rank := Outside.pin_rank U (⋃₀ P) C
    have card := Capacity.card U (⋃₀ P)
    unfold nullity at rest pos ⊢
    rw [Set.ncard_union_eq apart]
    omega

theorem crossCount :
    open Finset Matrix Module Function in
    ∀ {E : Type} [Fintype E] (U : Space E) (P : Set (Set E)) (A : Set E),
      Bundle U P → (straddling P A).ncard ≤ cutOrder U A + 1 := by
  intro E _ U P A h
  let Q := straddling P A
  let W := ⋃₀ Q
  have b : Bundle U Q := h.subset fun _ hc ↦ hc.1
  have left : rk U (W ∩ A) = (W ∩ A).ncard := by
    apply b.independent Set.inter_subset_left
    rintro C hc sub
    obtain ⟨i,ic,ia⟩ := hc.2.2
    exact ia (sub ic).2
  have right : rk U (W \ A) = (W \ A).ncard := by
    apply b.independent Set.sdiff_subset
    rintro C hc sub
    obtain ⟨i,ic,ia⟩ := hc.2.1
    exact (sub ic).2 ia
  have rank : overlap U (W ∩ A) (W \ A) = nullity U W := by
    rw [overlap,left,right,Set.inter_union_sdiff,Set.ncard_inter_add_ncard_sdiff_eq_ncard]
    rfl
  refine b.size.trans (Nat.add_le_add_right ?_ 1)
  rw [← rank_cut,← rank]
  exact overlap_mono _ Set.inter_subset_right (fun _ hi ↦ hi.2)

end GroupOptimization.DeltaModularIP.Shared.Grid

/-! # Detecting dependencies by their responses on the axes -/

namespace GroupOptimization.DeltaModularIP.Shared.Grid

open Binary Relations Mark Block Finset
open scoped Classical

variable {E : Type} [Fintype E] {U : Space E} {B D S : Set E} {w : E → Bits E}

/-- Pinning a subset of a coordinate basis retains every other axis. -/
theorem Axes.retained (axes : Axes U B w) (basis : IsBasis U B) (sub : D ⊆ B) :
    IsBasis (center U D) (B \ D) ∧ Axes (center U D) (B \ D) w := by
  have pin := Outside.pin_rank U D (B \ D)
  rw [Set.union_comm,Set.union_sdiff_cancel sub] at pin
  have all := Outside.pin_rank U D Set.univ
  rw [Set.univ_union] at all
  have ind := Capacity.sub_ind basis.1 sub
  have span : rk U B = rk U Set.univ := basis.2
  have count := Set.ncard_inter_add_ncard_sdiff_eq_ncard B D
  rw [Set.inter_eq_right.mpr sub] at count
  have := basis.1
  refine ⟨⟨by omega,by unfold Spans; omega⟩,?_⟩
  rintro r ⟨hr,off⟩
  refine ⟨⟨(axes r hr).1,LinearMap.mem_ker.mpr ?_⟩,fun i hi ↦ (axes r hr).2 i hi.1⟩
  funext i
  have ne : i.val ≠ r := fun eq ↦ off (eq ▸ i.property)
  exact ((axes r hr).2 i (sub i.property)).trans (ite_eq_right ne)

theorem response_eq_dot (x y : Bits E) (support : ∀ i, y i ≠ 0 ↔ i ∈ S) :
    response x S = x ⬝ᵥ y := by
  have eq : S.toFinset = univ.filter (fun i ↦ i ∈ S) := by ext; simp
  rw [response,eq,sum_filter,dotProduct]
  apply sum_congr rfl
  intro i _
  by_cases hi : i ∈ S
  · have one := (by decide : ∀ a : ZMod 2, a ≠ 0 → a = 1) _ ((support i).mpr hi)
    rw [ite_eq_left hi,one,mul_one]
  have zero : y i = 0 := by_contra fun nz ↦ hi ((support i).mp nz)
  rw [ite_eq_right hi,zero,mul_zero]

theorem dep_iff_response (U : Space E) (S : Set E) :
    Dep U S ↔ ∀ x ∈ U, response x S = 0 := by
  constructor
  · intro dep x hx
    obtain ⟨y,hy,support⟩ := dep.word
    exact (response_eq_dot x y support).trans (mem_dual.mp hy x hx)
  intro vanish
  let y : Bits E := fun i ↦ if i ∈ S then 1 else 0
  have support (i : E) : y i ≠ 0 ↔ i ∈ S := by by_cases hi : i ∈ S <;> simp [y,hi]
  refine ⟨y,mem_dual.mpr (fun x hx ↦ (response_eq_dot x y support).symm.trans (vanish x hx)),?_⟩
  ext i
  simp [activeOn,support]

theorem response_expand (basis : IsBasis U B) (axes : Axes U B w) {x : Bits E}
    (hx : x ∈ U) (S : Set E) :
    response x S = ∑ r ∈ B.toFinset, x r * response (w r) S := by
  conv => lhs; rw [basis.expand axes hx]
  simp only [response,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  rw [Finset.sum_comm]

theorem responseLaws :
    open Matrix Module Function in
    ∀ {E : Type} [Fintype E] (U : Space E) (B : Set E) (w : E → Bits E) (S : Set E),
      (Dep U S ↔ ∀ x ∈ U, response x S = 0) ∧
      (IsBasis U B → Axes U B w → (Dep U S ↔ silent w B S)) := by
  intro E _ U B w S
  refine ⟨dep_iff_response U S,fun basis axes ↦ ?_⟩
  rw [dep_iff_response]
  refine ⟨fun vanish r hr ↦ vanish _ (axes r hr).1,?_⟩
  intro quiet x hx
  rw [response_expand basis axes hx S]
  exact Finset.sum_eq_zero fun i hi ↦ by rw [quiet i (Set.mem_toFinset.mp hi),mul_zero]

end GroupOptimization.DeltaModularIP.Shared.Grid

/-! # A dependency on independent circuit blocks uses whole blocks -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Grid

open Finset Matrix Module Binary Function Relations Mark Block
open scoped Classical

variable {E : Type} [Fintype E] {U : Space E} {A B S C D : Set E} {P : Set (Set E)}

theorem isolate (support : (
    ∀ {E : Type} [Fintype E] (U : Space E) (S : Set E),
      (Circuit U S → Dep U S) ∧
      (Dep U S → S.Nonempty → ∃ C ⊆ S, Circuit U C) ∧
      (∀ T, Disjoint S T → overlap U S T = 0 → Dep U (S ∪ T) → Dep U S ∧ Dep U T))) (s : S ⊆ ⋃₀ P) (d : Dep U S) (sep : Skew U P)
    (c : C ∈ P) : Dep U (S ∩ C) := by
  have sub : S \ C ⊆ ⋃₀ (P \ {C}) := by
    rintro x ⟨xs,xc⟩
    obtain ⟨D,hd,xd⟩ := s xs
    exact ⟨D,⟨hd,fun eq ↦ xc ((show D = C from eq) ▸ xd)⟩,xd⟩
  have dis : Disjoint (S ∩ C) (S \ C) := Set.disjoint_left.mpr fun _ a b ↦ b.2 a.2
  have eq := Nat.eq_zero_of_le_zero
    ((overlap_mono U (Set.inter_subset_right (s := S)) sub).trans_eq (sep C c))
  exact ((support U (S ∩ C)).2.2 _ dis eq (by rwa [Set.inter_union_sdiff])).1

theorem circuit_part (support : (
    ∀ {E : Type} [Fintype E] (U : Space E) (S : Set E),
      (Circuit U S → Dep U S) ∧
      (Dep U S → S.Nonempty → ∃ C ⊆ S, Circuit U C) ∧
      (∀ T, Disjoint S T → overlap U S T = 0 → Dep U (S ∪ T) → Dep U S ∧ Dep U T))) (circ : Circuit U C) (d : Dep U (S ∩ C)) :
    S ∩ C = ∅ ∨ C ⊆ S := by
  rcases (S ∩ C).eq_empty_or_nonempty with eq|ne
  · exact Or.inl eq
  obtain ⟨D,sub,h⟩ := (support U _).2.1 d ne
  right
  refine Set.Subset.trans ?_ (sub.trans Set.inter_subset_left)
  by_contra bad
  have rank := circ.minimal D ⟨sub.trans Set.inter_subset_right,bad⟩
  exact h.dep.ne rank

theorem blockBundle :
    ∀ {E : Type} [Fintype E] (U : Space E) (A : Set E) (P : Set (Set E)) (ε : ℕ),
      Blocks U A P → (∀ C ∈ P, overlap U A C = ε) → Bundle U P := by
  intro E _ U A P ε h same
  refine ⟨h.toPieces,?_,?_⟩
  · intro S sub dep C c
    have d := dep.pin A
    have eq : S \ A = S := Set.Subset.antisymm Set.sdiff_subset
      fun _ s ↦ ⟨s,Set.disjoint_left.mp h.outside.symm (sub s)⟩
    rw [eq] at d
    exact circuit_part circuitSupport (h.circuit C c) (isolate circuitSupport sub d h.skew c)
  · intro C c D d ne
    have l := same C c
    have r := same D d
    by_cases z : ε = 0
    · exact (h.zero c (l.trans z)).dependency.add (h.zero d (r.trans z)).dependency (h.apart C c D d ne)
    have := h.one c
    exact (h.pair_pos c d ne (by omega) (by omega)).dependency

end GroupOptimization.DeltaModularIP.Shared.Grid

end

/-! # Forcing a long circuit from the cuts balanced on a sample

Work throughout with all original positions. At each step use a smallest
zero cut containing at least a third of the sample, in the previous such
shore. Thus we need no choices of branch decompositions.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Grid

open Finset Matrix Module Binary Function Relations Mark Block
open scoped Classical

theorem shorter :
    ∀ {E : Type} [Fintype E] (U : Space E) (C A : Set E),
      ConnectedPart U A → C ⊆ A → Circuit U C → 2 ≤ C.ncard →
      (∀ D ⊆ A, Circuit U D → D.ncard ≤ C.ncard) →
      ∀ F ⊆ A, Circuit (center U C) F → F.ncard < C.ncard := shorter_of_join joinCircuits

variable {E : Type} [Fintype E] {U : Space E} {W A : Set E} {p : ℕ}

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

theorem longCircuit :
    ∀ {E : Type} [Fintype E] (U : Space E) (W : Set E) (p a : ℕ),
      1 ≤ p → 3*p ≤ W.ncard → Balanced U W p (a^2 + 1) →
      ∃ C : Set E, Circuit U C ∧ a < C.ncard := by
  intro E _ U W p a hp many bal
  obtain ⟨C,_,circ,high⟩ := bal.long hp many a (cutOrder_univ _) (by rw [Set.inter_univ]; omega)
  exact ⟨C,circ,high⟩

end GroupOptimization.DeltaModularIP.Shared.Grid

end

/-! # Extracting separated intervals from an ordered bundle -/

namespace GroupOptimization.DeltaModularIP.Shared.Grid

open Binary Relations
open scoped Classical

variable {E : Type} [Fintype E] {U : Space E} {X Y : Set E} {P : Set (Set E)}
    {t : ℕ} {f : E → ℕ}

theorem BasisOrder.slots (h : BasisOrder U X Y P t f) (i : ℕ) :
    (straddling P {e | f e < i}).ncard ≤ t+1 := by
  have bound := crossCount U P (prefixSet X Y f i) h.bundle
  rw [(h.tight i).2.2] at bound
  refine (Set.ncard_le_ncard ?_).trans bound
  rintro C ⟨c,⟨e,ec,early⟩,⟨a,ac,late⟩⟩
  have away := h.off.mono_right (Set.subset_sUnion_of_mem c)
  refine ⟨c,⟨e,ec,.inr ⟨Set.disjoint_right.mp away ec,early⟩⟩,a,ac,?_⟩
  rintro (ax|⟨_,al⟩)
  · exact Set.disjoint_left.mp away (.inl ax) ac
  exact late al

namespace Intervals

def remaining (P : Set (Set E)) (f : E → ℕ) (s : ℕ) :=
  {C ∈ P | ∀ e ∈ C, s ≤ f e}

/-- The first strand to finish is the only one that can lie wholly
before the new boundary. All other discarded strands cross it. -/
theorem first (p : Pieces P) (inj : Set.InjOn f (⋃₀ P))
    (small : ∀ i, (straddling P {e | f e < i}).ncard ≤ t+1)
    (s : ℕ) (ne : (remaining P f s).Nonempty) :
    ∃ j > s, (∃ C ∈ P, C ⊆ region f s j) ∧
      (remaining P f s).ncard ≤ (remaining P f j).ncard + (t+2) := by
  have endpoint (C : Set E) : ∃ x : E, C ∈ P → x ∈ C ∧ ∀ y ∈ C, f y ≤ f x := by
    by_cases c : C ∈ P
    · obtain ⟨x,xc,maximal⟩ := Set.exists_max_image C f C.toFinite (p.nonempty C c)
      exact ⟨x,fun _ ↦ ⟨xc,maximal⟩⟩
    obtain ⟨D,d⟩ := ne
    obtain ⟨x,_⟩ := p.nonempty D d.1
    exact ⟨x,fun mem ↦ (c mem).elim⟩
  choose last ok using endpoint
  obtain ⟨C,⟨c,lo⟩,least⟩ := Set.exists_min_image (remaining P f s)
    (fun D ↦ f (last D)) (Set.toFinite _) ne
  obtain ⟨lc,high⟩ := ok C c
  let j := f (last C) + 1
  refine ⟨j,Nat.lt_succ_of_le (lo _ lc),⟨C,c,fun e he ↦
    ⟨lo e he,Nat.lt_succ_of_le (high _ he)⟩⟩,?_⟩
  have cover : remaining P f s ⊆ remaining P f j ∪ insert C (straddling P {e | f e < j}) := by
    intro D d
    by_cases keep : ∀ e ∈ D, j ≤ f e
    · exact .inl ⟨d.1,keep⟩
    push Not at keep
    obtain ⟨e,ed,early⟩ := keep
    by_cases eq : D = C
    · exact .inr (.inl eq)
    have ld := (ok D d.1).1
    have diff : f (last C) ≠ f (last D) := by
      intro same
      have same' := inj (Set.subset_sUnion_of_mem c lc) (Set.subset_sUnion_of_mem d.1 ld) same
      exact Set.disjoint_left.mp (p.apart D d.1 C c eq) ld (same' ▸ lc)
    have late : j ≤ f (last D) := lt_of_le_of_ne (least D d) diff
    exact .inr (.inr ⟨d.1,⟨e,ed,early⟩,last D,ld,not_lt.mpr late⟩)
  refine (Set.ncard_le_ncard cover).trans ((Set.ncard_union_le _ _).trans
    (Nat.add_le_add_left ((Set.ncard_insert_le _ _).trans ?_) _))
  exact Nat.add_le_add_right (small j) _

theorem choose_slots (p : Pieces P) (inj : Set.InjOn f (⋃₀ P))
    (small : ∀ i, (straddling P {e | f e < i}).ncard ≤ t+1)
    (l s : ℕ) (many : l * (t+2) ≤ (remaining P f s).ncard) :
    ∃ g : ℕ → ℕ, g 0 = s ∧ Slots P f g l := by
  induction l generalizing s with
  | zero =>
    exact ⟨fun i ↦ s+i,rfl,fun _ _ lt ↦ Nat.add_lt_add_left lt _,fun _ lt ↦ by omega⟩
  | succ l ih =>
    rw [Nat.succ_mul] at many
    obtain ⟨j,gt,block,count⟩ := first p inj small s
      ((Set.ncard_pos (Set.toFinite _)).mp (by omega))
    obtain ⟨g,base,mono,rest⟩ := ih j (by omega)
    let next : ℕ → ℕ
      | 0 => s
      | i+1 => g i
    refine ⟨next,rfl,?_,?_⟩
    · intro a b lt
      cases b with
      | zero => omega
      | succ b =>
        cases a with
        | zero => exact (gt.trans_le (base.ge.trans (mono.monotone (Nat.zero_le b))))
        | succ a => exact mono (Nat.lt_of_succ_lt_succ lt)
    intro i hi
    cases i with
    | zero =>
      change ∃ C ∈ P, C ⊆ region f s (g 0)
      rwa [base]
    | succ i => exact rest i (Nat.lt_of_succ_lt_succ hi)

end Intervals

theorem broadSlots :
    open Finset Matrix Module Function Mark Block in
    ∀ t l : ℕ, ∃ k : ℕ, ∀ {E : Type} [Fintype E] (P : Set (Set E)) (f : E → ℕ),
      Pieces P → Set.InjOn f (⋃₀ P) →
      (∀ i, (straddling P {e | f e < i}).ncard ≤ t+1) →
      k ≤ P.ncard → ∃ g, Slots P f g l := by
  intro t l
  refine ⟨l*(t+2),?_⟩
  intro E _ P f p inj small many
  have sub : P ⊆ Intervals.remaining P f 0 := fun _ c ↦ ⟨c,fun _ _ ↦ Nat.zero_le _⟩
  obtain ⟨g,_,slots⟩ := Intervals.choose_slots p inj small l 0
    (many.trans (Set.ncard_le_ncard sub))
  exact ⟨g,slots⟩

end GroupOptimization.DeltaModularIP.Shared.Grid

/-! # The rank contribution of repeated rows -/

namespace GroupOptimization.DeltaModularIP.Shared.Grid.Few

open Binary Relations Mark Block Module
open scoped Classical

variable {E : Type} [Fintype E] {V U : Space E} {K X Y D : Set E}
    {w : E → Bits E} {t : ℕ} {z : E → RowType t}

/-- Only one projected basis word is needed per row type. -/
theorem rank_types (basis : IsBasis V K) (axes : Axes V K w)
    (same : ∀ r ∈ K, ∀ s ∈ K, z r = z s → ∀ i ∈ Y, w r i = w s i) :
    rk V Y ≤ (z '' K).ncard := by
  let row (r : E) := restrictCoords (ZMod 2) Y (w r)
  have span : project V Y ≤ Submodule.span (ZMod 2) (row '' K) := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_project.mp hy
    rw [basis.expand axes hx,map_sum]
    apply Submodule.sum_mem
    intro r hr
    rw [map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨r,Set.mem_toFinset.mp hr,rfl⟩)
  refine (Submodule.finrank_mono span).trans ((finrank_span_le_ncard _ (Set.toFinite _)).trans ?_)
  choose rep inside eq using fun a : ↥(z '' K) ↦
    (show ∃ i ∈ K, z i = a.val from a.property)
  have onto : row '' K ⊆ Set.range (fun a ↦ row (rep a)) := by
    rintro _ ⟨r,hr,rfl⟩
    let a : ↥(z '' K) := ⟨z r,⟨r,hr,rfl⟩⟩
    exact ⟨a,funext fun i ↦ same _ (inside a) r hr (eq a) i i.property⟩
  apply (Set.ncard_le_ncard onto).trans
  rw [← Nat.card_coe_set_eq,← Nat.card_coe_set_eq]
  exact Nat.card_le_card_of_surjective (Set.rangeFactorization _) Set.rangeFactorization_surjective

theorem retained_rank (ind : rk U (Y ∪ D) = (Y ∪ D).ncard) (off : Disjoint Y D) :
    rk (center U D) Y = Y.ncard := by
  have pin := Outside.pin_rank U D Y
  rw [ind,Set.ncard_union_eq off,Capacity.sub_ind ind Set.subset_union_right] at pin
  omega

theorem remaining (R : Set E) (sub : K ⊆ R) (off : Disjoint X R)
    (basis : IsBasis U (X ∪ R)) (axes : Axes U (X ∪ R) w) :
    IsBasis (center (center U (R \ K)) X) K ∧ Axes (center (center U (R \ K)) X) K w := by
  have inc : (R \ K) ∪ X ⊆ X ∪ R := Set.union_subset
    (Set.sdiff_subset.trans Set.subset_union_right) Set.subset_union_left
  have eq : (X ∪ R) \ ((R \ K) ∪ X) = K := by
    ext i
    have : i ∈ K → i ∈ R := fun hi ↦ sub hi
    have : i ∈ X → i ∉ R := fun hi ↦ Set.disjoint_left.mp off hi
    simp only [Set.mem_union,Set.mem_sdiff]
    tauto
  have result := axes.retained basis inc
  rwa [eq,center_union] at result

end GroupOptimization.DeltaModularIP.Shared.Grid.Few

/-! # Whole strands bound the nullity of their union -/

namespace GroupOptimization.DeltaModularIP.Shared.Grid.Few

open Binary Relations Mark Block
open scoped Classical

variable {E : Type} [Fintype E] {U : Space E} {P Q : Set (Set E)}
    {X Y W A K : Set E} {t : ℕ} {f : E → ℕ} {w : E → Bits E}
    {z : E → RowType t} {H : E → Set (RowType t)} {Z : Set (RowType t)}
    {σ : Set E → ℕ} {F : Set (Set (RowType t))}

/-- Deleting one label per strand leaves an independent set. -/
theorem whole_bound (parts : Pieces Q)
    (whole : ∀ A ⊆ ⋃₀ Q, Dep U A → ∀ C ∈ Q, A ∩ C = ∅ ∨ C ⊆ A) :
    nullity U (⋃₀ Q) ≤ Q.ncard := by
  choose rep hit using fun C : Q ↦ parts.nonempty C.val C.property
  let L := Set.range rep
  have size : L.ncard ≤ Q.ncard := by
    rw [← Nat.card_coe_set_eq,← Nat.card_coe_set_eq]
    exact Nat.card_le_card_of_surjective (Set.rangeFactorization rep) Set.rangeFactorization_surjective
  have ind : (⋃₀ Q \ L).ncard ≤ rk U (⋃₀ Q \ L) := by
    by_contra! dep
    obtain ⟨B,sub,circ⟩ := find_circuit dep
    obtain ⟨i,hi⟩ := circ.nonempty
    obtain ⟨C,c,ic⟩ := (sub hi).1
    rcases whole B (sub.trans Set.sdiff_subset) circ.dependency C c with empty | full
    · exact empty.subset ⟨hi,ic⟩
    exact (sub (full (hit ⟨C,c⟩))).2 (Set.mem_range_self _)
  have le := ind.trans (Linking.mono U Set.sdiff_subset)
  have count := Set.ncard_inter_add_ncard_sdiff_eq_ncard (⋃₀ Q) L
  have bound := Set.ncard_le_ncard (show (⋃₀ Q) ∩ L ⊆ L from Set.inter_subset_right)
  unfold nullity
  omega

/-- A row whose type is absent from the pattern has no response anywhere
on the selected strands. -/
theorem silence (h : Repeated U X Y P Q t f w z H W Z σ F)
    (sub : A ⊆ ⋃₀ Q) (quiet : silent w (W ∩ z ⁻¹' (⋃₀ F)) A) :
    silent w W A := by
  intro r hr
  by_cases hit : z r ∈ ⋃₀ F
  · exact quiet r ⟨hr,hit⟩
  apply Finset.sum_eq_zero
  intro e he
  obtain ⟨C,c,ec⟩ := sub (Set.mem_toFinset.mp he)
  rw [h.table.bit r (h.win.rows hr) e ⟨C,h.win.sub c,ec⟩,ite_eq_right]
  intro pair
  have mem : H e ∩ Z ∈ F := by
    rw [← h.same C c]
    exact ⟨e,ec,rfl⟩
  exact hit ⟨_,mem,pair.2,h.win.types.subset ⟨r,hr,rfl⟩⟩

theorem nullity_bound (h : Repeated U X Y P Q t f w z H W Z σ F) (V : Space E)
    (axes : Axes V (W ∩ z ⁻¹' (⋃₀ F)) w) :
    nullity V (⋃₀ Q) ≤ Q.ncard := by
  apply whole_bound (h.table.bundle.toPieces.subset h.win.sub)
  intro A sub dep
  exact h.sums A sub (silence h sub fun r hr ↦
    (dep_iff_response _ _).mp dep _ (axes r hr).1)

end GroupOptimization.DeltaModularIP.Shared.Grid.Few

/-! # Connectivity when the repeated pattern uses few row types -/

namespace GroupOptimization.DeltaModularIP.Shared.Grid

open Binary Relations Mark Block
open scoped Classical

namespace Few

variable {E : Type} [Fintype E] {U V : Space E} {X Y S : Set E} {Q : Set (Set E)}

/-- The bundle already supplies all but at most one of the dependencies
seen after pinning the first terminal. -/
theorem overlap_bound (bundle : Bundle U Q) (sub : V ≤ U)
    (low : nullity (center V X) (⋃₀ Q) ≤ Q.ncard) : overlap V (⋃₀ Q) X ≤ 1 := by
  have up : rk V (⋃₀ Q) ≤ rk U (⋃₀ Q) :=
    Submodule.finrank_mono (project_mono sub _)
  have lower := bundle.size
  have pin := Outside.pin_rank V X (⋃₀ Q)
  have := Capacity.card U (⋃₀ Q)
  unfold nullity at low lower
  unfold overlap
  omega

theorem connects {t m : ℕ} (full : rk V Y = t)
    (small : rk (center V X) Y ≤ m) (loss : overlap V S X ≤ 1) :
    Connects (center V S) X Y (t - m - 1) := by
  have left : t - m ≤ overlap V Y X := by
    have pin := Outside.pin_rank V X Y
    unfold overlap
    omega
  have lower := left.trans (Capacity.mono_left V X (show Y ⊆ S ∪ Y from Set.subset_union_right))
  rw [← overlap_pin,overlap_comm (center V S)] at lower
  have bound : t - m - 1 ≤ overlap (center V S) X Y := by omega
  exact fun A sub dis ↦ bound.trans (Capacity.connects_overlap _ _ _ A sub dis)

end Few

theorem fewTypes :
    open Finset Matrix Module Function in
    ∀ {E : Type} [Fintype E] (U : Space E) (X Y : Set E) (P Q : Set (Set E)) (t : ℕ)
      (f : E → ℕ) (w : E → Bits E) (z : E → RowType t) (H : E → Set (RowType t))
      (W : Set E) (Z : Set (RowType t)) (σ : Set E → ℕ) (F : Set (Set (RowType t))),
      Repeated U X Y P Q t f w z H W Z σ F →
        Connects (center U (⋃₀ Q)) X Y (t - (⋃₀ F).ncard - 1) := by
  intro E _ U X Y P Q t f w z H W Z σ F h
  let R := ordinary X Y P
  let K := W ∩ z ⁻¹' (⋃₀ F)
  let D := R \ K
  let V := center U D
  have sub : K ⊆ R := Set.inter_subset_left.trans h.win.rows
  have xr : Disjoint X R := Set.disjoint_left.mpr fun _ x r ↦ r (.inl (.inl x))
  have yr : Disjoint Y R := Set.disjoint_left.mpr fun _ y r ↦ r (.inl (.inr y))
  obtain ⟨basis,axes⟩ := Few.remaining R sub xr h.table.first h.table.axes
  have full : rk V Y = t := by
    have ind := Capacity.sub_ind h.table.last.1
      (show Y ∪ D ⊆ Y ∪ R from Set.union_subset_union_right _ Set.sdiff_subset)
    have off := yr.mono_right (show D ⊆ R from Set.sdiff_subset)
    exact (Few.retained_rank ind off).trans h.table.right
  have small : rk (center V X) Y ≤ (⋃₀ F).ncard := by
    have cost : rk (center V X) Y ≤ (z '' K).ncard :=
      Few.rank_types basis axes fun r hr s hs ↦ (h.table.tag r (sub hr) s (sub hs)).mp
    apply cost.trans
    refine Set.ncard_le_ncard ?_
    rintro _ ⟨r,hr,rfl⟩
    exact hr.2
  have loss : overlap V (⋃₀ Q) X ≤ 1 :=
    Few.overlap_bound (h.table.bundle.subset h.win.sub) (show V ≤ U from inf_le_left)
      (Few.nullity_bound h (center V X) axes)
  have link := Few.connects full small loss
  unfold V at link
  rw [← center_union,Set.union_comm,center_union] at link
  exact link.unpin

end GroupOptimization.DeltaModularIP.Shared.Grid

/-! # Copies within a bundle

Each strand of a bundle of size at least three has two different
partners. Intersecting those pair supports isolates the strand. It
therefore contains all copies of each of its labels.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Grid.Series

open Binary Relations Mark Block
open scoped Classical

variable {E : Type} [Fintype E] {U V : Space E} {P : Set (Set E)}
    {C D S : Set E} {i : E}

theorem partners (many : 3 ≤ P.ncard) (C : Set E) :
    ∃ A ∈ P, ∃ B ∈ P, C ≠ A ∧ C ≠ B ∧ A ≠ B := by
  have one : ¬ P ⊆ {C} := by
    intro sub
    have := Set.ncard_le_ncard sub
    rw [Set.ncard_singleton] at this
    omega
  obtain ⟨A,a,out⟩ := Set.not_subset.mp one
  have ca : C ≠ A := Ne.symm out
  have two : ¬ P ⊆ {C,A} := by
    intro sub
    have := Set.ncard_le_ncard sub
    rw [Set.ncard_pair ca] at this
    omega
  obtain ⟨B,b,off⟩ := Set.not_subset.mp two
  refine ⟨A,a,B,b,ca,?_,?_⟩
  · exact fun eq ↦ off (Set.mem_insert_iff.mpr (.inl eq.symm))
  exact fun eq ↦ off (Set.mem_insert_iff.mpr (.inr eq.symm))

theorem avoid (p : Bundle (free U D) P) (many : 3 ≤ P.ncard) : Disjoint (⋃₀ P) D := by
  apply Set.disjoint_left.mpr
  rintro i ⟨C,c,hi⟩ hd
  obtain ⟨A,a,_,_,ne,_⟩ := partners many C
  obtain ⟨x,hx,supp⟩ := p.pair C c A a ne
  rw [free,dual_dual] at hx
  exact (supp.symm.subset (.inl hi)).2 ((Wing.mem_center_iff.mp hx).2 i hd)

theorem same (sub : dual U ≤ V) (dep : Dep U S) (hi : i ∈ S) : copies V i ⊆ S := by
  obtain ⟨x,hx,rfl⟩ := dep
  intro j hj
  exact ⟨Set.mem_univ _,(hj x (sub hx)).trans_ne hi.2⟩

theorem contains (sub : dual U ≤ V) (p : Bundle U P) (many : 3 ≤ P.ncard)
    (c : C ∈ P) (hi : i ∈ C) : copies V i ⊆ C := by
  obtain ⟨A,a,B,b,ca,cb,ab⟩ := partners many C
  have left := same sub (p.pair C c A a ca) (show i ∈ C ∪ A from .inl hi)
  have right := same sub (p.pair C c B b cb) (show i ∈ C ∪ B from .inl hi)
  intro j hj
  exact (left hj).resolve_right fun ja ↦ (right hj).elim
    (Set.disjoint_left.mp (p.apart A a C c ca.symm) ja)
    (Set.disjoint_left.mp (p.apart A a B b ab) ja)

theorem meets (detect : center (dual U) S = ⊥) (dep : Dep U C) (ne : C.Nonempty) :
    ∃ i ∈ C, i ∈ S := by
  obtain ⟨x,hx,rfl⟩ := dep
  by_contra! miss
  have pin : x ∈ center (dual U) S := by
    refine Wing.mem_center_iff.mpr ⟨hx,fun i his ↦ ?_⟩
    by_contra nz
    exact miss i ⟨Set.mem_univ _,nz⟩ his
  rw [detect,Submodule.mem_bot] at pin
  obtain ⟨i,_,nz⟩ := ne
  exact nz (congrFun pin i)

end GroupOptimization.DeltaModularIP.Shared.Grid.Series

/-! # Restoring cleared positions as free coordinates

Freeing pinned labels adds exactly one dimension for each newly free
position on a shore. These contributions cancel in the cut order.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Grid

open Binary Relations Mark Block
open scoped Classical

variable {E : Type} [Fintype E] (U : Space E)

theorem free_union (D B : Set E) : free U (D ∪ B) = free (free U D) B := by
  simp only [free,dual_dual,center_union]

namespace Clearing

theorem membership {x : Bits E} {D : Set E} :
    x ∈ free U D ↔ ∃ y ∈ U, ∀ i ∉ D, y i = x i := by
  rw [free,PanelDuality.dual_center,dual_dual]

theorem commute {J D : Set E} (dis : Disjoint J D) :
    center (free U D) J = free (center U J) D := by
  ext x
  rw [Wing.mem_center_iff,membership,membership]
  constructor
  · rintro ⟨⟨y,hy,same⟩,zero⟩
    refine ⟨y,Wing.mem_center_iff.mpr ⟨hy,?_⟩,same⟩
    intro i hi
    exact (same i (Set.disjoint_left.mp dis hi)).trans (zero i hi)
  rintro ⟨y,hy,same⟩
  obtain ⟨mem,zero⟩ := Wing.mem_center_iff.mp hy
  refine ⟨⟨y,mem,same⟩,fun i hi ↦ ?_⟩
  exact (same i (Set.disjoint_left.mp dis hi)).symm.trans (zero i hi)

theorem rank (J D S : Set E) :
    rk (cleared U J D) S = rk (free (center U J) D) S + ((J \ D) ∩ S).ncard := by
  have join : (S \ (J ∪ D)) ∪ J = (S \ D) ∪ J := by
    ext i
    simp only [Set.mem_union,Set.mem_sdiff]
    tauto
  have same : rk (center U J) (S \ (J ∪ D)) = rk (center U J) (S \ D) := by
    apply Nat.add_right_cancel (m := rk U J)
    rw [Outside.pin_rank,Outside.pin_rank,join]
  have split : S ∩ (J ∪ D) = (S ∩ D) ∪ (J \ D) ∩ S := by
    ext i
    simp only [Set.mem_union,Set.mem_sdiff,Set.mem_inter_iff]
    tauto
  have dis : Disjoint (S ∩ D) ((J \ D) ∩ S) := Set.disjoint_left.mpr fun _ l r ↦ r.1.2 l.2
  rw [cleared,freeRank,freeRank,same,split,Set.ncard_union_eq dis,add_assoc]

theorem order (J D S : Set E) :
    cutOrder (cleared U J D) S = cutOrder (free (center U J) D) S := by
  have cut (V : Space E) : cutOrder V S + rk V Set.univ = rk V S + rk V Sᶜ := by
    rw [rank_univ]
    exact cutOrder_add_finrank V S
  have left := cut (cleared U J D)
  rw [rank,rank,rank,Set.inter_univ] at left
  have right := cut (free (center U J) D)
  have split := Set.ncard_inter_add_ncard_sdiff_eq_ncard (J \ D) S
  rw [Set.sdiff_eq (J \ D)] at split
  omega

theorem coloop {D : Set E} {e : E} (mem : e ∈ D) :
    rk (free U D) {e}ᶜ < rk (free U D) Set.univ := by
  have strict : {e}ᶜ ∩ D ⊂ (Set.univ ∩ D) :=
    ⟨Set.inter_subset_inter_left D (Set.subset_univ _),
      fun le ↦ (le ⟨Set.mem_univ e,mem⟩).1 rfl⟩
  rw [freeRank,freeRank]
  exact Nat.add_lt_add_of_le_of_lt
    (Linking.mono U (fun _ m ↦ ⟨Set.mem_univ _,m.2⟩)) (Set.ncard_lt_ncard strict)

end Clearing

theorem clearLaws :
    open Finset Matrix Module Function in
    ∀ {E : Type} [Fintype E] (U : Space E) (J D : Set E),
      (Disjoint J D → center (free U D) J = free (center U J) D) ∧
      (∀ S, cutOrder (cleared U J D) S = cutOrder (free (center U J) D) S) ∧
      (∀ e ∈ J ∪ D, rk (cleared U J D) {e}ᶜ < rk (cleared U J D) Set.univ) :=
  fun U J D ↦ ⟨Clearing.commute U,Clearing.order U J D,fun _ mem ↦ Clearing.coloop _ mem⟩

end GroupOptimization.DeltaModularIP.Shared.Grid

/-! # A bounded long circuit avoiding the used labels -/

namespace GroupOptimization.DeltaModularIP.Shared.Grid

open Binary Relations Mark Block
open scoped Classical

variable {E : Type} [Fintype E] {U : Space E} {C W D : Set E}

/-- A free label cannot occur in a circuit. The other labels retain their
ranks, so the same set is a circuit before deletion. -/
theorem Circuit.of_free (h : Circuit (free U D) C) : Circuit U C ∧ Disjoint D C := by
  have sub : C ⊆ Dᶜ := Compression.circuit_sub (U := U) (by rwa [compl_compl])
  have dis : Disjoint C D := Set.disjoint_left.mpr fun _ hc ↦ sub hc
  refine ⟨⟨?_,?_⟩,dis.symm⟩
  · exact (Sample.retained U dis).symm.trans_lt h.dep
  · intro S strict
    exact (Sample.retained U (dis.mono_left strict.1)).symm.trans (h.minimal S strict)

theorem Balanced.free_loss {p k : ℕ} (bal : Balanced U W p k) (H : Set E) :
    Balanced (free U H) W p (k - H.ncard) := by
  intro A l r
  have loss := Padded.loss (dual U) H A
  rw [cutOrder_dual] at loss
  rw [free,cutOrder_dual]
  exact Nat.sub_le_iff_le_add.mpr ((bal A l r).trans loss)

theorem freshCircuit :
    open Finset Matrix Module Function in
    ∀ d h a m : ℕ, ∃ b : ℕ,
      ∀ {E : Type} [Fintype E] (U : Space E) (T H : Set E),
        Trim U d h → FullyLinked U T → b ≤ T.ncard → H.ncard ≤ a →
        ∃ C : Set E, Circuit U C ∧ Disjoint H C ∧ m < C.ncard ∧ C.ncard ≤ b := by
  intro d h a m
  let p := m^2 + a + d + 1
  let b := 3*p + 2^(6*p) * (h * 2^p)
  refine ⟨b,?_⟩
  intro E _ U T H trim linked many used
  have enough : 3*p ≤ T.ncard := (Nat.le_add_right _ _).trans many
  obtain ⟨W,sub,size⟩ := Set.exists_subset_card_eq enough
  obtain ⟨X,small,_,bal⟩ := smallSample U T W p d h trim linked sub size
  have strong : Balanced (free (free U Xᶜ) H) W p (m^2 + 1) := by
    intro A l r
    have bound := bal.free_loss H A l r
    unfold p at bound
    omega
  obtain ⟨C,c,long⟩ := longCircuit _ W p m (by unfold p; omega) size.ge strong
  obtain ⟨kept,off⟩ := c.of_free
  have inside := Compression.circuit_sub kept
  exact ⟨C,kept.of_free.1,off,long,(Set.ncard_le_ncard inside).trans small⟩

end GroupOptimization.DeltaModularIP.Shared.Grid

/-! # Updating the sets of pinned and deleted positions -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Grid

open Finset Matrix Module Binary Function Relations Mark Block
open scoped Classical

variable {E : Type} [Fintype E] {U : Space E} {X Y J D F : Set E} {P : Set (Set E)} {t : ℕ}

theorem cleared_empty (U : Space E) : cleared U ∅ ∅ = U := by
  have z (V : Space E) : center V ∅ = V := by
    ext x
    simp [Wing.mem_center_iff]
  rw [cleared,free,Set.empty_union,z,z,dual_dual]

theorem cleared_pin (laws : (
    ∀ {E : Type} [Fintype E] (U : Space E) (J D : Set E),
      (Disjoint J D → center (free U D) J = free (center U J) D) ∧
      (∀ S, cutOrder (cleared U J D) S = cutOrder (free (center U J) D) S) ∧
      (∀ e ∈ J ∪ D, rk (cleared U J D) {e}ᶜ < rk (cleared U J D) Set.univ))) (U : Space E) (off : Disjoint F (J ∪ D)) (S : Set E) :
    cutOrder (cleared U (J ∪ F) D) S = cutOrder (center (cleared U J D) F) S := by
  have eq : cleared U (J ∪ F) D = cleared U (J ∪ F) (J ∪ D) := by
    unfold cleared
    rw [← Set.union_assoc (J ∪ F) J D,
      Set.union_eq_self_of_subset_right Set.subset_union_left]
  rw [eq,(laws U (J ∪ F) (J ∪ D)).2.1,cleared,(laws (center U J) F (J ∪ D)).1 off,
    center_union]

theorem LinkedBundle.shorten_at (net : LinkedBundle U X Y P t)
    (pins : J ⊆ ⋃₀ P) (delete : D ⊆ ordinary X Y P)
    (link : Connects (cleared U J D) X Y t) :
    LinkedBundle (cleared U J D) X Y (shorten P J) t := by
  obtain ⟨b,labels,_⟩ := pinBundle U P J net.bundle pins
  have dis : Disjoint (⋃₀ (shorten P J)) (J ∪ D) := by
    rw [labels]
    exact Set.disjoint_left.mpr fun _ hx h ↦ h.elim hx.2
      (fun hd ↦ delete hd (.inr hx.1))
  refine ⟨net.sep,net.left,net.right,link,deleteBundle _ _ _ b dis,?_⟩
  rw [labels]
  exact net.off.mono_right Set.sdiff_subset

end GroupOptimization.DeltaModularIP.Shared.Grid

end

/-! # Maximizing contractions within a bundle and deletions outside -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Grid

open Finset Matrix Module Binary Function Relations Mark Block
open scoped Classical

variable {E : Type} [Fintype E] {U : Space E} {X Y J D : Set E} {P : Set (Set E)} {t : ℕ}

theorem LinkedBundle.maximal (net : LinkedBundle U X Y P t) (laws : (
    ∀ {E : Type} [Fintype E] (U : Space E) (J D : Set E),
      (Disjoint J D → center (free U D) J = free (center U J) D) ∧
      (∀ S, cutOrder (cleared U J D) S = cutOrder (free (center U J) D) S) ∧
      (∀ e ∈ J ∪ D, rk (cleared U J D) {e}ᶜ < rk (cleared U J D) Set.univ))) :
    ∃ J ⊆ ⋃₀ P, ∃ D ⊆ ordinary X Y P, Prepared (cleared U J D) X Y (shorten P J) t := by
  let choices := {p : Set E × Set E | p.1 ⊆ ⋃₀ P ∧ p.2 ⊆ ordinary X Y P ∧
    Connects (cleared U p.1 p.2) X Y t}
  have init : (∅,∅) ∈ choices :=
    ⟨Set.empty_subset _,Set.empty_subset _,by simpa only [cleared_empty] using net.link⟩
  obtain ⟨⟨J,D⟩,⟨pins,del,con⟩,best⟩ :=
    Set.exists_max_image choices (fun p ↦ p.1.ncard + p.2.ncard) choices.toFinite ⟨_,init⟩
  dsimp only at pins del con best
  refine ⟨J,pins,D,del,net.shorten_at pins del con,?_,?_⟩
  · intro e he good
    rw [sUnion_shorten] at he
    have dis : Disjoint {e} (J ∪ D) := Set.disjoint_singleton_left.mpr
      fun m ↦ m.elim he.2 (fun d ↦ del d (.inr he.1))
    have ok : Connects (cleared U (J ∪ {e}) D) X Y t := by
      intro S sub sep
      rw [cleared_pin laws U dis]
      exact good S sub sep
    have size := best (J ∪ {e},D) ⟨Set.union_subset pins (Set.singleton_subset_iff.mpr he.1),del,ok⟩
    dsimp only at size
    rw [Set.union_comm J,Set.singleton_union,Set.ncard_insert_of_notMem he.2] at size
    omega
  · intro e he good
    by_cases hit : e ∈ J ∪ D
    · exact (laws U J D).2.2 _ hit
    have was : e ∈ ordinary X Y P := by
      unfold ordinary at he
      rw [sUnion_shorten] at he
      exact fun m ↦ he (m.imp_right fun mem ↦ ⟨mem,fun j ↦ hit (.inl j)⟩)
    have ok : Connects (cleared U J (D ∪ {e})) X Y t := by
      rw [cleared,← Set.union_assoc,free_union _ (J ∪ D)]
      exact good
    have size := best (J,D ∪ {e}) ⟨pins,Set.union_subset del (Set.singleton_subset_iff.mpr was),ok⟩
    dsimp only at size
    have miss : e ∉ D := fun d ↦ hit (.inr d)
    rw [Set.union_comm D,Set.singleton_union,Set.ncard_insert_of_notMem miss] at size
    omega

end GroupOptimization.DeltaModularIP.Shared.Grid

end

/-! # Pinning a subfamily of strands

Whole strands outside the pinned family survive unchanged. If each
strand is itself a dependency, it is a circuit even after pinning
all the other strands. Comparing ranks gives skewness.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Grid

open Relations Mark Block
open scoped Classical

variable {E : Type} [Fintype E] {U : Space E} {P Q : Set (Set E)} {C : Set E}

theorem Direct.subset (dir : Direct U P) (sub : Q ⊆ P) : Direct U Q := by
  refine ⟨dir.toPieces.subset sub,fun C c ↦ dir.circuit C (sub c),?_⟩
  intro C c
  have incl : ⋃₀ (Q \ {C}) ⊆ ⋃₀ (P \ {C}) :=
    Set.sUnion_mono (fun _ m ↦ ⟨sub m.1,m.2⟩)
  exact Nat.eq_zero_of_le_zero ((overlap_mono U Set.Subset.rfl incl).trans_eq
    (dir.skew C (sub c)))

theorem Direct.bundle (dir : Direct U P) : Bundle U P := by
  refine ⟨dir.toPieces,?_,?_⟩
  · intro S sub dep C c
    exact circuit_part circuitSupport (dir.circuit C c) (isolate circuitSupport sub dep dir.skew c)
  intro C c D d ne
  exact (dir.circuit C c).dependency.add (dir.circuit D d).dependency (dir.apart C c D d ne)

namespace Reserve

omit [Fintype E] in
theorem avoid (p : Pieces P) (sub : Q ⊆ P) (c : C ∈ P \ Q) :
    C \ (⋃₀ Q) = C := by
  have inc : Q ⊆ P \ {C} := by
    intro D d
    exact ⟨sub d,fun eq ↦ c.2 ((show D = C from eq) ▸ d)⟩
  have dis := (p.rest c.1).mono_right (Set.sUnion_mono inc)
  exact Set.Subset.antisymm Set.sdiff_subset fun _ h ↦ ⟨h,Set.disjoint_left.mp dis h⟩

theorem pin (h : Bundle U P) (sub : Q ⊆ P) : Bundle (center U (⋃₀ Q)) (P \ Q) := by
  apply (pinBundle U P (⋃₀ Q) h (Set.sUnion_mono sub)).1.subset
  intro C c
  have eq := avoid h.toPieces sub c
  obtain ⟨i,hi⟩ := h.nonempty C c.1
  exact ⟨C,⟨c.1,fun le ↦ (eq.symm.subset hi).2 (le hi)⟩,eq⟩

theorem strand (h : Bundle U P) (c : C ∈ P) (dep : Dep U C) : Circuit U C := by
  obtain ⟨S,sub,circ⟩ := dep.exists_circuit (h.nonempty C c)
  have whole := h.whole S (sub.trans (Set.subset_sUnion_of_mem c)) circ.dependency C c
  have eq : S = C := Set.Subset.antisymm sub (whole.resolve_left fun empty ↦ by
    obtain ⟨i,hi⟩ := circ.nonempty
    exact empty.subset ⟨hi,sub hi⟩)
  exact eq ▸ circ

theorem direct (h : Bundle U P) (all : ∀ C ∈ P, Dep U C) : Direct U P := by
  refine ⟨h.toPieces,fun C c ↦ strand h c (all C c),?_⟩
  intro C c
  let Q := P \ {C}
  have out : C ∈ P \ Q := ⟨c,fun bad ↦ bad.2 rfl⟩
  have sub : Q ⊆ P := Set.sdiff_subset
  have dep := (all C c).pin (⋃₀ Q)
  rw [avoid h.toPieces sub out] at dep
  have old := (strand h c (all C c)).card_eq
  have new := (strand (pin h sub) out dep).card_eq
  apply (overlap_zero_iff U C (⋃₀ Q)).mpr
  rw [← Outside.pin_rank]
  omega

end Reserve

end GroupOptimization.DeltaModularIP.Shared.Grid

/-! # Reserving one strand and contracting independent circuit families -/

namespace GroupOptimization.DeltaModularIP.Shared.Grid

open Relations Mark Block

theorem oneReserve :
    open Finset Matrix Module Binary Function in
    open scoped Classical in
    ∀ {E : Type} [Fintype E] (U : Space E) (P : Set (Set E)) (R : Set E),
      Bundle U P → R ∈ P → Direct (center U R) (P \ {R}) := by
  intro E _ U P R h r
  have rest := Reserve.pin h (Set.singleton_subset_iff.mpr r)
  rw [Set.sUnion_singleton] at rest
  refine Reserve.direct rest ?_
  rintro C ⟨c,ne⟩
  have dep := (h.pair C c R r ne).pin R
  have eq : (C ∪ R) \ R = C := by
    refine Set.Subset.antisymm (fun _ m ↦ m.1.resolve_right m.2) ?_
    exact fun _ m ↦ ⟨.inl m,Set.disjoint_left.mp (h.apart C c R r ne) m⟩
  rwa [eq] at dep

theorem pinDirect :
    open Finset Matrix Module Binary Function in
    open scoped Classical in
    ∀ {E : Type} [Fintype E] (U : Space E) (P : Set (Set E)), Direct U P →
      Bundle U P ∧ ∀ Q ⊆ P, Direct (center U (⋃₀ Q)) (P \ Q) := by
  intro E _ U P dir
  refine ⟨dir.bundle,fun Q sub ↦ Reserve.direct (Reserve.pin dir.bundle sub) ?_⟩
  intro C c
  have dep := (dir.circuit C c.1).dependency.pin (⋃₀ Q)
  rwa [Reserve.avoid dir.toPieces sub c] at dep

end GroupOptimization.DeltaModularIP.Shared.Grid

/-! # Comparing prefix columns after retaining only the test rows -/

namespace GroupOptimization.DeltaModularIP.Shared.Grid.Incidence

open Relations Block
open scoped Classical

variable {E : Type} [Fintype E] {U : Space E} {w : E → Bits E} {B : Set E}
    {n a k : ℕ}

/-- A column indexed by a pair has its own private row and a nonempty
prefix of the common rows. The two tests recover both indices. -/
theorem columns (col : (
    open Finset Matrix Module Binary Function Mark in
    ∀ (n a : ℕ), Sparse n a → ∀ {E : Type} [Fintype E] (U : Space E)
      (B D : Set E) (w : E → Bits E),
      OmitBoth n U → IsBasis U B → Axes U B w → Distinct w B D →
      D.ncard ≤ a * B.ncard)) (sparse : Sparse n a) (exc : OmitBoth n U)
    (basis : IsBasis U B) (axes : Axes U B w)
    (x y : Fin k → E) (p : Fin k × Fin k → E)
    (subx : ∀ i, x i ∈ B) (suby : ∀ i, y i ∈ B)
    (common : ∀ i j h, w (x i) (p (j,h)) = 1 ↔ i ≤ h)
    (privateRow : ∀ i j h, w (y i) (p (j,h)) = 1 ↔ i = j) :
    k*k ≤ a * (k+k) := by
  let R := Set.range x ∪ Set.range y
  let A := B \ (B \ R)
  have left (i) : x i ∈ A := ⟨subx i,fun h ↦ h.2 (.inl (Set.mem_range_self i))⟩
  have right (i) : y i ∈ A := ⟨suby i,fun h ↦ h.2 (.inr (Set.mem_range_self i))⟩
  have recover (i j : Fin k × Fin k) (same : ∀ e ∈ A, w e (p i) = w e (p j)) : i = j := by
    rcases i with ⟨d,h⟩
    rcases j with ⟨b,l⟩
    refine Prod.ext ((privateRow d b l).mp ?_) (le_antisymm ?_ ?_)
    · exact (same _ (right d)).symm.trans ((privateRow d d h).mpr rfl)
    · exact (common h b l).mp ((same _ (left h)).symm.trans ((common h d h).mpr le_rfl))
    · exact (common l d h).mp ((same _ (left l)).trans ((common l b l).mpr le_rfl))
  have distinct : Distinct w A (Set.range p) := by
    constructor
    · rintro _ ⟨⟨i,h⟩,rfl⟩
      exact ⟨x h,left h,((common h i h).mpr le_rfl).trans_ne one_ne_zero⟩
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ same
    exact congrArg p (recover i j same)
  have inj : Function.Injective p := fun i j eq ↦ recover i j (fun _ _ ↦ by rw [eq])
  have retain := axes.retained basis (show B \ R ⊆ B from Set.sdiff_subset)
  have bound := col n a sparse _ A _ w (paddedExclusion n U (B \ R) exc).1
    retain.1 retain.2 distinct
  have card : A.ncard ≤ k+k := by
    have sub : A ⊆ R := fun _ h ↦ by_contra fun miss ↦ h.2 ⟨h.1,miss⟩
    have small := (Set.ncard_le_ncard sub).trans ((Set.ncard_union_le _ _).trans
      (Nat.add_le_add (range_bound x) (range_bound y)))
    rwa [Nat.card_fin] at small
  rw [Set.ncard_range_of_injective inj,Nat.card_prod,Nat.card_fin] at bound
  exact bound.trans (Nat.mul_le_mul_left _ card)

end GroupOptimization.DeltaModularIP.Shared.Grid.Incidence

/-! # Bounded degree of the incidence pattern

A large neighborhood supplies too many distinct columns on the first
levels of a single vertex and the first row of each private witness.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Grid

open Relations
open scoped Classical

theorem degree_of_size (col : (
    open Finset Matrix Module Binary Function Mark Block in
    ∀ (n a : ℕ), Sparse n a → ∀ {E : Type} [Fintype E] (U : Space E)
      (B D : Set E) (w : E → Bits E),
      OmitBoth n U → IsBasis U B → Axes U B w → Distinct w B D →
      D.ncard ≤ a * B.ncard)) (size : (
    open Finset Matrix Module Binary Function Mark Block in
    ∀ n a : ℕ, Sparse n a →
    ∀ {E T : Type} [Fintype E] [Fintype T] {l : ℕ} (U : Space E)
      (Y : Set E) (F : Set (Set T)) (r : T × Fin l → E) (c : Set T → Fin l → E)
      (w : E → Bits E), OmitBoth n U → Levels U Y F r c w → Y.ncard ≤ l → 1 ≤ l →
      ∀ D ∈ F, D.ncard ≤ 2*a)) :
    open Finset Matrix Module Binary Function Mark Block in
    ∀ n a : ℕ, 1 ≤ a → Sparse n a →
    ∀ {E T : Type} [Fintype E] [Fintype T] {l : ℕ} (U : Space E)
      (Y : Set E) (F : Set (Set T)) (r : T × Fin l → E) (c : Set T → Fin l → E)
      (w : E → Bits E), OmitBoth n U → Levels U Y F r c w → Y.ncard ≤ l → 2*a+1 ≤ l →
      ∀ v, (adjacentTypes F v).ncard ≤ (2*a)^2 := by
  intro n a _ sparse E T _ _ l U Y F r c w exc tab small levels v
  by_contra! many
  have edge := size n a sparse U Y F r c w exc tab small (by omega)
  obtain ⟨D,u,mem,centered,hit,unique⟩ := Incidence.incident v edge many
  let k := 2*a+1
  let level : Fin k → Fin l := Fin.castLE levels
  let first : Fin l := ⟨0,by omega⟩
  have on (i : Fin k) : u i ∈ ⋃₀ F := Set.subset_sUnion_of_mem (mem i) (hit i)
  have used : v ∈ ⋃₀ F := Set.subset_sUnion_of_mem (mem 0) (centered 0)
  have bound : k*k ≤ a*(k+k) := by
    apply Incidence.columns col sparse exc tab.basis tab.axes
      (fun i ↦ r (v,level i)) (fun i ↦ r (u i,first))
      (fun p ↦ c (D p.1) (level p.2))
    · exact fun i ↦ ⟨(v,level i),⟨used,Set.mem_univ _⟩,rfl⟩
    · exact fun i ↦ ⟨(u i,first),⟨on i,Set.mem_univ _⟩,rfl⟩
    · exact fun i j h ↦ Incidence.read_iff tab (mem j) (centered j) (level i) (level h)
    intro i j h
    change w (r (u i,first)) (c (D j) (level h)) = 1 ↔ i = j
    have low : first ≤ level h := Nat.zero_le _
    have iff : u i ∈ D j ↔ i = j := ⟨unique i j,fun eq ↦ eq ▸ hit i⟩
    rw [tab.bit _ (on i) _ _ (mem j)]
    simp [iff,low]
  have lt : a*(k+k) < k*k := by
    calc
      _ = 2*a*k := by ring
      _ < k*k := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (Nat.succ_pos _)
  exact lt.not_ge bound

end GroupOptimization.DeltaModularIP.Shared.Grid

/-! # Connected incidence patterns

A separation of the row types would split a strand into two nonempty
parts. On each row at most one part could contribute to the sum, so
that part would already be silent.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Grid

open Relations
open scoped Classical

theorem badLimit :
    open Finset Matrix Module Binary Function Mark Block in
    ∀ {E : Type} [Fintype E] (U : Space E) (X Y : Set E) (P Q : Set (Set E)) (t : ℕ)
      (f : E → ℕ) (w : E → Bits E) (z : E → RowType t) (H : E → Set (RowType t))
      (W : Set E) (Z : Set (RowType t)) (σ : Set E → ℕ),
      RowTable U X Y P t f w z H → Window P Q (ordinary X Y P) W f z Z σ →
      {C ∈ Q | ¬ MinimalSum w W C}.ncard ≤ sumBudget t := badLimit_of_laws responseLaws

theorem patternConnection :
    open Finset Matrix Module Binary Function Mark Block in
    ∀ {E : Type} [Fintype E] (U : Space E) (X Y : Set E) (P : Set (Set E)) (t : ℕ)
      (f : E → ℕ) (w : E → Bits E) (z : E → RowType t) (H : E → Set (RowType t))
      (W C : Set E),
      RowTable U X Y P t f w z H → W ⊆ ordinary X Y P → C ∈ P →
        MinimalSum w W C → ConnectedEdges (pattern H (z '' W) C) := by
  intro E _ U X Y P t f w z H W C tab rows c minimal A ss ne
  by_contra no
  let L := {e | ((H e ∩ z '' W) ∩ A).Nonempty}
  have contained (e : E) (he : e ∈ C) (hit : e ∈ L) : H e ∩ z '' W ⊆ A := by
    intro a ha
    by_contra out
    exact no ⟨_,⟨e,he,rfl⟩,hit,a,ha,out⟩
  obtain ⟨a,ha⟩ := ne
  obtain ⟨_,⟨e,he,rfl⟩,inc⟩ := ss.1 ha
  have part : (C ∩ L).Nonempty := ⟨e,he,a,inc,ha⟩
  have strict : C ∩ L ⊂ C := by
    refine ⟨Set.inter_subset_left,fun sub ↦ ss.2 ?_⟩
    rintro b ⟨_,⟨i,hi,rfl⟩,mem⟩
    exact contained i hi (sub hi).2 mem
  apply minimal.2 _ strict part
  intro r hr
  have typ : z r ∈ z '' W := ⟨r,hr,rfl⟩
  have read (i : E) (hi : i ∈ C) (miss : z r ∉ H i) : w r i = 0 := by
    rw [tab.bit r (rows hr) i (Set.subset_sUnion_of_mem c hi)]
    exact ite_eq_right (fun h ↦ miss h.2)
  by_cases hit : z r ∈ A
  · refine (Last.restrict _ ?_).trans (minimal.1 r hr)
    exact fun i hi ↦ read i hi.1 fun mem ↦ hi.2 ⟨z r,⟨mem,typ⟩,hit⟩
  exact Last.vanish _ _ (fun i hi ↦ read i hi.1 fun mem ↦
    hit (contained i hi.1 hi.2 ⟨mem,typ⟩))

end GroupOptimization.DeltaModularIP.Shared.Grid

/-! # Lifting collections of contracted strands to their original labels -/

namespace GroupOptimization.DeltaModularIP.Shared.Grid

open Relations Block
open scoped Classical

theorem collect_lift (laws : (
    open Finset Matrix Module Binary Function Mark in
    ∀ {E : Type} [Fintype E] (U : Space E) (J D : Set E),
      (Disjoint J D → center (free U D) J = free (center U J) D) ∧
      (∀ S, cutOrder (cleared U J D) S = cutOrder (free (center U J) D) S) ∧
      (∀ e ∈ J ∪ D, rk (cleared U J D) {e}ᶜ < rk (cleared U J D) Set.univ))) {E : Type} [Fintype E] {U : Space E}
    {X Y J D : Set E} {P : Set (Set E)} {b d : ℕ}
    (p : Pieces P) (sub : J ⊆ ⋃₀ P) (off : Disjoint D (⋃₀ P))
    (h : Collectible (cleared U J D) X Y (shorten P J) b d) :
    Collectible U X Y P b d := by
  obtain ⟨Q,short,size,link⟩ := h
  let R := {C ∈ P | ¬ C ⊆ J ∧ C \ J ∈ Q}
  have rp : R ⊆ P := fun _ c ↦ c.1
  have image : (fun C ↦ C \ J) '' R = Q := by
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨C,c,rfl⟩
      exact c.2.2
    intro S s
    obtain ⟨C,⟨c,live⟩,rfl⟩ := short s
    exact ⟨C,⟨c,live,s⟩,rfl⟩
  have inj := (p.shorten_inj J).mono
    (show R ⊆ {C ∈ P | ¬ C ⊆ J} from fun _ c ↦ ⟨c.1,c.2.1⟩)
  refine ⟨R,rp,by rw [← inj.ncard_image,image,size],?_⟩
  have labels : ⋃₀ Q ⊆ (⋃₀ P) \ J := (Set.sUnion_mono short).trans
    (sUnion_shorten P J).subset
  have safe := off.mono_right (Set.union_subset sub (labels.trans Set.sdiff_subset))
  have avoid : Disjoint (⋃₀ Q) (J ∪ D) := by
    refine Set.disjoint_union_right.mpr ⟨Set.disjoint_left.mpr fun _ hi ↦ (labels hi).2,?_⟩
    exact safe.symm.mono_left Set.subset_union_right
  have pins : ⋃₀ R ⊆ J ∪ ⋃₀ Q := by
    rintro i ⟨C,c,ic⟩
    by_cases hit : i ∈ J
    · exact .inl hit
    exact .inr ⟨C \ J,c.2.2,ic,hit⟩
  rw [cleared,(laws _ _ _).1 avoid,← center_union] at link
  exact (outward _ _ _ _ _ link).fewer pins

theorem collect_full (laws : (
    open Finset Matrix Module Binary Function Mark in
    ∀ {E : Type} [Fintype E] (U : Space E) (J D : Set E),
      (Disjoint J D → center (free U D) J = free (center U J) D) ∧
      (∀ S, cutOrder (cleared U J D) S = cutOrder (free (center U J) D) S) ∧
      (∀ e ∈ J ∪ D, rk (cleared U J D) {e}ᶜ < rk (cleared U J D) Set.univ))) {E : Type} [Fintype E] {U : Space E}
    {X Y J D : Set E} {P : Set (Set E)} {b d t : ℕ} (bt : b ≤ t)
    (h : Connects (cleared U J D) X Y t) (many : d ≤ {C ∈ P | C ⊆ J}.ncard) :
    Collectible U X Y P b d := by
  obtain ⟨Q,sub,size⟩ := Set.exists_subset_card_eq many
  refine ⟨Q,fun _ c ↦ (sub c).1,size,?_⟩
  have pins : ⋃₀ Q ⊆ J := by
    rintro i ⟨C,c,ic⟩
    exact (sub c).2 ic
  have link : Connects (free (center U J) D) X Y b := fun A xa dis ↦
    (bt.trans (h A xa dis)).trans_eq ((laws U J D).2.1 A)
  exact (outward _ _ _ _ _ link).fewer pins

end GroupOptimization.DeltaModularIP.Shared.Grid

/-! # Selecting separated strands and their preceding gaps -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Grid

open Finset Matrix Module Binary Function Relations Mark Block
open scoped Classical

theorem chooseWindow :
    ∀ t l : ℕ, 1 ≤ l → ∃ k : ℕ,
      ∀ {E : Type} [Fintype E] (U : Space E) (X Y : Set E) (P : Set (Set E)) (f : E → ℕ)
        (z : E → RowType t), BasisOrder U X Y P t f → k ≤ P.ncard →
        ∃ Q W Z σ, Q.ncard = l ∧ Window P Q (ordinary X Y P) W f z Z σ := by
  intro t l hl
  obtain ⟨m,uniform⟩ := samePalette t (2*l+1)
  obtain ⟨k,spaced⟩ := broadSlots t m
  refine ⟨k,?_⟩
  intro E _ U X Y P f z h many
  have onP : ⋃₀ P ⊆ (X ∪ Y)ᶜ := fun _ hx ↦ Set.disjoint_left.mp h.off.symm hx
  obtain ⟨g,slots⟩ := spaced P f h.bundle.toPieces (h.inj.mono onP) h.slots many
  obtain ⟨u,Z,consec,colors⟩ := uniform P (ordinary X Y P) f z g slots
  obtain ⟨Q,W,σ,size,win⟩ := Selection.build_window f hl h.bundle.toPieces consec colors
  exact ⟨Q,W,Z,σ,size,win⟩

end GroupOptimization.DeltaModularIP.Shared.Grid

end

/-! # Selecting strands with a common pattern

After dropping strands with a silent proper subset, a single pattern
occurs often enough. Restricting the window keeps the separating gaps.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Grid

open Relations Finset
open scoped Classical

private theorem common_pattern {I T : Type} [Fintype I] [Fintype T] [Nonempty T]
    (color : I → T) (S : Set I) (l : ℕ) (many : Fintype.card T * l ≤ S.ncard) :
    ∃ Q ⊆ S, ∃ F, Q.ncard = l ∧ ∀ x ∈ Q, color x = F := by
  have enough : (univ : Finset T).card * l ≤ S.toFinset.card := by
    rw [card_univ,Set.toFinset_card,← Nat.card_eq_fintype_card (α := ↥S),Nat.card_coe_set_eq]
    exact many
  obtain ⟨F,_,le⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to (f := color)
    (fun i _ ↦ mem_univ (color i)) univ_nonempty enough
  obtain ⟨Q,sub,num⟩ := exists_subset_card_eq le
  exact ⟨Q,fun _ h ↦ Set.mem_toFinset.mp (mem_filter.mp (sub h)).1,F,
    by rw [Set.ncard_coe_finset,num],fun _ h ↦ (mem_filter.mp (sub h)).2⟩

theorem getRepeat :
    open Matrix Module Binary Function Mark Block in
    ∀ t l : ℕ, 1 ≤ l → ∃ k : ℕ,
      ∀ {E : Type} [Fintype E] (U : Space E) (X Y : Set E) (P : Set (Set E)) (f : E → ℕ),
      BasisOrder U X Y P t f → k ≤ P.ncard →
      ∃ Q w z H W Z σ F, Q.ncard = l ∧ Repeated U X Y P Q t f w z H W Z σ F := by
  intro t l hl
  let d := Fintype.card (Set (Set (RowType t)))
  obtain ⟨k,pick⟩ := chooseWindow t (sumBudget t + d*l + 1) (by omega)
  refine ⟨k,?_⟩
  intro E _ U X Y P f order many
  obtain ⟨w,z,H,tab⟩ := readRows U X Y P t f order
  obtain ⟨T,W,Z,σ,size,win⟩ := pick U X Y P f z order many
  let bad := {C | ¬ MinimalSum w W C}
  have limit : (T ∩ bad).ncard ≤ sumBudget t :=
    badLimit U X Y P T t f w z H W Z σ tab win
  have count := Set.ncard_inter_add_ncard_sdiff_eq_ncard T bad
  obtain ⟨Q,sub,F,num,same⟩ := common_pattern (pattern H Z) (T \ bad) l
    (show d*l ≤ (T \ bad).ncard by omega)
  have select := win.subset (sub.trans Set.sdiff_subset)
  have minimal (C : Set E) (c : C ∈ Q) : MinimalSum w W C := not_not.mp (sub c).2
  refine ⟨Q,w,z,H,W,Z,σ,F,num,tab,select,minimal,same,
    lastStrand U X Y P Q t f w z H W Z σ tab select minimal,?_⟩
  obtain ⟨C,c⟩ := (Set.ncard_pos Q.toFinite).mp (by omega)
  rw [← same C c,← win.types]
  exact patternConnection U X Y P t f w z H W C tab win.rows (select.sub c) (minimal C c)

end GroupOptimization.DeltaModularIP.Shared.Grid

/-! # Reducing a counterexample to a prepared one -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Grid

open Finset Matrix Module Binary Function Relations Mark Block
open scoped Classical

theorem prepare :
    ∀ {E : Type} [Fintype E] (n t b d : ℕ) (U : Space E) (X Y : Set E) (P : Set (Set E)),
      b ≤ t → OmitBoth n U → LinkedBundle U X Y P t → ¬ Collectible U X Y P b d →
      ∃ (V : Space E) (Q : Set (Set E)), OmitBoth n V ∧ Prepared V X Y Q t ∧
        P.ncard < Q.ncard + d ∧ ¬ Collectible V X Y Q b d := by
  intro E _ n t b d U X Y P bt exc net bad
  obtain ⟨J,pins,D,del,h⟩ := net.maximal clearLaws
  have off : Disjoint D (⋃₀ P) := Set.disjoint_left.mpr fun _ m hit ↦ del m (.inr hit)
  have few : {C ∈ P | C ⊆ J}.ncard < d := lt_of_not_ge fun many ↦
    bad (collect_full clearLaws bt h.link many)
  have size := net.bundle.toPieces.ncard_shorten J
  have omits := (paddedExclusion n _ (J ∪ D) (paddedExclusion n U J exc).1).2
  exact ⟨_,_,omits,h,by omega,fun yes ↦
    bad (collect_lift clearLaws net.bundle.toPieces pins off yes)⟩

end GroupOptimization.DeltaModularIP.Shared.Grid

end

/-! # Converting serial linkages to linkages after pinning all other picks -/

namespace GroupOptimization.DeltaModularIP.Shared.Grid

open Relations Mark Block
open scoped Classical

variable {E : Type} [Fintype E] {U : Space E} {A B C : Set E} {P Q : Set (Set E)}

/-- The first strand can be pinned before any later test. When restricting
the family, unpin the other predecessors that are no longer needed. -/
theorem SerialLinks.first (s : SerialLinks U P A) (ne : P.Nonempty) :
    ∃ C ∈ P, Connects U C A A.ncard ∧
      ∀ Q ⊆ P \ {C}, ∀ B ⊆ A, SerialLinks (center U C) Q B := by
  obtain ⟨off,f,inj,links⟩ := s
  obtain ⟨C,c,first⟩ := Set.exists_min_image P f P.toFinite ne
  refine ⟨C,c,(links C c).unpin,?_⟩
  intro Q sub B small
  have qp : Q ⊆ P := sub.trans Set.sdiff_subset
  refine ⟨off.mono (Set.sUnion_mono qp) small,f,inj.mono qp,?_⟩
  intro D d
  have dp := qp d
  have lt : f C < f D :=
    lt_of_le_of_ne (first D dp) fun eq ↦ (sub d).2 (inj dp c eq.symm)
  have inc : C ∪ ⋃₀ {R ∈ Q | f R < f D} ⊆ ⋃₀ {R ∈ P | f R < f D} :=
    Set.union_subset (Set.subset_sUnion_of_mem ⟨c,lt⟩)
      (Set.sUnion_mono fun _ h ↦ ⟨qp h.1,h.2⟩)
  rw [← center_union]
  exact ((links D dp).fewer inc).restrict_full
    (off.mono_left (Set.subset_sUnion_of_mem dp)) small

theorem AllLinks.prepend (h : AllLinks (center U C) Q B) (dis : Disjoint C B)
    (ready : Connects (center U (⋃₀ Q)) C B B.ncard) :
    AllLinks U (insert C Q) B := by
  refine ⟨by rw [Set.sUnion_insert]; exact Set.disjoint_union_left.mpr ⟨dis,h.1⟩,?_⟩
  rintro D (rfl|d)
  · apply ready.fewer (Set.sUnion_mono _)
    rintro R ⟨mem,ne⟩
    exact mem.resolve_left ne
  have old := h.2 D d
  rw [← center_union] at old
  apply old.fewer
  rintro i ⟨R,⟨(rfl|r),ne⟩,hi⟩
  · exact .inl hi
  exact .inr ⟨R,⟨r,ne⟩,hi⟩

theorem secondPass_of_step (step : (
    open Finset Matrix Module Binary Function in
    ∀ n b d : ℕ, 4 ≤ n → 1 ≤ b → 3 ≤ d →
      ∃ t r : ℕ, b ≤ t ∧ d ≤ r ∧
      ∀ {E : Type} [Fintype E] (U : Space E) (C A : Set E) (P : Set (Set E)),
        OmitBoth n U → Disjoint C A → A.ncard = t → Connects U C A t →
        Bundle U P → Disjoint (C ∪ A) (⋃₀ P) → r ≤ P.ncard →
        ∃ Q ⊆ P, ∃ B ⊆ A, Q.ncard = d ∧ B.ncard = b ∧
          Connects (center U (⋃₀ Q)) C B B.ncard)) : SecondPass := by
  intro n b l hn hb
  induction l with
  | zero =>
    refine ⟨b,3,le_rfl,le_rfl,?_⟩
    intro E _ U A P _ size dir _ _
    exact ⟨∅,Set.empty_subset _,A,Set.Subset.rfl,Set.ncard_empty _,size,
      dir.subset (Set.empty_subset _),by simp [AllLinks]⟩
  | succ l ih =>
    obtain ⟨t,r,bt,hr,finish⟩ := ih
    obtain ⟨t',r',tt,rr,choose⟩ := step n t r hn (hb.trans bt) hr
    refine ⟨t',r'+1,bt.trans tt,by omega,?_⟩
    intro E _ U A P exc size dir many serial
    obtain ⟨C,c,linked,keep⟩ := serial.first ((Set.ncard_pos P.toFinite).mp (by omega))
    have dis := serial.1.mono_left (Set.subset_sUnion_of_mem c)
    have off : Disjoint (C ∪ A) (⋃₀ (P \ {C})) :=
      Set.disjoint_union_left.mpr ⟨dir.toPieces.rest c,
        serial.1.symm.mono_right (Set.sUnion_mono Set.sdiff_subset)⟩
    have enough : r' ≤ (P \ {C}).ncard := by
      rw [Set.ncard_sdiff_singleton_of_mem c]
      omega
    rw [size] at linked
    obtain ⟨R,sub,B,small,num,len,ready⟩ := choose U C A (P \ {C}) exc dis size linked
      (dir.bundle.subset Set.sdiff_subset) off enough
    have after : Direct (center U C) R := (oneReserve U P C dir.bundle c).subset sub
    obtain ⟨Q,qr,Y,yb,count,card,_,all⟩ := finish (center U C) B R
      (paddedExclusion n U C exc).1 len after num.ge (keep R sub B small)
    have left := qr.trans sub
    have inside := Set.insert_subset c (left.trans Set.sdiff_subset)
    have fresh : C ∉ Q := fun hit ↦ (left hit).2 rfl
    refine ⟨insert C Q,inside,Y,yb.trans small,by rw [Set.ncard_insert_of_notMem fresh,count],
      card,dir.subset inside,all.prepend (dis.mono_right (yb.trans small)) ?_⟩
    exact (ready.fewer (Set.sUnion_mono qr)).restrict_full (dis.mono_right small) yb

end GroupOptimization.DeltaModularIP.Shared.Grid

/-! # First selection of linked strands

Set a strand aside before each recursive choice. Its linkage survives
pinning the smaller bundle, hence also pinning the eventual reserve
and all earlier strands of the serial ordering.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Grid

open Relations Block
open scoped Classical

private theorem restrict_common {E : Type} [Fintype E] {U : Space E}
    {A B : Set E} {P Q : Set (Set E)} (links : CommonLinks U P A)
    (sub : Q ⊆ P) (inside : B ⊆ A) : CommonLinks U Q B := by
  refine ⟨links.1.mono (Set.sUnion_mono sub) inside,fun C c ↦ ?_⟩
  exact (links.2 C (sub c)).restrict_full
    (links.1.mono_left (Set.subset_sUnion_of_mem (sub c))) inside

theorem firstPass_of_step (step : (
    open Finset Matrix Module Binary Function Mark in
    ∀ n b d : ℕ, 4 ≤ n → 1 ≤ b → 3 ≤ d →
      ∃ t r : ℕ, b ≤ t ∧ d ≤ r ∧
      ∀ {E : Type} [Fintype E] (U : Space E) (C A : Set E) (P : Set (Set E)),
        OmitBoth n U → Disjoint C A → A.ncard = t → Connects U C A t →
        Bundle U P → Disjoint (C ∪ A) (⋃₀ P) → r ≤ P.ncard →
        ∃ Q ⊆ P, ∃ B ⊆ A, Q.ncard = d ∧ B.ncard = b ∧
          Connects (center U (⋃₀ Q)) C B B.ncard)) : FirstPass := by
  intro n b l hn hb
  induction l with
  | zero =>
    refine ⟨b,3,le_rfl,le_rfl,?_⟩
    intro E _ U A P _ size p many _
    obtain ⟨R,r⟩ := (Set.ncard_pos P.toFinite).mp (by omega)
    refine ⟨R,r,∅,Set.empty_subset _,A,Set.Subset.rfl,Set.ncard_empty _,size,
      (oneReserve U P R p r).subset (Set.empty_subset _),?_⟩
    exact ⟨by simp,fun _ ↦ 0,by simp,by simp⟩
  | succ l ih =>
    obtain ⟨a,d,ba,hd,prev⟩ := ih
    obtain ⟨t,r,at',dr,choose⟩ := step n a d hn (hb.trans ba) hd
    refine ⟨t,r+1,ba.trans at',by omega,?_⟩
    intro E _ U A P exc size p many links
    obtain ⟨C,c⟩ := (Set.ncard_pos P.toFinite).mp (by omega)
    have off := links.1.mono_left (Set.subset_sUnion_of_mem c)
    have rest : Disjoint (C ∪ A) (⋃₀ (P \ {C})) :=
      Set.disjoint_union_left.mpr ⟨p.toPieces.rest c,
        links.1.symm.mono_right (Set.sUnion_mono Set.sdiff_subset)⟩
    have left : r ≤ (P \ {C}).ncard := by
      rw [Set.ncard_sdiff_singleton_of_mem c]
      omega
    obtain ⟨T,ts,H,ha,num,numH,survive⟩ := choose U C A (P \ {C}) exc off size
      (by rw [← size]; exact links.2 C c) (p.subset Set.sdiff_subset) rest left
    have tp := ts.trans Set.sdiff_subset
    obtain ⟨R,res,Q,sub,B,bh,count,term,_,serial⟩ := prev U H T exc numH
      (p.subset tp) num.ge (restrict_common links tp ha)
    have fresh : C ∉ Q := fun cq ↦ (ts (sub cq).1).2 rfl
    have inc : insert C Q ⊆ P \ {R} := by
      refine Set.insert_subset ⟨c,?_⟩ fun _ m ↦ ⟨tp (sub m).1,(sub m).2⟩
      exact fun eq ↦ (ts res).2 (Eq.symm eq)
    refine ⟨R,tp res,insert C Q,inc,B,bh.trans ha,?_,term,
      (oneReserve U P R p (tp res)).subset inc,
      serial.append fresh (off.mono_right (bh.trans ha)) ?_⟩
    · rw [Set.ncard_insert_of_notMem fresh,count]
    rw [← center_union]
    exact (survive.restrict_full (off.mono_right ha) bh).fewer
      (Set.union_subset (Set.subset_sUnion_of_mem res) (Set.sUnion_mono (sub.trans Set.sdiff_subset)))

end GroupOptimization.DeltaModularIP.Shared.Grid

/-! # Linking two independent circuit spans after pinning the other circuits -/

namespace GroupOptimization.DeltaModularIP.Shared.Grid

open Relations Mark Block
open scoped Classical

variable {E : Type} {P : Set (Set E)} {C D : Set E}

theorem Pieces.omit_pair (p : Pieces P) (c : C ∈ P) (d : D ∈ P) :
    (⋃₀ P) \ (C ∪ D) = ⋃₀ (P \ {C,D}) := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro i ⟨⟨S,s,hi⟩,off⟩
    refine ⟨S,⟨s,?_⟩,hi⟩
    rintro (rfl|rfl)
    · exact off (.inl hi)
    exact off (.inr hi)
  rintro i ⟨S,⟨s,ne⟩,hi⟩
  refine ⟨⟨S,s,hi⟩,?_⟩
  rintro (ic|id)
  · exact Set.disjoint_left.mp (p.apart S s C c (fun eq ↦ ne (.inl eq))) hi ic
  exact Set.disjoint_left.mp (p.apart S s D d (fun eq ↦ ne (.inr eq))) hi id

theorem testPair :
    open Finset Matrix Module Binary Function in
    ∀ {E : Type} [Fintype E] (U : Space E) (P : Set (Set E)) (C D : Set E),
      Direct U P → (C,D) ∈ tests P →
      let A := (⋃₀ P) \ (C ∪ D)
      (A = ⋃₀ (P \ {C,D})) ∧ nullity (center U A) (C ∪ D) = 2 ∧
        overlap (center U A) C D = 0 := by
  rintro E _ U P C D dir ⟨c,d,ne⟩
  change C ∈ P at c
  change D ∈ P at d
  change C ≠ D at ne
  have removed := dir.toPieces.omit_pair c d
  have pair := (pinDirect U P dir).2 (P \ {C,D}) Set.sdiff_subset
  have sub : ({C,D} : Set (Set E)) ⊆ P :=
    Set.insert_subset c (Set.singleton_subset_iff.mpr d)
  rw [Set.sdiff_sdiff_cancel_left sub,← removed] at pair
  have left : C ∈ ({C,D} : Set (Set E)) := .inl rfl
  have right : D ∈ ({C,D} : Set (Set E)) := .inr rfl
  have eq : ({C,D} : Set (Set E)) \ {C} = {D} := by
    ext S
    simp only [Set.mem_sdiff,Set.mem_insert_iff,Set.mem_singleton_iff]
    grind
  have skew := pair.skew C left
  rw [eq,Set.sUnion_singleton] at skew
  refine ⟨removed,?_,skew⟩
  rw [nullity,Set.ncard_union_eq (dir.apart C c D d ne),
    (overlap_zero_iff _ _ _).mp skew,(pair.circuit C left).card_eq,
    (pair.circuit D right).card_eq]
  omega

theorem makeLink :
    open Finset Matrix Module Binary Function in
    ∀ {E : Type} [Fintype E] (U : Space E) (P : Set (Set E)) (C D : Set E) (k : ℕ),
      Direct U P → (C,D) ∈ tests P → PairTest U (⋃₀ P) C D k →
      ∃ J : Set E, Disjoint (⋃₀ P) J ∧ k ≤ nullity (center U (⋃₀ P)) J ∧
        rk (center U ((⋃₀ P) \ C)) J = J.ncard ∧ rk (center U ((⋃₀ P) \ D)) J = J.ncard := by
  intro E _ U P C D k dir pair test
  let A := (⋃₀ P) \ (C ∪ D)
  have c : C ∈ P := pair.1
  have d : D ∈ P := pair.2.1
  have dis := dir.apart C c D d pair.2.2
  have incl : C ∪ D ⊆ ⋃₀ P :=
    Set.union_subset (Set.subset_sUnion_of_mem c) (Set.subset_sUnion_of_mem d)
  have total : A ∪ (C ∪ D) = ⋃₀ P := Set.sdiff_union_of_subset incl
  obtain ⟨J,link,capacity⟩ := maximumLink (center U A) C D k dis test
  have skew : overlap (center U A) C D = 0 := (testPair U P C D dir pair).2.2
  rw [link.formula,skew,zero_add,← center_union,total] at capacity
  refine ⟨J,?_,capacity,?_,?_⟩
  · have avoid : Disjoint A J := by
      apply Set.disjoint_left.mpr
      intro i ha hj
      have one := Capacity.sub_ind link.ind (Set.singleton_subset_iff.mpr hj)
      have zero := Outside.pin_rank U A {i}
      rw [Set.union_eq_self_of_subset_left (Set.singleton_subset_iff.mpr ha)] at zero
      rw [Set.ncard_singleton] at one
      omega
    exact total ▸ Set.disjoint_union_left.mpr ⟨avoid,link.off⟩
  · have eq : (⋃₀ P) \ C = A ∪ D := by
      ext i
      have inside : i ∈ D → i ∈ ⋃₀ P := fun hi ↦ Set.subset_sUnion_of_mem d hi
      have no : i ∈ D → i ∉ C := fun hi ↦ Set.disjoint_right.mp dis hi
      simp only [A,Set.mem_sdiff,Set.mem_union]
      tauto
    rw [eq,center_union]
    have pin := Outside.pin_rank (center U A) D J
    rw [Set.union_comm,link.right,add_comm] at pin
    exact Nat.add_left_cancel pin
  · have eq : (⋃₀ P) \ D = A ∪ C := by
      ext i
      have inside : i ∈ C → i ∈ ⋃₀ P := fun hi ↦ Set.subset_sUnion_of_mem c hi
      have no : i ∈ C → i ∉ D := fun hi ↦ Set.disjoint_left.mp dis hi
      simp only [A,Set.mem_sdiff,Set.mem_union]
      tauto
    rw [eq,center_union]
    have pin := Outside.pin_rank (center U A) C J
    rw [Set.union_comm,link.left,add_comm] at pin
    exact Nat.add_left_cancel pin

end GroupOptimization.DeltaModularIP.Shared.Grid

/-! # Independent labels that are constant on every cell -/

namespace GroupOptimization.DeltaModularIP.Shared.Grid

open Relations Mark Block
open scoped Classical

variable {E : Type} [Fintype E] {U : Space E} {C Y L : Set E} {M : E → Set E}

/-- Pinning the other coordinates gives a dependency on the label and
exactly the part of its mask in C. -/
theorem Describes.pin_mask (h : Describes U Y L M) (C : Set E) {e : E} (he : e ∈ L) :
    Dep (center U (Y \ C)) (insert e (C ∩ M e)) := by
  obtain ⟨off,sub,dep⟩ := h e he
  have eq : insert e (M e) \ (Y \ C) = insert e (C ∩ M e) := by
    ext x
    have inside : x ∈ M e → x ∈ Y := fun hx ↦ sub hx
    have away : x = e → x ∉ Y := by rintro rfl; exact off
    simp only [Set.mem_insert_iff,Set.mem_sdiff,Set.mem_inter_iff]
    tauto
  rw [← eq]
  exact dep.pin _

theorem Describes.inj_mask (h : Describes U Y L M) (sub : C ⊆ Y)
    (ind : rk (center U (Y \ C)) L = L.ncard) : Set.InjOn (fun e ↦ C ∩ M e) L := by
  intro e he i hi same
  by_contra ne
  change C ∩ M e = C ∩ M i at same
  have left := h.pin_mask C he
  rw [same] at left
  have dep := left.symmDiff (h.pin_mask C hi)
  have off : e ∉ insert i (C ∩ M i) :=
    fun hit ↦ hit.elim ne fun mem ↦ (h e he).1 (sub mem.1)
  obtain ⟨T,ts,circ⟩ := dep.exists_circuit ⟨e,.inl ⟨Set.mem_insert _ _,off⟩⟩
  have incl : T ⊆ L := by
    intro x hx
    rcases ts hx with ⟨(rfl|mem),miss⟩|⟨(rfl|mem),miss⟩
    · exact he
    · exact (miss (.inr mem)).elim
    · exact hi
    exact (miss (.inr mem)).elim
  exact circ.dep.ne (Capacity.sub_ind ind incl)

theorem invisibleCount :
    open Finset Matrix Module Binary Function in
    ∀ {E : Type} [Fintype E] (U : Space E) (Y C L I : Set E) (M : E → Set E),
      C ⊆ Y → Describes U Y L M → rk (center U (Y \ C)) L = L.ncard →
      {e ∈ L | ¬ Visible M I C e}.ncard ≤ 2 ^ (patternsAt M I C).ncard := by
  intro E _ U Y C L I M sub desc ind
  let A := {e ∈ L | ¬ Visible M I C e}
  let code (e : A) := {s : patternsAt M I C | s.val ∈ signsAt M I '' (C ∩ M e.val)}
  have incl (e i : A) (le : code e ⊆ code i) : C ∩ M e.val ⊆ C ∩ M i.val := by
    rintro x ⟨xc,xe⟩
    let s : patternsAt M I C := ⟨signsAt M I x,x,xc,rfl⟩
    obtain ⟨y,⟨yc,yi⟩,same⟩ := le (show s ∈ code e from ⟨x,⟨xc,xe⟩,rfl⟩)
    refine ⟨xc,?_⟩
    by_contra miss
    exact i.property.2 ⟨s.val,s.property,⟨y,⟨yc,same⟩,yi⟩,x,⟨xc,rfl⟩,miss⟩
  have inj : Function.Injective code := by
    intro e i eq
    exact Subtype.ext (desc.inj_mask sub ind e.property.1 i.property.1
      (Set.Subset.antisymm (incl e i eq.subset) (incl i e eq.symm.subset)))
  have bound := Fintype.card_le_of_injective code inj
  rw [Fintype.card_set] at bound
  rw [← Nat.card_coe_set_eq,← Nat.card_coe_set_eq,Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card]
  exact bound

end GroupOptimization.DeltaModularIP.Shared.Grid

/-! # Slicing independent circuits and removing whole components -/

namespace GroupOptimization.DeltaModularIP.Shared.Grid

open Binary Relations Mark Block
open scoped Classical

variable {E : Type} [Fintype E] {U : Space E} {P : Set (Set E)}

theorem Direct.dep_union (dir : Direct U P) : Dep U (⋃₀ P) := by
  induction P, P.toFinite using Set.Finite.induction_on with
  | empty =>
    rw [Set.sUnion_empty]
    exact Dep.empty _
  | @insert C P fresh _ ih =>
    have c : C ∈ insert C P := Set.mem_insert _ _
    have sep : Disjoint C (⋃₀ P) := by
      apply Set.disjoint_left.mpr
      rintro i hi ⟨D,d,id⟩
      exact Set.disjoint_left.mp (dir.apart C c D (Set.mem_insert_of_mem _ d)
        (fun eq ↦ fresh (eq.symm ▸ d))) hi id
    rw [Set.sUnion_insert]
    exact (dir.circuit C c).dependency.add (ih (dir.subset (Set.subset_insert _ _))) sep

theorem sliceCircuits :
    open Finset Matrix Module Function in
    ∀ {E : Type} [Fintype E] (U : Space E) (P Q : Set (Set E)) (W : Set E → Set E),
      Direct U P → Q ⊆ P → (∀ C ∈ Q, W C ⊆ C ∧ (W C).Nonempty) →
      let K := ⋃₀ (W '' Q)
      Set.InjOn W Q ∧ K ⊆ ⋃₀ P ∧ (∀ C ∈ Q, C ∩ K = W C) ∧
        Direct (center U ((⋃₀ P) \ K)) (W '' Q) := by
  intro E _ U P Q W dir sub choose
  let K := ⋃₀ (W '' Q)
  let J := (⋃₀ P) \ K
  have inj : Set.InjOn W Q := by
    intro C c D d eq
    obtain ⟨i,hi⟩ := (choose C c).2
    by_contra ne
    exact Set.disjoint_left.mp (dir.apart C (sub c) D (sub d) ne)
      ((choose C c).1 hi) ((choose D d).1 (eq.subset hi))
  have inside : K ⊆ ⋃₀ P := by
    rintro i ⟨_,⟨C,c,rfl⟩,hi⟩
    exact ⟨C,sub c,(choose C c).1 hi⟩
  have cut (C : Set E) (c : C ∈ Q) : C ∩ K = W C := by
    refine Set.Subset.antisymm ?_ (fun i hi ↦ ⟨(choose C c).1 hi,W C,⟨C,c,rfl⟩,hi⟩)
    rintro i ⟨ic,_,⟨D,d,rfl⟩,id⟩
    have eq : C = D := by
      by_contra ne
      exact Set.disjoint_left.mp (dir.apart C (sub c) D (sub d) ne) ic ((choose D d).1 id)
    rwa [eq]
  have remain (C : Set E) (c : C ∈ Q) : C \ J = W C := by
    rw [← cut C c]
    ext i
    have : i ∈ C → i ∈ ⋃₀ P := fun h ↦ ⟨C,sub c,h⟩
    simp only [J,Set.mem_sdiff,Set.mem_inter_iff]
    tauto
  refine ⟨inj,inside,cut,Reserve.direct ?_ ?_⟩
  · apply (pinBundle U P J dir.bundle Set.sdiff_subset).1.subset
    rintro _ ⟨C,c,rfl⟩
    obtain ⟨i,hi⟩ := (choose C c).2
    have m := (remain C c).symm.subset hi
    exact ⟨C,⟨sub c,fun le ↦ m.2 (le m.1)⟩,remain C c⟩
  rintro _ ⟨C,c,rfl⟩
  rw [← remain C c]
  exact (dir.circuit C (sub c)).dependency.pin J

theorem removeWhole :
    open Finset Matrix Module Function in
    ∀ {E : Type} [Fintype E] (U : Space E) (P : Set (Set E)) (S C D : Set E) (e : E),
      Direct U P → S ⊆ ⋃₀ P → e ∉ ⋃₀ P → C ∈ P → D ∈ P → Dep U (insert e S) →
      (∀ H ∈ P, H ≠ C → H ≠ D → S ∩ H = ∅ ∨ H ⊆ S) →
      Dep U (insert e (S ∩ (C ∪ D))) := by
  intro E _ U P S C D e dir sub out c d dep whole
  let Q := {H ∈ P | H ≠ C ∧ H ≠ D ∧ H ⊆ S}
  have inc : Q ⊆ P := fun _ h ↦ h.1
  have eq : ⋃₀ Q = S \ (C ∪ D) := by
    apply Set.Subset.antisymm
    · rintro i ⟨H,⟨h,hc,hd,hs⟩,hi⟩
      exact ⟨hs hi,fun m ↦ m.elim (Set.disjoint_left.mp (dir.apart H h C c hc) hi)
        (Set.disjoint_left.mp (dir.apart H h D d hd) hi)⟩
    rintro i ⟨si,off⟩
    obtain ⟨H,h,hi⟩ := sub si
    have hc : H ≠ C := fun eq ↦ off (.inl (eq ▸ hi))
    have hd : H ≠ D := fun eq ↦ off (.inr (eq ▸ hi))
    have hs := (whole H h hc hd).resolve_left fun empty ↦ empty.subset ⟨si,hi⟩
    exact ⟨H,⟨h,hc,hd,hs⟩,hi⟩
  have components := (dir.subset inc).dep_union
  rw [eq] at components
  have result := dep.sdiff components (Set.sdiff_subset.trans (Set.subset_insert _ _))
  have rest : insert e S \ (S \ (C ∪ D)) = insert e (S ∩ (C ∪ D)) := by
    have miss : e ∉ S := fun h ↦ out (sub h)
    ext i
    by_cases same : i = e
    · simp [same,miss]
    by_cases si : i ∈ S <;> by_cases ic : i ∈ C <;> simp [same,si,ic]
  rwa [rest] at result

end GroupOptimization.DeltaModularIP.Shared.Grid

/-! # From a crossing dependency to a binary sum -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Grid

open Finset Matrix Module Binary Function Relations Mark Block
open scoped Classical

variable {E : Type} [Fintype E] {U : Space E} {A B : Set (Set E)} {k : ℕ}

theorem Bipartite.sums (bic : Bipartite U A B) (C : Set E) (c : C ∈ A) (D : Set E)
    (d : D ∈ B) : ∃ (e : E) (S T : Set E), ProperPart S C ∧ ProperPart T D ∧
      ∀ x ∈ U, x e = response x S + response x T := by
  obtain ⟨e,out,S,T,s,t,dep⟩ := bic.pairs C c D d
  have ca : C ∈ A ∪ B := .inl c
  have db : D ∈ A ∪ B := .inr d
  have ne : C ≠ D := fun eq ↦ Set.disjoint_left.mp bic.sep c (eq.symm ▸ d)
  have sep := (bic.direct.apart C ca D db ne).mono s.1.subset t.1.subset
  have dis : Disjoint S.toFinset T.toFinset := by simpa using sep
  have off : e ∉ S.toFinset ∪ T.toFinset := by
    intro mem
    apply out
    rcases Finset.mem_union.mp mem with m|m
    · exact ⟨C,ca,s.1.subset (Set.mem_toFinset.mp m)⟩
    exact ⟨D,db,t.1.subset (Set.mem_toFinset.mp m)⟩
  refine ⟨e,S,T,s,t,?_⟩
  intro x hx
  have zero := (dep_iff_response U _).mp dep x hx
  unfold response at zero
  have eq : ∀ w : Set E, w = insert e (S ∪ T) →
      w.toFinset = insert e (S.toFinset ∪ T.toFinset) := by
    intro w hw
    ext i
    simp [hw]
  rw [eq _ rfl,Finset.sum_insert off,
    Finset.sum_union dis] at zero
  exact (by decide : ∀ a b : ZMod 2, a+b = 0 → a = b) _ _ zero

theorem edge_injective (v : Ends k) : Injective (edge v) := by
  cases v with
  | inl i => exact fun _ _ eq ↦ congrArg Prod.snd eq
  | inr j => exact fun _ _ eq ↦ congrArg Prod.fst eq

theorem name_set {T I : Type} [Fintype T] [Fintype I] (P : Set T)
    (cnt : P.ncard = Fintype.card I) : ∃ f : I → T, Injective f ∧ ∀ i, f i ∈ P := by
  let g : P ≃ I := Fintype.equivOfCardEq (by
    rw [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq,cnt])
  exact ⟨fun i ↦ (g.symm i).val,Subtype.val_injective.comp g.symm.injective,
    fun i ↦ (g.symm i).property⟩

end GroupOptimization.DeltaModularIP.Shared.Grid

end

/-! # Assign one circuit to each edge and retain its two incident labels -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Grid

open Finset Matrix Module Binary Function Relations Mark Block
open scoped Classical

variable {E : Type} [Fintype E] {U : Space E} {A B : Set (Set E)} {k : ℕ}

theorem Bipartite.indexed (bic : Bipartite U A B) {C : Ends k → Set E} {D : Board k → Set E}
    (cl : Injective C) (dr : Injective D) (ca : ∀ v, C v ∈ A) (db : ∀ z, D z ∈ B) :
    Injective (Sum.elim C D) ∧ Direct U (Set.range (Sum.elim C D)) := by
  have diff (v z) : C v ≠ D z :=
    fun eq ↦ Set.disjoint_left.mp bic.sep (ca v) (eq.symm ▸ db z)
  constructor
  · rintro (v|z) (w|t) eq
    · exact congrArg Sum.inl (cl eq)
    · exact (diff _ _ eq).elim
    · exact (diff _ _ eq.symm).elim
    exact congrArg Sum.inr (dr eq)
  apply bic.direct.subset
  rintro _ ⟨v|z,rfl⟩
  · exact .inl (ca v)
  exact .inr (db z)

theorem portSelection_of_gates (thin : (
    ∀ l b : ℕ, 1 ≤ l → 3 ≤ b → ∃ r : ℕ, 1 ≤ r ∧
      ∀ {E T : Type} [Fintype E] [Fintype T] (A : Set (Set E)) (B : Set T)
        (M : Set E → T → Set E),
        A.ncard = 2*l → B.ncard = r → (∀ C ∈ A, ∀ i ∈ B, ProperPart (M C i) C) →
        ∃ L ⊆ A, ∃ Q ⊆ B, L.ncard = l ∧ Q.ncard = b ∧
          ∃ common, ∀ C ∈ L, Uniform C (M C) Q common)) (left : (
    ∀ {E T : Type} [Fintype E] [Fintype T] (C : Set E) (M : T → Set E) (Q : Set T)
      (common : Bool) {k : ℕ} (d : Fin k → T), Uniform C M Q common →
      Injective d → (∀ i, d i ∈ Q) → (∀ i, ProperPart (M (d i)) C) →
      ∃ (K : Set E) (p : Fin k → E), Gate C K (M ∘ d) p common)) (right : (
    ∀ {E : Type} [Fintype E] (C S T : Set E), ProperPart S C → ProperPart T C →
      ∃ K ⊆ C, ∃ x ∈ K, (∀ w : Bits E, Allows C K w → response w S = w x ∧ response w T = w x) ∧
        ∀ b : ZMod 2, ∃ w, Allows C K w ∧ w x = b)) :
    ∀ k : ℕ, 3 ≤ k → ∃ b : ℕ, 1 ≤ b ∧
      ∀ {E : Type} [Fintype E] (U : Space E) (A B : Set (Set E)),
        Bipartite U A B → A.ncard = 2 * (2*k) → B.ncard = b →
        ∃ (common : Bool) (C : Ends k → Set E), ∃ D K L p r e, Ports U common C D K L p r e := by
  intro k hk
  obtain ⟨b,hb,sel⟩ := thin (2*k) (k*k) (by omega) (by nlinarith)
  refine ⟨b,hb,?_⟩
  intro E _ U A B bic ha h
  obtain ⟨C₀,c₀⟩ := (Set.ncard_pos A.toFinite).mp (by omega)
  obtain ⟨i,_⟩ := bic.direct.nonempty _ (Or.inl c₀)
  let _ : Nonempty E := ⟨i⟩
  choose! e M N ms ns sums using bic.sums
  obtain ⟨F,fa,Q,qb,hf,hq,u,uni⟩ := sel A B M ha h ms
  obtain ⟨C,cl,cf⟩ := name_set (I := Ends k) F (by simp [Ends,hf,two_mul])
  obtain ⟨D,dr,dq⟩ := name_set (I := Board k) Q (by simp [Board,hq])
  have ca (v) := fa (cf v)
  have db (z) := qb (dq z)
  have row (v : Ends k) := left (C v) (M (C v)) Q u (D ∘ edge v)
    (uni _ (cf v)) (dr.comp (edge_injective v)) (fun t ↦ dq _) (fun t ↦ ms _ (ca v) _ (db _))
  choose K p gate using row
  have col (z : Board k) := right (D z) (N (C (.inl z.1)) (D z)) (N (C (.inr z.2)) (D z))
    (ns _ (ca _) _ (db z)) (ns _ (ca _) _ (db z))
  choose L sub r spot pair free using col
  obtain ⟨inj,direct⟩ := bic.indexed cl dr ca db
  refine ⟨u,C,D,K,L,p,r,fun v t ↦ e (C v) (D (edge v t)),inj,direct,
    fun v t ↦ (gate v).inside ((gate v).spot t),fun z ↦ sub z (spot z),
    fun v ↦ (gate v).mode,?_,fun v ↦ (gate v).realize,free⟩
  intro v t x hx cv d
  refine (sums _ (ca v) _ (db (edge v t)) x hx).trans (congrArg₂ (· + ·)
    ((gate v).eval x cv t) ?_)
  cases v with
  | inl i => exact (pair (i,t) x d).1
  | inr j => exact (pair (t,j) x d).2

end GroupOptimization.DeltaModularIP.Shared.Grid

end

/-! # Patching parity-constrained words on disjoint circuit summands -/

namespace GroupOptimization.DeltaModularIP.Shared.Grid

open Binary Relations Mark Block Finset Function
open scoped Classical

variable {E I : Type} [Fintype E] {U : Space E}

/-- On a circuit the single parity constraint is sufficient. Prescribe all
positions but one independently and recover that last bit by taking the sum. -/
theorem Circuit.realize {C : Set E} (c : Circuit U C) {x : Bits E} (even : response x C = 0) :
    restrictCoords (ZMod 2) C x ∈ project U C := by
  obtain ⟨e,he⟩ := c.nonempty
  have strict : C \ {e} ⊂ C := ⟨Set.sdiff_subset,fun sub ↦ (sub he).2 rfl⟩
  have full : project U (C \ {e}) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [Module.finrank_pi,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
    exact c.minimal _ strict
  obtain ⟨y,hy,same⟩ := mem_project.mp
    (show restrictCoords (ZMod 2) (C \ {e}) x ∈ project U (C \ {e}) from full.ge Submodule.mem_top)
  have other (i : E) (hi : i ∈ C) (ne : i ≠ e) : y i = x i :=
    congrFun same ⟨i,hi,ne⟩
  have total : (∑ i ∈ C.toFinset, (y i - x i)) = 0 := by
    rw [sum_sub_distrib]
    change response y C - response x C = 0
    rw [(dep_iff_response _ _).mp c.dependency y hy,even,sub_self]
  rw [sum_eq_single_of_mem e (Set.mem_toFinset.mpr he)
    (fun i hi ne ↦ sub_eq_zero.mpr (other i (Set.mem_toFinset.mp hi) ne))] at total
  refine mem_project.mpr ⟨y,hy,?_⟩
  funext i
  change y i.val = x i.val
  rcases eq_or_ne i.val e with eq|ne
  · rw [eq,sub_eq_zero.mp total]
  exact other i i.property ne

/-- Zero overlap lets each individual lift vanish on all other summands. -/
theorem Direct.patch [Fintype I] {C : I → Set E} (dir : Direct U (Set.range C))
    (inj : Injective C) (data : I → Bits E) (even : ∀ i, response (data i) (C i) = 0) :
    ∃ x ∈ U, ∀ i, ∀ e ∈ C i, x e = data i e := by
  let rest (i : I) := ⋃₀ (Set.range C \ {C i})
  have lift (i : I) : ∃ y ∈ center U (rest i),
      restrictCoords (ZMod 2) (C i) y = restrictCoords (ZMod 2) (C i) (data i) := by
    apply mem_project.mp
    rw [show project (center U (rest i)) (C i) = project U (C i) from
      project_center_of_overlap (dir.skew _ (Set.mem_range_self i))]
    exact (dir.circuit _ (Set.mem_range_self i)).realize (even i)
  choose y pin same using lift
  refine ⟨∑ i, y i,U.sum_mem fun i _ ↦ (pin i).1,?_⟩
  intro i e he
  rw [Finset.sum_apply,sum_eq_single_of_mem i (mem_univ _)]
  · exact congrFun (same i) ⟨e,he⟩
  intro j _ ne
  have mem : e ∈ rest j := ⟨C i,⟨Set.mem_range_self _,fun eq ↦ ne (inj eq).symm⟩,he⟩
  exact congrFun (LinearMap.mem_ker.mp (pin j).2) ⟨e,mem⟩

theorem patching :
    open Matrix Module in
    ∀ {I E : Type} [Fintype I] [Fintype E] (U : Space E) (C K : I → Set E),
      Injective C → Direct U (Set.range C) → ∃ J : Set E,
      (∀ x ∈ center U J, ∀ i, Allows (C i) (K i) x) ∧
      (∀ data : I → Bits E, (∀ i, Allows (C i) (K i) (data i)) →
        ∃ x ∈ center U J, ∀ i, ∀ e ∈ C i, x e = data i e) := by
  intro I E _ _ U C K inj dir
  let J := ⋃ i, C i \ K i
  refine ⟨J,?_,?_⟩
  · intro x hx i
    have dep := (dir.circuit _ (Set.mem_range_self i)).dependency
    refine ⟨(dep_iff_response _ _).mp dep x hx.1,fun e he ↦ ?_⟩
    exact congrFun (LinearMap.mem_ker.mp hx.2) ⟨e,Set.mem_iUnion.mpr ⟨i,he⟩⟩
  intro data ok
  obtain ⟨x,hx,same⟩ := dir.patch inj data (fun i ↦ (ok i).1)
  refine ⟨x,⟨hx,LinearMap.mem_ker.mpr ?_⟩,same⟩
  funext e
  obtain ⟨i,he⟩ := Set.mem_iUnion.mp e.property
  exact (same i e he.1).trans ((ok i).2 e he)

end GroupOptimization.DeltaModularIP.Shared.Grid

/-! # Clearing nonincident components by pinning outside the chosen cells -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Grid

open Finset Matrix Module Binary Function Relations Mark Block
open scoped Classical

variable {E : Type} [Fintype E] {U : Space E} {K I Y J C D : Set E} {e : E}
    {P Q A B : Set (Set E)} {M : E → Set E}

omit [Fintype E] in
theorem varies.proper (v : varies M C e) : ProperPart (C ∩ M e) C := by
  obtain ⟨x,xc,xm⟩ := v.2
  exact ⟨⟨Set.inter_subset_left,fun sub ↦ xm (sub xc).2⟩,v.1⟩

omit [Fintype E] in
theorem all_or_none (no : ¬ varies M C e) (sub : C ⊆ K) :
    (K ∩ M e) ∩ C = ∅ ∨ C ⊆ K ∩ M e := by
  rcases (C ∩ M e).eq_empty_or_nonempty with empty|ne
  · left
    exact Set.eq_empty_of_forall_notMem fun _ h ↦
      empty.subset ⟨h.2,h.1.2⟩
  exact Or.inr fun i hi ↦ ⟨sub hi,by_contra fun miss ↦ no ⟨ne,i,hi,miss⟩⟩

theorem cellMinor_of_slice (slice : (
    ∀ {E : Type} [Fintype E] (U : Space E) (P Q : Set (Set E)) (W : Set E → Set E),
      Direct U P → Q ⊆ P → (∀ C ∈ Q, W C ⊆ C ∧ (W C).Nonempty) →
      let K := ⋃₀ (W '' Q)
      Set.InjOn W Q ∧ K ⊆ ⋃₀ P ∧ (∀ C ∈ Q, C ∩ K = W C) ∧
        Direct (center U ((⋃₀ P) \ K)) (W '' Q))) (remove : (
    ∀ {E : Type} [Fintype E] (U : Space E) (P : Set (Set E)) (S C D : Set E) (e : E),
      Direct U P → S ⊆ ⋃₀ P → e ∉ ⋃₀ P → C ∈ P → D ∈ P → Dep U (insert e S) →
      (∀ H ∈ P, H ≠ C → H ≠ D → S ∩ H = ∅ ∨ H ⊆ S) →
      Dep U (insert e (S ∩ (C ∪ D))))) :
    ∀ {E : Type} [Fintype E] (U : Space E) (P Q A B : Set (Set E)) (M : E → Set E)
      (I : Set E) (W : Set E → Set E),
      Direct U P → Q ⊆ P → Describes U (⋃₀ P) I M → CellChoice M I Q A B W →
      ∃ J, Bipartite (center U J) (W '' A) (W '' B) ∧
        (W '' A).ncard = A.ncard ∧ (W '' B).ncard = B.ncard := by
  intro E _ U P Q A B M I W dir sub desc choice
  let L := W '' (A ∪ B)
  let K := ⋃₀ L
  let J := (⋃₀ P) \ K
  obtain ⟨inj,inside,_,res⟩ := slice U P (A ∪ B) W dir (choice.sub.trans sub) choice.cells
  have sep : Disjoint (W '' A) (W '' B) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨C,c,rfl⟩ ⟨D,d,eq⟩
    exact Set.disjoint_left.mp choice.sep c ((inj (.inr d) (.inl c) eq) ▸ d)
  refine ⟨J,⟨sep,by rwa [← Set.image_union],?_⟩,(inj.mono Set.subset_union_left).ncard_image,
    (inj.mono Set.subset_union_right).ncard_image⟩
  rw [← Set.image_union]
  rintro _ ⟨C,c,rfl⟩ _ ⟨D,d,rfl⟩
  obtain ⟨e,he,first,last,rest⟩ := choice.edges C c D d
  have dep : Dep (center U J) (insert e (K ∩ M e)) := desc.pin_mask K he
  have outside : e ∉ K := fun m ↦ (desc e he).1 (inside m)
  have wc : W C ∈ L := Set.mem_image_of_mem W (show C ∈ A ∪ B from .inl c)
  have wd : W D ∈ L := Set.mem_image_of_mem W (show D ∈ A ∪ B from .inr d)
  have clean : Dep (center U J) (insert e ((K ∩ M e) ∩ (W C ∪ W D))) := by
    refine remove _ L _ _ _ _ res Set.inter_subset_left outside wc wd dep ?_
    rintro _ ⟨T,t,rfl⟩ nc nd
    exact all_or_none (rest T t (fun eq ↦ nc (congrArg W eq)) (fun eq ↦ nd (congrArg W eq)))
      (Set.subset_sUnion_of_mem (Set.mem_image_of_mem W t))
  have keep : W C ∪ W D ⊆ K :=
    Set.union_subset (Set.subset_sUnion_of_mem wc) (Set.subset_sUnion_of_mem wd)
  refine ⟨e,outside,_,_,first.proper,last.proper,?_⟩
  rwa [Set.inter_comm _ (W C ∪ W D),← Set.inter_assoc,
    Set.inter_eq_left.mpr keep,Set.union_inter_distrib_right] at clean

end GroupOptimization.DeltaModularIP.Shared.Grid

end
