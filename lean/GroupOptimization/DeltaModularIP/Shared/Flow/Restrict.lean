import GroupOptimization.DeltaModularIP.Shared.Flow.Partition
import GroupOptimization.DeltaModularIP.Shared.Flow.Tariff

/-! # Ordered short returns on the signed lift of a menu instance -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Tables

open Finset GainGraphs GroupSFM GroupSFM.Machine
open scoped Classical

structure Atlas (n : ℕ) (G : Type) where
  y : State (Fin n) → ℚ
  count : ℕ
  state : Fin count → Finset (State (Fin n))
  close : State (Fin n) → Finset (State (Fin n))
  tag : State (Fin n) → State (Fin n) → G

namespace Atlas

def number (n : ℕ) : Stable.Numbering (State (Fin n)) :=
  (Stable.Numbering.fin n).prod .binary

variable {n g : ℕ} {G : Type} (A : Atlas n G)

def input (e : Fin g ≃ G) : Value :=
  let N := number n
  .pair (N.table fun v ↦ .rat (A.y v))
    (.pair (.vec A.count fun i ↦ N.bits (A.state i))
      (.pair (N.table fun i ↦ N.bits (A.close i))
        (N.table fun i ↦ N.table fun j ↦ .groupIndex e (A.tag i j))))

def Edge (X Y : Finset (State (Fin n))) :=
  X ∈ Set.range A.state ∧ Y ∈ Set.range A.state ∧ Y ⊂ X ∧ ∃ u, X \ Y ⊆ A.close u

variable {I : Type} (D : GainMultidigraph (State (Fin n)) I G) (w : I → ℚ)

def crosses (X : Finset (State (Fin n))) (j : I) := ¬ (D.tail j ∈ X ↔ D.head j ∈ X)

def hits (W : List (Walk D)) (X : Finset (State (Fin n))) :=
  ((W.flatMap Walk.arcs).filter fun j ↦ decide (crosses D X j)).length

def Covers (M B : ℕ) :=
  ∅ ∈ Set.range A.state ∧ univ ∈ Set.range A.state ∧
  ∀ W : List (Walk D), W.length ≤ M → ((W.flatMap Walk.arcs).map w).sum ≤ M →
    Relation.ReflTransGen (fun X Y ↦ A.Edge X Y ∧ hits D W X ≤ B) univ ∅

variable [AddCommGroup G]

def Routed (H : AddSubgroup G) :=
  ∀ u v, v ∈ A.close u → ∃ (p q : Walk D),
    p.start = u ∧ p.finish = v ∧ q.start = v ∧ q.finish = u ∧
    (p.arcs.map w).sum ≤ 1/16 ∧ (q.arcs.map w).sum ≤ 1/16 ∧ p.gain - A.tag u v ∈ H

variable {J : Instance G} {E : Type} (R : J.Roots E) (A : Atlas J.n G)

def len (b : ℚ) (j : E × Bool) : ℚ :=
  (R.w j.1 : ℚ) / b + A.y (R.graph.head j) + A.y (mate (R.graph.tail j))

structure Good (H : AddSubgroup G) (b : ℚ) (P M B : ℕ) : Prop where
  nonneg : ∀ v, 0 ≤ A.y v
  budget : ∑ v, A.y v ≤ P
  charge : ∀ W : Walk R.graph, W.finish = W.start → W.gain ∉ H →
    1 ≤ (W.arcs.map (A.len R b)).sum
  covers : A.Covers R.graph (fun j ↦ 4 * A.len R b j) M B
  routed : A.Routed R.graph (A.len R b) H

def Robust (H : AddSubgroup G) (K c : ℕ) (τ : ℚ) :=
  ∃ S : Finset (E × Bool), K * ∑ j ∈ S, (R.w j.1 : ℚ) ≤ τ ∧
    ∀ X : Finset (State (Fin J.n)), X.card ≤ c →
      ∃ C : SimpleCycle R.graph, C.gain ∉ H ∧ Disjoint C.verts X ∧
        ∀ j ∈ C.arcs, j ∈ S

end Atlas

def AtlasPrice : Prop :=
  ∀ (G : Type) [AddCommGroup G] [Fintype G] {g : ℕ} (e : Fin g ≃ G) (c K : ℕ), 0 < K →
    ∃ P C : ℕ, 0 < C ∧ ∀ M : ℕ, ∃ B : ℕ, ∀ r U : ℕ, 0 < U →
    ∀ {Ω : Type} {src : Ω → Value} {J : Ω → Instance G} {t : Ω → ℤ},
    BitData src (fun _ ↦ .pair (.idx 1) (.rat 1)) →
    BitData src (fun i ↦ (J i).input e) → BitData src (fun i ↦ .rat (t i)) →
    (∀ i, (J i).Ready r) → (∀ i, 0 < t i) →
    ∃ (m : Ω → ℕ) (R : ∀ i, (J i).Roots (Fin (m i))), (∀ i, (R i).Full) ∧
      ∀ H : AddSubgroup G, ∃ (yes : Ω → Prop) (A : ∀ i, Atlas (J i).n G),
        BitData src (fun i ↦ .pair (.bit (decide (yes i))) ((A i).input e)) ∧
        ∀ i, (¬yes i → Atlas.Robust (R i) H K c ((t i : ℚ) / U)) ∧
          (yes i → (A i).Good (R i) H ((t i : ℚ) / U / C) P M B)

end GroupOptimization.DeltaModularIP.Shared.Flow.Tables

end

/-! # One signed correction and one mask per ordered piece -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Tables

open Finset GainGraphs GroupSFM GroupSFM.Machine
open scoped Classical

namespace Atlas

variable {G : Type} [AddCommGroup G] {J : Instance G} {E : Type}
  {n : ℕ}

def Fresh (A : Atlas n G) (X Y : Finset (State (Fin n))) (v : Fin n) :=
  (∀ a, (v,a) ∈ X) ∧ ¬ (∀ a, (v,a) ∈ Y) ∧ ∀ a, A.y (v,a) < 1/16

structure PieceData (A : Atlas J.n G) (R : J.Roots E) (H : AddSubgroup G) (b : ℚ)
    (X Y : Finset (State (Fin J.n))) (π : Fin J.n → G) (σ : G)
    (U : Fin J.s → Finset (Fin 3)) : Prop where
  slots : ∀ i k, k ∈ U i → ∃ v s, J.A i k = some (v,s) ∧ A.Fresh X Y v
  covers : ∀ u, A.Fresh X Y (R.dart u).tail.1 → A.Fresh X Y (R.dart u).head.1 →
    (∀ a, ¬ crosses R.graph X (u,a)) → (∀ a, ¬ crosses R.graph Y (u,a)) →
    R.plus u ∈ U (R.table u) ∧ R.minus u ∈ U (R.table u)
  corrected : ∀ τ : ℚ, b ≤ τ →
    J.corrected (univ \ J.rare H τ) U π σ (b/32) H

end Atlas

def Piece : Prop :=
  ∀ (r : ℕ) {G : Type} [AddCommGroup G] {g : ℕ} (e : Fin g ≃ G)
    (H : AddSubgroup G) (P M B : ℕ)
    {Ω : Type} {src : Ω → Value} {J : Ω → Instance G} {E : Ω → Type}
    {R : ∀ i, (J i).Roots (E i)} {A : ∀ i, Atlas (J i).n G} {b : Ω → ℚ}
    {X Y : ∀ i, Finset (State (Fin (J i).n))},
    BitData src (fun _ ↦ .pair (.idx 1) (.rat 1)) →
    BitData src (fun i ↦ (J i).input e) → BitData src (fun i ↦ (A i).input e) →
    BitData src (fun i ↦ (Atlas.number (J i).n).bits (X i)) →
    BitData src (fun i ↦ (Atlas.number (J i).n).bits (Y i)) →
    (∀ i, (J i).Ready r) → (∀ i, (R i).Full) → (∀ i, 0 < b i) →
    (∀ i, (A i).Good (R i) H (b i) P M B) → (∀ i, (A i).Edge (X i) (Y i)) →
    ∃ (π : ∀ i, Fin (J i).n → G) (σ : Ω → G) (U : ∀ i, Fin (J i).s → Finset (Fin 3)),
      BitData src (fun i ↦ .labels e (π i)) ∧ BitData src (fun i ↦ .groupIndex e (σ i)) ∧
      BitData src (fun i ↦ .vec (J i).s fun j ↦ .mask (U i j)) ∧
      ∀ i, (A i).PieceData (R i) H (b i) (X i) (Y i) (π i) (σ i) (U i)

end GroupOptimization.DeltaModularIP.Shared.Flow.Tables

end

/-! # Comparing short routes modulo the toll subgroup -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Tables.Atlas

open Finset GainGraphs GroupSFM GroupSFM.Machine ResiduePatterns
open scoped Classical

variable {G : Type} [AddCommGroup G] {n r g P M B : ℕ}
  {J : Instance G} {E : Type} {R : J.Roots E} {A : Atlas J.n G}
  {b : ℚ} {H : AddSubgroup G}
  {o x y z : State (Fin J.n)} {X Y : Finset (State (Fin J.n))}

variable {h k : G} {l m : ℚ}

def Short (A : Atlas J.n G) (R : J.Roots E) (H : AddSubgroup G) (b : ℚ)
    (x y : State (Fin J.n)) (h : G) (l : ℚ) :=
  ∃ L, Follows R.graph x L y ∧ (L.map (A.len R b)).sum ≤ l ∧ (L.map R.graph.gain).sum - h ∈ H

theorem Short.add (s : A.Short R H b x y h l) (t : A.Short R H b y z k m) :
    A.Short R H b x z (h+k) (l+m) := by
  obtain ⟨L,p,hL,gL⟩ := s
  obtain ⟨K,q,hK,gK⟩ := t
  refine ⟨L++K,(follows_append _ _).mpr ⟨_,p,q⟩,?_,?_⟩
  · simpa only [List.map_append,List.sum_append] using add_le_add hL hK
  rw [List.map_append,List.sum_append,add_sub_add_comm]
  exact H.add_mem gL gK

theorem Short.zero (good : A.Good R H b P M B)
    (s : A.Short R H b x x h l) (lt : l < 1) : h ∈ H := by
  obtain ⟨L,p,hL,gL⟩ := s
  have mem : (L.map R.graph.gain).sum ∈ H := by
    by_contra bad
    exact lt.not_ge ((good.charge ⟨_,_,_,p⟩ rfl bad).trans hL)
  simpa using H.sub_mem mem gL

private def reflect (e : E × Bool) := (e.1,!e.2)

private theorem backwards (L : List (E × Bool)) (p : Follows R.graph x L y) :
    Follows R.graph (mate y) (L.reverse.map reflect) (mate x) := by
  induction L generalizing x with
  | nil => obtain rfl : x = y := p; rfl
  | cons e L ih =>
    obtain ⟨rfl,p⟩ := p
    rw [List.reverse_cons,List.map_append]
    refine (follows_append _ _).mpr ⟨_,ih p,?_⟩
    rcases e with ⟨i,_|_⟩ <;> simp [Follows,Instance.Roots.graph,gainLift,reflect,mate]

theorem Short.flip (s : A.Short R H b x y h l) :
    A.Short R H b (mate y) (mate x) h l := by
  obtain ⟨L,p,hL,gL⟩ := s
  refine ⟨_,backwards L p,?_,?_⟩
  · have e : A.len R b ∘ reflect = A.len R b := by
      funext j
      rcases j with ⟨i,_|_⟩ <;>
        simp [len,reflect,Instance.Roots.graph,gainLift,mate] <;> ring
    rwa [List.map_map,e,List.map_reverse,List.sum_reverse]
  rw [List.map_map,List.map_reverse,List.sum_reverse]
  exact gL

def Round (A : Atlas J.n G) (R : J.Roots E) (H : AddSubgroup G) (b : ℚ)
    (x y : State (Fin J.n)) (h : G) (l : ℚ) :=
  A.Short R H b x y h l ∧ A.Short R H b y x (-h) l

theorem Round.flip (s : A.Round R H b x y h l) :
    A.Round R H b (mate y) (mate x) h l := ⟨s.1.flip,s.2.flip⟩

theorem Round.symm (s : A.Round R H b x y h l) :
    A.Round R H b y x (-h) l := ⟨s.2,by rw [neg_neg]; exact s.1⟩

theorem Round.add (s : A.Round R H b x y h l) (t : A.Round R H b y z k m) :
    A.Round R H b x z (h+k) (l+m) :=
  ⟨s.1.add t.1,by rw [neg_add_rev,add_comm l]; exact t.2.add s.2⟩

theorem Round.weaken (s : A.Round R H b x y h l) (le : l ≤ m) :
    A.Round R H b x y h m := by
  obtain ⟨⟨L,p,hL,gL⟩,⟨K,q,hK,gK⟩⟩ := s
  exact ⟨⟨L,p,hL.trans le,gL⟩,⟨K,q,hK.trans le,gK⟩⟩

theorem round_tag (good : A.Good R H b P M B) (near : x ∈ A.close o) :
    A.Round R H b o x (A.tag o x) (1/16) := by
  obtain ⟨p,q,hp,ep,hq,eq,lp,lq,gp⟩ := good.routed _ _ near
  have f : A.Short R H b o x (A.tag o x) (1/16) :=
    ⟨p.arcs,by rw [← hp,← ep]; exact p.follows,lp,gp⟩
  have rev : Follows R.graph x q.arcs o := by rw [← hq,← eq]; exact q.follows
  have t : A.Short R H b x o q.gain (1/16) :=
    ⟨q.arcs,rev,lq,by change q.gain - q.gain ∈ H; simp⟩
  exact ⟨f,_,rev,lq,by rw [sub_neg_eq_add]; exact (t.add f).zero good (by norm_num)⟩

theorem compare (good : A.Good R H b P M B)
    (e : E × Bool)
    (p : A.Round R H b o (R.graph.tail e) h (3/16))
    (q : A.Round R H b o (R.graph.head e) k (3/16))
    (lt : A.len R b e ≤ 1/4) : R.graph.gain e - (k-h) ∈ H := by
  have s : A.Short R H b (R.graph.tail e) (R.graph.head e) (R.graph.gain e) (1/4) :=
    ⟨[e],⟨rfl,rfl⟩,by simpa using lt,by simp⟩
  rw [show R.graph.gain e - (k-h) = h + R.graph.gain e + -k by abel]
  exact ((p.1.add s).add q.2).zero good (by norm_num)

end GroupOptimization.DeltaModularIP.Shared.Flow.Tables.Atlas

end

/-! # Extending tags on missing mates by a common sum -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Tables.Atlas

open Finset GainGraphs GroupSFM GroupSFM.Machine ResiduePatterns
open scoped Classical

variable {G : Type} [AddCommGroup G] {n r g P M B : ℕ}
  {J : Instance G} {E : Type} {R : J.Roots E} {A : Atlas J.n G}
  {b : ℚ} {H : AddSubgroup G}
  {o x y z : State (Fin J.n)} {X Y : Finset (State (Fin J.n))}

def Paired (D : Finset (State (Fin n))) := ∃ v, (v,true) ∈ D ∧ (v,false) ∈ D

def SumTag (A : Atlas n G) (o : State (Fin n)) (D : Finset (State (Fin n))) (σ : G) :=
  Paired D → ∃ v, (v,true) ∈ D ∧ (v,false) ∈ D ∧
    A.tag o (v,true) + A.tag o (v,false) = σ

def potential (A : Atlas n G) (o : State (Fin n)) (D : Finset (State (Fin n))) (σ : G)
    (v : Fin n) :=
  if (v,true) ∈ D then A.tag o (v,true) else σ - A.tag o (v,false)

def signed (π : Fin n → G) (σ : G) (x : State (Fin n)) :=
  if x.2 then π x.1 else σ - π x.1

theorem signed_mate (π : Fin n → G) (σ : G) (x : State (Fin n)) :
    signed π σ (mate x) = σ - signed π σ x := by
  rcases x with ⟨v,_|_⟩ <;> simp [signed,mate]

theorem eval_dart (π : Fin n → G) (σ : G) (d : Dart (Fin n)) :
    correction π σ d.val = signed π σ d.head - signed π σ d.tail := by
  have sum (x : State (Fin n)) : ∑ v, atom x v = sgn x.2 := by
    rw [sum_eq_single x.1] <;> simp [atom]
    intro i h
    simp [h]
  have dot (x : State (Fin n)) : ∑ v, atom x v • π v = sgn x.2 • π x.1 := by
    simp [atom,ite_smul]
  simp only [correction,Dart.val,Pi.sub_apply,sub_smul,sum_sub_distrib,dot,sum]
  cases a : d.head.2 <;> cases c : d.tail.2 <;>
    norm_num [signed,sgn,a,c] <;> abel

omit [AddCommGroup G] in
theorem Fresh.either (fresh : A.Fresh X Y x.1) : x ∈ X \ Y ∨ mate x ∈ X \ Y := by
  obtain ⟨v,_|_⟩ := x
  all_goals
    obtain ⟨pos,neg,_⟩ := fresh
    by_cases hy : (v,true) ∈ Y
    · have hn : (v,false) ∉ Y := by
        intro hf
        exact neg (by rintro (_|_); exact hf; exact hy)
      first | exact Or.inl (mem_sdiff.mpr ⟨pos _,hn⟩) | exact Or.inr (mem_sdiff.mpr ⟨pos _,hn⟩)
    first | exact Or.inl (mem_sdiff.mpr ⟨pos _,hy⟩) | exact Or.inr (mem_sdiff.mpr ⟨pos _,hy⟩)

variable {σ : G} {D : Finset (State (Fin J.n))}

theorem round_mate (good : A.Good R H b P M B) (near : D ⊆ A.close o)
    (hs : A.SumTag o D σ) (pair : Paired D) : A.Round R H b o (mate o) σ (2/16) := by
  obtain ⟨v,p,q,rfl⟩ := hs pair
  have rev : A.Round R H b (v,true) (mate o) (A.tag o (v,false)) (1/16) :=
    (round_tag good (near q)).flip
  exact ((round_tag good (near p)).add rev).weaken (by norm_num)

theorem round_signed (good : A.Good R H b P M B) (near : D ⊆ A.close o)
    (hs : A.SumTag o D σ) (ex : x ∈ D ∨ mate x ∈ D)
    (ok : x ∈ D ∨ Paired D) :
    A.Round R H b o x (signed (A.potential o D σ) σ x) (3/16) := by
  obtain ⟨v,a⟩ := x
  have via {u} (hu : mate u ∈ D) (pair : Paired D) :
      A.Round R H b o u (σ - A.tag o (mate u)) (3/16) := by
    have t := (round_tag good (near hu)).flip.symm
    have eq : mate (mate u) = u := by simp [mate]
    rw [eq] at t
    rw [sub_eq_add_neg]
    exact ((round_mate good near hs pair).add t).weaken (by norm_num)
  by_cases p : (v,true) ∈ D
  · cases a
    · simp [signed,potential,p]
      apply via (u := (v,false)) p
      exact ok.elim (fun h ↦ ⟨v,p,h⟩) id
    simp [signed,potential,p]
    exact (round_tag good (near p)).weaken (by norm_num)
  have q : (v,false) ∈ D := by
    cases a <;> simpa [mate,p] using ex
  cases a
  · simp [signed,potential,p]
    exact (round_tag good (near q)).weaken (by norm_num)
  simp [signed,potential,p]
  exact via (u := (v,true)) q (ok.resolve_left p)

end GroupOptimization.DeltaModularIP.Shared.Flow.Tables.Atlas

end

/-! # Selecting the unique repeated orientation when mates are separated -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Tables.Atlas

open Finset GainGraphs GroupSFM GroupSFM.Machine ResiduePatterns
open scoped Classical

variable {G : Type} [AddCommGroup G] {n r g P M B : ℕ}
  {J : Instance G} {E : Type} {R : J.Roots E} {A : Atlas J.n G}
  {b : ℚ} {H : AddSubgroup G}
  {o x y z : State (Fin J.n)} {X Y : Finset (State (Fin J.n))}

open Terminals

def Flag (A : Atlas n G) (X Y : Finset (State (Fin n))) (T : Path n) (k : Fin 3) (d : Bool) :=
  ∃ v s, T k = some (v,s) ∧ A.Fresh X Y v ∧ ((v,s) ∈ X \ Y ↔ d = true)

def mask (A : Atlas n G) (X Y : Finset (State (Fin n))) (T : Path n) :=
  univ.filter fun k ↦ ∃ d, A.Flag X Y T k d ∧
    (Paired (X \ Y) ∨ ∃ j, j ≠ k ∧ A.Flag X Y T j d)

omit [AddCommGroup G] in
theorem slots {i : Fin J.s} {k : Fin 3} (h : k ∈ A.mask X Y (J.A i)) :
    ∃ v s, J.A i k = some (v,s) ∧ A.Fresh X Y v := by
  obtain ⟨_,⟨v,s,eq,f,_⟩,_⟩ := (mem_filter.mp h).2
  exact ⟨v,s,eq,f⟩

theorem slots_cover (u : E) (left : A.Fresh X Y (R.dart u).tail.1)
    (right : A.Fresh X Y (R.dart u).head.1)
    (cx : ∀ a, ¬ crosses R.graph X (u,a)) (cy : ∀ a, ¬ crosses R.graph Y (u,a)) :
    R.plus u ∈ A.mask X Y (J.A (R.table u)) ∧
    R.minus u ∈ A.mask X Y (J.A (R.table u)) := by
  have ne : R.plus u ≠ R.minus u := by
    intro eq
    have h := R.atPlus u
    rw [eq,R.atMinus] at h
    exact (R.dart u).diff (congrArg Prod.fst (Option.some.inj h.symm))
  have mx : (R.dart u).tail ∈ X ↔ (R.dart u).head ∈ X := not_not.mp (cx true)
  have my : (R.dart u).tail ∈ Y ↔ (R.dart u).head ∈ Y := not_not.mp (cy true)
  let d := decide ((R.dart u).tail ∈ X \ Y)
  have l : A.Flag X Y (J.A (R.table u)) (R.plus u) d :=
    ⟨_,_,R.atPlus u,left,by simp [d]⟩
  have r : A.Flag X Y (J.A (R.table u)) (R.minus u) d :=
    ⟨_,_,R.atMinus u,right,by simp [d,mx,my]⟩
  exact ⟨mem_filter.mpr ⟨mem_univ _,d,l,Or.inr ⟨_,ne.symm,r⟩⟩,
    mem_filter.mpr ⟨mem_univ _,d,r,Or.inr ⟨_,ne,l⟩⟩⟩

omit [AddCommGroup G] in
private theorem flag_eq {i : Fin J.s} {k : Fin 3} {d e : Bool}
    (h : A.Flag X Y (J.A i) k d) (h' : A.Flag X Y (J.A i) k e) : d = e := by
  obtain ⟨v,s,p,_,q⟩ := h
  obtain ⟨w,t,p',_,q'⟩ := h'
  rw [Option.some.inj (p.symm.trans p')] at q
  exact Bool.eq_iff_iff.mpr (q.symm.trans q')

omit [AddCommGroup G] in
theorem align {i : Fin J.s} {k l : Fin 3} (left : J.A i k = some x) (right : J.A i l = some y)
    (hk : k ∈ A.mask X Y (J.A i)) (hl : l ∈ A.mask X Y (J.A i)) :
    A.Fresh X Y x.1 ∧ A.Fresh X Y y.1 ∧
      (Paired (X \ Y) ∨ (x ∈ X \ Y ↔ y ∈ X \ Y)) := by
  obtain ⟨d,hk,pk⟩ := (mem_filter.mp hk).2
  obtain ⟨e,hl,pl⟩ := (mem_filter.mp hl).2
  have info {a : Fin 3} {v : State (Fin J.n)} {d : Bool}
      (m : J.A i a = some v) (h : A.Flag X Y (J.A i) a d) :
      A.Fresh X Y v.1 ∧ (v ∈ X \ Y ↔ d = true) := by
    obtain ⟨w,s,p,q,g⟩ := h
    rw [Option.some.inj (m.symm.trans p)]
    exact ⟨q,g⟩
  obtain ⟨fx,hx⟩ := info left hk
  obtain ⟨fy,hy⟩ := info right hl
  refine ⟨fx,fy,?_⟩
  rcases pk with p | ⟨a,na,fa⟩
  · exact Or.inl p
  rcases pl with p | ⟨b,nb,fb⟩
  · exact Or.inl p
  right
  have eq : d = e := by
    have cases : k = l ∨ k = b ∨ a = l ∨ a = b := by omega
    rcases cases with rfl|rfl|rfl|rfl
    · exact flag_eq hk hl
    · exact flag_eq hk fb
    · exact flag_eq fa hl
    exact flag_eq fa fb
  rw [hx,hy,eq]

end GroupOptimization.DeltaModularIP.Shared.Flow.Tables.Atlas

end

/-! # The common correction on every cheap supported step -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Tables.Atlas

open Finset GainGraphs GroupSFM GroupSFM.Machine ResiduePatterns
open scoped Classical

variable {G : Type} [AddCommGroup G] {n r g P M B : ℕ}
  {J : Instance G} {E : Type} {R : J.Roots E} {A : Atlas J.n G}
  {b : ℚ} {H : AddSubgroup G}
  {o x y z : State (Fin J.n)} {X Y : Finset (State (Fin J.n))}

theorem transfer_cases {x : Triple} (h : x ∈ UnitTransferOrZero) :
    x = 0 ∨ ∃ a b, a ≠ b ∧ x = rootKey a b := by
  have sum : x 0 + x 1 + x 2 = 0 := h.1
  have h0 := abs_le.mp (h.2 0)
  have h1 := abs_le.mp (h.2 1)
  have h2 := abs_le.mp (h.2 2)
  by_cases z : x 0 = 0 ∧ x 1 = 0 ∧ x 2 = 0
  · left
    funext k
    fin_cases k <;> simp [z]
  right
  have poss : (x 0 = 1 ∧ x 1 = -1) ∨ (x 0 = 1 ∧ x 2 = -1) ∨
      (x 1 = 1 ∧ x 0 = -1) ∨ (x 1 = 1 ∧ x 2 = -1) ∨
      (x 2 = 1 ∧ x 0 = -1) ∨ (x 2 = 1 ∧ x 1 = -1) := by omega
  rcases poss with h|h|h|h|h|h
  · refine ⟨0,1,by decide,?_⟩
    funext k; fin_cases k <;> norm_num [rootKey] <;> omega
  · refine ⟨0,2,by decide,?_⟩
    funext k; fin_cases k <;> norm_num [rootKey] <;> omega
  · refine ⟨1,0,by decide,?_⟩
    funext k; fin_cases k <;> norm_num [rootKey] <;> omega
  · refine ⟨1,2,by decide,?_⟩
    funext k; fin_cases k <;> norm_num [rootKey] <;> omega
  · refine ⟨2,0,by decide,?_⟩
    funext k; fin_cases k <;> norm_num [rootKey] <;> omega
  refine ⟨2,1,by decide,?_⟩
  funext k; fin_cases k <;> norm_num [rootKey] <;> omega

variable {σ : G}

private theorem cheap_arc (pos : 0 < b) (u : E) (a : Bool)
    (ht : A.Fresh X Y (R.dart u).tail.1) (hh : A.Fresh X Y (R.dart u).head.1)
    (cost : (R.w u : ℚ) ≤ b/32) : A.len R b (u,a) ≤ 1/4 := by
  have le : (R.w u : ℚ) / b ≤ 1/32 := (div_le_iff₀ pos).mpr (by linarith)
  have end1 := ht.2.2 (!(R.dart u).tail.2)
  have end2 := hh.2.2 (R.dart u).head.2
  cases a <;> simp [len,Instance.Roots.graph,gainLift,mate] <;> linarith

private theorem arc_correction (good : A.Good R H b P M B) (pos : 0 < b)
    (near : X \ Y ⊆ A.close o) (hs : A.SumTag o (X \ Y) σ) (u : E)
    (pk : R.plus u ∈ A.mask X Y (J.A (R.table u)))
    (mk : R.minus u ∈ A.mask X Y (J.A (R.table u)))
    (cost : (R.w u : ℚ) ≤ b/32) :
    R.gain u - correction (A.potential o (X \ Y) σ) σ (R.dart u).val ∈ H := by
  obtain ⟨ht,hh,ok⟩ := align (R.atPlus u) (R.atMinus u) pk mk
  have t := Fresh.either (x := (R.dart u).tail) ht
  have h := Fresh.either (x := (R.dart u).head) hh
  rw [eval_dart]
  by_cases use : Paired (X \ Y) ∨ ((R.dart u).tail ∈ X \ Y ∧ (R.dart u).head ∈ X \ Y)
  · exact compare good (u,true)
      (round_signed good near hs t (use.elim Or.inr (fun e ↦ Or.inl e.1)))
      (round_signed good near hs h (use.elim Or.inr (fun e ↦ Or.inl e.2)))
      (cheap_arc pos u true ht hh cost)
  have nt : mate (R.dart u).tail ∈ X \ Y := t.resolve_left fun a ↦
    use (ok.imp_right fun eq ↦ ⟨a,eq.mp a⟩)
  have nh : mate (R.dart u).head ∈ X \ Y := h.resolve_left fun a ↦
    use (ok.imp_right fun eq ↦ ⟨eq.mpr a,a⟩)
  have back := compare good (u,false)
    (round_signed good near hs (Or.inl nh) (Or.inl nh))
    (round_signed good near hs (Or.inl nt) (Or.inl nt))
    (cheap_arc pos u false ht hh cost)
  simp only [Instance.Roots.graph,gainLift,Bool.false_eq_true,ite_false] at back
  rw [signed_mate,signed_mate,sub_sub_sub_cancel_left] at back
  exact back

theorem pieceData (ready : J.Ready r) (full : R.Full) (good : A.Good R H b P M B)
    (pos : 0 < b) (near : X \ Y ⊆ A.close o) (hs : A.SumTag o (X \ Y) σ) :
    A.PieceData R H b X Y (A.potential o (X \ Y) σ) σ (fun i ↦ A.mask X Y (J.A i)) := by
  refine ⟨fun _ _ ↦ slots,fun u ↦ slots_cover u,?_⟩
  intro τ le i hi j frozen cost step
  rcases transfer_cases step with z|⟨a,c,ne,m⟩
  · have mem : J.shift i j ∈ H := by
      by_contra no
      apply (mem_sdiff.mp hi).2
      apply mem_filter.mpr
      refine ⟨mem_univ _,j,z,no,?_⟩
      rw [← Instance.reduced_base z]
      have red := (Int.cast_le (R := ℚ)).mpr (Instance.reduced_le ready i j)
      linarith
    simpa [Instance.contrib,z,Instance.emit_zero,correction] using mem
  have ka : a ∈ A.mask X Y (J.A i) := by
    by_contra h
    have := frozen a h
    simp [m,rootKey,ne] at this
  have kc : c ∈ A.mask X Y (J.A i) := by
    by_contra h
    have := frozen c h
    simp [m,rootKey,ne.symm] at this
  obtain ⟨u,rfl,eq,rfl,rfl⟩ := full i j a c ne m
  obtain rfl := Fin.ext eq
  rw [R.contrib_eq]
  exact arc_correction good pos near hs u ka kc cost

end GroupOptimization.DeltaModularIP.Shared.Flow.Tables.Atlas

end

/-! # Frontiers and bids for a single order step -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Tables.Instance

open Finset Matrix
open scoped Classical

open FlowPrivate Terminals ResiduePatterns GainGraphs
open GroupSFM GroupSFM.Machine

variable {G : Type} [AddCommGroup G] {g r : ℕ} {J : Instance G}
  {E : Type} {R : J.Roots E} {x y z : J.Word}

abbrev Level (J : Instance G) := Finset (State (Fin J.n))

def pending {n : ℕ} (X : Finset (State (Fin n))) (v : Fin n) := ∀ a, (v,a) ∈ X

def past {n : ℕ} (X : Finset (State (Fin n))) := univ.filter fun v ↦ ¬ pending X v

def paid (J : Instance G) (X : J.Level) (i : Fin J.s) :=
  2 ≤ (univ.filter fun k ↦ ∃ v ∈ past X, pin (J.A i k) v ≠ 0).card

def straddles (J : Instance G) (X : J.Level) (i : Fin J.s) (j : Fin (J.T i).size) :=
  (∃ v ∈ past X, J.contrib i j v ≠ 0) ∧ (∃ v ∉ past X, J.contrib i j v ≠ 0)

def front (J : Instance G) (X : J.Level) (y : J.Word) : J.Word :=
  fun i ↦ if J.straddles X i (y i) then y i else J.x i

def overlay (J : Instance G) (p z : J.Word) : J.Word :=
  fun i ↦ if p i = J.x i then z i else p i

def separate (J : Instance G) (p z : J.Word) := ∀ i, p i ≠ J.x i → z i = J.x i

def newAt (X Y : J.Level) (v : Fin J.n) := pending X v ∧ ¬ pending Y v

def payNow (J : Instance G) (X Y : J.Level) (i : Fin J.s) :=
  ¬ J.paid X i ∧ J.paid Y i

def token (J : Instance G) (X Y : J.Level) (p : J.Word) : J.Word :=
  fun i ↦ if J.payNow X Y i then p i else J.x i

structure Trial (J : Instance G) where
  X : J.Level
  Y : J.Level
  a : G
  b : G
  p : J.Word

abbrev Node (J : Instance G) := J.Level × J.Word × G

def nodeData (J : Instance G) (e : Fin g ≃ G) (t : J.Node) : Value :=
  .pair ((Atlas.number J.n).bits t.1) (.pair (J.keys t.2.1) (.groupIndex e t.2.2))

def startNode (J : Instance G) : J.Node := (univ,J.x,0)

def stopNode (J : Instance G) (d : J.Word) : J.Node :=
  (∅,J.x,J.a - mark J.T J.x - ∑ i, J.shift i (d i))

namespace Trial

variable (t : J.Trial)

def src : J.Node := (t.X,J.front t.X t.p,t.a)

def dst : J.Node := (t.Y,J.front t.Y t.p,t.b)

def live (d : J.Word) (H : AddSubgroup G) (τ : ℚ) :=
  univ.filter fun i ↦ i ∉ J.rare H τ ∧ d i = J.x i ∧
    t.p i = J.x i ∧ J.payNow t.X t.Y i

def demand (d : J.Word) (v : Fin J.n) : ℤ :=
  if newAt (J := J) t.X t.Y v then
    -((∑ i, J.contrib i (d i)) v + (∑ i, J.contrib i (t.p i)) v)
  else 0

def target := t.b - t.a - ∑ i, J.shift i (J.token t.X t.Y t.p i)

def label (z : J.Word) := J.overlay (J.token t.X t.Y t.p) z

def Fits (d : J.Word) (z : J.Word) :=
  (∑ i, J.contrib i (z i)) = t.demand d ∧ (∑ i, J.shift i (z i)) = t.target

end Trial

structure Offer (J : Instance G) where
  yes : Prop
  test : J.Trial
  child : J.Word

namespace Offer

variable (o : J.Offer)

def fee := cost J.T (o.test.label o.child) - cost J.T J.x

def data (e : Fin g ≃ G) : Value :=
  .pair (.bit (decide o.yes)) (.pair (J.nodeData e o.test.src)
    (.pair (J.nodeData e o.test.dst) (.pair (.rat o.fee) (J.keys (o.test.label o.child)))))

end Offer

structure Complete {m : ℕ} (w : Fin m → J.Offer) (d : J.Word) (R : J.Roots E)
    (A : Atlas J.n G) (H : AddSubgroup G) (τ b : ℚ) (D N B : ℕ) : Prop where
  valid : ∀ j, (w j).yes →
    let t := (w j).test
    A.Edge t.X t.Y ∧ J.separate d t.p ∧ t.Fits d (w j).child ∧
    ∀ i, (w j).child i ≠ J.x i → i ∈ t.live d H τ
  covers : ∀ t : J.Trial, A.Edge t.X t.Y → J.separate d t.p →
    (univ.filter fun i ↦ t.p i ≠ J.x i).card ≤ 2 * B →
    ∃ j, (w j).test = t ∧ ∃ π σ U, A.PieceData R H b t.X t.Y π σ U ∧
      ∀ z, t.Fits d z → J.allowed (t.live d H τ) U z →
        J.inexpensive D N (b/32) z →
        (w j).yes ∧ cost J.T (w j).child ≤ cost J.T z

def BoardPrice : Prop :=
  Piece → Sparse → RestrictPrice →
  ∀ (r : ℕ) {G : Type} [AddCommGroup G] {g : ℕ} (e : Fin g ≃ G) (D : ℕ),
    ∃ N : ℕ, 0 < N ∧ ∀ (H : AddSubgroup G), H ≠ ⊤ →
    (∀ {k : ℕ} (u : Fin k ≃ H), FixedPrice r u) →
    ∀ (P M B : ℕ)
      {Ω : Type} {src : Ω → Value} {J : Ω → Instance G} {E : Ω → Type}
      {R : ∀ i, (J i).Roots (E i)} {A : ∀ i, Atlas (J i).n G} {τ b : Ω → ℚ}
      {d : ∀ i, (J i).Word},
    BitData src (fun _ ↦ .pair (.idx 1) (.rat 1)) →
    BitData src (fun i ↦ (J i).input e) → BitData src (fun i ↦ (A i).input e) →
    BitData src (fun i ↦ .rat (τ i)) → BitData src (fun i ↦ .rat (b i)) →
    BitData src (fun i ↦ (J i).keys (d i)) →
    (∀ i, (J i).Ready r) → (∀ i, (R i).Full) →
    (∀ i, 0 < b i) → (∀ i, b i ≤ τ i) → (∀ i, (A i).Good (R i) H (b i) P M B) →
    ∃ (m : Ω → ℕ) (w : ∀ i, Fin (m i) → (J i).Offer),
      BitData src (fun i ↦ (J i).nodeData e (J i).startNode) ∧
      BitData src (fun i ↦ (J i).nodeData e ((J i).stopNode (d i))) ∧
      BitData src (fun i ↦ .vec (m i) fun j ↦ (w i j).data e) ∧
      ∀ i, Complete (w i) (d i) (R i) (A i) H (τ i) (b i) D N B

end GroupOptimization.DeltaModularIP.Shared.Flow.Tables.Instance

end

/-! # Pricing a positive gap via an ordered quotient lift -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Tables

open Finset Matrix
open scoped Classical

open GroupSFM GroupSFM.Machine

def OrderPrice : Prop :=
  ∀ (r : ℕ) {G : Type} [AddCommGroup G] [Fintype G] {g : ℕ} (e : Fin g ≃ G)
    (P C U : ℕ), 0 < C → 0 < U → ∃ M : ℕ, ∀ (B : ℕ) (H : AddSubgroup G), H ≠ ⊤ →
    (∀ {k : ℕ} (u : Fin k ≃ H), FixedPrice r u) →
    ∀ {Ω : Type} {src : Ω → Value} {J : Ω → Instance G} {t : Ω → ℤ}
      {E : Ω → Type} {R : ∀ i, (J i).Roots (E i)} {A : ∀ i, Atlas (J i).n G},
    BitData src (fun _ ↦ .pair (.idx 1) (.rat 1)) →
    BitData src (fun i ↦ (J i).input e) → BitData src (fun i ↦ .rat (t i)) →
    BitData src (fun i ↦ (A i).input e) →
    (∀ i, (J i).Ready r) → (∀ i, 0 < t i) → (∀ i, (R i).Full) →
    (∀ i, (A i).Good (R i) H ((t i : ℚ) / U / C) P M B) →
    ∃ (yes : Ω → Prop) (y : ∀ i, (J i).Word),
      BitData src (fun i ↦ output (J i).T (yes i) (y i)) ∧
      ∀ i, (yes i → (J i).feasible (y i)) ∧
        ∀ z, (J i).optimal z → 2 * (J i).q.R ≤ (J i).excess z →
          (J i).excess z ≤ t i → t i ≤ 4 * (J i).excess z →
          ((J i).rare H ((t i : ℚ) / U)).card ≤ (Fintype.card G)^2 →
          yes i ∧ cost (J i).T (y i) ≤ cost (J i).T z

end GroupOptimization.DeltaModularIP.Shared.Flow.Tables

end

/-! # Combining polynomial lists and constant families of partial optimizers -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Tables.Long

open Finset GroupSFM GroupSFM.Machine FlowPrivate Terminals ResiduePatterns
open scoped Classical
open TrimodularIP.Margin GroupConstrainedIP Certificates

variable {G : Type} [AddCommGroup G] {g r : ℕ} {J : Instance G}
    {Ω : Type} {E : Env Ω} {src : Ω → Value} {e : Fin g ≃ G} {K : Ω → Instance G}

def Hits (src : Ω → Value) (K : Ω → Instance G) (P : ∀ i, (K i).Word → Prop) :=
  ∃ b : ∀ i, Marks.Bid (K i).T, Binary src (fun i ↦ (b i).data) ∧
    ∀ i, ((b i).yes → (K i).feasible (b i).x) ∧
      ∀ z, P i z → (b i).yes ∧ cost (K i).T (b i).x ≤ cost (K i).T z

variable {P Q : ∀ i, (K i).Word → Prop}

theorem Hits.mono (a : Hits src K P) (h : ∀ i z, Q i z → P i z) :
    Hits src K Q := by
  obtain ⟨b,w,g⟩ := a
  exact ⟨b,w,fun i ↦ ⟨(g i).1,fun z hz ↦ (g i).2 z (h i z hz)⟩⟩

theorem none (seed : Binary src (fun _ ↦ Seed.seed true))
    (data : Binary src (fun i ↦ (K i).input e)) :
    Hits src K (fun _ _ ↦ False) := by
  refine ⟨fun i ↦ ⟨False,(K i).x⟩,?_,by simp⟩
  exact Binary.map seed data.snd.fst fun D a ↦
    ((Run.no D).both a).congr fun _ ↦ by simp [Marks.Bid.data,output,Instance.keys]

theorem Hits.merge (a : Hits src K P) (b : Hits src K Q)
    (seed : Binary src (fun _ ↦ Seed.seed true))
    (data : Binary src (fun i ↦ (K i).input e)) :
    Hits src K (fun i z ↦ P i z ∨ Q i z) := by
  obtain ⟨x,hx,u⟩ := a
  obtain ⟨y,hy,v⟩ := b
  let Z (i : Ω) : Fin 2 → Marks.Bid (K i).T := ![x i,y i]
  have arr : Binary src (fun i ↦ .vec 2 fun j ↦ (Z i j).data) := by
    refine Binary.map seed (hx.pair hy) fun _ h ↦ Run.fixedVector fun j ↦ ?_
    fin_cases j
    · exact h.fst
    exact h.snd
  obtain ⟨w,code,best⟩ := Partition.best (B := Z) seed data arr
  refine ⟨w,code,fun i ↦ ⟨?_,?_⟩⟩
  · intro yes
    obtain ⟨j,hj⟩ := (best i).1 yes
    rw [hj] at yes ⊢
    fin_cases j
    · exact (u i).1 yes
    exact (v i).1 yes
  intro z hz
  rcases hz with p|q
  · obtain ⟨yes,le⟩ := (u i).2 z p
    obtain ⟨won,better⟩ := (best i).2 0 yes
    exact ⟨won,better.trans le⟩
  obtain ⟨yes,le⟩ := (v i).2 z q
  obtain ⟨won,better⟩ := (best i).2 1 yes
  exact ⟨won,better.trans le⟩

theorem many {κ : Type} [Finite κ] (seed : Binary src (fun _ ↦ Seed.seed true))
    (data : Binary src (fun i ↦ (K i).input e))
    (p : κ → ∀ i, (K i).Word → Prop) (solve : ∀ a, Hits src K (p a)) :
    Hits src K (fun i z ↦ ∃ a, p a i z) := by
  let _ := Fintype.ofFinite κ
  suffices ∀ S : Finset κ, Hits src K (fun i z ↦ ∃ a ∈ S, p a i z) from
    (this univ).mono fun _ _ h ↦ by simpa using h
  intro S
  induction S using Finset.induction_on with
  | empty => exact (none seed data).mono fun _ _ h ↦ by simp at h
  | insert a S _ ih =>
    refine ((solve a).merge ih seed data).mono ?_
    rintro i z ⟨u,hu,ok⟩
    rcases mem_insert.mp hu with rfl|mem
    · exact .inl ok
    exact .inr ⟨u,mem,ok⟩

theorem guard {a : Ω → Prop} (seed : Binary src (fun _ ↦ Seed.seed true))
    (data : Binary src (fun i ↦ (K i).input e))
    (test : Binary src (fun i ↦ .bit (decide (a i))))
    (solve : Hits (fun i : {i // a i} ↦ src i.1) (fun i ↦ K i.1) (fun i ↦ P i.1)) :
    Hits src K (fun i z ↦ a i ∧ P i z) := by
  obtain ⟨b,h,g⟩ := solve
  let out (i) : Marks.Bid (K i).T := if p : a i then b ⟨i,p⟩ else ⟨False,(K i).x⟩
  refine ⟨out,Binary.split (C := a) test ?_ ?_,?_⟩
  · exact h.congr fun i ↦ by simp [out,i.2]
  · refine Binary.map (seed.pull Subtype.val) (data.snd.fst.pull Subtype.val) fun D x ↦ ?_
    exact ((Run.no D).both x).congr fun i ↦ by simp [out,i.2,Marks.Bid.data,output,Instance.keys]
  intro i
  by_cases hi : a i
  · simpa [out,hi] using g ⟨i,hi⟩
  simp [out,hi]

theorem collect {m : Ω → ℕ} (seed : Binary src (fun _ ↦ Seed.seed true))
    (data : Binary src (fun i ↦ (K i).input e))
    (count : Binary src (fun i ↦ .idx (m i)))
    (p : ∀ i, Fin (m i) → (K i).Word → Prop)
    (solve : Hits (fun i : Steps m ↦ .pair (src i.1) (.idx i.2.val))
      (fun i ↦ K i.1) (fun i ↦ p i.1 i.2)) :
    Hits src K (fun i z ↦ ∃ j, p i j z) := by
  obtain ⟨b,h,g⟩ := solve
  obtain ⟨w,code,best⟩ := Partition.best (B := fun i j ↦ b ⟨i,j⟩)
    seed data (Binary.tab count h)
  refine ⟨w,code,fun i ↦ ⟨?_,?_⟩⟩
  · intro yes
    obtain ⟨j,hj⟩ := (best i).1 yes
    rw [hj] at yes ⊢
    exact (g ⟨i,j⟩).1 yes
  rintro z ⟨j,hj⟩
  obtain ⟨yes,le⟩ := (g ⟨i,j⟩).2 z hj
  obtain ⟨won,better⟩ := (best i).2 j yes
  exact ⟨won,better.trans le⟩

theorem finish (a : Hits src K (fun i z ↦ (K i).optimal z)) :
    ∃ (yes : Ω → Prop) (y : ∀ i, (K i).Word),
      BitData src (fun i ↦ output (K i).T (yes i) (y i)) ∧
      ∀ i, answer (K i).A (K i).T (total (K i).A (K i).T (K i).x) (K i).a (yes i) (y i) := by
  obtain ⟨b,h,g⟩ := a
  refine ⟨fun i ↦ (b i).yes,fun i ↦ (b i).x,bitData_iff.mpr h,fun i ↦ ⟨(g i).1,?_⟩⟩
  intro z eq tag
  let S := univ.filter (K i).feasible
  have hz : z ∈ S := mem_filter.mpr ⟨mem_univ _,eq,tag⟩
  obtain ⟨y,hy,min⟩ := exists_min_image S (cost (K i).T) ⟨z,hz⟩
  obtain ⟨yes,le⟩ := (g i).2 y ⟨(mem_filter.mp hy).2,
    fun u hu ↦ min u (mem_filter.mpr ⟨mem_univ _,hu⟩)⟩
  exact ⟨yes,le.trans (min _ hz)⟩

end GroupOptimization.DeltaModularIP.Shared.Flow.Tables.Long

end

/-! # A fixed excess guess and all proper quotient groups -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Tables.Long

open Finset GroupSFM GroupSFM.Machine FlowPrivate Terminals ResiduePatterns
open scoped Classical
open TrimodularIP.Margin GroupConstrainedIP Certificates

variable {G : Type} [AddCommGroup G] {g r : ℕ} {J : Instance G}
    {Ω : Type} {E : Env Ω} {src : Ω → Value} {e : Fin g ≃ G} {K : Ω → Instance G}

variable [Fintype G]

def divisor (G : Type) [Fintype G] := 8 * (Fintype.card G + 1)

theorem separation {z t : ℤ} (G : Type) [Fintype G] (pos : 0 < t) (ub : t ≤ 4*z) :
    (Fintype.card G + 1 : ℚ) * ((t : ℚ)/divisor G) < z := by
  have a : 0 < (t:ℚ) := by exact_mod_cast pos
  have b : (t:ℚ) ≤ 4*z := by exact_mod_cast ub
  unfold divisor
  push_cast
  rw [← mul_div_assoc,div_lt_iff₀ (by positivity)]
  nlinarith [Nat.cast_nonneg (α := ℚ) (Fintype.card G),
    mul_le_mul_of_nonneg_left b (Nat.cast_nonneg (α := ℚ) (Fintype.card G))]

def target (J : Instance G) (t : ℤ) (z : J.Word) :=
  J.optimal z ∧ 2 * J.q.R ≤ J.excess z ∧ J.excess z ≤ t ∧ t ≤ 4 * J.excess z

theorem fixed (repair : CheapRepair) (atlas : AtlasPrice) (order : OrderPrice)
    (smaller : ∀ (H : AddSubgroup G), H ≠ ⊤ → ∀ {k : ℕ} (u : Fin k ≃ H), FixedPrice r u)
    {t : Ω → ℤ} (seed : Binary src (fun _ ↦ Seed.seed true))
    (data : Binary src (fun i ↦ (K i).input e))
    (time : Binary src (fun i ↦ .rat (t i)))
    (ok : ∀ i, (K i).Ready r) (pos : ∀ i, 0 < t i) :
    Hits src K (fun i ↦ target (K i) (t i)) := by
  let U := divisor G
  have up : 0 < U := by unfold U divisor; positivity
  obtain ⟨c,k,hk,cheap⟩ := repair r (G := G)
  obtain ⟨P,C,hC,plans⟩ := atlas G e c k hk
  obtain ⟨M,dp⟩ := order r e P C U hC up
  obtain ⟨B,plans'⟩ := plans M
  obtain ⟨m,R,full,run⟩ := plans' r U up (J := K) (t := t) seed.finish data.finish
    time.finish ok pos
  let τ (i) := (t i : ℚ) / U
  let S := {H : AddSubgroup G // H ≠ ⊤}
  let small (H : S) (i) := ((K i).rare H.1 (τ i)).card ≤ (Fintype.card G)^2
  let p (H : S) (i) (z : (K i).Word) := target (K i) (t i) z ∧ small H i ∧
    ¬ Atlas.Robust (R i) H.1 k c (τ i)
  have solve (H : S) : Hits src K (p H) := by
    obtain ⟨yes,A,hA,cert⟩ := run H.1
    have inp := bitData_iff.mp hA
    let I := {i // yes i}
    obtain ⟨tag,y,code,good⟩ := dp B H.1 H.2 (smaller H.1 H.2)
      (J := fun i : I ↦ K i.1) (t := fun i ↦ t i.1)
      (E := fun i ↦ Fin (m i.1)) (R := fun i ↦ R i.1) (A := fun i ↦ A i.1)
      (seed.pull Subtype.val).finish (data.pull Subtype.val).finish
      (time.pull Subtype.val).finish (inp.snd.pull Subtype.val).finish
      (fun i ↦ ok i.1) (fun i ↦ pos i.1) (fun i ↦ full i.1)
      (fun i ↦ (cert i.1).2 i.2)
    have pass : Hits (fun i : I ↦ src i.1) (fun i ↦ K i.1) (fun i ↦ p H i.1) := by
      refine ⟨fun i ↦ ⟨tag i,y i⟩,bitData_iff.mp code,fun i ↦ ⟨(good i).1,?_⟩⟩
      rintro z ⟨⟨opt,large,lb,ub⟩,rare,_⟩
      exact (good i).2 z opt large lb ub rare
    refine (Long.guard (P := p H) seed data inp.fst pass).mono ?_
    exact fun i z h ↦ ⟨Classical.byContradiction fun no ↦ h.2.2 ((cert i).1 no),h⟩
  refine (many seed data p solve).mono ?_
  rintro i z ⟨opt,large,lb,ub⟩
  have positive : 0 < τ i := div_pos (by exact_mod_cast pos i) (by exact_mod_cast up)
  obtain ⟨H,strict,a,b⟩ := cheap (R i) z (τ i) (ok i) opt positive (separation G (pos i) ub)
  exact ⟨⟨H,strict⟩,⟨opt,large,lb,ub⟩,a,b⟩

end GroupOptimization.DeltaModularIP.Shared.Flow.Tables.Long

end

/-! # Adding independent changes to the reference assignment -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Tables.Instance

open Finset Matrix
open scoped Classical

open FlowPrivate Terminals ResiduePatterns GainGraphs
open GroupSFM GroupSFM.Machine

variable {G : Type} [AddCommGroup G] {g r : ℕ} {J : Instance G}
  {E : Type} {R : J.Roots E} {x y z : J.Word}

omit [AddCommGroup G] in
theorem separate.symm (h : J.separate x y) : J.separate y x := by
  intro i ne
  exact Classical.byContradiction fun n ↦ ne (h i n)

omit [AddCommGroup G] in
theorem separate.effect (h : J.separate x y) :
    J.effect (J.overlay x y) = J.effect x + J.effect y := by
  simp only [Instance.effect,← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  by_cases e : x i = J.x i
  · simp [overlay,e]
  simp [overlay,e,h i e]

theorem separate.net (h : J.separate x y) :
    J.net (J.overlay x y) = J.net x + J.net y := by
  simp only [Instance.net,← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  by_cases e : x i = J.x i
  · simp [overlay,e]
  simp [overlay,e,h i e]

omit [AddCommGroup G] in
theorem separate.cost_eq (h : J.separate x y) :
    cost J.T (J.overlay x y) = cost J.T x + cost J.T y - cost J.T J.x := by
  simp only [cost,← sum_sub_distrib,← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  by_cases e : x i = J.x i
  · simp [overlay,e]
  simp [overlay,e,h i e]

end GroupOptimization.DeltaModularIP.Shared.Flow.Tables.Instance

end

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Tables

open Finset Matrix GroupSFM GroupSFM.Machine FlowPrivate Terminals ResiduePatterns
open scoped Classical

namespace Limit

variable {G : Type} [AddCommGroup G] {g n r D : ℕ} {J : Instance G}

structure Rule (J : Instance G) where
  F : Finset (Fin J.s)
  U : Fin J.s → Finset (Fin 3)
  π : Fin J.n → G
  σ : G
  T : ℚ

def bound (g D : ℕ) := Fintype.card ((Fin 3 → Fin (2*D+1)) × Fin g)

def level (T : ℚ) (k : ℕ) := T / 2^k

theorem anti {T : ℚ} (pos : 0 < T) : Antitone (level T) :=
  fun _ _ h ↦ div_le_div_of_nonneg_left pos.le (by positivity)
    (pow_le_pow_right₀ (by norm_num) h)

theorem gap {α : Type} (A : Finset α) (w : α → ℚ) (T : ℚ) (pos : 0 < T)
    {m : ℕ} (size : A.card ≤ m) :
    ∃ k : Fin (m+1), ∀ x ∈ A, w x ≤ 2*level T k → w x ≤ level T k := by
  by_contra! bad
  choose a mem le gt using bad
  have ne (i j : Fin (m+1)) (lt : i < j) : a i ≠ a j := by
    intro eq
    have d : 2*level T j ≤ level T i := by
      have := anti pos (show i.val+1 ≤ j.val from lt)
      have e : 2*level T (i.val+1) = level T i.val := by unfold level; rw [pow_succ]; field_simp
      linarith
    exact (gt i).not_ge (eq.symm ▸ (le j).trans d)
  have inj : Function.Injective a := fun i j eq ↦
    le_antisymm (not_lt.mp fun h ↦ ne j i h eq.symm) (not_lt.mp fun h ↦ ne i j h eq)
  have hi := card_le_card (show univ.image a ⊆ A from image_subset_iff.mpr fun i _ ↦ mem i)
  rw [card_image_of_injective _ inj,card_univ,Fintype.card_fin] at hi
  omega

variable (e : Fin g ≃ G) (D : ℕ) (C : Rule J) (i : Fin J.s)

def box := univ.filter fun j ↦
  (∀ k, |J.move i j k| ≤ (D : ℤ)) ∧ ∀ k ∉ C.U i, J.move i j k = 0

omit [AddCommGroup G] in
include e in
theorem count : (box D C i).card ≤ bound g D := by
  let code (j : ↥(box D C i)) : (Fin 3 → Fin (2*D+1)) × Fin g :=
    (fun k ↦ ⟨(J.move i j k + D).toNat,by
      have := abs_le.mp ((mem_filter.mp j.2).2.1 k)
      omega⟩,e.symm ((J.T i).h j))
  have inj : Function.Injective code := by
    intro u v eq
    obtain ⟨a,b⟩ := Prod.mk.inj eq
    apply Subtype.ext
    apply (J.T i).distinct
    refine Prod.ext ?_ (e.symm.injective b)
    change (J.T i).q u = (J.T i).q v
    funext k
    have p := abs_le.mp ((mem_filter.mp u.2).2.1 k)
    have q := abs_le.mp ((mem_filter.mp v.2).2.1 k)
    have h : (J.move i u k + D).toNat = (J.move i v k + D).toNat :=
      congrArg Fin.val (congrFun a k)
    simp only [Instance.move,Pi.sub_apply] at p q h
    omega
  simpa [bound] using Fintype.card_le_of_injective code inj

variable (pos : 0 < C.T)

def key := pick (gap (box D C i) (fun j ↦ (J.weight i j : ℚ)) C.T pos (count e D C i))
def cut := level C.T (key e D C i pos)
def kept := univ.filter fun j ↦ j = J.x i ∨
  i ∈ C.F ∧ (J.weight i (J.x i) : ℚ) ≤ cut e D C i pos ∧
    j ∈ box D C i ∧ (J.weight i j : ℚ) ≤ cut e D C i pos

omit [AddCommGroup G] in
theorem base : J.x i ∈ kept e D C i pos := mem_filter.mpr ⟨mem_univ _,.inl rfl⟩

omit [AddCommGroup G] in
theorem inside {j} (h : j ∈ kept e D C i pos) : j ∈ box D C i := by
  rcases (mem_filter.mp h).2 with eq | h
  · subst j; simp [box]
  exact h.2.2.1

omit [AddCommGroup G] in
theorem high : cut e D C i pos ≤ C.T :=
  (anti pos (Nat.zero_le _)).trans (by simp [level])

omit [AddCommGroup G] in
theorem low : C.T / ((2^bound g D : ℕ) : ℚ) ≤ cut e D C i pos := by
  push_cast
  exact anti pos (Nat.le_of_lt_succ (key e D C i pos).isLt)

end Limit

end GroupOptimization.DeltaModularIP.Shared.Flow.Tables

end

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Tables

open Finset Matrix GroupSFM GroupSFM.Machine FlowPrivate Terminals ResiduePatterns
open scoped Classical

namespace Limit

variable {G : Type} [AddCommGroup G] {g n r D : ℕ} {J : Instance G}

variable (e : Fin g ≃ G) (D : ℕ) (C : Rule J) (i : Fin J.s) (pos : 0 < C.T)
  {a b j l : Fin (J.T i).size}

omit [AddCommGroup G] in
theorem interior {d : ℕ} {v : Fin d → Triple} {S : Finset (Fin d)}
    (ha : a ∈ box D C i) (hb : b ∈ box D C i)
    (sum : ∑ k, v k = (J.T i).q b - (J.T i).q a)
    (ok : ∀ k, Polyhedra.ConformalTo (v k) ((J.T i).q b - (J.T i).q a))
    (eq : (J.T i).q j = (J.T i).q a + ∑ k ∈ S, v k) :
    j ∈ box D C i := by
  obtain ⟨x,p⟩ := (mem_filter.mp ha).2
  obtain ⟨y,q⟩ := (mem_filter.mp hb).2
  have bet (t) : (J.move i a t ≤ J.move i j t ∧ J.move i j t ≤ J.move i b t) ∨
      (J.move i b t ≤ J.move i j t ∧ J.move i j t ≤ J.move i a t) := by
    have h := congrFun sum t
    simp only [Instance.move,Pi.sub_apply,eq,Pi.add_apply,Finset.sum_apply] at h ⊢
    rcases same_sign ok t with g|g
    · have u := sum_nonneg (s := S) (f := fun k ↦ v k t) fun k _ ↦ g k
      have m := sum_le_sum_of_subset_of_nonneg (subset_univ S) (f := fun k ↦ v k t)
        fun k _ _ ↦ g k
      omega
    have u := sum_nonpos (s := S) (f := fun k ↦ v k t) fun k _ ↦ g k
    have m := sum_le_sum_of_subset_of_nonpos (subset_univ S) (f := fun k ↦ v k t)
      fun k _ _ ↦ g k
    omega
  refine mem_filter.mpr ⟨mem_univ _,fun t ↦ ?_,fun t ht ↦ ?_⟩
  · have := bet t; have := abs_le.mp (x t); have := abs_le.mp (y t); rw [abs_le];omega
  have := bet t; have := p t ht; have := q t ht; omega

theorem bound_weight (ok : J.Ready r)
    (sum : (J.T i).q j + (J.T i).q l = (J.T i).q a + (J.T i).q b)
    (cost : (J.T i).c j + (J.T i).c l ≤ (J.T i).c a + (J.T i).c b) :
    J.weight i j ≤ J.weight i a + J.weight i b := by
  have q : J.contrib i j + J.contrib i l = J.contrib i a + J.contrib i b := by
    simp only [Instance.contrib,Instance.move,← Instance.emit_add]
    congr 1
    rw [sub_add_sub_comm,sum,sub_add_sub_comm]
  have eq := congrArg (fun z ↦ J.q.price ⬝ᵥ z) q
  simp only [dotProduct_add] at eq
  have nn := Instance.weight_nonneg ok i l
  have c := mul_le_mul_of_nonneg_left cost ok.quoted.pos.le
  unfold Instance.weight at nn ⊢
  linarith

theorem closed (ok : J.Ready r) (ha : a ∈ kept e D C i pos) (hb : b ∈ kept e D C i pos) :
    ∃ (d : ℕ) (v : Fin d → Triple) (t : Fin d → G) (w : Fin d → ℤ),
      (∑ k, v k) = (J.T i).q b - (J.T i).q a ∧
      (∑ k, t k) = (J.T i).h b - (J.T i).h a ∧
      (∑ k, w k) = (J.T i).c b - (J.T i).c a ∧
      (∀ k, v k ∈ UnitTransferOrZero ∧ Polyhedra.ConformalTo (v k) ((J.T i).q b - (J.T i).q a)) ∧
      ∀ S : Finset (Fin d), ∃ j ∈ kept e D C i pos,
        (J.T i).q j = (J.T i).q a + ∑ k ∈ S, v k ∧
        (J.T i).h j = (J.T i).h a + ∑ k ∈ S, t k ∧
        (J.T i).c j ≤ (J.T i).c a + ∑ k ∈ S, w k := by
  by_cases live : i ∈ C.F ∧ (J.weight i (J.x i) : ℚ) ≤ cut e D C i pos
  swap
  · have eq {x} (hx : x ∈ kept e D C i pos) : x = J.x i :=
      (mem_filter.mp hx).2.resolve_right fun h ↦ live ⟨h.1,h.2.1⟩
    rw [eq ha,eq hb]
    refine ⟨0,0,0,0,by simp,by simp,by simp,fun k ↦ Fin.elim0 k,fun _ ↦ ?_⟩
    exact ⟨J.x i,base e D C i pos,by simp⟩
  have low {x} (hx : x ∈ kept e D C i pos) : (J.weight i x : ℚ) ≤ cut e D C i pos := by
    rcases (mem_filter.mp hx).2 with eq | p
    · exact eq.symm ▸ live.2
    exact p.2.2.2
  obtain ⟨d,v,t,w,hv,ht,hw,unit,offers⟩ := ok.valid.exchange i a b
  refine ⟨d,v,t,w,hv,ht,hw,unit,fun S ↦ ?_⟩
  obtain ⟨_,⟨j,q,h,rfl⟩,c⟩ := offers S
  obtain ⟨_,⟨l,p,_,rfl⟩,u⟩ := offers Sᶜ
  have boxj := interior D C i (inside e D C i pos ha) (inside e D C i pos hb)
    hv (fun k ↦ (unit k).2) q
  refine ⟨j,mem_filter.mpr ⟨mem_univ _,.inr ⟨live.1,live.2,boxj,?_⟩⟩,q,h,c⟩
  have keys : (J.T i).q j + (J.T i).q l = (J.T i).q a + (J.T i).q b := by
    rw [q,p,add_add_add_comm,sum_add_sum_compl,hv];abel
  have cost : (J.T i).c j + (J.T i).c l ≤ (J.T i).c a + (J.T i).c b := by
    apply (add_le_add c u).trans
    rw [add_add_add_comm,sum_add_sum_compl,hw];omega
  have bd : (J.weight i j : ℚ) ≤ (J.weight i a : ℚ) + J.weight i b := by
    exact_mod_cast bound_weight i ok keys cost
  apply pick_spec (gap (box D C i) (fun j ↦ (J.weight i j : ℚ)) C.T pos (count e D C i)) j boxj
  change _ ≤ 2*cut e D C i pos
  linarith [low ha,low hb]

end Limit

end GroupOptimization.DeltaModularIP.Shared.Flow.Tables

end

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Tables

open Finset Matrix GroupSFM GroupSFM.Machine FlowPrivate Terminals ResiduePatterns
open scoped Classical

namespace Limit

variable {G : Type} [AddCommGroup G] {g n r D : ℕ} {J : Instance G}

variable (π : Fin n → G) (σ : G)

def even (x : Fin n → ℤ) := 2 ∣ ∑ i, x i

theorem corr_add {x y : Fin n → ℤ} (hx : even x) (hy : even y) :
    correction π σ (x+y) = correction π σ x + correction π σ y := by
  unfold even at hx hy
  have div : ((∑ i, x i) + (∑ i, y i)) / 2 =
      ((∑ i, x i) / 2) + ((∑ i, y i) / 2) := by omega
  simp only [correction,Pi.add_apply,add_smul,sum_add_distrib,div]
  abel

theorem corr_sum {α : Type} {v : α → Fin n → ℤ} (h : ∀ i, even (v i)) (S : Finset α) :
    correction π σ (∑ k ∈ S, v k) = ∑ k ∈ S, correction π σ (v k) := by
  induction S using Finset.induction_on with
  | empty => simp [correction]
  | @insert i S hnot ih =>
    have ev : even (∑ k ∈ S, v k) := by
      simp only [even,Finset.sum_apply]
      rw [sum_comm]
      exact dvd_sum fun i _ ↦ h _
    rw [sum_insert hnot,sum_insert hnot,corr_add π σ (h _) ev,ih]

omit [AddCommGroup G] in
theorem parity (P : Path n) (v : Triple) (balanced : v ∈ W)
    (missing : ∀ k, P k = none → v k = 0) : even (emit P v) := by
  have eq : ∑ k, v k = 0 := by rw [Fin.sum_univ_three]; exact balanced
  simp only [even,emit,Finset.sum_apply,Pi.smul_apply]
  rw [sum_comm]
  nth_rw 1 [← sub_zero (∑ k, ∑ i, v k • pin (P k) i)]
  rw [← eq,← sum_sub_distrib]
  refine dvd_sum fun k _ ↦ ?_
  cases h : P k with
  | none => simp [missing k h]
  | some x =>
    obtain ⟨i,a⟩ := x
    cases a <;> simp [Terminals.pin,Gain.Reading.unit,Stable.Box.act]; omega

variable (C : Rule J) (i : Fin J.s)

theorem even_key (ok : J.Ready r) (j) : even (J.contrib i j) := by
  apply parity
  · have bal (j) : (J.T i).q j 0 + (J.T i).q j 1 + (J.T i).q j 2 = 0 := (J.T i).valid j
    simp only [W,Set.mem_ofPred_eq,Instance.move,Pi.sub_apply]
    linarith [bal j,bal (J.x i)]
  intro k hk
  simp [Instance.move,ok.valid.missing i k hk]

def label (j : Fin (J.T i).size) := J.shift i j - correction C.π C.σ (J.contrib i j)

theorem step_even (ok : J.Ready r) {v : Triple} {a b}
    (unit : v ∈ UnitTransferOrZero)
    (conf : Polyhedra.ConformalTo v ((J.T i).q b - (J.T i).q a)) :
    even (emit (J.A i) v) := by
  refine parity _ _ unit.1 fun k hk ↦ (conf k).1 ?_
  simp [ok.valid.missing i k hk]

theorem shiftSum (ok : J.Ready r) {a b} {d : ℕ} {v : Fin d → Triple} {t : Fin d → G}
    (ev : ∀ k, even (emit (J.A i) (v k))) (S : Finset (Fin d))
    (q : (J.T i).q b = (J.T i).q a + ∑ k ∈ S, v k)
    (h : (J.T i).h b = (J.T i).h a + ∑ k ∈ S, t k) :
    label C i b = label C i a + ∑ k ∈ S, (t k - correction C.π C.σ (emit (J.A i) (v k))) := by
  have eq : J.contrib i b = J.contrib i a + ∑ k ∈ S, emit (J.A i) (v k) := by
    rw [← Instance.emit_sum,Instance.contrib,Instance.contrib,← Instance.emit_add]
    congr 1
    unfold Instance.move
    rw [q];abel
  have sum : even (∑ k ∈ S, emit (J.A i) (v k)) := by
    simp only [even,Finset.sum_apply];rw [sum_comm];exact dvd_sum fun _ _ ↦ ev _
  unfold label Instance.shift
  rw [eq,corr_add _ _ (even_key i ok a) sum,corr_sum C.π C.σ ev,h,sum_sub_distrib]
  abel

end Limit

end GroupOptimization.DeltaModularIP.Shared.Flow.Tables

end

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Tables

open Finset Matrix GroupSFM GroupSFM.Machine FlowPrivate Terminals ResiduePatterns
open scoped Classical

namespace Limit

variable {G : Type} [AddCommGroup G] {g n r D : ℕ} {J : Instance G}

structure Good (r : ℕ) (C : Rule J) (H : AddSubgroup G) : Prop where
  pos : 0 < C.T
  ok : J.Ready r
  key : J.corrected C.F C.U C.π C.σ C.T H

def lower (H : AddSubgroup G) (a : G) : H := if h : a ∈ H then ⟨a,h⟩ else 0

theorem lower_val {a : G} {H : AddSubgroup G} (ha : a ∈ H) : (lower H a : G) = a := by
  simp [lower,ha]

variable (e : Fin g ≃ G) (D : ℕ) {C : Rule J} {H : AddSubgroup G}
  (p : Good r C H) (i : Fin J.s)

def read := (kept e D C i p.pos).orderEmbOfFin rfl

theorem mem (j) : read e D p i j ∈ kept e D C i p.pos :=
  (kept e D C i p.pos).orderEmbOfFin_mem rfl j

theorem onto {j} (h : j ∈ kept e D C i p.pos) : ∃ k, read e D p i k = j :=
  ((kept e D C i p.pos).range_orderEmbOfFin rfl).ge h

theorem zero_label : label C i (J.x i) = 0 := by
  simp [label,correction]

theorem inH {j} (hj : j ∈ kept e D C i p.pos) : label C i j ∈ H := by
  obtain ⟨d,v,t,w,hv,ht,_,unit,offers⟩ := closed e D C i p.pos p.ok (base e D C i p.pos) hj
  have ev := fun k ↦ step_even i p.ok (unit k).1 (unit k).2
  rw [shiftSum C i p.ok (a := J.x i) (t := t) ev univ
    (by rw [hv,add_sub_cancel]) (by rw [ht,add_sub_cancel]),zero_label,zero_add]
  apply H.sum_mem
  intro k _
  obtain ⟨u,hu,q,h,_⟩ := offers {k}
  have sig := shiftSum C i p.ok ev {k} q h
  rw [zero_label,zero_add,sum_singleton] at sig
  rw [← sig]
  by_cases ne : u = J.x i
  · rw [ne,zero_label];exact H.zero_mem
  obtain ⟨hi,_,inside,wt⟩ := (mem_filter.mp hu).2.resolve_left ne
  apply p.key i hi u (mem_filter.mp inside).2.2 (wt.trans (high e D C i p.pos))
  rw [Instance.move,q,sum_singleton,add_sub_cancel_left]
  exact (unit k).1

def menu : Menu H where
  size := (kept e D C i p.pos).card
  q j := J.move i (read e D p i j)
  h j := lower H (label C i (read e D p i j))
  c j := (J.T i).c (read e D p i j)
  valid j := by
    have bal (j) : (J.T i).q j 0 + (J.T i).q j 1 + (J.T i).q j 2 = 0 := (J.T i).valid j
    simp only [W,Set.mem_ofPred_eq,Instance.move,Pi.sub_apply]
    linarith [bal (read e D p i j),bal (J.x i)]
  distinct := by
    intro a b eq
    obtain ⟨q,h⟩ := Prod.mk.inj eq
    have l := congrArg (fun x : H ↦ x.val) h
    rw [lower_val (inH e D p i (mem e D p i a)),lower_val (inH e D p i (mem e D p i b)),
      label,label,Instance.contrib,Instance.contrib,q] at l
    exact (read e D p i).injective ((J.T i).distinct
      (Prod.ext (sub_left_inj.mp q) (sub_left_inj.mp (sub_left_inj.mp l))))

theorem mark_read (a) : ((menu e D p i).h a : G) = label C i (read e D p i a) :=
  lower_val (inH e D p i (mem e D p i a))

theorem sub_sum {α : Type} {S : Finset α} {f : α → H} :
    ((∑ k ∈ S, f k : H) : G) = ∑ k ∈ S, (f k : G) := map_sum H.subtype f S

theorem exchange : (menu e D p i).Exchange := by
  intro a b
  obtain ⟨d,v,t,w,hv,ht,hw,unit,offers⟩ := closed e D C i p.pos p.ok
    (mem e D p i a) (mem e D p i b)
  have ev := fun k ↦ step_even i p.ok (unit k).1 (unit k).2
  let z k := t k - correction C.π C.σ (emit (J.A i) (v k))
  have hz (k) : z k ∈ H := by
    obtain ⟨u,hu,q,h,_⟩ := offers {k}
    have sig := shiftSum C i p.ok ev {k} q h
    rw [sum_singleton] at sig
    change _ = _ + z k at sig
    rw [eq_sub_of_add_eq' sig.symm]
    exact
      H.sub_mem (inH e D p i hu) (inH e D p i (mem e D p i a))
  let s (k) : H := ⟨z k,hz k⟩
  have eq : (menu e D p i).q b - (menu e D p i).q a =
      (J.T i).q (read e D p i b) - (J.T i).q (read e D p i a) := by
    simp only [menu,Instance.move];abel
  refine ⟨d,v,s,w,hv.trans eq.symm,?_,hw,eq.symm ▸ unit,fun S ↦ ?_⟩
  · apply Subtype.ext
    rw [sub_sum,AddSubgroup.coe_sub,mark_read,mark_read,
      shiftSum C i p.ok (a := read e D p i a) (t := t) ev univ
        (by rw [hv,add_sub_cancel]) (by rw [ht,add_sub_cancel]),add_sub_cancel_left]
  obtain ⟨j,hj,q,h,c⟩ := offers S
  obtain ⟨l,rfl⟩ := onto e D p i hj
  refine ⟨_,⟨l,?_,?_,rfl⟩,c⟩
  · simp only [menu,Instance.move,q];abel
  apply Subtype.ext
  rw [AddSubgroup.coe_add,sub_sum,mark_read]
  apply (mark_read e D p i l).trans
  exact shiftSum C i p.ok ev S q h

theorem valid : Valid J.A (menu e D p) r := by
  refine ⟨fun i ↦ card_pos.mpr ⟨_,base e D C i p.pos⟩,exchange e D p,
    p.ok.valid.separate,fun i k h j ↦ ?_,p.ok.valid.packed⟩
  simp [menu,Instance.move,p.ok.valid.missing i k h]

end Limit

end GroupOptimization.DeltaModularIP.Shared.Flow.Tables

end

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Tables

open Finset Matrix GroupSFM GroupSFM.Machine FlowPrivate Terminals ResiduePatterns
open scoped Classical

namespace Limit

variable {G : Type} [AddCommGroup G] {g n r D : ℕ} {J : Instance G}

variable (e : Fin g ≃ G) (D : ℕ) {C : Rule J} {H : AddSubgroup G} (p : Good r C H)

def restore (y : Pick (menu e D p)) : J.Word := fun i ↦ read e D p i (y i)

theorem allowed (y : Pick (menu e D p)) : J.allowed C.F C.U (restore e D p y) := by
  intro i hi
  obtain ⟨h,_,b,_⟩ := (mem_filter.mp (mem e D p i (y i))).2.resolve_left hi
  exact ⟨h,(mem_filter.mp b).2.2⟩

theorem capture (y : J.Word) (h : J.allowed C.F C.U y)
    (l : J.inexpensive D (2^bound g D) C.T y) :
    ∃ x : Pick (menu e D p), restore e D p x = y := by
  have sel (i : Fin J.s) : ∃ j, read e D p i j = y i := by
    apply onto
    refine mem_filter.mpr ⟨mem_univ _,or_iff_not_imp_left.mpr fun ne ↦ ?_⟩
    obtain ⟨a,b⟩ := h i ne
    obtain ⟨c,d,u⟩ := l i ne
    exact ⟨a,u.trans (low e D C i p.pos),mem_filter.mpr ⟨mem_univ _,c,b⟩,
      d.trans (low e D C i p.pos)⟩
  choose x hx using sel
  exact ⟨x,funext hx⟩

theorem marks (y : Pick (menu e D p)) :
    ↑(mark (menu e D p) y) = (∑ j, J.shift j (restore e D p y j)) -
      correction C.π C.σ (total J.A (menu e D p) y) := by
  have ev (i) : even (emit (J.A i) ((menu e D p i).q (y i))) :=
    even_key i p.ok (read e D p i (y i))
  rw [mark,sub_sum,total,corr_sum C.π C.σ ev,← sum_sub_distrib]
  exact sum_congr rfl fun i _ ↦ mark_read e D p i (y i)

theorem solve {a : G} {d : Fin J.n → ℤ} {yes : Prop} {y : Pick (menu e D p)}
    (h : answer J.A (menu e D p) d (lower H (a - correction C.π C.σ d)) yes y) :
    let x := restore e D p y
    let b := yes ∧ a - correction C.π C.σ d ∈ H
    (b → (∑ i, J.contrib i (x i)) = d ∧ (∑ i, J.shift i (x i)) = a ∧ J.allowed C.F C.U x) ∧
      ∀ z : J.Word, (∑ i, J.contrib i (z i)) = d → (∑ i, J.shift i (z i)) = a →
        J.allowed C.F C.U z → J.inexpensive D (2^bound g D) C.T z →
        b ∧ cost J.T x ≤ cost J.T z := by
  constructor
  · rintro ⟨hy,mem⟩
    obtain ⟨t,m⟩ := h.1 hy
    have eq := marks e D p y
    rw [t,m,lower_val mem] at eq
    exact ⟨t,sub_left_inj.mp eq.symm,allowed e D p y⟩
  intro z t m hz cheap
  obtain ⟨w,rfl⟩ := capture e D p z hz cheap
  change total J.A (menu e D p) w = d at t
  have eq := marks e D p w
  rw [t,m] at eq
  have mem : a - correction C.π C.σ d ∈ H := eq ▸ (mark (menu e D p) w).property
  have lab : mark (menu e D p) w = lower H (a - correction C.π C.σ d) :=
    Subtype.ext (eq.trans (lower_val mem).symm)
  obtain ⟨ok,cost⟩ := h.2 w t lab
  exact ⟨⟨ok,mem⟩,cost⟩

end Limit

end GroupOptimization.DeltaModularIP.Shared.Flow.Tables

end

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Tables

open Finset Matrix GroupSFM GroupSFM.Machine FlowPrivate Terminals ResiduePatterns
open scoped Classical

namespace Limit

variable {G : Type} [AddCommGroup G] {g n r D : ℕ} {J : Instance G}

open TrimodularIP.Margin GroupConstrainedIP Certificates

variable {Ω : Type} {E : Env Ω} {e : Fin g ≃ G} {K : Ω → Instance G}
    {C : ∀ i, Rule (K i)} {j : ∀ i, Fin (K i).s}
    {x : ∀ i, Fin ((K i).T (j i)).size}

def Rule.data (e : Fin g ≃ G) (C : Rule J) : Value :=
  .pair (.mask C.F) (.pair (.vec J.s fun j ↦ .mask (C.U j))
    (.pair (.labels e C.π) (.pair (.groupIndex e C.σ) (.rat C.T))))

omit [AddCommGroup G] in
theorem moveCode (data : SP E (fun i ↦ (K i).input e)) (a : SP E (fun i ↦ .idx (j i).val))
    (b : SP E (fun i ↦ .idx (x i).val)) :
    SP E (fun i ↦ .integerVector ((K i).move (j i) (x i))) := by
  have row := data.fst.snd.get (i := j) a
  have y := (row.get (i := x) b).fst
  have z := (row.get (i := fun i ↦ (K i).x (j i)) (data.snd.fst.get (i := j) a)).fst
  refine y.len.vector fun _ l v ↦ ?_
  exact (((y.pull l).entry v).subQ ((z.pull l).entry v)).congr fun _ ↦ by simp [Instance.move]

omit [AddCommGroup G] in
theorem contribCode (data : SP E (fun i ↦ (K i).input e)) (a : SP E (fun i ↦ .idx (j i).val))
    (b : SP E (fun i ↦ .idx (x i).val)) :
    SP E (fun i ↦ .integerVector ((K i).contrib (j i) (x i))) := by
  have row := moveCode (x := x) data a b
  have path := data.fst.fst.get (i := j) a
  refine data.snd.snd.fst.fst.snd.len.vector fun _ l v ↦ ?_
  simp only [Instance.contrib,emit,Finset.sum_apply,Int.cast_sum]
  refine (row.pull l).len.sumQ fun _ h k ↦ ?_
  have coeff := (row.pull (h.trans l)).entry k
  have val := ((path.pull (h.trans l)).get (i := fun i ↦ i.2) k).entry (v.pull h)
  exact (coeff.mulQ val).congr fun _ ↦ by simp [pathMatrix]

omit [AddCommGroup G] in
theorem weightCode (data : SP E (fun i ↦ (K i).input e)) (a : SP E (fun i ↦ .idx (j i).val))
    (b : SP E (fun i ↦ .idx (x i).val)) :
    SP E (fun i ↦ .rat ((K i).weight (j i) (x i))) := by
  have row := data.fst.snd.get (i := j) a
  have now := row.get (i := x) b
  have old := row.get (i := fun i ↦ (K i).x (j i)) (data.snd.fst.get (i := j) a)
  have quote := data.snd.snd.fst
  have diff := quote.fst.fst.mulQ (now.snd.snd.subQ old.snd.snd)
  have loss := quote.snd.fst.snd.entry a
  have price := quote.fst.snd.dot (contribCode (x := x) data a b)
  exact ((diff.subQ price).addQ (loss.addQ loss)).congr fun i ↦
    by simp [Instance.weight,dotProduct,two_mul]

omit [AddCommGroup G] in
theorem boxCode (D : ℕ) (data : SP E (fun i ↦ (K i).input e))
    (h : SP E (fun i ↦ (C i).data e)) (a : SP E (fun i ↦ .idx (j i).val)) :
    SP E (fun i ↦ .mask (box D (C i) (j i))) := by
  have allowed := h.snd.fst.get (i := j) a
  refine (data.fst.snd.get (i := j) a).len.mask fun F l b ↦ ?_
  have row := moveCode (K := fun i : Steps (fun i ↦ ((K i).T (j i)).size) ↦ K i.1)
    (j := fun i ↦ j i.1) (x := fun i ↦ i.2) (data.pull l) (a.pull l) b
  refine (row.len.all (R := fun i t ↦ |(K i.1).move (j i.1) i.2 t| ≤ (D : ℤ) ∧
    (t ∉ (C i.1).U (j i.1) → (K i.1).move (j i.1) i.2 t = 0)) ?_).iff
    fun _ ↦ by simp [box,forall_and]
  intro L u t
  have k := (row.pull u).entry t
  have mem := (allowed.pull (u.trans l)).mem (i := fun i ↦ i.2) t
  exact ((k.absQ.leQ (Run.const L D).castQ).conj (mem.neg.imp (k.eqQ (Run.zeroQ L)))).iff
    fun _ ↦ by simp only [← Int.cast_abs,← Int.cast_natCast (R := ℚ),Int.cast_le,Int.cast_eq_zero]

end Limit

end GroupOptimization.DeltaModularIP.Shared.Flow.Tables

end

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Tables

open Finset Matrix GroupSFM GroupSFM.Machine FlowPrivate Terminals ResiduePatterns
open scoped Classical

namespace Limit

variable {G : Type} [AddCommGroup G] {g n r D : ℕ} {J : Instance G}

open TrimodularIP.Margin GroupConstrainedIP Certificates

variable {Ω : Type} {E : Env Ω} {e : Fin g ≃ G} {K : Ω → Instance G}
    {C : ∀ i, Rule (K i)} {j : ∀ i, Fin (K i).s}
    {x : ∀ i, Fin ((K i).T (j i)).size}

omit [AddCommGroup G] in
theorem levelCode {n : ℕ} {k : Ω → Fin n} {T : Ω → ℚ}
    (t : SP E (fun i ↦ .rat (T i))) (u : SP E (fun i ↦ .idx (k i).val)) :
    SP E (fun i ↦ .rat (level (T i) (k i))) := by
  have vals : SP E (fun i ↦ .vec n fun j ↦ .rat (level (T i) j)) := by
    refine Run.fixedVector fun j ↦ ?_
    exact (t.divQ (Run.const E (2^j.val)).castQ fun _ ↦ by positivity).congr
      fun _ ↦ by simp [level]
  exact vals.get (i := k) u

omit [AddCommGroup G] in
theorem cutCode (D : ℕ) (pos : ∀ i, 0 < (C i).T)
    (data : SP E (fun i ↦ (K i).input e))
    (h : SP E (fun i ↦ (C i).data e)) (a : SP E (fun i ↦ .idx (j i).val)) :
    SP E (fun i ↦ .rat (cut e D (C i) (j i) (pos i))) := by
  have m := boxCode D data h a
  have t := h.snd.snd.snd.snd
  let B := bound g D
  apply levelCode (k := fun i ↦ key e D (C i) (j i) (pos i)) t
  refine (Run.const E (B+1)).selectIndex
    (R := fun i k ↦ ∀ x ∈ box D (C i) (j i), ((K i).weight (j i) x : ℚ) ≤
      2*level (C i).T k → ((K i).weight (j i) x : ℚ) ≤ level (C i).T k)
    (fun i ↦ gap _ _ _ (pos i) (count e D (C i) (j i))) fun _ l k ↦ ?_
  have z := levelCode (k := fun i : Steps (fun _ : Ω ↦ B+1) ↦ i.2) (t.pull l) k
  refine (m.len.pull l).all (R := fun (i : Steps (fun _ : Ω ↦ B+1)) (x : Fin ((K i.1).T (j i.1)).size) ↦ x ∈ box D (C i.1) (j i.1) →
    ((K i.1).weight (j i.1) x : ℚ) ≤ 2*level (C i.1).T i.2 →
      ((K i.1).weight (j i.1) x : ℚ) ≤ level (C i.1).T i.2) fun _ u b ↦ ?_
  have w := weightCode (K := fun i : Steps
      (fun i : Steps (fun _ : Ω ↦ B+1) ↦ ((K i.1).T (j i.1)).size) ↦ K i.1.1)
    (j := fun i ↦ j i.1.1) (x := fun i ↦ i.2) (data.pull (u.trans l)) (a.pull (u.trans l)) b
  have mem := (m.pull (u.trans l)).mem (i := fun i ↦ i.2) b
  exact (mem.imp ((w.leQ ((z.pull u).addQ (z.pull u))).imp (w.leQ (z.pull u)))).iff
    fun _ ↦ by simp [two_mul]

omit [AddCommGroup G] in
theorem keptCode (D : ℕ) (pos : ∀ i, 0 < (C i).T)
    (data : SP E (fun i ↦ (K i).input e))
    (h : SP E (fun i ↦ (C i).data e)) (a : SP E (fun i ↦ .idx (j i).val)) :
    SP E (fun i ↦ .mask (kept e D (C i) (j i) (pos i))) := by
  have m := boxCode D data h a
  have z := cutCode D pos data h a
  have old := data.snd.fst.get (i := j) a
  have w := weightCode (x := fun i ↦ (K i).x (j i)) data a old
  have on := h.fst.mem (i := j) a
  refine m.len.mask fun _ l b ↦ ?_
  have v := weightCode (K := fun i : Steps (fun i ↦ ((K i).T (j i)).size) ↦ K i.1)
    (j := fun i ↦ j i.1) (x := fun i ↦ i.2) (data.pull l) (a.pull l) b
  have mem := (m.pull l).mem (i := fun i ↦ i.2) b
  exact ((b.eqFin (old.pull l)).disj ((on.pull l).conj
    (((w.leQ z).pull l).conj (mem.conj (v.leQ (z.pull l)))))).iff fun _ ↦ by simp [kept]

end Limit

end GroupOptimization.DeltaModularIP.Shared.Flow.Tables

end

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Tables

open Finset Matrix GroupSFM GroupSFM.Machine FlowPrivate Terminals ResiduePatterns
open scoped Classical

namespace Limit

variable {G : Type} [AddCommGroup G] {g n r D : ℕ} {J : Instance G}

open TrimodularIP.Margin GroupConstrainedIP Certificates

variable {Ω : Type} {E : Env Ω} {e : Fin g ≃ G} {K : Ω → Instance G}
    {C : ∀ i, Rule (K i)} {j : ∀ i, Fin (K i).s}
    {x : ∀ i, Fin ((K i).T (j i)).size}

variable {n : Ω → ℕ} {π : ∀ i, Fin (n i) → G} {σ : Ω → G} {v : ∀ i, Fin (n i) → ℤ}

theorem evalCode (hs : ∀ i, E.oracle i = silent)
    (sign : SP E (fun i ↦ .labels e (π i)))
    (word : SP E (fun i ↦ .integerVector (v i))) :
    ISP E (fun i ↦ .groupIndex e (∑ j, v i j • π i j)) := by
  let L : ∀ i, Labelling.{0} (n i) := fun i ↦ ⟨g,G,inferInstance,e,π i,0⟩
  have table : SP E (fun _ ↦ .fixedTable e) :=
    Run.fixedVector fun _ ↦ Run.fixedVector fun _ ↦ Run.const E _
  have h : SP E (fun i ↦ (L i).input) := table.both (sign.both (Run.const E (e.symm 0).val))
  exact Run.evaluateZ (L := L) (x := v) h word hs

theorem halfCode (hs : ∀ i, E.oracle i = silent)
    (sign : SP E (fun i ↦ .groupIndex e (σ i)))
    (word : SP E (fun i ↦ .integerVector (v i))) :
    ISP E (fun i ↦ .groupIndex e (((∑ j, v i j) / 2 : ℤ) • σ i)) := by
  have sum : SP E (fun i ↦ .heights fun _ : Fin 1 ↦ ∑ j, v i j) :=
    Run.fixedVector fun _ ↦ word.sumQArray.congr fun _ ↦ by simp
  have two : SP E (fun _ ↦ .heights fun _ : Fin 1 ↦ (2 : ℤ)) :=
    Run.fixedVector fun _ ↦ (Run.const E 2).castQ.congr fun _ ↦ by simp
  have u : SP E (fun i ↦ .labels e (fun _ : Fin 1 ↦ σ i)) :=
    Run.fixedVector fun _ ↦ sign
  refine (sum.divArrayPass two hs (by intros; norm_num)).share hs fun _ l a ↦ ?_
  exact (evalCode (v := fun i (_ : Fin 1) ↦ (∑ j, v i j) / 2)
    (l.silent hs) (u.pull l) a.fst).congr fun _ ↦ by simp

theorem corrCode (hs : ∀ i, E.oracle i = silent)
    (a : SP E (fun i ↦ .labels e (π i))) (b : SP E (fun i ↦ .groupIndex e (σ i)))
    (word : SP E (fun i ↦ .integerVector (v i))) :
    ISP E (fun i ↦ .groupIndex e (correction (π i) (σ i) (v i))) := by
  refine (evalCode hs a word).share hs fun _ l f ↦ ?_
  refine (halfCode (l.silent hs) (b.pull l) (word.pull l)).share (l.silent hs) fun _ k h ↦ ?_
  exact (groupMap₂ e (fun x y ↦ -x+y) (f.pull k) h).integer (k.silent (l.silent hs))

theorem residualCode {a : Ω → G} {d : ∀ i, Fin (K i).n → ℤ}
    (hs : ∀ i, E.oracle i = silent) (h : SP E (fun i ↦ (C i).data e))
    (goal : SP E (fun i ↦ .groupIndex e (a i))) (word : SP E (fun i ↦ .integerVector (d i))) :
    ISP E (fun i ↦ .groupIndex e (a i - correction (C i).π (C i).σ (d i))) := by
  refine (corrCode hs h.snd.snd.fst h.snd.snd.snd.fst word).share hs fun _ l corr ↦ ?_
  exact (groupMap₂ e (· - ·) (goal.pull l) corr).integer (l.silent hs)

theorem labelCode (hs : ∀ i, E.oracle i = silent)
    (data : SP E (fun i ↦ (K i).input e)) (h : SP E (fun i ↦ (C i).data e))
    (a : SP E (fun i ↦ .idx (j i).val)) (b : SP E (fun i ↦ .idx (x i).val)) :
    ISP E (fun i ↦ .groupIndex e (label (C i) (j i) (x i))) := by
  have row := data.fst.snd.get (i := j) a
  have y := (row.get (i := x) b).snd.fst
  have z := (row.get (i := fun i ↦ (K i).x (j i)) (data.snd.fst.get (i := j) a)).snd.fst
  exact residualCode hs h (groupMap₂ e (· - ·) y z) (contribCode (x := x) data a b)

end Limit

end GroupOptimization.DeltaModularIP.Shared.Flow.Tables

end

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Tables

open Finset Matrix GroupSFM GroupSFM.Machine FlowPrivate Terminals ResiduePatterns
open scoped Classical

namespace Limit

variable {G : Type} [AddCommGroup G] {g n r D : ℕ} {J : Instance G}

open TrimodularIP.Margin GroupConstrainedIP Certificates

variable {Ω : Type} {E : Env Ω} {e : Fin g ≃ G} {K : Ω → Instance G}
    {C : ∀ i, Rule (K i)} {j : ∀ i, Fin (K i).s}
    {x : ∀ i, Fin ((K i).T (j i)).size}

variable {H : AddSubgroup G} {k : ℕ} (u : Fin k ≃ H) (D : ℕ)
    (p : ∀ i, Good r (C i) H)

theorem rowCode (hs : ∀ i, E.oracle i = silent)
    (data : SP E (fun i ↦ (K i).input e)) (h : SP E (fun i ↦ (C i).data e))
    (a : SP E (fun i ↦ .idx (j i).val)) :
    ISP E (fun i ↦ (menu e D (p i) (j i)).input u) := by
  have row := data.fst.snd.get (i := j) a
  have mask := keptCode D (fun i ↦ (p i).pos) data h a
  have ix := mask.orderedIndices (r := fun i ↦ (menu e D (p i) (j i)).size) (fun _ ↦ rfl)
  refine (ix.len.integer hs).vec fun _ l b ↦ ?_
  let P := Steps fun i ↦ (menu e D (p i) (j i)).size
  let y (i : P) := read e D (p i.1) (j i.1) i.2
  have key : SP _ (fun i : P ↦ .idx (y i).val) := (ix.pull l).get (i := fun i ↦ i.2) b
  have price := ((row.pull l).get (i := y) key).snd.snd
  have mov := moveCode (K := fun i : P ↦ K i.1) (j := fun i ↦ j i.1)
    (x := y) (data.pull l) (a.pull l) key
  have gain := labelCode (K := fun i : P ↦ K i.1) (j := fun i ↦ j i.1)
    (x := y) (l.silent hs) (data.pull l) (h.pull l) (a.pull l) key
  refine gain.share (l.silent hs) fun _ l' tag ↦ ?_
  exact ((mov.pull l').both ((groupMap e u (lower H) tag).both (price.pull l'))).integer
    (l'.silent (l.silent hs))

theorem menusCode (hs : ∀ i, E.oracle i = silent)
    (data : SP E (fun i ↦ (K i).input e)) (h : SP E (fun i ↦ (C i).data e)) :
    ISP E (fun i ↦ menus (menu e D (p i)) u) := by
  refine (data.fst.snd.len.integer hs).vec fun _ l j ↦ ?_
  exact rowCode (K := fun i : Steps (fun i ↦ (K i).s) ↦ K i.1)
    (j := fun i ↦ i.2) u D (fun i ↦ p i.1) (l.silent hs) (data.pull l) (h.pull l) j

theorem restoreCode {y : ∀ i, Pick (menu e D (p i))}
    (data : SP E (fun i ↦ (K i).input e)) (h : SP E (fun i ↦ (C i).data e))
    (keys : SP E (fun i ↦ .vec (K i).s fun j ↦ .idx (y i j).val)) :
    SP E (fun i ↦ (K i).keys (restore e D (p i) (y i))) := by
  refine keys.len.vec fun _ l j ↦ ?_
  have mask := keptCode (K := fun i : Steps (fun i ↦ (K i).s) ↦ K i.1)
    (j := fun i ↦ i.2) D (fun i ↦ (p i.1).pos) (data.pull l) (h.pull l) j
  have ix := mask.orderedIndices (r := fun i ↦ (menu e D (p i.1) i.2).size) (fun _ ↦ rfl)
  exact ix.get (i := fun i ↦ y i.1 i.2) ((keys.pull l).get (i := fun i ↦ i.2) j)

theorem memberCode {a : Ω → G} (H : AddSubgroup G)
    (key : SP E (fun i ↦ .groupIndex e (a i))) :
    SP E (fun i ↦ .bit (decide (a i ∈ H))) := by
  refine groupBranch e (body := fun x _ ↦ .bit (decide (x ∈ H))) key fun x ↦ ?_
  cases decide (x ∈ H)
  · exact Run.no E
  exact Run.yes E

end Limit

end GroupOptimization.DeltaModularIP.Shared.Flow.Tables

end

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Tables

open Finset Matrix GroupSFM GroupSFM.Machine FlowPrivate Terminals ResiduePatterns
open scoped Classical

open TrimodularIP.Margin GroupConstrainedIP Certificates
open Limit

theorem restrictPrice : RestrictPrice := by
  intro r G _ g e D
  refine ⟨2^bound g D,by positivity,?_⟩
  intro H _ sub Ω src J F U π σ T d a seed data live slots pot phase price demand target ok pos gain
  let := Fintype.ofEquiv _ e
  let u := (Fintype.equivFin H).symm
  let C (i) : Rule (J i) := ⟨F i,U i,π i,σ i,T i⟩
  have p (i) : Good r (C i) H := ⟨pos i,ok i,gain i⟩
  let b (i) := a i - correction (π i) (σ i) (d i)
  have first := bitData_iff.mp seed
  have input := bitData_iff.mp data
  have rule : Binary src (fun i ↦ (C i).data e) :=
    (bitData_iff.mp live).pair ((bitData_iff.mp slots).pair ((bitData_iff.mp pot).pair
      ((bitData_iff.mp phase).pair (bitData_iff.mp price))))
  have goal : Binary src (fun i ↦ .groupIndex e (b i)) :=
    Binary.integer first (rule.pair ((bitData_iff.mp target).pair (bitData_iff.mp demand)))
      fun _ hs h ↦ residualCode (C := C) (a := a) (d := d) hs h.fst h.snd.fst h.snd.snd
  have child : Binary src (fun i ↦ menus (menu e D (p i)) u) :=
    Binary.integer first (input.pair rule) fun _ hs h ↦ menusCode u D p hs h.fst h.snd
  obtain ⟨yes,y,out,hy⟩ := sub u (A := fun i ↦ (J i).A) (T := fun i ↦ menu e D (p i))
    (target := fun i ↦ lower H (b i)) (d := d) seed
    (bitData_iff.mpr (Binary.map first goal fun _ h ↦ groupMap e u (lower H) h))
    (bitData_iff.mpr input.fst.fst) (bitData_iff.mpr child) demand (fun i ↦ valid e D (p i))
  refine ⟨fun i ↦ yes i ∧ b i ∈ H,fun i ↦ restore e D (p i) (y i),bitData_iff.mpr ?_,
    fun i ↦ Limit.solve e D (p i) (a := a i) (hy i)⟩
  have code := bitData_iff.mp out
  have bit : Binary src (fun i ↦ .bit (decide (yes i ∧ b i ∈ H))) :=
    Binary.map first (code.fst.pair goal) fun _ h ↦ h.fst.conj (memberCode H h.snd)
  have word := Binary.map first ((input.pair rule).pair code.snd) fun _ h ↦
    restoreCode D p (y := y) h.fst.fst h.fst.snd h.snd
  exact (bit.pair word).congr fun i ↦ by
    unfold output Instance.keys
    congr 2
    exact decide_eq_decide.mpr Iff.rfl

end GroupOptimization.DeltaModularIP.Shared.Flow.Tables

end

/-! # A bounded deletion isolates the support of a mixing coefficient -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Equality

open Matrix Finset
open scoped Classical

variable {V I G : Type} [AddCommGroup G] {w : ℕ}

theorem plain_eq [Fintype V] [Fintype I] (f : I → Dart V) (τ : Terminals V w) :
    plain f τ = (generic f (fun _ ↦ 1))⁻¹.submatrix (mate ∘ τ) id := by
  ext
  simp [plain,expose,scale,inv,hole]

theorem active_mem [Fintype V] {f : I → Dart V} {δ : I ⊕ V → Var V I} {b : Fn V I} {v : V} :
    v ∈ active f δ b ↔ ∃ i, touches f v i ∧ δ (.inl i) b ≠ 0 := by
  simp [active]

theorem defect_skew [Fintype V] [Fintype I] (f : I → Dart V) (γ : I → G)
    (τ : Terminals V w) (j : AddChar G ℂ) (s : Fn V I) :
    (defect f γ τ j s)ᵀ = -defect f γ τ j s := by
  have eq (j : AddChar G ℂ) (x y) : response f γ τ j x y = -response f γ τ j y x :=
    congrArg (fun M ↦ M (hole τ y) (hole τ x))
      (skew_inverse _ (generic_skew f _) (generic_unit f _ (baseline γ j)))
  ext x y
  simp only [transpose_apply,Matrix.neg_apply,defect,residual_apply]
  rw [eq _ y x,eq j y x]
  ring

theorem Clears.base {f : I → Dart V} {τ : Terminals V w}
    {K : Type} [Field K] {P : Matrix (Port w) (State V) K} {W : Submodule K (Port w → K)}
    {X : Finset V} (cut : Clears f τ P W X) {y z : State V}
    (a : Access (directed f) (univ.image τ) (both X) y)
    (b : Access (directed f) (univ.image τ) (both X) (mate y)) (eq : y.1 = z.1) :
    Independent W (P.col z) (P.col (mate z)) := by
  obtain ⟨v,i⟩ := y
  obtain ⟨u,j⟩ := z
  change v = u at eq
  subst u
  cases i <;> cases j
  · exact (cut (.inr v) b a).swap
  · exact cut (.inr v) b a
  · exact (cut (.inr v) a b).swap
  exact cut (.inr v) a b

theorem activeCut :
    open Module in
    ∀ {V I G : Type} [Fintype V] [Fintype I] [AddCommGroup G] {w n p : ℕ}
      (f : I → Dart V) (γ : I → G) (τ : Terminals V w) (j : AddChar G ℂ)
      (s : Fn V I) (δ : I ⊕ V → Var V I),
      Basis δ → s ≠ 0 → (∀ e, δ e s = 0) → (lift (Set.range f)).Pack univ p →
      let Z := defect f γ τ j s
      Z.rank ≤ n →
      ∀ x a b c, Representation (plain f τ) (colored f γ τ j s) Z x a b c →
        ∃ X : Finset V, X.card ≤ guardCost (n+2+p) p ∧
          ∀ y, Access (directed f) (univ.image τ) (both X) y →
            Access (directed f) (univ.image τ) (both X) (mate y) → y.1 ∉ active f δ b := by
  intro V I G _ _ _ w n p f γ τ j s δ basis ns fixed pack Z low x a b c rep
  let P := plain f τ
  let W := space Z ⊔ plane (Fn V I) (P.col x) (P.col (mate x))
  have dim : Module.finrank (Fn V I) W ≤ n+2 :=
    (dim_sum _ _).trans (Nat.add_le_add low (dim_plane _ _))
  obtain ⟨X,size,cut⟩ := planeCut f p (n+2) τ W pack dim
  rw [← plain_eq] at cut
  have turns := edgeSwing f γ τ j s δ basis fixed
  let Q := colored f γ τ j s
  have ref (z : State V) : ∃ d : Var V I, Swing d P Q (inv f (fun _ ↦ 1)) (inv f (twist γ j))
      Z s z (P.col (mate z)) (Q.col (mate z)) := by
    obtain ⟨v,d⟩ := z
    have h := turns (.inr v)
    simp only [charge,char_zero,one_smul] at h
    cases d
    · exact ⟨_,h.2⟩
    exact ⟨_,h.1⟩
  have sk := defect_skew f γ τ j s
  refine ⟨X,size,?_⟩
  intro y ay by' active
  have base (z : State V) (eq : y.1 = z.1) := cut.base ay by' eq
  obtain ⟨i,touch,live⟩ := active_mem.mp active
  rcases touch with e|e
  · have free := base (f i).tail e.symm
    obtain ⟨_,k⟩ := ref (f i).tail
    exact change_block rep sk ns (turns (.inl i)).1 k live free
  have free := base (mate (f i).head) e.symm
  have neg : (-δ (.inl i)) b ≠ 0 := by simp [live]
  obtain ⟨_,k⟩ := ref (mate (f i).head)
  exact change_block rep sk ns (turns (.inl i)).2 k neg free

end GroupOptimization.DeltaModularIP.Shared.Flow.Equality

end

/-! # Support of the transfer after a deletion -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Equality

open Matrix Finset
open scoped Classical

variable {V I K : Type} {f : I → Dart V} {X : Finset V} {S : Finset (State V)}
  [Fintype V] [Field K] {x y : State V}

theorem Arrives.toAccess (a : Arrives f S X x) (m : x.1 ∉ X) :
    Access (directed f) S (both X) x := by
  induction a with
  | start h _ => exact .start h (by simpa)
  | step _ e _ ih =>
    exact .step (ih (mem_sdiff.mp e.1).2) e.2.2 (by simpa)

theorem arrived (m : x ∈ S) : Arrives f S X x := .start m (notMem_empty _)

private theorem no_entry (A : Matrix (State V) (State V) K) (unit : IsUnit A.det)
    (R : State V → Prop) (closed : ∀ x y, A x y ≠ 0 → R x → R (mate y))
    (h : R (mate x)) (out : ¬R y) : A⁻¹ x y = 0 := by
  let L : Submodule K (State V → K) := {
    carrier := {v | ∀ z, R z → v z = 0}
    zero_mem' := by intro z _; rfl
    add_mem' := by
      intro a b u v z hz
      simp [u z hz,v z hz]
    smul_mem' := by
      intro c a u z hz
      simp [u z hz] }
  let F : L →ₗ[K] L := {
    toFun := fun v ↦ ⟨A *ᵥ (v.val ∘ mate),by
      intro z hz
      apply sum_eq_zero
      intro i _
      by_cases e : A z i = 0
      · simp [e]
      simp [v.property _ (closed _ _ e hz)]⟩
    map_add' := by
      intro a b
      apply Subtype.ext
      exact mulVec_add _ _ _
    map_smul' := by
      intro a b
      apply Subtype.ext
      exact mulVec_smul _ _ _ }
  have inj : Function.Injective F := by
    intro a b e
    have eq : a.val ∘ mate = b.val ∘ mate :=
      Matrix.mulVec_injective_of_det_ne_zero unit.ne_zero (congrArg Subtype.val e)
    exact Subtype.ext (funext fun z ↦ by simpa [mate_twice] using congrFun eq (mate z))
  have hit : Pi.single y (1:K) ∈ L := by
    intro z hz
    have no : z ≠ y := fun e ↦ out (e ▸ hz)
    simp [no]
  obtain ⟨u,hF⟩ := (LinearMap.injective_iff_surjective.mp inj) ⟨_,hit⟩
  have eq : A *ᵥ (u.val ∘ mate) = Pi.single y 1 := congrArg Subtype.val hF
  have solve := congrArg (A⁻¹ *ᵥ ·) eq
  rw [mulVec_mulVec,A.nonsing_inv_mul unit,one_mulVec] at solve
  simpa [u.property _ h] using (congrFun solve x).symm

variable [Fintype I]

omit [Fintype I] [Fintype V] in
theorem trim_base (f : I → Dart V) (X : Finset V) (c : I ⊕ V → ℂ)
    (base : ∀ v, c (.inr v) = 1) (v) : trim f X c (.inr v) = 1 :=
  base v

omit [Fintype I] in
private theorem trim_step (c : I ⊕ V → ℂ) (e : I ⊕ V) (m : trim f X c e ≠ 0)
    (a : Arrives f S X (leftEnd f e)) : Arrives f S X (mate (rightEnd f e)) := by
  cases e with
  | inr v => exact a
  | inl i =>
    by_cases h : (f i).tail.1 ∈ X ∨ (f i).head.1 ∈ X
    · simp [trim,h] at m
    push Not at h
    rw [rightEnd,mate_twice]
    exact .step a ⟨by simp [leftEnd,h.1],by simp [h.2],
      i,Or.inl ⟨rfl,rfl⟩⟩ (notMem_empty _)

theorem trim_reach (c : I ⊕ V → ℂ) (base : ∀ v, c (.inr v) = 1)
    (a : Arrives f S X (mate x)) (nz : inv f (trim f X c) x y ≠ 0) :
    Arrives f S X y := by
  by_contra no
  refine nz (no_entry _ (generic_unit f _ (trim_base f X c base)) _ ?_ a no)
  intro u v hit reached
  rw [generic_eq,adjacency,Matrix.sum_apply] at hit
  obtain ⟨e,_,non⟩ := exists_ne_zero_of_sum_ne_zero hit
  have m : trim f X c e ≠ 0 := by
    intro z
    simp [alt,z] at non
  by_cases h : leftEnd f e = u ∧ rightEnd f e = v
  · obtain ⟨rfl,rfl⟩ := h
    exact trim_step c e m reached
  by_cases r : leftEnd f e = v ∧ rightEnd f e = u
  · obtain ⟨rfl,rfl⟩ := r
    cases e with
    | inr i => exact reached
    | inl i =>
      by_cases t : (f i).tail.1 ∈ X ∨ (f i).head.1 ∈ X
      · simp [trim,t] at m
      push Not at t
      exact .step reached ⟨by simp [rightEnd,mate,t.2],by simp [leftEnd,mate,t.1],
        i,Or.inr ⟨rfl,rfl⟩⟩ (notMem_empty _)
  simp [alt,h,r] at non

end GroupOptimization.DeltaModularIP.Shared.Flow.Equality

end

/-! # Derivatives cannot reach isolated supports -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Equality

open Matrix Finset
open scoped Classical

variable {V I : Type} [Fintype V] {f : I → Dart V} {X Y : Finset V}
  {S : Finset (State V)} {x y : State V} {d : Var V I}

private theorem off (cut : Isolated f S X Y) (varies : Varies f Y d)
    (c : I ⊕ V → ℂ) (e : I ⊕ V) (m : trim f X c e ≠ 0) (live : d (variableAt e) ≠ 0)
    (a : Arrives f S X (leftEnd f e)) (b : Arrives f S X (rightEnd f e)) : False := by
  cases e with
  | inr v => exact live (varies.1 v)
  | inl i =>
    by_cases t : (f i).tail.1 ∈ X ∨ (f i).head.1 ∈ X
    · exact m (by simp [trim,t])
    push Not at t
    have p := a.toAccess t.1
    have q := b.toAccess (show (rightEnd f (.inl i)).1 ∉ X from t.2)
    rcases varies.2 i live with g|g
    · exact cut _ p (.step q ⟨i,Or.inr ⟨rfl,rfl⟩⟩ (by simp [leftEnd,mate,t.1])) g
    exact cut (f i).head (.step p ⟨i,Or.inl ⟨rfl,rfl⟩⟩ (by simp [t.2])) q g

variable [Fintype I]

private theorem entry (cut : Isolated f S X Y) (varies : Varies f Y d)
    (c : I ⊕ V → ℂ) (a : Arrives f S X x) (b : Arrives f S X y) :
    d (generic f (trim f X c) x y) = 0 := by
  change (generic f (trim f X c)).map d x y = 0
  rw [derive_generic,adjacency,Matrix.sum_apply]
  apply sum_eq_zero
  intro e _
  by_cases m : trim f X c e = 0
  · simp [m,GainGraphs.fieldConst,alt]
  by_cases l : d (variableAt e) = 0
  · simp [l,alt]
  by_cases h : leftEnd f e = x ∧ rightEnd f e = y
  · obtain ⟨rfl,rfl⟩ := h
    exact (off cut varies c e m l a b).elim
  by_cases r : leftEnd f e = y ∧ rightEnd f e = x
  · obtain ⟨rfl,rfl⟩ := r
    exact (off cut varies c e m l b a).elim
  simp [alt,h,r]

theorem ignore (cut : Isolated f S X Y) (varies : Varies f Y d)
    (c : I ⊕ V → ℂ) (base : ∀ v, c (.inr v) = 1)
    (a : Arrives f S X (mate x)) (b : Arrives f S X (mate y)) :
    d (inv f (trim f X c) x y) = 0 := by
  let A := generic f (trim f X c)
  have unit : IsUnit A.det := generic_unit f _ (trim_base f X c base)
  have sk := skew_inverse A (generic_skew f _) unit
  change A⁻¹.map d x y = 0
  rw [derive_inv _ _ unit,Matrix.neg_apply,neg_eq_zero,Matrix.mul_apply]
  refine sum_eq_zero fun j _ ↦ ?_
  by_cases yj : A⁻¹ y j = 0
  · have eq : A⁻¹ j y = -A⁻¹ y j := congrArg (fun T ↦ T y j) sk
    simp [eq,yj]
  have bj := trim_reach c base b yj
  apply mul_eq_zero_of_left
  rw [Matrix.mul_apply]
  refine sum_eq_zero fun i _ ↦ ?_
  by_cases xi : A⁻¹ x i = 0
  · rw [xi,zero_mul]
  exact mul_eq_zero_of_right _ (entry cut varies c (trim_reach c base a xi) bj)

end GroupOptimization.DeltaModularIP.Shared.Flow.Equality

end

/-! # The rank cost of deleting a set of sites -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Equality

open Matrix Finset
open scoped Classical

variable {V I : Type} [Fintype V] [Fintype I] {w : ℕ}
  (f : I → Dart V) (X : Finset V) (c : I ⊕ V → ℂ)

private theorem unchanged (x y : State V) (a : x.1 ∉ X) (b : y.1 ∉ X) :
    generic f c x y = generic f (trim f X c) x y := by
  rw [generic_eq,generic_eq,adjacency,adjacency,Matrix.sum_apply,Matrix.sum_apply]
  refine sum_congr rfl fun e _ ↦ ?_
  cases e with
  | inr v => rfl
  | inl i =>
    by_cases t : (f i).tail.1 ∈ X ∨ (f i).head.1 ∈ X
    · have r : ¬((f i).tail = x ∧ mate (f i).head = y) := by
        rintro ⟨rfl,rfl⟩
        exact t.elim a b
      have s : ¬((f i).tail = y ∧ mate (f i).head = x) := by
        rintro ⟨rfl,rfl⟩
        exact t.elim b a
      simp [leftEnd,rightEnd,alt,r,s]
    simp [trim,t]

private theorem loss :
    (generic f c - generic f (trim f X c)).rank ≤ 4*X.card := by
  let D : Matrix (both X) (State V) (Fn V I) := of fun i ↦ Pi.single i.val 1
  have zero (x) (h : D *ᵥ x = 0) (i : State V) (m : i.1 ∈ X) : x i = 0 := by
    simpa [D,mulVec] using congrFun h ⟨i,in_both.mpr m⟩
  refine (rank_restrict _ D D ?_).trans ?_
  · intro x y hx hy
    unfold mulVec dotProduct
    refine sum_eq_zero fun i _ ↦ ?_
    by_cases a : i.1 ∈ X
    · rw [zero x hx i a,zero_mul]
    apply mul_eq_zero_of_right
    refine sum_eq_zero fun j _ ↦ ?_
    by_cases b : j.1 ∈ X
    · rw [zero y hy j b,mul_zero]
    simp only [Matrix.sub_apply,unchanged f X c i j a b,sub_self,zero_mul]
  rw [Fintype.card_coe,both,card_product,card_univ,Fintype.card_bool]
  omega

theorem exposure_loss (base : ∀ v, c (.inr v) = 1) (τ : Terminals V w) (s : Fn V I) :
    (expose τ (inv f c) s - expose τ (inv f (trim f X c)) s).rank ≤ 4*X.card := by
  let A := generic f c
  let B := generic f (trim f X c)
  have ha : IsUnit A.det := generic_unit f _ base
  have hb : IsUnit B.det := generic_unit f _ (trim_base f X c base)
  have eq : inv f c - inv f (trim f X c) = B⁻¹ * (B-A) * A⁻¹ := by
    rw [Matrix.mul_sub,B.nonsing_inv_mul hb,Matrix.sub_mul,Matrix.one_mul,
      Matrix.mul_assoc,A.mul_nonsing_inv ha,Matrix.mul_one]
    rfl
  have rank : (inv f c - inv f (trim f X c)).rank ≤ 4*X.card := by
    rw [eq]
    refine (rank_mul_le_left _ _).trans ((rank_mul_le_right _ _).trans ?_)
    rw [← neg_sub A,← neg_one_smul (Fn V I)]
    exact (rank_scale _ _).trans (loss f X c)
  have disp : expose τ (inv f c) s - expose τ (inv f (trim f X c)) s =
      scales s w * (inv f c - inv f (trim f X c)).submatrix (hole τ) id := by
    ext
    simp [scales,expose,mul_sub]
  rw [disp]
  exact (rank_mul_le_right _ _).trans ((rank_submatrix_le _ _ _).trans rank)

end GroupOptimization.DeltaModularIP.Shared.Flow.Equality

end

/-! # A common space accounts for all active off-diagonal coefficients -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Equality

open Matrix Finset Module
open scoped Classical

variable {V I : Type} [Fintype V] [Fintype I] {w : ℕ} {f : I → Dart V}
  {τ : Terminals V w} {X Y : Finset V} {s : Fn V I} {d : Var V I}

omit [Fintype I] in
private theorem reach_hole (τ : Terminals V w) (i) :
    Arrives f (univ.image τ) X (mate (hole τ i)) := by
  rw [hole,mate_twice]
  exact arrived (mem_image_of_mem _ (mem_univ _))

private theorem approx (cut : Isolated f (univ.image τ) X Y) (varies : Varies f Y d)
    (ds : d s = 0) (c : I ⊕ V → ℂ) (base : ∀ v, c (.inr v) = 1) :
    ∃ W : Submodule (Fn V I) (Port w → Fn V I), finrank (Fn V I) W ≤ 8*X.card ∧
      ∀ y, Arrives f (univ.image τ) X (mate y) →
        ((expose τ (inv f c) s).map d).col y ∈ W := by
  let A := expose τ (inv f c) s
  let B := expose τ (inv f (trim f X c)) s
  refine ⟨space ((A-B).map d),(derive_rank d (A-B)).trans
    ((Nat.mul_le_mul_left _ (exposure_loss f X c base τ s)).trans (by omega)),?_⟩
  intro y arrive
  have eq : ((expose τ (inv f c) s).map d).col y = ((A-B).map d).col y := by
    ext i
    have z := ignore cut varies c base (reach_hole τ i) arrive
    simp [A,B,expose,Derivation.leibniz,z,scale_fixed ds]
  rw [eq]
  exact col_mem _ _

private theorem accessible :
    ∃ W : Submodule (Fn V I) (Port w → Fn V I), finrank (Fn V I) W ≤ 4*X.card ∧
      ∀ y, (plain f τ).col y ∉ W → Arrives f (univ.image τ) X y := by
  let c : I ⊕ V → ℂ := fun _ ↦ 1
  let B := expose τ (inv f (trim f X c)) 1
  refine ⟨space (plain f τ - B),exposure_loss f X c (fun _ ↦ rfl) τ 1,?_⟩
  intro y out
  by_contra no
  have zero (i) : B i y = 0 := by
    have z : inv f (trim f X c) (hole τ i) y = 0 :=
      by_contra (fun ne ↦ no (trim_reach c (fun _ ↦ rfl) (reach_hole τ i) ne))
    simp [B,expose,z]
  have eq : (plain f τ - B).col y = (plain f τ).col y := by ext; simp [zero]
  exact out (eq ▸ col_mem (plain f τ - B) y)

omit [Fintype V] [Fintype I] in
private theorem lost_of {U K : Type} [Fintype U] [Field K] [Algebra ℂ K]
    {P Q : Matrix U (State V) K} {Z : Matrix U U K} {x : State V} {a b : K} {c : U → K}
    (rep : Representation P Q Z x a b c) (d : Derivation ℂ K K) (W : Submodule K (U → K))
    (z : space (Z.map d) ≤ W) (px : (P.map d).col x ∈ W)
    (pm : (P.map d).col (mate x) ∈ W) (qx : (Q.map d).col x ∈ W)
    (h : Independent (space Z ⊔ W) (P.col x) (P.col (mate x))) : d b = 0 := by
  apply (h (d a) (d b) _).2
  have hit : (Q.map d).col x - (a • (P.map d).col x + b • (P.map d).col (mate x)) -
      Z.map d *ᵥ c ∈ W := W.sub_mem (W.sub_mem qx
        (W.add_mem (W.smul_mem _ px) (W.smul_mem _ pm))) (z ⟨c,rfl⟩)
  have eq : d a • P.col x + d b • P.col (mate x) =
      - (Z *ᵥ (d ∘ c)) + ((Q.map d).col x -
      (a • (P.map d).col x + b • (P.map d).col (mate x)) - Z.map d *ᵥ c) := by
    rw [rep.derive d]; abel
  rw [eq]
  exact Submodule.add_mem_sup ((space Z).neg_mem (show _ ∈ space Z from ⟨_,rfl⟩)) hit

theorem lostColumns :
    ∀ {V I G : Type} [Fintype V] [Fintype I] [AddCommGroup G] {w : ℕ}
      (f : I → Dart V) (γ : I → G) (τ : Terminals V w) (j : AddChar G ℂ)
      (s : Fn V I) (d : Var V I) (X Y : Finset V),
      Isolated f (univ.image τ) X Y → Varies f Y d → d s = 0 →
      ∃ W : Submodule (Fn V I) (Port w → Fn V I), finrank (Fn V I) W ≤ 20*X.card ∧
        ∀ x a b c, Representation (plain f τ) (colored f γ τ j s) (defect f γ τ j s) x a b c →
        d b ≠ 0 → ¬ Independent (space (defect f γ τ j s) ⊔ W)
          ((plain f τ).col x) ((plain f τ).col (mate x)) := by
  intro V I G _ _ _ w f γ τ j s d X Y cut varies ds
  let P := plain f τ
  let Q := colored f γ τ j s
  let Z := defect f γ τ j s
  obtain ⟨F,fs,reached⟩ := accessible (f := f) (τ := τ) (X := X)
  obtain ⟨A,asize,p⟩ := approx cut varies (show d 1 = 0 by simp) (fun _ ↦ 1) (fun _ ↦ rfl)
  obtain ⟨B,bsize,q⟩ := approx cut varies ds (twist γ j) (baseline γ j)
  let W := F ⊔ (A ⊔ B)
  have left : A ≤ W := le_sup_left.trans le_sup_right
  have right : B ≤ W := le_sup_right.trans le_sup_right
  have z : space (Z.map d) ≤ W := by
    apply space_le
    intro i
    have eq : (Z.map d).col i =
        s • (P.map d).col (hole τ i) - scale s i.1 • (Q.map d).col (hole τ i) := by
      ext k
      have e : twist γ (V := V) (1 : AddChar G ℂ) = fun _ ↦ 1 := by ext; simp [twist]
      simp [Z,defect,P,plain,Q,colored,expose,residual_apply,response,inv,e,Derivation.leibniz,
        ds,scale_fixed ds,show ∀ b, scale (1:Fn V I) b = 1 by simp [scale]]
    rw [eq]
    exact W.sub_mem (W.smul_mem _ (left (p _ (reach_hole τ i))))
      (W.smul_mem _ (right (q _ (reach_hole τ i))))
  refine ⟨W,?_,?_⟩
  · exact (dim_sum _ _).trans ((Nat.add_le_add fs ((dim_sum _ _).trans
      (Nat.add_le_add asize bsize))).trans (by omega))
  intro x a b c rep live free
  have le : F ≤ space Z ⊔ W := le_sup_left.trans le_sup_right
  have u := reached x (mt (@le _) free.left)
  have v := reached (mate x) (mt (@le _) free.swap.left)
  exact live (lost_of rep d W z (left (p x v)) (left (p _ (by rw [mate_twice]; exact u)))
    (right (q x v)) free)

end GroupOptimization.DeltaModularIP.Shared.Flow.Equality

end

/-! # Infinitesimal rescaling at vertices -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Equality

open Matrix Finset GainGraphs
open scoped Classical

variable {V I K U : Type} [Field K] (f : I → Dart V)

theorem signs (R : Finset V) (good : ¬Negative f R) :
    ∃ σ : State V → K, (∀ x, σ x ≠ 0) ∧ (∀ x, σ (mate x) = -σ x) ∧
      ∀ i, (f i).tail.1 ∈ R → (f i).head.1 ∈ R → σ (f i).tail = σ (f i).head := by
  obtain ⟨A,_,coh,cover,closed⟩ := Gain.balancedSheets (lift (Set.range f)) (both R)
    (both_stable f R) good
  have flip (x : State V) (m : x.1 ∈ R) : mate x ∈ A ↔ x ∉ A :=
    ⟨fun b a ↦ coh.1 x a (mate_distinct x) b,fun no ↦
      (cover _ (in_both.mpr m)).resolve_left no⟩
  let σ : State V → K := fun x ↦
    if (if x.1 ∈ R then x ∈ A else x.2 = true) then 1 else -1
  refine ⟨σ,fun x ↦ by unfold σ; split_ifs <;> simp,?_,?_⟩
  · intro x
    by_cases m : x.1 ∈ R
    · have t : (mate x).1 ∈ R := m
      by_cases a : x ∈ A <;> simp [σ,m,t,flip x m,a]
    obtain ⟨v,b⟩ := x
    cases b <;> simp [σ,mate] at m ⊢ <;> simp [m]
  intro i a b
  have e : (lift (Set.range f)).adj (f i).tail (f i).head :=
    lift_edge ⟨i,Or.inl ⟨rfl,rfl⟩⟩
  have eq : (f i).tail ∈ A ↔ (f i).head ∈ A :=
    ⟨fun m ↦ closed _ m _ (in_both.mpr b) e,
      fun m ↦ closed _ m _ (in_both.mpr a) ((lift _).symm e)⟩
  simp [σ,a,b,eq]

variable [Fintype I] [Fintype V] (δ : I ⊕ V → Var V I) (σ : State V → Fn V I)

def gauge : Var V I :=
  ∑ e, ((σ (leftEnd f e) + σ (rightEnd f e)) * variableAt e) • δ e

theorem gauge_apply (x : Fn V I) :
    gauge f δ σ x =
      ∑ e, ((σ (leftEnd f e) + σ (rightEnd f e)) * variableAt e) * δ e x := by
  simp [gauge]

theorem gauge_matrix (basis : Basis δ) (c : I ⊕ V → ℂ) :
    (generic f c).map (gauge f δ σ) =
      diagonal σ * generic f c + generic f c * diagonal σ := by
  rw [derive_generic]
  have hit (i) : gauge f δ σ (variableAt i) =
      (σ (leftEnd f i) + σ (rightEnd f i)) * variableAt i := by
    rw [gauge_apply,sum_eq_single i]
    · simp [basis i]
    · intro e _ ne; simp [basis e,ne]
    simp
  rw [generic_eq,adjacency,adjacency,Finset.mul_sum,Finset.sum_mul,← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [hit]
  ext x y
  simp only [Matrix.add_apply,diagonal_mul,mul_diagonal,alt,of_apply,map_mul]
  unfold variableAt fieldConst
  by_cases a : leftEnd f i = x ∧ rightEnd f i = y
  · obtain ⟨rfl,rfl⟩ := a
    split_ifs <;> ring
  by_cases b : leftEnd f i = y ∧ rightEnd f i = x
  · obtain ⟨rfl,rfl⟩ := b
    split_ifs <;> ring
  simp [a,b]

theorem gauge_inv (basis : Basis δ) (c : I ⊕ V → ℂ) (base : ∀ v, c (.inr v) = 1)
    (x y : State V) : gauge f δ σ (inv f c x y) = -(σ x + σ y) * inv f c x y := by
  let A := generic f c
  have unit := generic_unit f c base
  have e : A⁻¹.map (gauge f δ σ) = -(A⁻¹ * diagonal σ + diagonal σ * A⁻¹) := by
    rw [derive_inv _ A unit,gauge_matrix _ _ _ basis,Matrix.mul_add,Matrix.add_mul,
      ← Matrix.mul_assoc A⁻¹ A,A.nonsing_inv_mul unit,Matrix.one_mul,
      Matrix.mul_assoc A⁻¹ _ A⁻¹,Matrix.mul_assoc,A.mul_nonsing_inv unit,Matrix.mul_one]
  have eq := congrArg (fun M ↦ M x y) e
  simp [A,inv] at eq ⊢
  rw [eq]
  ring

end GroupOptimization.DeltaModularIP.Shared.Flow.Equality

end

/-! # Independence modulo two nested subspaces -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Equality

open Matrix Finset Module
open scoped Classical

variable {V U K : Type} [Field K] {W Q : Submodule K (U → K)}
  {P : Matrix U (State V) K} {A B : Finset (State V)} {x : State V}

@[simp] theorem hull_empty (W : Submodule K (U → K)) (P : Matrix U (State V) K) :
    hull W P ∅ = W := by simp [hull]

theorem hull_insert (W : Submodule K (U → K)) (P : Matrix U (State V) K)
    (A : Finset (State V)) (x : State V) :
    hull W P (insert x A) = hull W P A ⊔ plane K (P.col x) (P.col (mate x)) := by
  rw [hull,hull,plane,sup_assoc,← Submodule.span_union]
  congr 2
  ext p
  simp only [Set.mem_ofPred_eq,Set.mem_union,mem_insert,Set.mem_insert_iff,Set.mem_singleton_iff]
  constructor
  · rintro ⟨y,rfl|hy,h⟩
    · exact Or.inr h
    exact Or.inl ⟨y,hy,h⟩
  rintro (⟨y,hy,h⟩|h)
  · exact ⟨y,Or.inr hy,h⟩
  exact ⟨x,Or.inl rfl,h⟩

theorem hull_mono (W : Submodule K (U → K)) (P : Matrix U (State V) K)
    (h : B ⊆ A) : hull W P B ≤ hull W P A :=
  by
    unfold hull
    refine sup_le_sup le_rfl (Submodule.span_mono ?_)
    rintro _ ⟨y,m,eq⟩
    exact ⟨y,h m,eq⟩

theorem Joint.mono (h : Joint W P A) (sub : B ⊆ A) : Joint W P B :=
  fun _ s _ m ↦ h _ (s.trans sub) _ (sub m)

theorem Joint.extend (h : Joint W P A)
    (new : Independent (hull W P A) (P.col x) (P.col (mate x))) : Joint W P (insert x A) := by
  intro B sub y m out
  by_cases hx : x ∈ B
  · have rest : B.erase x ⊆ A := fun z hz ↦
      (mem_insert.mp (sub (mem_erase.mp hz).2)).resolve_left (mem_erase.mp hz).1
    have inside : y ∈ A := (mem_insert.mp m).resolve_left (fun eq ↦ out (eq ▸ hx))
    have s : insert y (B.erase x) ⊆ A := insert_subset inside rest
    have ok := new.mono (hull_mono W P s)
    rw [hull_insert] at ok
    rw [← insert_erase hx,hull_insert]
    exact (h _ rest y inside (fun m ↦ out (mem_erase.mp m).2)).extend ok
  have rest : B ⊆ A := fun z hz ↦
    (mem_insert.mp (sub hz)).resolve_left (fun eq ↦ hx (eq ▸ hz))
  rcases mem_insert.mp m with rfl|mem
  · exact new.mono (hull_mono W P rest)
  exact h B rest y mem out

variable [Fintype U]

theorem Joint.dim (h : Joint W P A) :
    finrank K (hull W P A) = finrank K W + 2*A.card := by
  induction A using Finset.induction_on with
  | empty => rw [hull_empty]; simp
  | @insert x A fresh ih =>
    have inside : A ⊆ insert x A := subset_insert ..
    have ok := h _ inside x (mem_insert_self ..) fresh
    rw [hull_insert,ok.dim,ih (h.mono inside),card_insert_of_notMem fresh]
    omega

theorem Joint.loss (h : Joint W P A) (Q : Submodule K (U → K))
    (bad : ∀ x ∈ A, ¬Independent (W ⊔ Q) (P.col x) (P.col (mate x))) :
    A.card ≤ finrank K Q := by
  have spread : finrank K (hull (W ⊔ Q) P A) ≤
      finrank K W + finrank K Q + A.card := by
    clear h
    induction A using Finset.induction_on with
    | empty => rw [hull_empty]; simpa using dim_sum W Q
    | @insert x A fresh ih =>
      let R := hull (W ⊔ Q) P A
      have lim := ih (fun _ m ↦ bad _ (mem_insert_of_mem m))
      have dep : ¬ Independent R (P.col x) (P.col (mate x)) := fun a ↦
        bad x (mem_insert_self ..) (a.mono le_sup_left)
      obtain ⟨T,le,left,right,u,eq⟩ := dependent dep
      rw [hull_insert,card_insert_of_notMem fresh,← add_assoc]
      have more : R ⊔ plane K (P.col x) (P.col (mate x)) ≤ T := sup_le le (plane_le left right)
      refine (Submodule.finrank_mono more).trans ?_
      rw [eq]
      exact (dim_sum _ _).trans (Nat.add_le_add lim (finrank_span_singleton_le u))
  have le : hull W P A ≤ hull (W ⊔ Q) P A := sup_le_sup le_sup_left le_rfl
  have bound := (Submodule.finrank_mono le).trans spread
  rw [h.dim] at bound
  omega

end GroupOptimization.DeltaModularIP.Shared.Flow.Equality

end

/-! # The support of a nonzero off-diagonal coefficient has a negative walk -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Equality

open Matrix Finset
open scoped Classical

variable {V U K : Type} [Fintype U] [Field K] [Algebra ℂ K]

private theorem gauge_obstruction {P Q : Matrix U (State V) K} {Z : Matrix U U K}
    {x : State V} {a b : K} {c : U → K}
    (h : Representation P Q Z x a b c) (d : Derivation ℂ K K) (kill : d b = 0)
    (σ : State V → K) (ρ : U → K) (flip : σ (mate x) = -σ x)
    (dp : ∀ i y, d (P i y) = -(ρ i + σ y) * P i y)
    (dq : ∀ i y, d (Q i y) = -(ρ i + σ y) * Q i y)
    (dz : ∀ i j, d (Z i j) = -(ρ i + ρ j) * Z i j) :
    2 * σ x * b = 0 := by
  let v : U → K := fun i ↦ ρ i * c i - σ x * c i - d (c i)
  have zv (i) : (Z *ᵥ v) i = -((Z.map d *ᵥ c) i) -
      (ρ i + σ x) * (Z *ᵥ c) i - (Z *ᵥ (d ∘ c)) i := by
    simp only [v,mulVec,dotProduct,← sum_neg_distrib,Finset.mul_sum,← sum_sub_distrib,
      Matrix.map_apply,dz,Function.comp_apply]
    refine sum_congr rfl fun j _ ↦ ?_
    ring
  apply (h.free (d a) (2 * σ x * b) _).2
  refine ⟨v,?_⟩
  ext i
  have m := congrFun (h.derive d) i
  have e := congrFun h.eqn i
  rw [mulVecLin_apply,zv]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Matrix.col_apply,
    Matrix.map_apply,kill,dp,dq,flip] at m e ⊢
  rw [e] at m
  linear_combination m

theorem activeNegative :
    open Module in
    ∀ {V I G : Type} [Fintype V] [Fintype I] [AddCommGroup G] {w : ℕ}
      (f : I → Dart V) (γ : I → G) (τ : Terminals V w) (j : AddChar G ℂ)
      (s : Fn V I) (δ : I ⊕ V → Var V I),
      Basis δ → (∀ e, δ e s = 0) →
      ∀ x a b c, Representation (plain f τ) (colored f γ τ j s) (defect f γ τ j s) x a b c →
        b ≠ 0 → Negative f (active f δ b) := by
  intro V I G _ _ _ w f γ τ j s δ basis fixed x a b c rep nz
  by_contra good
  obtain ⟨σ,live,flip,equal⟩ := signs (K := Fn V I) f _ good
  let d := gauge f δ σ
  have kill : d b = 0 := by
    unfold d
    rw [gauge_apply]
    apply sum_eq_zero
    intro e _
    cases e with
    | inr v =>
      have eq : σ (v,false) = -σ (v,true) := flip (v,true)
      simp [leftEnd,rightEnd,eq]
    | inl i =>
      by_cases z : δ (.inl i) b = 0
      · rw [z,mul_zero]
      have eq := equal i (active_mem.mpr ⟨i,Or.inl rfl,z⟩)
        (active_mem.mpr ⟨i,Or.inr rfl,z⟩)
      simp [leftEnd,rightEnd,flip,eq]
  have ds : d s = 0 := by simp [d,gauge_apply,fixed]
  let ρ := σ ∘ hole τ
  have deriv (c : I ⊕ V → ℂ) (base : ∀ v, c (.inr v) = 1) (u : Fn V I)
      (du : d u = 0) (i y) :
      d (expose τ (inv f c) u i y) = -(ρ i + σ y) * expose τ (inv f c) u i y := by
    simp only [expose,of_apply,Derivation.leibniz,scale_fixed du,smul_eq_mul,
      show d (inv f c (hole τ i) y) = _ from gauge_inv f δ σ basis c base _ _,ρ,Function.comp_apply]
    ring
  have z (i k) : d (defect f γ τ j s i k) =
      -(ρ i + ρ k) * defect f γ τ j s i k := by
    have r (t : AddChar G ℂ) :
        d (response f γ τ t i k) = -(ρ i + ρ k) * response f γ τ t i k :=
      gauge_inv f δ σ basis _ (baseline γ t) _ _
    simp only [defect,residual_apply,map_sub,Derivation.leibniz,ds,r,scale_fixed ds,smul_eq_mul]
    ring
  have no := gauge_obstruction rep d kill σ ρ (flip x)
    (deriv _ (fun _ ↦ rfl) 1 (by simp)) (deriv _ (baseline γ j) s ds) z
  exact (mul_ne_zero (mul_ne_zero two_ne_zero (live x)) nz) no

end GroupOptimization.DeltaModularIP.Shared.Flow.Equality

end

/-! # Thin signed flows use fewer simple lifted cycles than group elements -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Trail

open Finset Matrix
open scoped Classical

open GainGraphs

variable {V I G : Type}

def Thin [AddCommGroup G] (D : I → V → ℤ) (γ : I → G) (S : Finset I) :=
  ∀ T ⊆ S, (∑ i ∈ T, D i) = 0 → (∑ i ∈ T, γ i) = 0 → T = ∅

end GroupOptimization.DeltaModularIP.Shared.Flow.Trail

end
