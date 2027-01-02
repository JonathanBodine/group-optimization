import Challenges.DeltaModularIP.Shared.Disks
import GroupOptimization.DeltaModularIP.Shared.LocalPrograms
import GroupOptimization.DeltaModularIP.Shared.Torso.Chosen
import Mathlib.Geometry.Euclidean.Inversion.Basic
import Mathlib.Order.Ideal
import Mathlib.Topology.Compactness.Lindelof

/-!
# Plane topology and a flat wall with an apex (Appendix D.6–D.7)

The plane is ℂ with its Euclidean metric. Wall coordinates use the maximum
norm. Edge labels are distinct even for parallel edges. Subgraphs keep their original labels.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Module
open scoped Classical

namespace Disk

open Function (Bijective Injective Involutive Surjective comp_apply)
open GroupSFM.Machine hiding Small
open PlaneWall (Sphere)

/-- Theorems 8.9–8.10. An endpoint array with the vertex count. -/
def graphCode {u m : ℕ} (G : Graph (Fin u) (Fin m)) : Value :=
  .pair (.idx u) (.vec m fun e ↦ .pair (.idx (G.tail e).val) (.idx (G.head e).val))

/-- Theorems 8.9–8.10. Encode a subset by its increasing list of indices. -/
def setCode {u : ℕ} (S : Set (Fin u)) : Value :=
  let l := S.toFinset.sort (· ≤ ·)
  .vec l.length fun i ↦ .idx (l.get i).val

/-- Theorem 8.10. List the vertices and edges of each flap. -/
def flapCode {u m : ℕ} (D : Flaps (Fin u) (Fin m)) : Value :=
  .vec D.count fun i ↦ .pair (setCode (D.verts i)) (setCode (D.edges i))

open Interface (Operations)

namespace GraphRAM

open Function (update)

/-- Theorems 8.9–8.10. A flat array of indices encodes the same input or output as the
Appendix A program. Tags 0 and 1 encode bits, 2 an index, 3 a pair and 4 a vector.
The vector length precedes its entries. There is no encoding for a rational register. -/
inductive Layout : Value → List ℕ → Prop
  | bit (b : Bool) : Layout (.bit b) [b.toNat]
  | idx (i : ℕ) : Layout (.idx i) [2, i]
  | pair {x y a b} (hx : Layout x a) (hy : Layout y b) : Layout (.pair x y) (3 :: (a ++ b))
  | vec {n : ℕ} {f : Fin n → Value} {a : Fin n → List ℕ} (h : ∀ i, Layout (f i) (a i)) :
      Layout (.vec n f) (4 :: n :: (List.ofFn a).flatten)

/-- Theorems 8.9–8.10. A finite program of index instructions. Load and store use the
address held in a cell. A branch jumps to a fixed instruction if the comparison succeeds. -/
inductive Instruction where
  | one (dst : ℕ)
  | load (dst addr : ℕ)
  | store (addr src : ℕ)
  | add (dst x y : ℕ)
  | sub (dst x y : ℕ)
  | mul (dst x y : ℕ)
  | branchLT (x y target : ℕ)

/-- Each instruction costs one step. In particular, a store overwrites just one cell. -/
def step (pc : ℕ) (mem : ℕ → ℕ) : Instruction → ℕ × (ℕ → ℕ)
  | .one dst => (pc+1, update mem dst 1)
  | .load dst addr => (pc+1, update mem dst (mem (mem addr)))
  | .store addr src => (pc+1, update mem (mem addr) (mem src))
  | .add dst x y => (pc+1, update mem dst (mem x + mem y))
  | .sub dst x y => (pc+1, update mem dst (mem x - mem y))
  | .mul dst x y => (pc+1, update mem dst (mem x * mem y))
  | .branchLT x y target => (if mem x < mem y then target else pc+1, mem)

/-- The code starts at position zero and halts just past its last instruction. Cell zero
holds the input length initially and the output length at termination. The other cells start
with the input followed by zeros. All cells, including indirect addresses, stay bounded. -/
def Exec (code : List Instruction) (time bound : ℕ) (input out : Value) : Prop :=
  ∃ (src dst : List ℕ) (t : ℕ) (pc : ℕ → ℕ) (mem : ℕ → ℕ → ℕ),
    Layout input src ∧ Layout out dst ∧ t ≤ time ∧ pc 0 = 0 ∧
    (∀ j, mem 0 j = ((src.length :: src)[j]?).getD 0) ∧
    (∀ i < t, ∃ op, code[pc i]? = some op ∧ step (pc i) (mem i) op = (pc (i+1), mem (i+1))) ∧
    pc t = code.length ∧ (∀ i ≤ t, ∀ j, mem i j ≤ bound) ∧
    mem t 0 = dst.length ∧ ∀ j : Fin dst.length, mem t (j.val+1) = dst.get j

end GraphRAM

/-- Theorems 8.9–8.10. From `start input` pass just the index 1 and the graph data to q.
These inputs contain no registers. No instruction creates a register from bits or indices,
and the word charge bounds each index by value. The projections and pairing are charged. -/
def graphProgram (q : Program) : Program :=
  let left : Program := .code (.rational (.prim .fst))
  let right : Program := .code (.rational (.prim .snd))
  .comp (.pair (.comp left left) right) q

/-- Theorems 8.9–8.10. The same answer is obtained in polynomially many Appendix A
operations and in O(n_V n_E) random-access steps. Copying a vector to change one entry
can take many Appendix A operations. One degree d suffices for the polynomial bounds on
operations, word charge and RAM indices. The register-width exponent is e. -/
def graphRun (q : Program) (code : List GraphRAM.Instruction) (c d e u m : ℕ)
    (input : Value) (accept : Value → Prop) : Prop :=
  StrongRun (graphProgram q) d e (u + m) input fun out ↦
    (∃ t, Interface.Operations (graphProgram q) (start input) t out ∧ t ≤ (u+m+2)^d) ∧
    GraphRAM.Exec code (c * (u+1) * (m+u+1)) ((u+m+2)^d) input out ∧ accept out

/-- Encode a path by its vertex and edge lists in traversal order. -/
def ruralDivisions_aux_pathCode {u m : ℕ} {Γ : Graph (Fin u) (Fin m)}
    (P : Path Γ) : Value :=
  .pair (.vec (P.len+1) fun i ↦ .idx (P.v i).val) (.vec P.len fun i ↦ .idx (P.e i).val)

section

open Shared Shared.WallGraph Shared.Torso

section

variable {E V : Type} {a b : E → V} {H : Set E} {A Z T S K : Set V}
    {t : E → Set V} {x y : V} {e : E}

def ruralDivisions_aux_meets (a b : E → V) (e : E) (x : V) := a e = x ∨ b e = x

structure ruralDivisions_aux_Coloring (a b : E → V) (H : Set E) (A Z : Set V) (t : E → Set V) : Prop where
  ends : vertices a b H ⊆ A
  direct : ∀ e ∈ H, a e ∈ Z → b e ∈ Z → t e = {a e,b e}
  off : ∀ e ∈ H, ∀ T, Region a b H A Z T → (a e ∈ T ∨ b e ∈ T) → t e = fringe a b H Z T

theorem ruralDivisions_aux_regionAt (h : x ∈ A \ Z) (a b : E → V) (H : Set E) :
    ∃ T, Region a b H A Z T ∧ x ∈ T := by
  obtain ⟨T,r,sub⟩ := (Torso.maximal a b H A Z).1 {x}
    (Set.singleton_subset_iff.mpr h) (Set.singleton_nonempty _)
    (by rintro _ _ _ rfl _ rfl; rfl)
  exact ⟨T,r,sub rfl⟩

theorem ruralDivisions_aux_inRegion (R : Region a b H A Z T) (he : e ∈ H) (side : a e ∈ T ∨ b e ∈ T)
    (h : x ∈ A \ Z) (inc : ruralDivisions_aux_meets a b e x) : x ∈ T := by
  rcases inc with rfl|rfl <;> rcases side with ha|hb
  · exact ha
  · exact R.full _ hb _ h ⟨e,he,.inr ⟨rfl,rfl⟩⟩
  · exact R.full _ ha _ h ⟨e,he,.inl ⟨rfl,rfl⟩⟩
  exact hb

theorem ruralDivisions_aux_Coloring.ofOutside (h : ruralDivisions_aux_Coloring a b H A Z t) (he : e ∈ H)
    (inc : ruralDivisions_aux_meets a b e x) (R : Region a b H A Z T) (hx : x ∈ T) :
    t e = fringe a b H Z T :=
  h.off _ he _ R (by rcases inc with rfl|rfl; exact .inl hx; exact .inr hx)

theorem ruralDivisions_aux_Coloring.side (h : ruralDivisions_aux_Coloring a b H A Z t) (he : e ∈ H) :
    (a e ∈ Z ∧ b e ∈ Z ∧ t e = {a e,b e}) ∨
    ∃ T, Region a b H A Z T ∧ (a e ∈ T ∨ b e ∈ T) ∧ t e = fringe a b H Z T := by
  by_cases l : a e ∈ Z
  · by_cases r : b e ∈ Z
    · exact .inl ⟨l,r,h.direct _ he l r⟩
    obtain ⟨T,R,hx⟩ := ruralDivisions_aux_regionAt (show b e ∈ A \ Z from ⟨h.ends (.inr ⟨e,he,rfl⟩),r⟩) a b H
    exact .inr ⟨T,R,.inr hx,h.off _ he _ R (.inr hx)⟩
  obtain ⟨T,R,hx⟩ := ruralDivisions_aux_regionAt (show a e ∈ A \ Z from ⟨h.ends (.inl ⟨e,he,rfl⟩),l⟩) a b H
  exact .inr ⟨T,R,.inl hx,h.off _ he _ R (.inl hx)⟩

theorem ruralDivisions_aux_Coloring.retained (h : ruralDivisions_aux_Coloring a b H A Z t) (he : e ∈ H) (hx : x ∈ Z)
    (inc : ruralDivisions_aux_meets a b e x) : x ∈ t e := by
  rcases h.side he with ⟨_,_,eq⟩|⟨T,R,side,eq⟩
  · rw [eq]; rcases inc with rfl|rfl; exact .inl rfl; exact .inr rfl
  rw [eq]
  refine ⟨hx,?_⟩
  rcases inc with rfl|rfl <;> rcases side with l|r
  · exact ((R.inside l).2 hx).elim
  · exact ⟨_,r,e,he,.inr ⟨rfl,rfl⟩⟩
  · exact ⟨_,l,e,he,.inl ⟨rfl,rfl⟩⟩
  exact ((R.inside r).2 hx).elim

theorem ruralDivisions_aux_Coloring.internalEdge (h : ruralDivisions_aux_Coloring a b H A Z t) (R : Region a b H A Z T)
    (hx : x ∈ T) (edge : Adj a b H x y) :
    Adj a b (H ∩ t ⁻¹' {fringe a b H Z T}) x y := by
  obtain ⟨e,he,ends⟩ := edge
  exact ⟨e,⟨he,h.ofOutside he (ends.imp And.left And.right) R hx⟩,ends⟩

theorem ruralDivisions_aux_Coloring.data (h : ruralDivisions_aux_Coloring a b H A Z t) (small : Small a b H A Z)
    (hs : S ∈ t '' H) :
    S ⊆ Z ∧ S.ncard ≤ 3 ∧ S ⊆ vertices a b (H ∩ t ⁻¹' {S}) ∧
    ∀ x ∈ S, ∀ y ∈ S, x ≠ y → (x,y) ∈ roads a b H A Z := by
  obtain ⟨e,he,rfl⟩ := hs
  rcases h.side he with ⟨l,r,eq⟩|⟨T,R,_,eq⟩
  · rw [eq]
    refine ⟨Set.insert_subset l (Set.singleton_subset_iff.mpr r),?_,?_,?_⟩
    · exact (Set.ncard_insert_le _ _).trans (by simp)
    · exact Set.insert_subset (.inl ⟨e,⟨he,eq⟩,rfl⟩)
        (Set.singleton_subset_iff.mpr (.inr ⟨e,⟨he,eq⟩,rfl⟩))
    rintro x (rfl|rfl) y (rfl|rfl) ne
    · exact (ne rfl).elim
    · exact ⟨l,r,ne,.inl ⟨e,he,.inl ⟨rfl,rfl⟩⟩⟩
    · exact ⟨r,l,ne,.inl ⟨e,he,.inr ⟨rfl,rfl⟩⟩⟩
    exact (ne rfl).elim
  rw [eq]
  refine ⟨fun _ h ↦ h.1,small T R.inside R.tied,?_,
    fun x hx y hy ne ↦ ⟨hx.1,hy.1,ne,.inr ⟨T,R,hx,hy⟩⟩⟩
  rintro x ⟨_,u,hu,ex⟩
  obtain ⟨i,hi,l|r⟩ := h.internalEdge R hu ex
  · exact .inr ⟨i,hi,l.2⟩
  exact .inl ⟨i,hi,r.1⟩

end

variable {V E : Type} {G : Graph V E} {Z X Y : Set V} {F : Set E}

theorem ruralDivisions_aux_path (conn : Tied G.tail G.head F X)
    {x y : V} (hx : x ∈ X) (hy : y ∈ X) :
    ∃ P : Path G, P.between x y ∧ Set.range P.v ⊆ X ∧ Set.range P.e ⊆ F := by
  obtain ⟨n,p,⟨inj,steps⟩,first,last,inside⟩ := travel _ _ _ _ conn _ hx _ hy
  choose e sub joins using steps
  have distinct : Injective e := by
    intro i j eq
    have h := joins j
    rw [← eq] at h
    rcases joins i with ⟨a,b⟩|⟨a,b⟩ <;> rcases h with ⟨c,d⟩|⟨c,d⟩
    · exact Fin.castSucc_injective _ (inj (a.symm.trans c))
    · have l := inj (a.symm.trans c)
      have r := inj (b.symm.trans d)
      have := congrArg Fin.val l
      have hr := congrArg Fin.val r
      simp only [Fin.val_succ,Fin.val_castSucc] at this hr
      omega
    · have l := inj (a.symm.trans c)
      have r := inj (b.symm.trans d)
      have := congrArg Fin.val l
      have hr := congrArg Fin.val r
      simp only [Fin.val_succ,Fin.val_castSucc] at this hr
      omega
    exact Fin.succ_injective _ (inj (a.symm.trans c))
  refine ⟨⟨n,⟨p,inj⟩,⟨e,distinct⟩,joins⟩,⟨first,last⟩,inside,?_⟩
  rintro _ ⟨i,rfl⟩
  exact sub i

theorem ruralDivisions_aux_tied (P : Path G) :
    Tied G.tail G.head Set.univ (Set.range P.v) := by
  have walk : Walk G.tail G.head Set.univ P.v :=
    ⟨P.v.injective,fun i ↦ ⟨P.e i,trivial,P.step i⟩⟩
  have h := traceWalk _ _ _ _ _ walk 0 (Fin.last _) (Fin.zero_le _)
  rwa [show Set.Icc (0 : Fin (P.len+1)) (Fin.last P.len) = Set.univ from
    Set.eq_univ_of_forall fun i ↦ ⟨Fin.zero_le i,Fin.le_last i⟩,Set.image_univ] at h

/-- A cross joins the two pairs of opposite terminals by vertex-disjoint paths. -/
def ruralDivisions_aux_cross (G : Graph V E) (c : Fin 4 → V) :=
  ∃ P Q : Path G, P.between (c 0) (c 2) ∧ Q.between (c 1) (c 3) ∧
    Disjoint (Set.range P.v) (Set.range Q.v)

variable {t : E → Set V} {c : Fin 4 → V} {n : ℕ} {s : Fin n → Set V}

section

/-- Trace a connected vertex set of a core to a smaller core by expanding
in the original graph and restricting again. -/
private theorem ruralDivisions_aux_traceCore (sub : X ⊆ Z) (sy : Y ⊆ Z)
    (con : Tied Prod.fst Prod.snd (roads G.tail G.head Set.univ Set.univ Z) Y) :
    Tied Prod.fst Prod.snd (roads G.tail G.head Set.univ Set.univ X) (Y ∩ X) := by
  obtain ⟨a,b,d⟩ := Torso.lift _ _ _ _ Z Y (Set.subset_univ _) sy con
  have tr := Torso.trace _ _ _ _ X _ a d
  rwa [← b,Set.inter_assoc,Set.inter_eq_self_of_subset_right sub]

private def ruralDivisions_aux_fourAt (G : Graph V E) (Z K : Set V) (v : V) :=
  ∀ U ⊆ Z \ K, v ∈ U →
    4 ≤ (fringe Prod.fst Prod.snd (roads G.tail G.head Set.univ Set.univ Z) (Z \ U) U).ncard

/-- Graph Minors XIII, (8.2)(4). A small separator in the smaller core
also separates in the preceding core. Take the old component of the vertex
after removing the separator and trace it back down. -/
private theorem ruralDivisions_aux_preserve [Fintype V] {K : Set V} {v : V}
    (old : ruralDivisions_aux_fourAt G Z K v) (sub : X ⊆ Z) (keep : K ⊆ X) :
    ruralDivisions_aux_fourAt G X K v := by
  intro U hu hv
  let B := (fringe Prod.fst Prod.snd (roads G.tail G.head Set.univ Set.univ X) (X \ U) U)
  have off (x) (hx : x ∈ U) : x ∉ B := fun h ↦ h.1.2 hx
  obtain ⟨T,comp,vt⟩ := ruralDivisions_aux_regionAt (show v ∈ Z \ B from
    ⟨sub (hu hv).1,off _ hv⟩) Prod.fst Prod.snd (roads G.tail G.head Set.univ Set.univ Z)
  have tz : T ⊆ Z := fun _ h ↦ (comp.inside h).1
  have tr := ruralDivisions_aux_traceCore (G := G) sub tz comp.tied
  have stay : T ∩ X ⊆ U := by
    refine tr.closed U ⟨vt,(hu hv).1⟩ hv ?_
    intro i _ iu j hj edge
    by_contra out
    exact (comp.inside hj.1).2 ⟨⟨hj.2,out⟩,i,iu,edge⟩
  have cut : T ⊆ Z \ K :=
    fun x hx ↦ ⟨tz hx,fun hk ↦ (hu (stay ⟨hx,keep hk⟩)).2 hk⟩
  refine (old T cut vt).trans (Set.ncard_le_ncard ?_)
  rintro z ⟨⟨hz,notin⟩,w,hw,edge⟩
  by_contra h
  exact notin (comp.full _ hw z ⟨hz,h⟩ edge)

private def ruralDivisions_aux_order (G : Graph V E) (Z U : Set V) :=
  (fringe Prod.fst Prod.snd (roads G.tail G.head Set.univ Set.univ Z) (Z \ U) U).ncard

/-- Graph Minors XIII, (8.2)–(8.3). A successful test keeps the core.
Otherwise a minimum-order separation deletes its side away from the rim. -/
def ruralDivisions_aux_step (G : Graph V E) (K : Set V) (v : V) (Z X : Set V) :=
  (ruralDivisions_aux_fourAt G Z K v ∧ X = Z) ∨
    ∃ U ⊆ Z \ K, v ∈ U ∧ ruralDivisions_aux_order G Z U ≤ 3 ∧
      (∀ T ⊆ Z \ K, v ∈ T → ruralDivisions_aux_order G Z U ≤ ruralDivisions_aux_order G Z T) ∧
      X = Z \ U

theorem ruralDivisions_aux_next [Fintype V] (G : Graph V E) (K : Set V)
    (v : V) (Z : Set V) : ∃ X, ruralDivisions_aux_step G K v Z X := by
  by_cases ok : ruralDivisions_aux_fourAt G Z K v
  · exact ⟨Z,.inl ⟨ok,rfl⟩⟩
  unfold ruralDivisions_aux_fourAt at ok
  push Not at ok
  obtain ⟨U,hU,hv,small⟩ := ok
  let cuts := {T | T ⊆ Z \ K ∧ v ∈ T}
  obtain ⟨W,⟨hw,vw⟩,least⟩ := Set.exists_min_image cuts
    (fun T ↦ ruralDivisions_aux_order G Z T) cuts.toFinite ⟨U,hU,hv⟩
  have le := least U ⟨hU,hv⟩
  exact ⟨Z \ W,.inr ⟨W,hw,vw,Nat.le_of_lt_succ (le.trans_lt small),
    fun T ht vt ↦ least T ⟨ht,vt⟩,rfl⟩⟩

private def ruralDivisions_aux_inv (G : Graph V E) (K Z L : Set V) :=
  K ⊆ Z ∧ Small G.tail G.head Set.univ Set.univ Z ∧
    ∀ v ∈ L, ruralDivisions_aux_fourAt G Z K v

private theorem ruralDivisions_aux_update [Fintype V] {K L : Set V} {v : V}
    (good : ruralDivisions_aux_inv G K Z L) (step : ruralDivisions_aux_step G K v Z X) :
    ruralDivisions_aux_inv G K X (insert v L) := by
  rcases step with ⟨hv,rfl⟩ | ⟨U,hu,hv,cut,_,rfl⟩
  · exact ⟨good.1,good.2.1,by rintro _ (rfl|h); exact hv; exact good.2.2 _ h⟩
  have keep : K ⊆ Z \ U := fun _ h ↦ ⟨good.1 h,fun m ↦ (hu m).2 h⟩
  refine ⟨keep,Torso.trim _ _ _ _ Z U (Set.subset_univ _) good.2.1 (hu.trans Set.sdiff_subset)
    cut,?_⟩
  rintro w (rfl|h)
  · exact fun _ sub mem ↦ ((sub mem).1.2 hv).elim
  exact ruralDivisions_aux_preserve (good.2.2 _ h) Set.sdiff_subset keep

/-- Correctness of the single pass in Graph Minors XIII, (8.3). -/
theorem ruralDivisions_aux_scan [Fintype V] (G : Graph V E) (K : Set V)
    (step : V → Set V → Set V) (hs : ∀ v Z, ruralDivisions_aux_step G K v Z (step v Z))
    (order : List V) (all : ∀ v, v ∈ order) :
    let Z := order.foldl (fun S v ↦ step v S) Set.univ
    K ⊆ Z ∧ Small G.tail G.head Set.univ Set.univ Z ∧ Four Prod.fst Prod.snd (roads G.tail G.head Set.univ Set.univ Z) Z K := by
  have loop (l : List V) : ruralDivisions_aux_inv G K
      (l.foldl (fun S v ↦ step v S) Set.univ) {v | v ∈ l} := by
    induction l using List.reverseRecOn with
    | nil =>
      refine ⟨Set.subset_univ _,?_,by simp⟩
      intro T sub _
      have eq : T = ∅ := Set.eq_empty_of_forall_notMem fun _ h ↦ (sub h).2 trivial
      simp [eq,fringe]
    | append_singleton l v ih =>
      rw [List.foldl_append,List.foldl_cons,List.foldl_nil,
        show {w | w ∈ l ++ [v]} = insert v {w | w ∈ l} by ext; simp [or_comm]]
      exact ruralDivisions_aux_update ih (hs _ _)
  have good := loop order
  intro Z
  refine ⟨good.1,good.2.1,?_⟩
  rintro T sub ⟨v,hv⟩
  exact good.2.2 v (all v) T sub hv

end

section

variable {K A B : Set V} {v : V} {n : ℕ}

/-- A separation for the scan is tested in the original graph. Only
retained vertices can count towards the order of the separation. -/
private structure ruralDivisions_aux_cut (G : Graph V E) (Z K : Set V) (v : V)
    (A B : Set V) : Prop where
  source : v ∈ A
  far : Disjoint A K
  outer : B ⊆ Z
  separate : Disjoint A B
  stop : ∀ x ∈ A, ∀ y, Adj G.tail G.head Set.univ x y → y ∈ A ∪ B

private theorem ruralDivisions_aux_cutDown [Fintype V]
    (cut : ruralDivisions_aux_cut G Z K v A B) :
    A ∩ Z ⊆ Z \ K ∧ ruralDivisions_aux_order G Z (A ∩ Z) ≤ B.ncard := by
  have stop {x y} (hx : x ∈ A) (out : y ∉ Z) (edge : Adj G.tail G.head Set.univ x y) :
      y ∈ A := (cut.stop _ hx _ edge).resolve_right (fun h ↦ out (cut.outer h))
  have follow {x y} (hx : x ∈ A) (hy : y ∉ A) (edge : (x,y) ∈ roads G.tail G.head
      Set.univ Set.univ Z) : y ∈ B := by
    rcases edge.2.2.2 with h|⟨T,t,⟨_,u,hu,ux⟩,_,w,hw,wy⟩
    · exact (cut.stop _ hx _ h).resolve_left hy
    have ua := stop hx (t.inside hu).2 ux.flip
    have sub : T ⊆ A := t.tied.closed A hu ua
      (fun _ _ h _ hj ij ↦ stop h (t.inside hj).2 ij)
    exact (cut.stop _ (sub hw) _ wy).resolve_left hy
  refine ⟨fun _ h ↦ ⟨h.2,Set.disjoint_left.mp cut.far h.1⟩,Set.ncard_le_ncard ?_⟩
  rintro y ⟨⟨hy,out⟩,x,hx,⟨u,w⟩,h,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
  · exact follow hx.1 (fun m ↦ out ⟨m,hy⟩) h
  have back : (w,u) ∈ roads G.tail G.head Set.univ Set.univ Z := by
    refine ⟨h.2.1,h.1,h.2.2.1.symm,?_⟩
    rcases h.2.2.2 with l|⟨T,t,l,r⟩
    · exact .inl l.flip
    exact .inr ⟨T,t,r,l⟩
  exact follow hx.1 (fun m ↦ out ⟨m,hy⟩) back

/-- Lift the source side of a separation of the torso by adjoining
all discarded components incident with that side. -/
private theorem ruralDivisions_aux_cutUp (keep : K ⊆ Z) (sub : X ⊆ Z \ K) (mem : v ∈ X) :
    ∃ A B, ruralDivisions_aux_cut G Z K v A B ∧ B.ncard = ruralDivisions_aux_order G Z X := by
  let R := roads G.tail G.head Set.univ Set.univ Z
  let B := fringe Prod.fst Prod.snd R (Z \ X) X
  let A := X ∪ {x | ∃ T, Region G.tail G.head Set.univ Set.univ Z T ∧ x ∈ T ∧
    ∃ w ∈ X, w ∈ fringe G.tail G.head Set.univ Z T}
  have onZ {x} (h : x ∈ A) (hx : x ∈ Z) : x ∈ X := by
    rcases h with h|⟨_,t,m,_⟩
    · exact h
    exact ((t.inside m).2 hx).elim
  have touch {w y} (hw : w ∈ X) (hy : y ∈ Z)
      (edge : Adj G.tail G.head Set.univ w y ∨
        ∃ T, Region G.tail G.head Set.univ Set.univ Z T ∧
          w ∈ fringe G.tail G.head Set.univ Z T ∧ y ∈ fringe G.tail G.head Set.univ Z T) :
      y ∈ A ∪ B := by
    by_cases m : y ∈ X
    · exact .inl (.inl m)
    exact .inr ⟨⟨hy,m⟩,w,hw,(w,y),⟨(sub hw).1,hy,fun e ↦ m ((show w = y from e) ▸ hw),edge⟩,.inl ⟨rfl,rfl⟩⟩
  refine ⟨A,B,⟨.inl mem,Set.disjoint_left.mpr (fun _ h k ↦ (sub (onZ h (keep k))).2 k),
    fun _ h ↦ h.1.1,Set.disjoint_left.mpr (fun _ h k ↦ k.1.2 (onZ h k.1.1)),?_⟩,rfl⟩
  rintro x (hx|⟨T,t,xt,w,hw,wt⟩) y edge
  · by_cases hy : y ∈ Z
    · exact touch hx hy (.inl edge)
    obtain ⟨T,t,yt⟩ := ruralDivisions_aux_regionAt (show y ∈ Set.univ \ Z from
      ⟨trivial,hy⟩) G.tail G.head Set.univ
    exact .inl (.inr ⟨T,t,yt,x,hx,(sub hx).1,y,yt,edge.flip⟩)
  by_cases hy : y ∈ Z
  · exact touch hw hy (.inr ⟨T,t,wt,hy,x,xt,edge⟩)
  exact .inl (.inr ⟨T,t,t.full x xt y ⟨trivial,hy⟩ edge,w,hw,wt⟩)

/-- A successful fourth augmentation or a minimum cut of order at
most three supplies the two alternatives of Graph Minors XIII (8.3). -/
private theorem ruralDivisions_aux_cutStep [Fintype V] (keep : K ⊆ Z) (hv : v ∈ Z)
    (lower : ∀ A B, ruralDivisions_aux_cut G Z K v A B → n ≤ B.ncard)
    (answer : (4 ≤ n ∧ X = Z) ∨ (n < 4 ∧
      ∃ A B, ruralDivisions_aux_cut G Z K v A B ∧ B.ncard = n ∧ X = Z \ A)) :
    ruralDivisions_aux_step G K v Z X := by
  have small (T) (sub : T ⊆ Z \ K) (h : v ∈ T) : n ≤ ruralDivisions_aux_order G Z T := by
    obtain ⟨A,B,cut,eq⟩ := ruralDivisions_aux_cutUp (G := G) keep sub h
    exact (lower _ _ cut).trans_eq eq
  rcases answer with ⟨big,rfl⟩|⟨lt,A,B,cut,eq,rfl⟩
  · exact .inl ⟨fun T ht h ↦ big.trans (small T ht h),rfl⟩
  obtain ⟨sub,le⟩ := ruralDivisions_aux_cutDown cut
  have bound := le.trans_eq eq
  exact .inr ⟨A ∩ Z,sub,⟨cut.source,hv⟩,bound.trans (Nat.le_of_lt_succ lt),
    fun T ht h ↦ bound.trans (small T ht h),by ext; simp⟩

end

/- Unit augmentations suffice to distinguish a cut of order at most
three from four disjoint paths. A search carries the amended flow of
each path along with its endpoint. -/
section

variable {W : Type} [Fintype W] {C F : W → W → ℤ} {s x y : W} {K A : Set W} {k : ℕ}

def ruralDivisions_aux_flux (F : W → W → ℤ) (A : Set W) :=
  ∑ i : W × W, if i.1 ∈ A ∧ i.2 ∉ A then F i.1 i.2 else 0

def ruralDivisions_aux_push (F : W → W → ℤ) (x y : W) :=
  fun i j ↦ F i j + (if (i,j) = (x,y) then 1 else 0) - (if (i,j) = (y,x) then 1 else 0)

def ruralDivisions_aux_ind (A : Set W) (x : W) : ℤ := if x ∈ A then 1 else 0

private theorem ruralDivisions_aux_fluxPush (F : W → W → ℤ) (A : Set W) (x y : W) :
    ruralDivisions_aux_flux (ruralDivisions_aux_push F x y) A =
      ruralDivisions_aux_flux F A + ruralDivisions_aux_ind A x - ruralDivisions_aux_ind A y := by
  let term (i : W × W) : ℤ := if i.1 ∈ A ∧ i.2 ∉ A then 1 else 0
  have e : ruralDivisions_aux_flux (ruralDivisions_aux_push F x y) A =
      ruralDivisions_aux_flux F A +
        (∑ i : W × W, if i = (x,y) then term i else 0) -
        (∑ i : W × W, if i = (y,x) then term i else 0) := by
    unfold ruralDivisions_aux_flux
    rw [← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : i.1 ∈ A ∧ i.2 ∉ A <;> simp [term,ruralDivisions_aux_push,h]
  rw [e]
  by_cases hx : x ∈ A <;> by_cases hy : y ∈ A <;>
    simp [term,ruralDivisions_aux_ind,hx,hy]

private theorem ruralDivisions_aux_fluxMono (h : ∀ i j, F i j ≤ C i j) (A : Set W) :
    ruralDivisions_aux_flux F A ≤ ruralDivisions_aux_flux C A := by
  apply Finset.sum_le_sum
  intro i _
  split
  · exact h _ _
  exact le_rfl

structure ruralDivisions_aux_flow (C : W → W → ℤ) (s : W) (K : Set W)
    (k : ℕ) (F : W → W → ℤ) : Prop where
  valid : ∀ i j, F i j ≤ C i j
  value : ∀ A, s ∈ A → Disjoint A K → ruralDivisions_aux_flux F A = k

private theorem ruralDivisions_aux_zeroFlow (C : W → W → ℤ) (h : ∀ i j, 0 ≤ C i j)
    (s : W) (K : Set W) : ruralDivisions_aux_flow C s K 0 (fun _ _ ↦ 0) :=
  ⟨h,fun _ _ _ ↦ by simp [ruralDivisions_aux_flux]⟩

structure ruralDivisions_aux_route (C F : W → W → ℤ) (s : W)
    (A : Set W) (x : W) (L : W → W → ℤ) : Prop where
  reached : x ∈ A
  valid : ∀ i j, L i j ≤ C i j
  fresh : ∀ y ∉ A, ∀ z, L z y = F z y
  change : ∀ U, ruralDivisions_aux_flux L U = ruralDivisions_aux_flux F U +
    ruralDivisions_aux_ind U s - ruralDivisions_aux_ind U x

variable {L : W → W → ℤ}

theorem ruralDivisions_aux_grow (r : ruralDivisions_aux_route C F s A x L)
    (new : y ∉ A) (live : F x y < C x y) :
    ruralDivisions_aux_route C F s (insert y A) y (ruralDivisions_aux_push L x y) := by
  refine ⟨.inl rfl,?_,?_,?_⟩
  · intro i j
    have h := r.valid i j
    unfold ruralDivisions_aux_push
    split
    next e =>
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      rw [r.fresh _ new]
      split <;> omega
    split <;> omega
  · intro w hw z
    have yw : w ≠ y := fun e ↦ hw (.inl e)
    have xw : w ≠ x := fun e ↦ hw (.inr (e.symm ▸ r.reached))
    simp [ruralDivisions_aux_push,yw,xw,r.fresh _ (fun k ↦ hw (.inr k))]
  intro U
  rw [ruralDivisions_aux_fluxPush,r.change]
  ring

private theorem ruralDivisions_aux_augment (f : ruralDivisions_aux_flow C s K k F)
    (r : ruralDivisions_aux_route C F s A x L) (endpt : x ∈ K) :
    ruralDivisions_aux_flow C s K (k+1) L := by
  refine ⟨r.valid,?_⟩
  intro U hs off
  rw [r.change,f.value U hs off]
  simp [ruralDivisions_aux_ind,hs,Set.disjoint_left.mp off.symm endpt]

private theorem ruralDivisions_aux_saturate (f : ruralDivisions_aux_flow C s K k F)
    (start : s ∈ A) (off : Disjoint A K)
    (closed : ∀ i ∈ A, ∀ j, F i j < C i j → j ∈ A) :
    ruralDivisions_aux_flux C A = k := by
  rw [← f.value A start off]
  apply Finset.sum_congr rfl
  intro i _
  split
  next h =>
    exact le_antisymm (le_of_not_gt fun l ↦ h.2 (closed _ h.1 _ l)) (f.valid _ _)
  rfl

end

section

/-- Split a vertex into an entrance and an exit. A retained vertex
has capacity one. All other connections have capacity four, since the
scan never needs a flow of larger value. -/
def ruralDivisions_aux_capacity (G : Graph V E) (Z : Set V)
    (x y : V × Bool) : ℤ :=
  if x.2 then
    if y.2 = false ∧ (x.1 = y.1 ∨ Adj G.tail G.head Set.univ x.1 y.1) then 4 else 0
  else if y.2 = true ∧ x.1 = y.1 then if x.1 ∈ Z then 1 else 4 else 0

theorem ruralDivisions_aux_capacityBounds (G : Graph V E) (Z : Set V) (i j) :
    0 ≤ ruralDivisions_aux_capacity G Z i j ∧ ruralDivisions_aux_capacity G Z i j ≤ 4 := by
  unfold ruralDivisions_aux_capacity
  split_ifs <;> decide

def ruralDivisions_aux_exits (S : Set (V × Bool)) : Set V :=
  {w | (w,true) ∈ S}

def ruralDivisions_aux_gate (S : Set (V × Bool)) : Set V :=
  {w | (w,false) ∈ S ∧ (w,true) ∉ S}

variable [Fintype V] {S : Set (V × Bool)} {K A B : Set V} {v : V}

theorem ruralDivisions_aux_gateSize
    (light : ∀ i ∈ S, ∀ j ∉ S, ruralDivisions_aux_capacity G Z i j < 4) :
    ruralDivisions_aux_gate S ⊆ Z ∧
    ruralDivisions_aux_flux (ruralDivisions_aux_capacity G Z) S =
      (ruralDivisions_aux_gate S).ncard := by
  have sub : ruralDivisions_aux_gate S ⊆ Z := by
    intro w h
    have bound := light (w,false) h.1 (w,true) h.2
    by_contra off
    simp [ruralDivisions_aux_capacity,off] at bound
  let g (x : V) := ((x,false),(x,true))
  have inj : Injective g := fun _ _ h ↦ congrArg (fun i : (V × Bool) × (V × Bool) ↦ i.1.1) h
  let T := (ruralDivisions_aux_gate S).toFinset
  refine ⟨sub,?_⟩
  unfold ruralDivisions_aux_flux
  rw [← Finset.sum_subset (Finset.subset_univ (T.image g)) ?_,Finset.sum_image inj.injOn]
  · have e : (T.card : ℤ) = (ruralDivisions_aux_gate S).ncard := by
      rw [Set.ncard_eq_toFinset_card']
    rw [← e,show (T.card : ℤ) = ∑ _x ∈ T, (1 : ℤ) by simp]
    apply Finset.sum_congr rfl
    intro x hx
    have h : x ∈ ruralDivisions_aux_gate S := Set.mem_toFinset.mp hx
    simp [g,ruralDivisions_aux_capacity,h.1,h.2,sub h]
  rintro ⟨⟨x,l⟩,⟨y,r⟩⟩ _ miss
  split
  next h =>
    have lt := light _ h.1 _ h.2
    cases l
    · by_cases e : r = true ∧ x = y
      · obtain ⟨rfl,rfl⟩ := e
        exact (miss (Finset.mem_image.mpr ⟨x,Set.mem_toFinset.mpr h,rfl⟩)).elim
      simp [ruralDivisions_aux_capacity,e]
    by_cases adj : r = false ∧ (x = y ∨ Adj G.tail G.head Set.univ x y)
    · simp [ruralDivisions_aux_capacity,adj] at lt
    simp [ruralDivisions_aux_capacity,adj]
  rfl

private theorem ruralDivisions_aux_gateLower {F : V × Bool → V × Bool → ℤ} {k : ℕ}
    (f : ruralDivisions_aux_flow (ruralDivisions_aux_capacity G Z) (v,true)
      ((fun w ↦ (w,true)) '' K) k F)
    (cut : ruralDivisions_aux_cut G Z K v A B) : k ≤ B.ncard := by
  let S : Set (V × Bool) := {i | i.1 ∈ A ∨ (i.2 = false ∧ i.1 ∈ B)}
  have far : Disjoint S ((fun w ↦ (w,true)) '' K) := by
    apply Set.disjoint_left.mpr
    rintro _ h ⟨w,hw,rfl⟩
    exact Set.disjoint_left.mp cut.far (h.resolve_right (by simp)) hw
  have light : ∀ i ∈ S, ∀ j ∉ S, ruralDivisions_aux_capacity G Z i j < 4 := by
    rintro ⟨x,l⟩ hx ⟨y,r⟩ hy
    cases l
    · by_cases e : x = y
      · subst y
        have h := cut.outer (hx.resolve_left (fun ha ↦ hy (.inl ha))).2
        cases r <;> simp [ruralDivisions_aux_capacity,h]
      simp [ruralDivisions_aux_capacity,e]
    have h : x ∈ A := hx.resolve_right (by simp)
    have miss : ¬ (r = false ∧ (x = y ∨ Adj G.tail G.head Set.univ x y)) := by
      rintro ⟨rfl,rfl|a⟩
      · exact hy (.inl h)
      exact hy ((cut.stop _ h _ a).imp_right fun b ↦ ⟨rfl,b⟩)
    simp [ruralDivisions_aux_capacity,miss]
  have eq : ruralDivisions_aux_gate S = B := by
    ext w
    constructor
    · rintro ⟨h,k⟩
      exact (h.resolve_left (fun m ↦ k (.inl m))).2
    intro h
    exact ⟨.inr ⟨rfl,h⟩,fun m ↦ Set.disjoint_left.mp cut.separate
      (m.resolve_right (by simp)) h⟩
  have b := ruralDivisions_aux_fluxMono f.valid S
  rw [f.value S (.inl cut.source) far,(ruralDivisions_aux_gateSize light).2,eq] at b
  exact_mod_cast b

private theorem ruralDivisions_aux_gateCut
    (hv : (v,true) ∈ S) (off : Disjoint S ((fun w ↦ (w,true)) '' K))
    (size : ruralDivisions_aux_flux (ruralDivisions_aux_capacity G Z) S < 4) :
    ruralDivisions_aux_cut G Z K v (ruralDivisions_aux_exits S) (ruralDivisions_aux_gate S) ∧
    ruralDivisions_aux_flux (ruralDivisions_aux_capacity G Z) S =
      (ruralDivisions_aux_gate S).ncard := by
  have light : ∀ i ∈ S, ∀ j ∉ S, ruralDivisions_aux_capacity G Z i j < 4 := by
    intro i hi j hj
    have b := Finset.single_le_sum (s := Finset.univ)
      (f := fun t : (V × Bool) × (V × Bool) ↦ if t.1 ∈ S ∧ t.2 ∉ S then
        ruralDivisions_aux_capacity G Z t.1 t.2 else 0)
      (fun t _ ↦ by split; exact (ruralDivisions_aux_capacityBounds G Z _ _).1; exact le_rfl)
      (Finset.mem_univ (i,j))
    simpa [hi,hj] using b.trans_lt size
  obtain ⟨sub,eq⟩ := ruralDivisions_aux_gateSize light
  refine ⟨⟨hv,Set.disjoint_left.mpr fun x h k ↦ Set.disjoint_left.mp off h ⟨x,k,rfl⟩,
    sub,Set.disjoint_left.mpr (fun _ h k ↦ k.2 h),?_⟩,eq⟩
  intro x hx y edge
  by_cases h : (y,true) ∈ S
  · exact .inl h
  refine .inr ⟨?_,h⟩
  by_contra no
  have l := light (x,true) hx (y,false) no
  simp [ruralDivisions_aux_capacity,edge] at l

end

section

variable {W : Type} [Fintype W] {C F : W → W → ℤ} {s x y : W}
    {K A : Set W} {k : ℕ} {N : W → List W}

abbrev ruralDivisions_aux_frame (W : Type) := W × (W → W → ℤ) × List W

abbrev ruralDivisions_aux_searchState (W : Type) :=
  Set W × List (ruralDivisions_aux_frame W)

/-- The top frame stores the flow obtained on reaching its vertex and
the remaining entries of its adjacency list. A step processes one entry
or removes an exhausted frame. A terminal, once found, stays on top. -/
def ruralDivisions_aux_advance (N : W → List W) (C F : W → W → ℤ) (K : Set W) :
    ruralDivisions_aux_searchState W → ruralDivisions_aux_searchState W
  | (A,[]) => (A,[])
  | (A,(x,L,l)::q) =>
    if x ∈ K then (A,(x,L,l)::q)
    else match l with
    | [] => (A,q)
    | y::ys =>
      let r := (x,L,ys)::q
      if y ∉ A ∧ F x y < C x y then
        (insert y A,(y,ruralDivisions_aux_push L x y,N y)::r)
      else (A,r)

def ruralDivisions_aux_begin (N : W → List W) (F : W → W → ℤ) (s : W) :
    ruralDivisions_aux_searchState W := ({s},[(s,F,N s)])

def ruralDivisions_aux_finished (K : Set W) : ruralDivisions_aux_searchState W → Prop
  | (_,[]) => True
  | (_,(x,_,_)::_) => x ∈ K

def ruralDivisions_aux_budget (N : W → List W) (q : ruralDivisions_aux_searchState W) :=
  (∑ x : W, if x ∈ q.1 then 0 else (N x).length + 1) +
    (q.2.map fun t ↦ t.2.2.length + 1).sum

def ruralDivisions_aux_fuel (N : W → List W) := ∑ x, ((N x).length + 1)

theorem ruralDivisions_aux_debit (N : W → List W) (A : Set W) {y : W} (fresh : y ∉ A) :
    (∑ x, if x ∈ insert y A then 0 else (N x).length + 1) + ((N y).length + 1) =
      ∑ x, if x ∈ A then 0 else (N x).length + 1 := by
  have e : ((N y).length + 1) = ∑ x, if x = y then (N x).length + 1 else 0 := by simp
  rw [e,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  by_cases eq : x = y
  · subst x; simp [fresh]
  simp [eq]

theorem ruralDivisions_aux_initialBudget (N : W → List W) (F : W → W → ℤ) (s : W) :
    ruralDivisions_aux_budget N (ruralDivisions_aux_begin N F s) =
      ruralDivisions_aux_fuel N := by
  simpa [ruralDivisions_aux_budget,ruralDivisions_aux_begin,ruralDivisions_aux_fuel] using
    ruralDivisions_aux_debit N ∅ (Set.notMem_empty s)

theorem ruralDivisions_aux_spend (q : ruralDivisions_aux_searchState W)
    (more : ¬ ruralDivisions_aux_finished K q) :
    ruralDivisions_aux_budget N (ruralDivisions_aux_advance N C F K q) + 1 =
      ruralDivisions_aux_budget N q := by
  rcases q with ⟨A,_ | ⟨⟨x,L,_ | ⟨y,l⟩⟩,r⟩⟩
  · exact (more trivial).elim
  · change x ∉ K at more
    simp [ruralDivisions_aux_advance,more,ruralDivisions_aux_budget]; omega
  change x ∉ K at more
  by_cases h : y ∉ A ∧ F x y < C x y
  · have debit := ruralDivisions_aux_debit N A h.1
    simp only [Set.mem_insert_iff] at debit
    simp [ruralDivisions_aux_advance,more,h,ruralDivisions_aux_budget]
    omega
  simp [ruralDivisions_aux_advance,more,h,ruralDivisions_aux_budget]; omega

theorem ruralDivisions_aux_deadline (n : ℕ) (q : ruralDivisions_aux_searchState W)
    (le : ruralDivisions_aux_budget N q ≤ n) :
    ruralDivisions_aux_finished K ((ruralDivisions_aux_advance N C F K)^[n] q) := by
  induction n generalizing q with
  | zero =>
    by_contra h
    have e := ruralDivisions_aux_spend (N := N) (C := C) (F := F) q h
    omega
  | succ n ih =>
    by_cases stop : ruralDivisions_aux_finished K q
    · have e : ruralDivisions_aux_advance N C F K q = q := by
        rcases q with ⟨A,_ | ⟨⟨x,L,l⟩,r⟩⟩
        · rfl
        change x ∈ K at stop
        simp [ruralDivisions_aux_advance,stop]
      rwa [Function.iterate_fixed e]
    rw [Function.iterate_succ_apply]
    apply ih
    have e := ruralDivisions_aux_spend (N := N) (C := C) (F := F) q stop
    omega

end

section

variable {W : Type} [Fintype W] {C F : W → W → ℤ} {s x y : W}
    {K A : Set W} {k : ℕ} {N : W → List W} {q : ruralDivisions_aux_searchState W}

def ruralDivisions_aux_skew (F : W → W → ℤ) := ∀ x y, F x y = -F y x

omit [Fintype W] in
theorem ruralDivisions_aux_pushSkew (sk : ruralDivisions_aux_skew F) (x y : W) :
    ruralDivisions_aux_skew (ruralDivisions_aux_push F x y) := by
  intro i j
  simp only [ruralDivisions_aux_push,Prod.mk.injEq,show j = x ∧ i = y ↔ i = y ∧ j = x
    from and_comm,show j = y ∧ i = x ↔ i = x ∧ j = y from and_comm]
  rw [sk i j]
  ring

/-- Every edge from a reached vertex to an unreached one that still
admits augmentation occurs in an unprocessed suffix on the stack. -/
structure ruralDivisions_aux_progress (N : W → List W) (C F : W → W → ℤ)
    (s : W) (K : Set W) (q : ruralDivisions_aux_searchState W) : Prop where
  start : s ∈ q.1
  routes : ∀ x L l, (x,L,l) ∈ q.2 →
    ruralDivisions_aux_route C F s q.1 x L ∧ ruralDivisions_aux_skew L ∧ l ⊆ N x
  border : ∀ x ∈ q.1, ∀ y ∉ q.1, F x y < C x y →
    ∃ L l, (x,L,l) ∈ q.2 ∧ y ∈ l
  final : ∀ x ∈ q.1, x ∈ K → ∃ L l r, q.2 = (x,L,l)::r

private theorem ruralDivisions_aux_progressStart (valid : ∀ i j, F i j ≤ C i j)
    (sk : ruralDivisions_aux_skew F) (full : ∀ i j, F i j < C i j → j ∈ N i)
    (s : W) (K : Set W) :
    ruralDivisions_aux_progress N C F s K (ruralDivisions_aux_begin N F s) := by
  refine ⟨rfl,?_,?_,?_⟩
  · intro x L l h
    obtain ⟨rfl,rfl,rfl⟩ : x = s ∧ L = F ∧ l = N s := by
      simpa [ruralDivisions_aux_begin] using h
    exact ⟨⟨rfl,valid,fun _ _ _ ↦ rfl,by intro; ring⟩,sk,List.Subset.refl _⟩
  · rintro _ rfl y _ h
    exact ⟨_,_,List.mem_cons_self,full _ _ h⟩
  rintro _ rfl _
  exact ⟨_,_,_,rfl⟩

private theorem ruralDivisions_aux_process
    (full : ∀ i j, F i j < C i j → j ∈ N i)
    (old : ruralDivisions_aux_progress N C F s K q) :
    ruralDivisions_aux_progress N C F s K (ruralDivisions_aux_advance N C F K q) := by
  rcases q with ⟨A,_ | ⟨⟨x,L,l⟩,r⟩⟩
  · exact old
  by_cases last : x ∈ K
  · simpa [ruralDivisions_aux_advance,last] using old
  have off (z) (hz : z ∈ A) (zk : z ∈ K) : False := by
    obtain ⟨M,l',r',e⟩ := old.final z hz zk
    have eq : x = z := (Prod.mk.inj (List.cons.inj e).1).1
    exact last (eq.symm ▸ zk)
  have cover (z) (hz : z ∈ A) (w) (hw : w ∉ A) (live : F z w < C z w) :
      (z = x ∧ w ∈ l) ∨ ∃ M t, (z,M,t) ∈ r ∧ w ∈ t := by
    obtain ⟨M,t,h,wt⟩ := old.border z hz w hw live
    rcases List.mem_cons.mp h with eq|m
    · simp only [Prod.mk.injEq] at eq
      obtain ⟨rfl,rfl,rfl⟩ := eq
      exact .inl ⟨rfl,wt⟩
    exact .inr ⟨M,t,m,wt⟩
  obtain ⟨route,sk,rem⟩ := old.routes x L l List.mem_cons_self
  cases l with
  | nil =>
    simp only [ruralDivisions_aux_advance,ite_eq_right last]
    refine ⟨old.start,fun _ _ _ h ↦ old.routes _ _ _ (List.mem_cons_of_mem _ h),
      fun z hz w hw h ↦ (cover z hz w hw h).resolve_left (by simp),?_⟩
    exact fun z hz zk ↦ (off z hz zk).elim
  | cons y l =>
    let t := (x,L,l)::r
    have prev (z M b) (h : (z,M,b) ∈ t) :
        ruralDivisions_aux_route C F s A z M ∧ ruralDivisions_aux_skew M ∧ b ⊆ N z := by
      rcases List.mem_cons.mp h with eq|m
      · simp only [Prod.mk.injEq] at eq
        obtain ⟨rfl,rfl,rfl⟩ := eq
        exact ⟨route,sk,fun _ h ↦ rem (List.mem_cons_of_mem y h)⟩
      exact old.routes _ _ _ (List.mem_cons_of_mem _ m)
    have prevBorder (z) (hz : z ∈ A) (w) (hw : w ∉ A) (live : F z w < C z w)
        (miss : z = x → w ≠ y) : ∃ M b, (z,M,b) ∈ t ∧ w ∈ b := by
      rcases cover z hz w hw live with ⟨e,m⟩ | ⟨M,b,h,k⟩
      · subst z
        exact ⟨L,l,List.mem_cons_self,(List.mem_cons.mp m).resolve_left (miss rfl)⟩
      exact ⟨M,b,List.mem_cons_of_mem _ h,k⟩
    simp only [ruralDivisions_aux_advance,ite_eq_right last]
    split
    next live =>
      have grow := ruralDivisions_aux_grow route live.1 live.2
      refine ⟨.inr old.start,?_,?_,?_⟩
      · intro z M b h
        rcases List.mem_cons.mp h with eq|m
        · simp only [Prod.mk.injEq] at eq
          obtain ⟨rfl,rfl,rfl⟩ := eq
          exact ⟨grow,ruralDivisions_aux_pushSkew sk _ _,List.Subset.refl _⟩
        obtain ⟨d,k,g⟩ := prev z M b m
        exact ⟨⟨.inr d.reached,d.valid,fun _ h ↦ d.fresh _ (fun a ↦ h (.inr a)),d.change⟩,k,g⟩
      · rintro z (rfl|hz) w hw j
        · exact ⟨_,_,List.mem_cons_self,full _ _ j⟩
        obtain ⟨M,b,h,k⟩ := prevBorder z hz w (fun a ↦ hw (.inr a)) j
          (fun _ e ↦ hw (.inl e))
        exact ⟨M,b,List.mem_cons_of_mem _ h,k⟩
      rintro z (rfl|hz) zk
      · exact ⟨_,_,_,rfl⟩
      exact (off z hz zk).elim
    next skip =>
      refine ⟨old.start,prev,?_,fun z hz zk ↦ (off z hz zk).elim⟩
      intro z hz w hw live
      apply prevBorder z hz w hw live
      rintro rfl rfl
      exact skip ⟨hw,live⟩

end

section

variable {W : Type} [Fintype W] {C F : W → W → ℤ} {s : W}
    {K : Set W} {k : ℕ} {N : W → List W}

def ruralDivisions_aux_search (N : W → List W) (C F : W → W → ℤ)
    (s : W) (K : Set W) (j : ℕ) :=
  (ruralDivisions_aux_advance N C F K)^[j] (ruralDivisions_aux_begin N F s)

theorem ruralDivisions_aux_progressAt (valid : ∀ i j, F i j ≤ C i j)
    (sk : ruralDivisions_aux_skew F) (full : ∀ i j, F i j < C i j → j ∈ N i)
    (s : W) (K : Set W) (j : ℕ) :
    ruralDivisions_aux_progress N C F s K (ruralDivisions_aux_search N C F s K j) := by
  unfold ruralDivisions_aux_search
  induction j with
  | zero => exact ruralDivisions_aux_progressStart valid sk full s K
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact ruralDivisions_aux_process full ih

abbrev ruralDivisions_aux_result (W : Type) := Set W ⊕ (W → W → ℤ)

def ruralDivisions_aux_readSearch :
    ruralDivisions_aux_searchState W → ruralDivisions_aux_result W
  | (A,[]) => .inl A
  | (_,(_,L,_)::_) => .inr L

def ruralDivisions_aux_round (N : W → List W) (C : W → W → ℤ) (s : W)
    (K : Set W) : ruralDivisions_aux_result W → ruralDivisions_aux_result W
  | .inl A => .inl A
  | .inr F => ruralDivisions_aux_readSearch
      (ruralDivisions_aux_search N C F s K (ruralDivisions_aux_fuel N))

def ruralDivisions_aux_solve (N : W → List W) (C : W → W → ℤ) (s : W)
    (K : Set W) (k : ℕ) :=
  (ruralDivisions_aux_round N C s K)^[k] (.inr (fun _ _ ↦ 0))

def ruralDivisions_aux_opt (C : W → W → ℤ) (s : W) (K : Set W) (k : ℕ) :
    ruralDivisions_aux_result W → Prop
  | .inl A => s ∈ A ∧ Disjoint A K ∧ ∃ j < k, ∃ F, ruralDivisions_aux_flow C s K j F ∧
      ruralDivisions_aux_flux C A = j
  | .inr F => ruralDivisions_aux_flow C s K k F ∧ ruralDivisions_aux_skew F

private theorem ruralDivisions_aux_readOpt (f : ruralDivisions_aux_flow C s K k F)
    {q : ruralDivisions_aux_searchState W} (old : ruralDivisions_aux_progress N C F s K q)
    (done : ruralDivisions_aux_finished K q) :
    ruralDivisions_aux_opt C s K (k+1) (ruralDivisions_aux_readSearch q) := by
  rcases q with ⟨A,_ | ⟨⟨x,L,l⟩,r⟩⟩
  · have off : Disjoint A K := by
      apply Set.disjoint_left.mpr
      intro i hi h
      obtain ⟨_,_,_,e⟩ := old.final i hi h
      cases e
    refine ⟨old.start,off,k,Nat.lt_succ_self _,F,f,ruralDivisions_aux_saturate f old.start off ?_⟩
    intro i hi j live
    by_contra h
    obtain ⟨_,_,e,_⟩ := old.border i hi j h live
    cases e
  obtain ⟨route,sk,_⟩ := old.routes x L l List.mem_cons_self
  exact ⟨ruralDivisions_aux_augment f route done,sk⟩

theorem ruralDivisions_aux_optimal (nonneg : ∀ i j, 0 ≤ C i j)
    (full : ∀ i j, 0 < C i j ∨ 0 < C j i → j ∈ N i) (s : W) (K : Set W) (k : ℕ) :
    ruralDivisions_aux_opt C s K k (ruralDivisions_aux_solve N C s K k) := by
  induction k with
  | zero => exact ⟨ruralDivisions_aux_zeroFlow C nonneg s K,fun _ _ ↦ neg_zero.symm⟩
  | succ k ih =>
    rw [ruralDivisions_aux_solve,Function.iterate_succ_apply']
    change ruralDivisions_aux_opt C s K (k+1)
      (ruralDivisions_aux_round N C s K (ruralDivisions_aux_solve N C s K k))
    cases eq : ruralDivisions_aux_solve N C s K k with
    | inl A =>
      rw [eq] at ih
      obtain ⟨a,b,j,h,r⟩ := ih
      exact ⟨a,b,j,Nat.lt_succ_of_lt h,r⟩
    | inr F =>
      rw [eq] at ih
      obtain ⟨flow,sk⟩ := ih
      have all (i j) (l : F i j < C i j) : j ∈ N i := by
        have u := flow.valid j i
        have v := sk i j
        exact full i j (by omega)
      exact ruralDivisions_aux_readOpt flow
        (ruralDivisions_aux_progressAt flow.valid sk all s K _)
        (ruralDivisions_aux_deadline _ _ (ruralDivisions_aux_initialBudget N F s).le)

end

section

/-- Scan the endpoint arrays once for each vertex. Keeping repetitions
in the lists avoids sorting and costs two entries per original edge. -/
def ruralDivisions_aux_neighbors (G : Graph V E) (edges : List E) (x : V) : List V :=
  x :: (((edges.filter (fun e ↦ decide (G.tail e = x))).map G.head) ++
        ((edges.filter (fun e ↦ decide (G.head e = x))).map G.tail))

def ruralDivisions_aux_lists (G : Graph V E) (edges : List E) (x : V × Bool) :=
  (ruralDivisions_aux_neighbors G edges x.1).map fun y ↦ (y,!x.2)

theorem ruralDivisions_aux_entries [Fintype V] (edges : List E) (a : E → V) :
    (∑ x : V, (edges.filter fun e ↦ decide (a e = x)).length) = edges.length := by
  induction edges with
  | nil => simp
  | cons e r ih =>
    have eq (x : V) : ((e::r).filter fun i ↦ decide (a i = x)).length =
        (r.filter fun i ↦ decide (a i = x)).length + (if a e = x then 1 else 0) := by
      by_cases h : a e = x <;> simp [h]
    simp_rw [eq]
    rw [Finset.sum_add_distrib,ih]
    simp

theorem ruralDivisions_aux_listSize [Fintype V] (G : Graph V E) (edges : List E) :
    ruralDivisions_aux_fuel (ruralDivisions_aux_lists G edges) =
      4 * (Fintype.card V + edges.length) := by
  unfold ruralDivisions_aux_fuel
  rw [Fintype.sum_prod_type_right,Fintype.sum_bool]
  simp only [ruralDivisions_aux_lists,ruralDivisions_aux_neighbors,List.length_map,
    List.length_cons,List.length_append,Finset.sum_const,Finset.card_univ,
    smul_eq_mul,Finset.sum_add_distrib,ruralDivisions_aux_entries]
  ring

theorem ruralDivisions_aux_sparse {edges : List E} (all : ∀ e, e ∈ edges)
    (G : Graph V E) (Z : Set V) :
    ∀ x y, 0 < ruralDivisions_aux_capacity G Z x y ∨
      0 < ruralDivisions_aux_capacity G Z y x → y ∈ ruralDivisions_aux_lists G edges x := by
  have inc (x y) (h : x = y ∨ Adj G.tail G.head Set.univ x y) :
      y ∈ ruralDivisions_aux_neighbors G edges x := by
    rcases h with rfl|⟨e,_,⟨l,r⟩|⟨l,r⟩⟩
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_append_left _
        (List.mem_map.mpr ⟨e,List.mem_filter.mpr ⟨all e,decide_eq_true l⟩,r⟩))
    exact List.mem_cons_of_mem _ (List.mem_append_right _
      (List.mem_map.mpr ⟨e,List.mem_filter.mpr ⟨all e,decide_eq_true r⟩,l⟩))
  rintro ⟨x,b⟩ ⟨y,d⟩ h
  refine List.mem_map.mpr ⟨y,inc x y ?_,?_⟩
  · by_contra bad
    have f := not_or.mp bad
    have r : ¬ Adj G.tail G.head Set.univ y x := fun e ↦ f.2 e.flip
    simp [ruralDivisions_aux_capacity,f.1,Ne.symm f.1,f.2,r] at h
  cases b <;> cases d <;> first | rfl | simp [ruralDivisions_aux_capacity] at h

def ruralDivisions_aux_trimResult (Z : Set V) :
    ruralDivisions_aux_result (V × Bool) → Set V
  | .inl S => Z \ ruralDivisions_aux_exits S
  | .inr _ => Z

/-- Graph Minors XIII (8.3), a single test in the current core. The
split graph is implicit, using the same lists throughout the scan. -/
def ruralDivisions_aux_testVertex [Fintype V] (G : Graph V E) (edges : List E)
    (K : Set V) (v : V) (Z : Set V) :=
  if v ∈ Z then ruralDivisions_aux_trimResult Z (ruralDivisions_aux_solve
    (ruralDivisions_aux_lists G edges) (ruralDivisions_aux_capacity G Z)
    (v,true) ((fun w ↦ (w,true)) '' K) 4)
  else Z

private theorem ruralDivisions_aux_testVertexCorrect [Fintype V] {edges : List E}
    (all : ∀ e, e ∈ edges) (G : Graph V E) {K Z : Set V} (keep : K ⊆ Z) (v : V) :
    ruralDivisions_aux_step G K v Z (ruralDivisions_aux_testVertex G edges K v Z) := by
  unfold ruralDivisions_aux_testVertex
  split
  next hv =>
    have ok := ruralDivisions_aux_optimal (fun x y ↦ (ruralDivisions_aux_capacityBounds G Z x y).1)
      (ruralDivisions_aux_sparse all G Z) (v,true) ((fun w ↦ (w,true)) '' K) 4
    cases e : ruralDivisions_aux_solve (ruralDivisions_aux_lists G edges)
        (ruralDivisions_aux_capacity G Z) (v,true) ((fun w ↦ (w,true)) '' K) 4 with
    | inl S =>
      rw [e] at ok
      obtain ⟨hs,off,n,lt,F,flow,val⟩ := ok
      obtain ⟨cut,eq⟩ := ruralDivisions_aux_gateCut (Z := Z) (G := G) hs off
        (by rw [val]; exact_mod_cast lt)
      apply ruralDivisions_aux_cutStep keep hv (fun _ _ h ↦ ruralDivisions_aux_gateLower flow h)
      exact .inr ⟨lt,_,_,cut,by exact_mod_cast eq.symm.trans val,rfl⟩
    | inr F =>
      rw [e] at ok
      obtain ⟨flow,_⟩ := ok
      exact ruralDivisions_aux_cutStep keep hv (fun _ _ h ↦ ruralDivisions_aux_gateLower flow h)
        (.inl ⟨le_rfl,rfl⟩)
  next out =>
    exact .inl ⟨fun _ sub h ↦ (out (sub h).1).elim,rfl⟩

end

/-- During the scan only sets containing the rim can occur. A total
choice of the step relation may be filled in arbitrarily elsewhere. -/
theorem ruralDivisions_aux_runScan [Fintype V] (G : Graph V E) (K : Set V)
    {edges : List E} (all : ∀ e, e ∈ edges) (order : List V) :
    ∃ step : V → Set V → Set V, (∀ v Z, ruralDivisions_aux_step G K v Z (step v Z)) ∧
      order.foldl (fun S v ↦ ruralDivisions_aux_testVertex G edges K v S) Set.univ =
        order.foldl (fun S v ↦ step v S) Set.univ := by
  choose aux ha using ruralDivisions_aux_next G K
  let step (v : V) (S : Set V) :=
    if K ⊆ S then ruralDivisions_aux_testVertex G edges K v S else aux v S
  have correct (v S) : ruralDivisions_aux_step G K v S (step v S) := by
    unfold step
    split
    next h => exact ruralDivisions_aux_testVertexCorrect all G h v
    exact ha _ _
  have stays (w) (S) (keep : K ⊆ S) : K ⊆ step w S := by
    rcases correct w S with ⟨_,e⟩|⟨T,sub,_,_,_,e⟩
    · rwa [e]
    rw [e]
    exact fun _ h ↦ ⟨keep h,fun k ↦ (sub k).2 h⟩
  refine ⟨step,correct,?_⟩
  suffices eq : ∀ S, K ⊆ S →
      order.foldl (fun S v ↦ ruralDivisions_aux_testVertex G edges K v S) S =
        order.foldl (fun S v ↦ step v S) S from eq _ (Set.subset_univ K)
  induction order with
  | nil => exact fun _ _ ↦ rfl
  | cons w l ih =>
    intro S keep
    rw [List.foldl_cons,List.foldl_cons,← ih _ (stays w S keep)]
    simp only [step,ite_eq_left keep]

section

variable {W : Type} [Fintype W] {C : W → W → ℤ} {N : W → List W} {s : W}

def ruralDivisions_aux_reach (N : W → List W) (C : W → W → ℤ) (s : W) :=
  (ruralDivisions_aux_search N C (fun _ _ ↦ 0) s ∅ (ruralDivisions_aux_fuel N)).1

/-- The same search, with zero flow and no terminals, returns the
least successor-closed set containing the start vertex. -/
theorem ruralDivisions_aux_reachSpec (nonneg : ∀ i j, 0 ≤ C i j)
    (full : ∀ i j, 0 < C i j → j ∈ N i) (s : W) :
    let U := ruralDivisions_aux_reach N C s
    s ∈ U ∧ (∀ i ∈ U, ∀ j, 0 < C i j → j ∈ U) ∧
    ∀ A : Set W, s ∈ A → (∀ i ∈ A, ∀ j, 0 < C i j → j ∈ A) → U ⊆ A := by
  let F : W → W → ℤ := fun _ _ ↦ 0
  let q := ruralDivisions_aux_search N C F s ∅
  have progress (j) : ruralDivisions_aux_progress N C F s ∅ (q j) :=
    ruralDivisions_aux_progressAt nonneg (fun _ _ ↦ neg_zero.symm) full s ∅ j
  have stopped : ruralDivisions_aux_finished ∅ (q (ruralDivisions_aux_fuel N)) :=
    ruralDivisions_aux_deadline _ _ (ruralDivisions_aux_initialBudget N F s).le
  have empty : (q (ruralDivisions_aux_fuel N)).2 = [] := by
    generalize q (ruralDivisions_aux_fuel N) = z at *
    rcases z with ⟨_,_ | ⟨⟨_,_,_⟩,_⟩⟩
    · rfl
    exact False.elim stopped
  intro U
  refine ⟨(progress _).start,?_,?_⟩
  · intro x hx y live
    by_contra miss
    obtain ⟨_,_,h,_⟩ := (progress (ruralDivisions_aux_fuel N)).border x hx y miss live
    rw [empty] at h
    cases h
  intro A start step
  have all (j : ℕ) : (q j).1 ⊆ A := by
    induction j with
    | zero => exact Set.singleton_subset_iff.mpr start
    | succ j ih =>
      have e : q (j+1) = ruralDivisions_aux_advance N C F ∅ (q j) :=
        Function.iterate_succ_apply' _ _ _
      rw [e]
      have good := progress j
      generalize q j = z at ih good ⊢
      rcases z with ⟨B,_ | ⟨⟨x,L,_ | ⟨y,l⟩⟩,r⟩⟩
      · exact ih
      · simpa [ruralDivisions_aux_advance] using ih
      have xa := ih (good.routes x L (y::l) List.mem_cons_self).1.reached
      by_cases h : y ∉ B ∧ F x y < C x y
      · rw [ruralDivisions_aux_advance]
        simpa only [ite_eq_right (Set.notMem_empty x),ite_eq_left h] using
          (Set.insert_subset (step x xa y h.2) (show B ⊆ A from ih))
      simpa [ruralDivisions_aux_advance,h] using ih
  exact all _

end

section

variable [Fintype V] {edges : List E}

/-- Search in the graph induced by the discarded vertices. -/
def ruralDivisions_aux_offCapacity (G : Graph V E) (Z : Set V) (u v : V) : ℤ :=
  if u ∉ Z ∧ v ∉ Z ∧ (u = v ∨ Adj G.tail G.head Set.univ u v) then 1 else 0

def ruralDivisions_aux_component (G : Graph V E) (edges : List E) (Z : Set V) (u : V) :=
  ruralDivisions_aux_reach (ruralDivisions_aux_neighbors G edges)
    (ruralDivisions_aux_offCapacity G Z) u

theorem ruralDivisions_aux_componentEq (all : ∀ e, e ∈ edges) {u : V}
    (r : Region G.tail G.head Set.univ Set.univ Z X) (hu : u ∈ X) :
    ruralDivisions_aux_component G edges Z u = X := by
  let C := ruralDivisions_aux_offCapacity G Z
  have nn (x y) : 0 ≤ C x y := by
    unfold C ruralDivisions_aux_offCapacity
    split <;> decide
  have pos (x y) (h : 0 < C x y) : x ∉ Z ∧ y ∉ Z ∧ (x = y ∨ Adj G.tail G.head Set.univ x y) := by
    unfold C ruralDivisions_aux_offCapacity at h
    split at h
    · assumption
    exact (lt_irrefl _ h).elim
  have full (x y) (h : 0 < C x y) : y ∈ ruralDivisions_aux_neighbors G edges x := by
    rcases (pos x y h).2.2 with rfl|⟨e,_,⟨l,r⟩|⟨l,r⟩⟩
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_append_left _
        (List.mem_map.mpr ⟨e,List.mem_filter.mpr ⟨all e,decide_eq_true l⟩,r⟩))
    exact List.mem_cons_of_mem _ (List.mem_append_right _
      (List.mem_map.mpr ⟨e,List.mem_filter.mpr ⟨all e,decide_eq_true r⟩,l⟩))
  obtain ⟨start,closed,least⟩ := ruralDivisions_aux_reachSpec nn full u
  apply Set.Subset.antisymm (least X hu _) (r.tied.closed _ hu start _)
  · intro x hx y h
    rcases (pos x y h).2.2 with rfl|adj
    · exact hx
    exact r.full x hx y ⟨trivial,(pos x y h).2.1⟩ adj
  intro x hx m y hy a
  exact closed x m y (by simp [C,ruralDivisions_aux_offCapacity,(r.inside hx).2,
    (r.inside hy).2,a])

def ruralDivisions_aux_border (G : Graph V E) (edges : List E) (Z : Set V) (u : V) :=
  fringe G.tail G.head Set.univ Z (ruralDivisions_aux_component G edges Z u)

/-- Graph Minors XIII (8.6)(i,ii). A table of component boundaries,
indexed by endpoints, gives the label of every edge. -/
def ruralDivisions_aux_mark (G : Graph V E) (edges : List E) (Z : Set V) (e : E) :=
  if G.tail e ∉ Z then ruralDivisions_aux_border G edges Z (G.tail e)
  else if G.head e ∉ Z then ruralDivisions_aux_border G edges Z (G.head e)
  else {G.tail e,G.head e}

theorem ruralDivisions_aux_marks (all : ∀ e, e ∈ edges) (G : Graph V E) (Z : Set V) :
    ruralDivisions_aux_Coloring G.tail G.head Set.univ Set.univ Z
      (ruralDivisions_aux_mark G edges Z) := by
  refine ⟨Set.subset_univ _,?_,?_⟩
  · intro e _ h k
    simp [ruralDivisions_aux_mark,h,k]
  intro e he T r side
  unfold ruralDivisions_aux_mark ruralDivisions_aux_border
  split
  next out =>
    have h := ruralDivisions_aux_inRegion r he side
      (show G.tail e ∈ Set.univ \ Z from ⟨trivial,out⟩) (.inl rfl)
    rw [ruralDivisions_aux_componentEq all r h]
  next left =>
    split
    next out =>
      have h := ruralDivisions_aux_inRegion r he side
        (show G.head e ∈ Set.univ \ Z from ⟨trivial,out⟩) (.inr rfl)
      rw [ruralDivisions_aux_componentEq all r h]
    next right =>
      rcases side with h|h
      · exact (left (r.inside h).2).elim
      exact (right (r.inside h).2).elim

end

/-- The graph and the four terminals in the specified order. -/
def ruralDivisions_aux_input {u m : ℕ} (Γ : Graph (Fin u) (Fin m))
    (c : Fin 4 → Fin u) : Value :=
  .pair (graphCode Γ) (.vec 4 fun i ↦ .idx (c i).val)

abbrev ruralDivisions_aux_env := LocalInput true

section

variable {Ω Δ : Type} {G : ruralDivisions_aux_env Ω} {W : ruralDivisions_aux_env Δ}
    {s : Ω → ℕ} {x y : Ω → Value} {P : Ω → Prop}

def ruralDivisions_aux_subenv (G : ruralDivisions_aux_env Ω) (P : Ω → Prop) :
    ruralDivisions_aux_env {i // P i} :=
  ⟨fun i ↦ G.N i.1,fun i ↦ G.src i.1,G.words.pull Subtype.val,fun i ↦ G.shape i.1⟩

theorem ruralDivisions_aux_restrictEnv (G : ruralDivisions_aux_env Ω) (P : Ω → Prop) :
    LocalLift (ruralDivisions_aux_subenv G P) G Subtype.val :=
  ⟨rfl,localSource _⟩

/-- Restrict each of two subprograms to the inputs on which it runs.
For example, only read the top item of a nonempty stack. -/
theorem LocalWork.branch [DecidablePred P]
    (test : LocalWork G (fun i ↦ .bit (decide (P i))) s)
    (yes : ∀ W : ruralDivisions_aux_env {i // P i}, LocalLift W G Subtype.val →
      LocalWork W (fun i ↦ x i.1) (fun i ↦ s i.1))
    (no : ∀ W : ruralDivisions_aux_env {i // ¬ P i}, LocalLift W G Subtype.val →
      LocalWork W (fun i ↦ x i.1) (fun i ↦ s i.1)) :
    LocalWork G x s := by
  obtain ⟨t,a,c,ta,ba,run⟩ := test
  obtain ⟨p,b,d,tb,bb,rp⟩ := yes _ (ruralDivisions_aux_restrictEnv G P)
  obtain ⟨q,e,f,te,be,rq⟩ := no _ (ruralDivisions_aux_restrictEnv G _)
  let l (i) := if h : P i then b ⟨i,h⟩ else e ⟨i,h⟩
  have time : Time G.N (fun i ↦ (l i).time) := by
    obtain ⟨u,hu⟩ := tb
    obtain ⟨v,hv⟩ := te
    refine ⟨max u v,fun i B _ ↦ ?_⟩
    dsimp only [l]
    split
    next h => exact (hu ⟨i,h⟩ B trivial).trans (Nat.pow_le_pow_right
      (show 0 < G.N i + B + 2 by omega) (le_max_left _ _))
    next h => exact (hv ⟨i,h⟩ B trivial).trans (Nat.pow_le_pow_right
      (show 0 < G.N i + B + 2 by omega) (le_max_right _ _))
  refine ⟨.branch t p q,fun i ↦ (a i).join (l i),c+(d+f),(ta.add time).add (.const 1),?_,?_⟩
  · intro track
    have more : widthGrowth G l := by
      obtain ⟨u,hu⟩ := bb track
      obtain ⟨v,hv⟩ := be track
      refine ⟨max u v,fun i B _ ↦ ?_⟩
      dsimp only [l]
      split
      next h => exact (hu ⟨i,h⟩ B trivial).trans (Nat.pow_le_pow_right
        (show 0 < G.N i + B + 2 by omega) (le_max_left _ _))
      next h => exact (hv ⟨i,h⟩ B trivial).trans (Nat.pow_le_pow_right
        (show 0 < G.N i + B + 2 by omega) (le_max_right _ _))
    exact ((ba track).max more).mono fun i ↦ by simp only [Cost.join]; omega
  intro i
  obtain ⟨ex,z,j,op,bj⟩ := run i
  by_cases h : P i
  · obtain ⟨ey,u,k,ok,bk⟩ := rp ⟨i,h⟩
    dsimp only at bk
    simp only [l,dite_eq_left h,decide_eq_true h] at ex op ⊢
    exact ⟨.branchT ex ey,by simp [Cost.join,z,u],_,.branch op ok,by rw [add_mul,add_mul]; omega⟩
  obtain ⟨ey,u,k,ok,bk⟩ := rq ⟨i,h⟩
  dsimp only at bk
  simp only [l,dite_eq_right h,decide_eq_false h] at ex op ⊢
  exact ⟨.branchF ex ey,by simp [Cost.join,z,u],_,.branch op ok,by rw [add_mul,add_mul]; omega⟩

theorem LocalWork.eqIdx {a b : Ω → ℕ}
    (h : LocalWork G (fun i ↦ .idx (a i)) s)
    (k : LocalWork G (fun i ↦ .idx (b i)) s) :
    LocalWork G (fun i ↦ .bit (decide (a i = b i))) s :=
  (h.pair k).step .eq (fun _ ↦ rfl) (fun _ ↦ by simp [Value.words]) (fun _ ↦ Nat.zero_le _)

end

/-- A family of inputs on which a graph program is required to run.
Its precondition is used only for verifying the operations. -/
structure ruralDivisions_aux_instance where
  u : ℕ
  m : ℕ
  graph : Graph (Fin u) (Fin m)
  corners : Fin 4 → Fin u
  distinct : Injective corners

def ruralDivisions_aux_instance.input (i : ruralDivisions_aux_instance) :=
  ruralDivisions_aux_input i.graph i.corners

theorem ruralDivisions_aux_instance.words (i : ruralDivisions_aux_instance) :
    (start i.input).words ≤ (i.u + i.m + 2)^2 * 10 := by
  have e : (∑ j : Fin i.m, ((i.graph.tail j).val + 1 + ((i.graph.head j).val + 1) + 1)) ≤
      i.m * (i.u + i.u + 1) := by
    simpa using (Finset.sum_le_sum (s := Finset.univ) (f := fun j : Fin i.m ↦
      (i.graph.tail j).val + 1 + ((i.graph.head j).val + 1) + 1)
      (g := fun _ ↦ i.u + i.u + 1) (fun j _ ↦ by omega))
  have c : (∑ j, ((i.corners j).val + 1)) ≤ 4 * i.u := by
    simpa using (Finset.sum_le_sum (s := Finset.univ) (f := fun j ↦ (i.corners j).val + 1)
      (g := fun _ ↦ i.u) (fun j _ ↦ by omega))
  simp only [start,ruralDivisions_aux_instance.input,ruralDivisions_aux_input,graphCode,Value.words]
  nlinarith

/- Linear conversion of a list of selected indices into the required
vector. Pair the first half with the second half, in reverse order.
For odd length the middle entry occurs in both halves. -/
/- Shiloach (1980), reduction R3 and Lemma 2.1. An off-core
component used in a shortcut has two distinct attachments on the same
path. Since there are at most three attachments altogether, the two
paths can be lifted independently. -/
section

variable {V E : Type} [Fintype V] {A : Graph V E} {c : Fin 4 → V}
    {Z X Y : Set V}

def ruralDivisions_aux_pairSets (a b : E → V) (H : Set E) (D : Set V)
    (c : Fin 4 → V) (X Y : Set V) :=
  X ⊆ D ∧ Y ⊆ D ∧ Tied a b H X ∧ Tied a b H Y ∧ Disjoint X Y ∧
    c 0 ∈ X ∧ c 2 ∈ X ∧ c 1 ∈ Y ∧ c 3 ∈ Y

def ruralDivisions_aux_reduced (A : Graph V E) (c : Fin 4 → V) (Z X Y : Set V) :=
  ruralDivisions_aux_pairSets Prod.fst Prod.snd
    (roads A.tail A.head Set.univ Set.univ Z) Z c X Y

def ruralDivisions_aux_enlarge (A : Graph V E) (Z X : Set V) :=
  Torso.expand A.tail A.head Set.univ Set.univ Z X

theorem ruralDivisions_aux_shortcuts
    (small : Small A.tail A.head Set.univ Set.univ Z)
    (paths : ruralDivisions_aux_reduced A c Z X Y) :
    ruralDivisions_aux_pairSets A.tail A.head Set.univ Set.univ c
      (ruralDivisions_aux_enlarge A Z X) (ruralDivisions_aux_enlarge A Z Y) := by
  obtain ⟨x,y,l,r,d,s,t,u,v⟩ := paths
  exact ⟨Set.subset_univ _,Set.subset_univ _,
    (Torso.lift _ _ _ _ Z X (Set.subset_univ _) x l).2.2,
    (Torso.lift _ _ _ _ Z Y (Set.subset_univ _) y r).2.2,
    Torso.apart _ _ _ _ Z X Y small x y d,Or.inl s,Or.inl t,Or.inl u,Or.inl v⟩

theorem ruralDivisions_aux_twoPathsIff
    (keep : Set.range c ⊆ Z) (small : Small A.tail A.head Set.univ Set.univ Z) :
    ruralDivisions_aux_cross A c ↔ ∃ X Y, ruralDivisions_aux_reduced A c Z X Y := by
  constructor
  · rintro ⟨P,Q,p,q,d⟩
    have k (j) := keep (Set.mem_range_self j)
    exact ⟨_,_,Set.inter_subset_right,Set.inter_subset_right,
      Torso.trace _ _ _ _ Z _ (Set.subset_univ _) (ruralDivisions_aux_tied P),
      Torso.trace _ _ _ _ Z _ (Set.subset_univ _) (ruralDivisions_aux_tied Q),
      d.mono Set.inter_subset_left Set.inter_subset_left,
      ⟨⟨_,p.1⟩,k 0⟩,⟨⟨_,p.2⟩,k 2⟩,⟨⟨_,q.1⟩,k 1⟩,⟨⟨_,q.2⟩,k 3⟩⟩
  rintro ⟨X,Y,h⟩
  obtain ⟨_,_,l,r,d,s,t,u,v⟩ := ruralDivisions_aux_shortcuts small h
  obtain ⟨P,p,ps,_⟩ := ruralDivisions_aux_path (G := A) l s t
  obtain ⟨Q,q,qs,_⟩ := ruralDivisions_aux_path (G := A) r u v
  exact ⟨P,Q,p,q,d.mono ps qs⟩

end

section

variable {u m : ℕ} {A : Graph (Fin u) (Fin m)} {X : Set (Fin u)} {s t : Fin u}

theorem ruralDivisions_aux_edgesInj {V E : Type} {G : Graph V E} {n : ℕ}
    {p : Fin (n+1) → V} {e : Fin n → E} (inj : Injective p)
    (joins : ∀ i, G.joins (e i) (p i.castSucc) (p i.succ)) : Injective e := by
  intro i j eq
  have h := joins j
  rw [← eq] at h
  rcases joins i with ⟨a,b⟩|⟨a,b⟩ <;> rcases h with ⟨c,d⟩|⟨c,d⟩ <;>
    have l := congrArg Fin.val (inj (a.symm.trans c)) <;>
    have r := congrArg Fin.val (inj (b.symm.trans d)) <;>
    simp only [Fin.val_succ,Fin.val_castSucc] at l r <;> omega

end

/- Graph Minors XIII (8.1), four terminals. The inner circuit of the
auxiliary graph adds precisely the edges between the two pairs. No such
edge can be used by either member of a solution. -/



/- Hopcroft and Tarjan, Lemma 3. Form separate lists for the two
ends of an edge. Each insertion records the preceding head in the
link field of the new edge. The null link is zero. -/
section

variable {u k : ℕ} {v : Fin k → Fin u} {S : Set (Fin k)} {x : Fin u}

def ruralDivisions_aux_occ (v : Fin k → Fin u) (S : Set (Fin k)) (x : Fin u) (d : ℕ) :=
  ((List.finRange k).take d).reverse.filter fun i ↦ decide (i ∈ S ∧ v i = x)

def ruralDivisions_aux_link : List (Fin k) → ℕ
  | [] => 0
  | e::_ => e.val + 1

def ruralDivisions_aux_heads (v : Fin k → Fin u) (S : Set (Fin k)) (d : ℕ) (x : Fin u) :=
  ruralDivisions_aux_link (ruralDivisions_aux_occ v S x d)

def ruralDivisions_aux_links (v : Fin k → Fin u) (S : Set (Fin k)) (d : ℕ) (i : Fin k) :=
  if i.val < d then ruralDivisions_aux_heads v S i.val (v i) else 0

theorem ruralDivisions_aux_occStep (v : Fin k → Fin u) (S : Set (Fin k)) (x : Fin u)
    (j : Fin k) :
    ruralDivisions_aux_occ v S x (j.val+1) =
      if j ∈ S ∧ v j = x then j :: ruralDivisions_aux_occ v S x j.val
      else ruralDivisions_aux_occ v S x j.val := by
  unfold ruralDivisions_aux_occ
  rw [List.take_succ_eq_append_getElem (by simp)]
  by_cases h : j ∈ S ∧ v j = x <;> simp [List.reverse_append,h]

theorem ruralDivisions_aux_headStep (v : Fin k → Fin u) (S : Set (Fin k)) (j : Fin k) :
    ruralDivisions_aux_heads v S (j.val+1) =
      if j ∈ S then Function.update (ruralDivisions_aux_heads v S j.val) (v j) (j.val+1)
      else ruralDivisions_aux_heads v S j.val := by
  ext x
  by_cases eq : x = v j
  · subst x
    by_cases h : j ∈ S <;> simp [ruralDivisions_aux_heads,ruralDivisions_aux_occStep,h,
      ruralDivisions_aux_link]
  by_cases h : j ∈ S <;>
    simp [ruralDivisions_aux_heads,ruralDivisions_aux_occStep,eq,Ne.symm eq,h]

theorem ruralDivisions_aux_linkStep (v : Fin k → Fin u) (S : Set (Fin k)) (j : Fin k) :
    ruralDivisions_aux_links v S (j.val+1) =
      Function.update (ruralDivisions_aux_links v S j.val) j
        (ruralDivisions_aux_heads v S j.val (v j)) := by
  ext i
  by_cases eq : i = j
  · subst i; simp [ruralDivisions_aux_links]
  have h := mt Fin.ext eq
  simp [ruralDivisions_aux_links,eq,show i.val < j.val + 1 ↔ i.val < j.val by omega]

private theorem ruralDivisions_aux_occTail {i : Fin k} {l : List (Fin k)} (d : ℕ)
    (h : ruralDivisions_aux_occ v S x d = i :: l) :
    i ∈ S ∧ v i = x ∧ l = ruralDivisions_aux_occ v S x i.val ∧
      ruralDivisions_aux_links v S k i = ruralDivisions_aux_link l := by
  have mem : i ∈ ruralDivisions_aux_occ v S x d := h.symm ▸ List.mem_cons_self
  obtain ⟨active,hi⟩ := of_decide_eq_true (List.mem_filter.mp mem).2
  have tail : l = ruralDivisions_aux_occ v S x i.val := by
    clear mem
    induction d with
    | zero => simp [ruralDivisions_aux_occ] at h
    | succ d ih =>
      by_cases lt : d < k
      · rw [ruralDivisions_aux_occStep v S x ⟨d,lt⟩] at h
        split at h
        · obtain ⟨eq,rfl⟩ := List.cons.inj h
          rw [← eq]
        exact ih h
      have eq : ruralDivisions_aux_occ v S x (d+1) = ruralDivisions_aux_occ v S x d := by
        simp [ruralDivisions_aux_occ,List.take_of_length_le (l := List.finRange k)
          (by simp; omega : (List.finRange k).length ≤ d+1),
          List.take_of_length_le (l := List.finRange k) (by simp; omega : (List.finRange k).length ≤ d)]
      rw [eq] at h
      exact ih h
  exact ⟨active,hi,tail,by simp [ruralDivisions_aux_links,ruralDivisions_aux_heads,hi,tail]⟩

end

/- Hopcroft and Tarjan, Lemma 3. Use a single auxiliary root with
one arc to every vertex. Its children start searches in the distinct
components, including isolated vertices. -/
section

variable {u k : ℕ} (e : Fin k → Fin u × Fin u) (S : Set (Fin k))

theorem ruralDivisions_aux_occDrop {v : Fin k → Fin u} {x : Fin u} {i : Fin k}
    {l : List (Fin k)} (d t : ℕ) (h : (ruralDivisions_aux_occ v S x t).drop d = i::l) :
    v i = x ∧ ruralDivisions_aux_links v S k i = ruralDivisions_aux_link l := by
  induction t generalizing d with
  | zero => simp [ruralDivisions_aux_occ] at h
  | succ t ih =>
    by_cases lt : t < k
    · cases d with
      | zero =>
        rw [List.drop_zero] at h
        have u := ruralDivisions_aux_occTail (t+1) h
        exact ⟨u.2.1,u.2.2.2⟩
      | succ d =>
        rw [ruralDivisions_aux_occStep v S x ⟨t,lt⟩] at h
        split at h
        · exact ih _ h
        exact ih _ h
    have eq : ruralDivisions_aux_occ v S x (t+1) = ruralDivisions_aux_occ v S x t := by
      unfold ruralDivisions_aux_occ
      rw [List.take_of_length_le (by rw [List.length_finRange]; omega : (List.finRange k).length ≤ t+1),
        List.take_of_length_le (by rw [List.length_finRange]; omega : (List.finRange k).length ≤ t)]
    rw [eq] at h
    exact ih _ h

end

/- Hopcroft and Tarjan, Lemma 3. Discovery numbers start at one.
An exit stores the largest number in the completed subtree. -/

/- Operations on explicit vectors of bits and indices. The bounds in
Time include copying all entries of a vector when an entry changes. -/
section

open GroupSFM.Machine (Small)

variable {Ω Δ : Type} {G : ruralDivisions_aux_env Ω} {W : ruralDivisions_aux_env Δ}
    {x y z : Ω → Value} {n m : Ω → ℕ} {f g : Ω → Bool}
    {v : ∀ i, Fin (n i) → Value} {P : Ω → Prop}

def ruralDivisions_aux_P (G : ruralDivisions_aux_env Ω) (x : Ω → Value) :=
  ∃ s, LocalWork G x s

theorem LocalWork.poly {s : Ω → ℕ} (h : LocalWork G x s) :
    ruralDivisions_aux_P G x := ⟨_,h⟩

theorem ruralDivisions_aux_P.size (h : ruralDivisions_aux_P G x) :
    Time G.N (fun i ↦ (x i).words) := h.choose_spec.size

private theorem ruralDivisions_aux_P.count (h : ruralDivisions_aux_P G (fun i ↦ .idx (n i))) :
    Time G.N n := h.choose_spec.count

theorem ruralDivisions_aux_P.congr (h : ruralDivisions_aux_P G x)
    (eq : ∀ i, x i = y i) : ruralDivisions_aux_P G y := funext eq ▸ h

theorem ruralDivisions_aux_P.pull {π : Δ → Ω} (h : ruralDivisions_aux_P G x)
    (l : LocalLift W G π) : ruralDivisions_aux_P W (fun i ↦ x (π i)) :=
  (h.choose_spec.pull l).poly

theorem ruralDivisions_aux_P.pair (h : ruralDivisions_aux_P G x)
    (k : ruralDivisions_aux_P G y) : ruralDivisions_aux_P G (fun i ↦ .pair (x i) (y i)) :=
  ((h.choose_spec.cost (t := fun i ↦ max (h.choose i) (k.choose i)) (fun _ ↦ le_max_left _ _)).pair
    (k.choose_spec.cost (fun _ ↦ le_max_right _ _))).poly

theorem ruralDivisions_aux_P.fst
    (h : ruralDivisions_aux_P G (fun i ↦ .pair (x i) (y i))) : ruralDivisions_aux_P G x :=
  h.choose_spec.fst.poly

theorem ruralDivisions_aux_P.snd
    (h : ruralDivisions_aux_P G (fun i ↦ .pair (x i) (y i))) : ruralDivisions_aux_P G y :=
  h.choose_spec.snd.poly

theorem ruralDivisions_aux_P.len
    (h : ruralDivisions_aux_P G (fun i ↦ .vec (n i) (v i))) :
    ruralDivisions_aux_P G (fun i ↦ .idx (n i)) := h.choose_spec.len.poly

theorem ruralDivisions_aux_P.get {j : ∀ i, Fin (n i)}
    (h : ruralDivisions_aux_P G (fun i ↦ .vec (n i) (v i)))
    (k : ruralDivisions_aux_P G (fun i ↦ .idx (j i).val)) :
    ruralDivisions_aux_P G (fun i ↦ v i (j i)) :=
  ((h.choose_spec.cost (t := fun i ↦ max (h.choose i) (k.choose i)) (fun _ ↦ le_max_left _ _)).get
    (j := j) (k.choose_spec.cost (fun _ ↦ le_max_right _ _))).poly

theorem ruralDivisions_aux_P.add (h : ruralDivisions_aux_P G (fun i ↦ .idx (n i)))
    (k : ruralDivisions_aux_P G (fun i ↦ .idx (m i))) :
    ruralDivisions_aux_P G (fun i ↦ .idx (n i + m i)) :=
  ((h.choose_spec.cost (t := fun i ↦ max (h.choose i) (k.choose i)) (fun _ ↦ le_max_left _ _)).add
    (k.choose_spec.cost (fun _ ↦ le_max_right _ _))).poly

theorem ruralDivisions_aux_P.sub (h : ruralDivisions_aux_P G (fun i ↦ .idx (n i)))
    (k : ruralDivisions_aux_P G (fun i ↦ .idx (m i))) :
    ruralDivisions_aux_P G (fun i ↦ .idx (n i - m i)) :=
  ((h.choose_spec.cost (t := fun i ↦ max (h.choose i) (k.choose i)) (fun _ ↦ le_max_left _ _)).sub
    (k.choose_spec.cost (fun _ ↦ le_max_right _ _))).poly

theorem ruralDivisions_aux_P.eqIdx (h : ruralDivisions_aux_P G (fun i ↦ .idx (n i)))
    (k : ruralDivisions_aux_P G (fun i ↦ .idx (m i))) :
    ruralDivisions_aux_P G (fun i ↦ .bit (decide (n i = m i))) :=
  ((h.choose_spec.cost (t := fun i ↦ max (h.choose i) (k.choose i)) (fun _ ↦ le_max_left _ _)).eqIdx
    (k.choose_spec.cost (fun _ ↦ le_max_right _ _))).poly

theorem ruralDivisions_aux_P.lt (h : ruralDivisions_aux_P G (fun i ↦ .idx (n i)))
    (k : ruralDivisions_aux_P G (fun i ↦ .idx (m i))) :
    ruralDivisions_aux_P G (fun i ↦ .bit (decide (n i < m i))) :=
  ((h.choose_spec.cost (t := fun i ↦ max (h.choose i) (k.choose i)) (fun _ ↦ le_max_left _ _)).lt
    (k.choose_spec.cost (fun _ ↦ le_max_right _ _))).poly

theorem ruralDivisions_aux_P.chooseBit (h : ruralDivisions_aux_P G (fun i ↦ .bit (f i)))
    (k : ruralDivisions_aux_P G x) (l : ruralDivisions_aux_P G y) :
    ruralDivisions_aux_P G (fun i ↦ if f i then x i else y i) := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := k
  obtain ⟨c,hc⟩ := l
  exact ((ha.cost (t := fun i ↦ a i+b i+c i) (by intro; omega)).choose
    (hb.cost (by intro; omega)) (hc.cost (by intro; omega))).poly

end

section

open GroupSFM.Machine (Small)

variable {Ω Δ : Type} {G : ruralDivisions_aux_env Ω} {W : ruralDivisions_aux_env Δ}
    {x y : Ω → Value} {n : Ω → ℕ} {v : ∀ i, Fin (n i) → Value} {P : Ω → Prop}

private theorem ruralDivisions_aux_P.share (h : ruralDivisions_aux_P G x)
    (body : ∀ W : ruralDivisions_aux_env Ω, LocalLift W G id →
      LocalWork W x → ruralDivisions_aux_P W y) :
    ruralDivisions_aux_P G y := by
  obtain ⟨W,l,r,en,es⟩ := localExtend G id x h.size
  obtain ⟨a,b⟩ := body W l r
  obtain ⟨s,p⟩ := h
  refine ⟨fun i ↦ s i+a i,(p.cost (fun _ ↦ Nat.le_add_right ..)).share ?_⟩
  intro D k d
  have w : LocalLift D W id := ⟨k.dim.trans en.symm,
    (k.src.pair d).congr fun i ↦ (es i).symm⟩
  exact (b.pull w).cost fun i ↦ Nat.le_add_left ..

theorem ruralDivisions_aux_P.tab (h : ruralDivisions_aux_P G (fun i ↦ .idx (n i)))
    (body : ∀ W : ruralDivisions_aux_env (Steps n), LocalLift W G Sigma.fst →
      ruralDivisions_aux_P W (fun i ↦ .idx i.2.val) → ruralDivisions_aux_P W (fun i ↦ v i.1 i.2)) :
    ruralDivisions_aux_P G (fun i ↦ .vec (n i) (v i)) := by
  apply h.share
  intro D k d
  obtain ⟨W,l,r,en,es⟩ := localExtend D (@Sigma.fst Ω (fun i ↦ Fin (n i)))
    (fun i ↦ .idx i.2.val) ((d.count.pull Sigma.fst).mono fun i ↦ i.2.isLt)
  have lift : LocalLift W G Sigma.fst :=
    ⟨l.dim.trans (congrArg (fun f ↦ fun i : Steps n ↦ f i.1) k.dim),k.src.pull l⟩
  obtain ⟨a,b⟩ := body W lift r.poly
  refine ⟨fun i ↦ ∑ j : Fin (n i), (a ⟨i,j⟩ + 1), d.tab (d := a) (fun i ↦ Nat.le_succ _) ?_⟩
  intro U g idx
  have w : LocalLift U W id := ⟨g.dim.trans en.symm,
    (g.src.pair idx).congr fun i ↦ (es i).symm⟩
  exact b.pull w

theorem ruralDivisions_aux_P.loop {a : Ω → ℕ → Value}
    (h : ruralDivisions_aux_P G (fun i ↦ .idx (n i)))
    (init : ruralDivisions_aux_P G (fun i ↦ a i 0))
    (store : Time (fun i : Steps n ↦ G.N i.1) (fun i ↦ (a i.1 i.2.val).words))
    (body : ∀ W : ruralDivisions_aux_env (Steps n), LocalLift W G Sigma.fst →
      ruralDivisions_aux_P W (fun i ↦ .idx i.2.val) → ruralDivisions_aux_P W (fun i ↦ a i.1 i.2.val) →
      ruralDivisions_aux_P W (fun i ↦ a i.1 (i.2.val+1))) :
    ruralDivisions_aux_P G (fun i ↦ a i (n i)) := by
  apply (h.pair init).share
  intro D k d
  have room : Time (fun i : Steps n ↦ D.N i.1) (fun i ↦ (a i.1 i.2.val).words) := by
    rw [k.dim]; exact store
  obtain ⟨W,l,r,en,es⟩ := localExtend D (@Sigma.fst Ω (fun i ↦ Fin (n i)))
    (fun i ↦ .pair (.idx i.2.val) (a i.1 i.2.val))
    ((((d.fst.count.pull Sigma.fst).mono (x:=fun i : Steps n ↦ i.2.val + 1) fun i ↦ i.2.isLt).add
      room).add (.const 1))
  have lift : LocalLift W G Sigma.fst :=
    ⟨l.dim.trans (congrArg (fun f ↦ fun i : Steps n ↦ f i.1) k.dim),k.src.pull l⟩
  obtain ⟨t,b⟩ := body W lift r.fst.poly r.snd.poly
  refine ⟨fun i ↦ ∑ j : Fin (n i), (t ⟨i,j⟩ + 1),
    d.fst.loop (a := a) (d := t) d.snd room (fun i ↦ Nat.le_succ _) ?_⟩
  intro U g idx data
  have w : LocalLift U W id := ⟨g.dim.trans en.symm,
    (g.src.pair (idx.pair data)).congr fun i ↦ (es i).symm⟩
  exact b.pull w

theorem ruralDivisions_aux_P.branch [DecidablePred P]
    (test : ruralDivisions_aux_P G (fun i ↦ .bit (decide (P i))))
    (yes : ∀ W : ruralDivisions_aux_env {i // P i}, LocalLift W G Subtype.val →
      ruralDivisions_aux_P W (fun i ↦ x i.1))
    (no : ∀ W : ruralDivisions_aux_env {i // ¬ P i}, LocalLift W G Subtype.val →
      ruralDivisions_aux_P W (fun i ↦ x i.1)) :
    ruralDivisions_aux_P G x := by
  obtain ⟨a,b⟩ := yes _ (ruralDivisions_aux_restrictEnv G P)
  obtain ⟨c,d⟩ := no _ (ruralDivisions_aux_restrictEnv G _)
  obtain ⟨t,p⟩ := test
  let f (i) := if h : P i then a ⟨i,h⟩ else c ⟨i,h⟩
  refine ⟨fun i ↦ t i + f i, (p.cost (fun _ ↦ Nat.le_add_right ..)).branch ?_ ?_⟩
  · intro W l
    have w : LocalLift W (ruralDivisions_aux_subenv G P) id := ⟨l.dim,l.src⟩
    exact (b.pull w).cost fun i ↦ by simp [f,i.property]
  intro W l
  have w : LocalLift W (ruralDivisions_aux_subenv G (fun i ↦ ¬P i)) id :=
    ⟨l.dim,l.src⟩
  exact (d.pull w).cost fun i ↦ by simp [f,i.property]

end

section

variable {Ω : Type} {G : ruralDivisions_aux_env Ω}
    {W : Ω → Type} {code : ∀ i, W i → Value} {l : ∀ i, List (W i)} {a : ∀ i, W i}

theorem ruralDivisions_aux_P.nat (unit : ruralDivisions_aux_P G (fun _ ↦ .idx 1))
    (n : ℕ) : ruralDivisions_aux_P G (fun _ ↦ .idx n) := by
  induction n with
  | zero => exact unit.sub unit
  | succ n ih => exact ih.add unit

end

/- Simulate the bounded random-access computation in Appendix A. The
simulation stores an index vector, copies it on a write, and freezes
the configuration on reaching the instruction after the program. -/
section

open GraphRAM
open GroupSFM.Machine (Small)

variable {Ω : Type} {G : ruralDivisions_aux_env Ω} {n a b pc : Ω → ℕ}
    {M : Ω → ℕ → ℕ}

theorem ruralDivisions_aux_P.mul (h : ruralDivisions_aux_P G (fun i ↦ .idx (a i)))
    (k : ruralDivisions_aux_P G (fun i ↦ .idx (b i))) :
    ruralDivisions_aux_P G (fun i ↦ .idx (a i * b i)) := by
  let x i := Value.pair (.idx (a i)) (.idx (b i))
  let y i := Value.idx (a i * b i)
  have w := (h.pair k).size
  have v : Time G.N (fun i ↦ (y i).words) := (h.count.mul k.count).add (.const 1)
  obtain ⟨s,p,t,c,time,growth,ex⟩ := h.pair k
  refine ⟨s,.comp p (.code (.rational (.prim .mul))),fun i ↦ (t i).join (.step (x i) (y i)),
    c+1,(time.add (((w.add v).add (.const 1)).pow 2)).add (.const 1),?_,fun i ↦ ?_⟩
  · intro track
    exact (growth track).mono fun i ↦ by simp [Cost.join,Cost.step,x,y,Value.width]
  obtain ⟨run,z,l,op,le⟩ := ex i
  refine ⟨.comp run (.code (.rational (.prim rfl))),by simp [Cost.join,z,Cost.step],
    _,.comp op (.prim rfl),?_⟩
  rw [add_mul,one_mul]; omega

private def ruralDivisions_aux_ramVector (n : ℕ) (M : ℕ → ℕ) : Value :=
  .vec n fun i ↦ .idx (M i.val)

private def ruralDivisions_aux_configuration (n : ℕ) (q : ℕ × (ℕ → ℕ)) :=
  Value.pair (.idx q.1) (ruralDivisions_aux_ramVector n q.2)

private theorem ruralDivisions_aux_P.load
    (data : ruralDivisions_aux_P G (fun i ↦ ruralDivisions_aux_ramVector (n i) (M i)))
    (address : ruralDivisions_aux_P G (fun i ↦ .idx (a i))) (valid : ∀ i, a i < n i) :
    ruralDivisions_aux_P G (fun i ↦ .idx (M i (a i))) := by
  unfold ruralDivisions_aux_ramVector at data
  exact data.get (j := fun i ↦ ⟨a i,valid i⟩) address

private theorem ruralDivisions_aux_P.store
    (data : ruralDivisions_aux_P G (fun i ↦ ruralDivisions_aux_ramVector (n i) (M i)))
    (address : ruralDivisions_aux_P G (fun i ↦ .idx (a i)))
    (val : ruralDivisions_aux_P G (fun i ↦ .idx (b i))) :
    ruralDivisions_aux_P G (fun i ↦ ruralDivisions_aux_ramVector (n i)
      (Function.update (M i) (a i) (b i))) := by
  unfold ruralDivisions_aux_ramVector at data ⊢
  apply data.len.tab
  intro H l idx
  exact ((idx.eqIdx (address.pull l)).chooseBit (val.pull l)
    ((data.pull l).get (j := fun i ↦ i.2) idx)).congr fun i ↦ by
      by_cases e : i.2.val = a i.1 <;> simp [e]

private def ruralDivisions_aux_direct : Instruction → ℕ
  | .one d => d
  | .load d x | .store d x | .branchLT d x _ => max d x
  | .add d x y | .sub d x y | .mul d x y => max d (max x y)

private theorem ruralDivisions_aux_P.instruction
    (unit : ruralDivisions_aux_P G (fun _ ↦ .idx 1))
    (counter : ruralDivisions_aux_P G (fun i ↦ .idx (pc i)))
    (data : ruralDivisions_aux_P G (fun i ↦ ruralDivisions_aux_ramVector (n i) (M i)))
    (range : ∀ i j, M i j < n i) (op : Instruction)
    (direct : ∀ i, ruralDivisions_aux_direct op < n i) :
    ruralDivisions_aux_P G (fun i ↦ ruralDivisions_aux_configuration (n i)
      (step (pc i) (M i) op)) := by
  have read (j : ℕ) (le : j ≤ ruralDivisions_aux_direct op) :=
    data.load (unit.nat j) (fun i ↦ le.trans_lt (direct i))
  have next := counter.add unit
  cases op with
  | one d => exact next.pair (data.store (unit.nat d) unit)
  | load d x =>
    exact next.pair (data.store (unit.nat d)
      (data.load (read x (le_max_right _ _)) (fun i ↦ range i x)))
  | store d x =>
    exact next.pair (data.store (read d (le_max_left _ _)) (read x (le_max_right _ _)))
  | add d x y =>
    exact next.pair (data.store (unit.nat d)
      ((read x (by simp [ruralDivisions_aux_direct])).add (read y (by simp [ruralDivisions_aux_direct]))))
  | sub d x y =>
    exact next.pair (data.store (unit.nat d)
      ((read x (by simp [ruralDivisions_aux_direct])).sub (read y (by simp [ruralDivisions_aux_direct]))))
  | mul d x y =>
    exact next.pair (data.store (unit.nat d)
      ((read x (by simp [ruralDivisions_aux_direct])).mul (read y (by simp [ruralDivisions_aux_direct]))))
  | branchLT x y target =>
    have test := (read x (le_max_left _ _)).lt (read y (le_max_right _ _))
    exact ((test.chooseBit (unit.nat target) next).pair data).congr fun i ↦ by
      by_cases e : M i x < M i y <;> simp [ruralDivisions_aux_configuration,step,e]

end

section

open GraphRAM
open GroupSFM.Machine (Small)

variable {Ω : Type} {G : ruralDivisions_aux_env Ω} {n a b pc : Ω → ℕ}
    {M : Ω → ℕ → ℕ}

private def ruralDivisions_aux_dispatch (code : List Instruction) (a pc : ℕ) (M : ℕ → ℕ) :=
  match code[a]? with
  | some op => step pc M op
  | none => (pc,M)

private theorem ruralDivisions_aux_P.dispatch
    (unit : ruralDivisions_aux_P G (fun _ ↦ .idx 1))
    (counter : ruralDivisions_aux_P G (fun i ↦ .idx (pc i)))
    (data : ruralDivisions_aux_P G (fun i ↦ ruralDivisions_aux_ramVector (n i) (M i)))
    (range : ∀ i j, M i j < n i) (code : List Instruction)
    (direct : ∀ op ∈ code, ∀ i, ruralDivisions_aux_direct op < n i)
    (pointer : ruralDivisions_aux_P G (fun i ↦ .idx (a i))) :
    ruralDivisions_aux_P G (fun i ↦ ruralDivisions_aux_configuration (n i)
      (ruralDivisions_aux_dispatch code (a i) (pc i) (M i))) := by
  induction code generalizing a with
  | nil => exact (counter.pair data).congr fun i ↦ by simp [ruralDivisions_aux_dispatch,
      ruralDivisions_aux_configuration]
  | cons op code ih =>
    have yes := unit.instruction counter data range op (direct _ List.mem_cons_self)
    have no := ih (fun v h ↦ direct _ (List.mem_cons_of_mem _ h)) (pointer.sub unit)
    exact ((pointer.eqIdx (unit.nat 0)).chooseBit yes no).congr fun i ↦ by
      cases a i <;> simp [ruralDivisions_aux_dispatch]

private theorem ruralDivisions_aux_P.padSource {src : Ω → List ℕ}
    (unit : ruralDivisions_aux_P G (fun _ ↦ .idx 1))
    (size : ruralDivisions_aux_P G (fun i ↦ .idx (n i)))
    (data : ruralDivisions_aux_P G (fun i ↦ Value.ofList Value.idx (src i))) :
    ruralDivisions_aux_P G (fun i ↦ ruralDivisions_aux_ramVector (n i)
      (fun j ↦ (((src i).length :: src i)[j]?).getD 0)) := by
  unfold ruralDivisions_aux_ramVector
  unfold Value.ofList at data
  apply size.tab
  intro H l idx
  apply ruralDivisions_aux_P.branch (P := fun j ↦ j.2.val = 0)
    (idx.eqIdx ((unit.nat 0).pull l))
  · intro J k
    exact (data.len.pull (l.trans k)).congr fun j ↦ by simp [j.property,comp_apply]
  intro J k
  let π := fun j : {j : Steps n // ¬ j.2.val = 0} ↦ j.val.1
  let r := fun j : {j : Steps n // ¬ j.2.val = 0} ↦ j.val.2.val - 1
  have rem (j : {j : Steps n // ¬ j.2.val = 0}) : j.val.2.val = r j + 1 :=
    (Nat.sub_add_cancel (Nat.pos_of_ne_zero j.property)).symm
  have pos : ruralDivisions_aux_P J (fun j ↦ .idx (r j)) :=
    (idx.pull k).sub (unit.pull (l.trans k))
  apply ruralDivisions_aux_P.branch (P := fun j ↦ r j < (src (π j)).length)
    (pos.lt (data.len.pull (l.trans k)))
  · intro K g
    exact ((data.pull ((l.trans k).trans g)).get (j := fun j ↦ ⟨r j.val,j.property⟩)
      (pos.pull (π := Subtype.val) g)).congr fun j ↦ by
        change Value.idx _ = .idx ((((src (π j.val)).length :: src (π j.val))[j.val.val.2.val]?).getD 0)
        rw [rem j.val,List.getElem?_cons_succ,List.getElem?_eq_getElem j.property]
        rfl
  intro K g
  exact (unit.nat 0 |>.pull ((l.trans k).trans g)).congr fun j ↦ by
    change Value.idx 0 = .idx ((((src (π j.val)).length :: src (π j.val))[j.val.val.2.val]?).getD 0)
    rw [rem j.val,List.getElem?_cons_succ,List.getElem?_eq_none (le_of_not_gt j.property)]
    rfl

private theorem ruralDivisions_aux_P.trimOutput {dst : Ω → List ℕ}
    (unit : ruralDivisions_aux_P G (fun _ ↦ .idx 1))
    (data : ruralDivisions_aux_P G (fun i ↦ ruralDivisions_aux_ramVector (n i) (M i)))
    (range : ∀ i j, M i j < n i)
    (len : ∀ i, M i 0 = (dst i).length)
    (out : ∀ i, ∀ j : Fin (dst i).length, M i (j.val+1) = (dst i).get j) :
    ruralDivisions_aux_P G (fun i ↦ Value.ofList Value.idx (dst i)) := by
  have size : ruralDivisions_aux_P G (fun i ↦ .idx (dst i).length) :=
    (data.load (unit.nat 0) (fun i ↦ Nat.zero_lt_of_lt (range i 0))).congr
      fun i ↦ congrArg _ (len i)
  unfold Value.ofList
  apply size.tab
  intro H l j
  exact ((data.pull l).load (j.add (unit.pull l)) (fun i ↦
    lt_of_le_of_lt i.2.isLt (show (dst i.1).length < n i.1 by rw [← len]; exact range i.1 0))).congr fun i ↦
      congrArg _ (out _ _)

private theorem ruralDivisions_aux_ramWords (n lim pc : ℕ) (M : ℕ → ℕ)
    (bound : ∀ j, M j ≤ lim) :
    (ruralDivisions_aux_configuration n (pc,M)).words ≤
      pc+1 + (n*(lim+1)+n+1)+1 := by
  simp only [ruralDivisions_aux_configuration,ruralDivisions_aux_ramVector,Value.words]
  gcongr
  simpa using Finset.sum_le_sum (s := Finset.univ)
    (fun j : Fin n ↦ fun _ ↦ Nat.add_le_add_right (bound j.val) 1)

end

section

open GraphRAM
open GroupSFM.Machine (Small)

variable {Ω : Type} {G : ruralDivisions_aux_env Ω} {time limit : Ω → ℕ}

theorem ruralDivisions_aux_P.simulate {input out : Ω → Value}
    (unit : ruralDivisions_aux_P G (fun _ ↦ .idx 1))
    (timeCode : ruralDivisions_aux_P G (fun i ↦ .idx (time i)))
    (limitCode : ruralDivisions_aux_P G (fun i ↦ .idx (limit i)))
    (source : ∀ src : Ω → List ℕ, (∀ i, GraphRAM.Layout (input i) (src i)) →
      ruralDivisions_aux_P G (fun i ↦ Value.ofList Value.idx (src i)))
    (code : List Instruction)
    (run : ∀ i, GraphRAM.Exec code (time i) (limit i) (input i) (out i)) :
    ∃ dst : Ω → List ℕ, (∀ i, GraphRAM.Layout (out i) (dst i)) ∧
      ruralDivisions_aux_P G (fun i ↦ Value.ofList Value.idx (dst i)) := by
  unfold GraphRAM.Exec at run
  choose src dst t pc mem ins outs stop start initial transition halt cells len terms using run
  let room := code.toFinset.sup ruralDivisions_aux_direct
  let n (i) := limit i + room + 1
  have capacity : ruralDivisions_aux_P G (fun i ↦ .idx (n i)) :=
    (limitCode.add (unit.nat room)).add unit
  have addr (op) (h : op ∈ code) (i) : ruralDivisions_aux_direct op < n i :=
    Nat.lt_succ_of_le (le_trans (Finset.le_sup (f := ruralDivisions_aux_direct)
      (List.mem_toFinset.mpr h)) (Nat.le_add_left room _))
  have safe (i) (d : ℕ) (j) : mem i (min d (t i)) j < n i :=
    Nat.lt_succ_of_le ((cells i _ (min_le_right ..) j).trans (Nat.le_add_right _ _))
  have index (i) (d) (le : d ≤ t i) : pc i d ≤ code.length := by
    rcases le.eq_or_lt with rfl|lt
    · exact (halt i).le
    obtain ⟨op,h,_⟩ := transition i d lt
    by_contra! bad
    rw [List.getElem?_eq_none bad.le] at h
    contradiction
  let conf i d := (pc i (min d (t i)),mem i (min d (t i)))
  let state i d := ruralDivisions_aux_configuration (n i) (conf i d)
  have stepEq (i d) :
      ruralDivisions_aux_dispatch code (conf i d).1 (conf i d).1 (conf i d).2 = conf i (d+1) := by
    by_cases h : d < t i
    · obtain ⟨op,eq,next⟩ := transition i d h
      simp only [conf,min_eq_left h.le,min_eq_left (Nat.succ_le_of_lt h),ruralDivisions_aux_dispatch,eq,next]
    have le := le_of_not_gt h
    simp [conf,min_eq_right le,min_eq_right (le.trans (Nat.le_succ d)),
      ruralDivisions_aux_dispatch,halt i]
  have init : ruralDivisions_aux_P G (fun i ↦ state i 0) :=
    ((unit.nat 0).pair (unit.padSource capacity (source src ins))).congr fun i ↦ by
      simp only [state,conf,Nat.zero_min,ruralDivisions_aux_configuration,start i]
      rw [show mem i 0 = _ from funext (initial i)]
  have size : Time G.N (fun i ↦ code.length+1 + (n i*(limit i+1)+n i+1)+1) :=
    ((Small.const (code.length+1)).add
      (((capacity.count.mul (limitCode.count.add (.const 1))).add capacity.count).add (.const 1))).add
      (.const 1)
  have done : ruralDivisions_aux_P G (fun i ↦ state i (time i)) := by
    apply timeCode.loop (a := state) init
    · apply (size.pull Sigma.fst).mono
      intro j
      have le := index j.1 _ (min_le_right j.2.val (t j.1))
      exact (ruralDivisions_aux_ramWords _ _ _ _ (cells j.1 _ (min_le_right j.2.val (t j.1)))).trans
        (by gcongr)
    intro H l _ data
    change ruralDivisions_aux_P H (fun j ↦ .pair (.idx (conf j.1 j.2.val).1)
      (ruralDivisions_aux_ramVector (n j.1) (conf j.1 j.2.val).2)) at data
    exact ((unit.pull l).dispatch data.fst data.snd
      (fun i ↦ safe i.1 i.2.val) code (fun op h i ↦ addr op h i.1) data.fst).congr
      fun j ↦ congrArg _ (stepEq j.1 j.2.val)
  simp only [state,conf,ruralDivisions_aux_configuration,min_eq_right (stop _)] at done
  refine ⟨dst,outs,unit.trimOutput done.snd ?_ len terms⟩
  exact fun i j ↦ Nat.lt_succ_of_le ((cells i _ le_rfl j).trans (Nat.le_add_right _ _))

end

/-- Every primitive and every execution of a loop body in the operation
count is paid for by the corresponding word charge. -/
theorem ruralDivisions_aux_opTime {p x a y} (ops : Operations p x a y) :
    ∀ {t z}, p.Exec x t z → a ≤ t.time ∧ y = z := by
  change OperationCount none p x a y at ops
  generalize hm : (none : Option (Value → Cost → Value → Prop)) = mode at ops
  induction ops with
  | instruction | ask | control => cases hm
  | prim r =>
    intro t z he
    cases he with | code h =>
      obtain ⟨rfl,rfl⟩ := (IExec.rational (.prim r)).deterministic h
      exact ⟨by simp only [Cost.step]; exact Nat.one_le_pow _ _ (Nat.succ_pos _),rfl⟩
  | divide r =>
    intro t z he
    cases he with | code h =>
      obtain ⟨rfl,rfl⟩ := r.deterministic h
      cases r
      exact ⟨by simp only [Cost.step]; exact Nat.one_le_pow _ _ (Nat.succ_pos _),rfl⟩
  | pair _ _ ih jh =>
    have ih := @ih hm
    have jh := @jh hm
    intro t z he
    cases he with | pair l r =>
      obtain ⟨a,rfl⟩ := ih l
      obtain ⟨b,rfl⟩ := jh r
      exact ⟨by simp only [Cost.pair,Cost.join]; omega,rfl⟩
  | comp _ _ ih jh =>
    have ih := @ih hm
    have jh := @jh hm
    intro t z he
    cases he with | comp l r =>
      obtain ⟨a,rfl⟩ := ih l
      obtain ⟨b,rfl⟩ := jh r
      exact ⟨by simp only [Cost.join]; omega,rfl⟩
  | branch _ _ ih jh =>
    have ih := @ih hm
    have jh := @jh hm
    intro t z he
    cases he with
    | branchT l r =>
      obtain ⟨a,eq⟩ := ih l
      cases eq
      obtain ⟨b,rfl⟩ := jh r
      exact ⟨by simp only [Cost.join]; omega,rfl⟩
    | branchF l r =>
      obtain ⟨a,eq⟩ := ih l
      cases eq
      obtain ⟨b,rfl⟩ := jh r
      exact ⟨by simp only [Cost.join]; omega,rfl⟩
  | tab _ _ ih jh =>
    have ih := @ih hm
    intro t z he
    cases he with | tab l r =>
      obtain ⟨a,eq⟩ := ih l
      cases eq
      cases funext fun i ↦ (jh i hm (r i)).2
      have b := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ (jh i hm (r i)).1
      exact ⟨by simp only [Cost.join,Cost.many]; omega,rfl⟩
  | @loop _ p q r x n a b y c _ _ _ ih jh kh =>
    have ih := @ih hm
    have jh := @jh hm
    intro t z he
    cases he with | @loop _ _ _ _ _ _ m d w l u v =>
      obtain ⟨a',eq⟩ := ih l
      cases eq
      obtain ⟨b',e⟩ := jh u
      have rows : ∀ i ≤ n, y i = w i := by
        intro i hi
        induction i with
        | zero => exact e
        | succ i h =>
          have hv := v ⟨i,hi⟩
          simp only [← h (by omega)] at hv
          exact (kh ⟨i,hi⟩ hm hv).2
      have hc : ∑ i, c i ≤ ∑ i, (d i).time := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hv := v i
        rw [← rows i i.isLt.le] at hv
        exact (kh i hm hv).1
      exact ⟨by simp only [Cost.join,Cost.many]; omega,rows n le_rfl⟩
  | stop _ ih =>
    have ih := @ih hm
    intro t z he
    cases he with | @whileLoop _ _ n _ _ _ _ tests _ stop =>
      cases n with
      | zero =>
        have h := (ih stop).1
        exact ⟨by simp only [Cost.join]; omega,rfl⟩
      | succ n => cases (ih (tests 0)).2
  | @step _ p q x y z a b c _ _ _ ih jh kh =>
    have ih := @ih hm
    have jh := @jh hm
    have kh := @kh hm
    intro t w he
    cases he with | @whileLoop _ _ n last v u d tests steps exit =>
      cases n with
      | zero => cases (ih exit).2
      | succ n =>
        have h := (ih (tests 0)).1
        obtain ⟨k,eq⟩ := jh (steps 0)
        let rest : Cost := (Cost.many fun i : Fin n ↦ (u i.succ).join (d i.succ)).join last
        have tail : Program.Exec (.whileLoop p q) y rest (v (n+1)) := by
          rw [eq]
          exact .whileLoop (n := n) (y := fun j ↦ v (j+1))
            (a := fun i ↦ u i.succ) (b := fun i ↦ d i.succ)
            (fun i ↦ tests i.succ) (fun i ↦ steps i.succ) exit
        obtain ⟨r,ans⟩ := kh tail
        refine ⟨?_,ans⟩
        simp only [rest,Cost.join,Cost.many] at r ⊢
        rw [Fin.sum_univ_succ]
        have le := Nat.pow_le_pow_left (show n+1 ≤ n+1+1 from Nat.le_succ _) 2
        omega

/- The flat representation is used only at the input and output of a
RAM run. A vector of indices is sufficient for all intermediate tapes. -/
def ruralDivisions_aux_tape (l : List ℕ) := Value.ofList Value.idx l

private theorem ruralDivisions_aux_tapeWords (l : List ℕ) :
    (ruralDivisions_aux_tape l).words = (l.map fun i ↦ i+1).sum + l.length + 1 := by
  simp only [ruralDivisions_aux_tape,Value.ofList,Value.words]
  have h := List.sum_ofFn (f := fun i : Fin l.length ↦ l.get i + 1)
  have e := congrArg (List.map fun x : ℕ ↦ x+1) (List.ofFn_get l)
  rw [List.map_ofFn] at e
  rw [← h,← e]
  rfl

private theorem ruralDivisions_aux_tapeAppend (a b : List ℕ) :
    (ruralDivisions_aux_tape (a++b)).words + 1 =
      (ruralDivisions_aux_tape a).words + (ruralDivisions_aux_tape b).words := by
  simp only [ruralDivisions_aux_tapeWords,List.map_append,List.sum_append,List.length_append]
  omega

theorem ruralDivisions_aux_tapePart (a b c : List ℕ) :
    (ruralDivisions_aux_tape b).words ≤ (ruralDivisions_aux_tape (a++b++c)).words := by
  have ab := ruralDivisions_aux_tapeAppend a b
  have abc := ruralDivisions_aux_tapeAppend (a++b) c
  have ha : 0 < (ruralDivisions_aux_tape a).words := by rw [ruralDivisions_aux_tapeWords]; omega
  have hc : 0 < (ruralDivisions_aux_tape c).words := by rw [ruralDivisions_aux_tapeWords]; omega
  omega

section

variable {Ω : Type} {G : ruralDivisions_aux_env Ω}
    {l r : Ω → List ℕ} {n : Ω → ℕ}

private theorem ruralDivisions_aux_P.tapeLen
    (data : ruralDivisions_aux_P G (fun i ↦ ruralDivisions_aux_tape (l i))) :
    ruralDivisions_aux_P G (fun i ↦ .idx (l i).length) := by
  unfold ruralDivisions_aux_tape Value.ofList at data
  exact data.len

private theorem ruralDivisions_aux_P.letter {j : ∀ i, Fin (l i).length}
    (data : ruralDivisions_aux_P G (fun i ↦ ruralDivisions_aux_tape (l i)))
    (index : ruralDivisions_aux_P G (fun i ↦ .idx (j i).val)) :
    ruralDivisions_aux_P G (fun i ↦ .idx ((l i).get (j i))) := by
  unfold ruralDivisions_aux_tape Value.ofList at data
  exact data.get (j := j) index

private theorem ruralDivisions_aux_P.emptyTape (one : ruralDivisions_aux_P G (fun _ ↦ .idx 1)) :
    ruralDivisions_aux_P G (fun _ ↦ ruralDivisions_aux_tape []) := by
  unfold ruralDivisions_aux_tape Value.ofList
  apply (one.nat 0).tab
  intro H k j
  exact j.congr fun i ↦ Fin.elim0 i.2

private theorem ruralDivisions_aux_P.writeFirst (one : ruralDivisions_aux_P G (fun _ ↦ .idx 1))
    (x : ruralDivisions_aux_P G (fun i ↦ .idx (n i)))
    (data : ruralDivisions_aux_P G (fun i ↦ ruralDivisions_aux_tape (l i))) :
    ruralDivisions_aux_P G (fun i ↦ ruralDivisions_aux_tape (n i :: l i)) := by
  unfold ruralDivisions_aux_tape Value.ofList
  apply (data.tapeLen.add one).tab
  intro H k j
  apply ruralDivisions_aux_P.branch (P := fun i ↦ i.2.val = 0) (j.eqIdx ((one.nat 0).pull k))
  · intro W f
    exact (x.pull (k.trans f)).congr fun i ↦ by simp [i.property,comp_apply]
  intro W f
  exact ((data.pull (k.trans f)).letter
    (j := fun i ↦ ⟨i.val.2.val-1,by
      have lo := i.property
      have hi : i.val.2.val < (l i.val.1).length + 1 := i.val.2.isLt
      simp only [comp_apply]
      omega⟩) ((j.pull f).sub (one.pull (k.trans f)))).congr fun i ↦ by
    simp [List.get_eq_getElem,List.getElem_cons,i.property,comp_apply]

private theorem ruralDivisions_aux_P.append
    (a : ruralDivisions_aux_P G (fun i ↦ ruralDivisions_aux_tape (l i)))
    (b : ruralDivisions_aux_P G (fun i ↦ ruralDivisions_aux_tape (r i))) :
    ruralDivisions_aux_P G (fun i ↦ ruralDivisions_aux_tape (l i ++ r i)) := by
  have size : ruralDivisions_aux_P G (fun i ↦ .idx (l i ++ r i).length) :=
    (a.tapeLen.add b.tapeLen).congr fun i ↦ by simp
  unfold ruralDivisions_aux_tape Value.ofList
  apply size.tab
  intro H k j
  apply ruralDivisions_aux_P.branch (P := fun i ↦ i.2.val < (l i.1).length)
    (j.lt (a.tapeLen.pull k))
  · intro W f
    exact ((a.pull (k.trans f)).letter (j := fun i ↦ ⟨i.val.2.val,i.property⟩)
      (j.pull f)).congr fun i ↦ by simp [List.getElem_append_left i.property,comp_apply]
  intro W f
  exact ((b.pull (k.trans f)).letter (j := fun i ↦ ⟨i.val.2.val - (l i.val.1).length,by
    have h := i.val.2.isLt
    simp only [List.length_append] at h
    have := i.property
    simp only [comp_apply]
    omega⟩) ((j.pull f).sub (a.tapeLen.pull (k.trans f)))).congr fun i ↦ by
      simp [List.getElem_append_right (le_of_not_gt i.property),comp_apply]

theorem ruralDivisions_aux_P.readFirst (one : ruralDivisions_aux_P G (fun _ ↦ .idx 1))
    (data : ruralDivisions_aux_P G (fun i ↦ ruralDivisions_aux_tape (n i :: l i))) :
    ruralDivisions_aux_P G (fun i ↦ .idx (n i)) ∧
    ruralDivisions_aux_P G (fun i ↦ ruralDivisions_aux_tape (l i)) := by
  refine ⟨data.letter (l := fun i ↦ n i :: l i) (j := fun i ↦ ⟨0,Nat.succ_pos _⟩) (one.nat 0),?_⟩
  have size : ruralDivisions_aux_P G (fun i ↦ .idx (l i).length) :=
    (data.tapeLen.sub one).congr fun i ↦ by simp
  unfold ruralDivisions_aux_tape Value.ofList
  apply size.tab
  intro H k j
  exact ((data.pull k).letter (l := fun i ↦ n i.1 :: l i.1)
        (j := fun i ↦ ⟨i.2.val+1,Nat.succ_lt_succ i.2.isLt⟩) (j.add (one.pull k))).congr
          fun i ↦ by simp

end

section

open GroupSFM.Machine (Small)

variable {Ω : Type} {G : ruralDivisions_aux_env Ω} {x y : Ω → Value}
    {n : Ω → ℕ} {v : ∀ i, Fin (n i) → Value}

theorem ruralDivisions_aux_uniqueLayout {x : Value} {a b : List ℕ}
    (left : GraphRAM.Layout x a) (right : GraphRAM.Layout x b) : a = b := by
  induction left generalizing b with
  | bit | idx => cases right; rfl
  | pair l r ih jh =>
    cases right with
    | pair l' r' => rw [ih l',jh r']
  | vec h ih =>
    cases right with
    | vec h' => rw [funext fun i ↦ ih i (h' i)]

private theorem ruralDivisions_aux_tapeBound {n : ℕ} (a : Fin n → List ℕ) (k : ℕ) :
    (ruralDivisions_aux_tape ((List.ofFn a).take k).flatten).words ≤
      (∑ i, (ruralDivisions_aux_tape (a i)).words) + 1 := by
  have step : ∀ l : List (List ℕ), (ruralDivisions_aux_tape l.flatten).words ≤
      (l.map fun x ↦ (ruralDivisions_aux_tape x).words).sum + 1 := by
    intro l
    induction l with
    | nil => simp [ruralDivisions_aux_tapeWords]
    | cons x l ih =>
      have h := ruralDivisions_aux_tapeAppend x l.flatten
      simp only [List.flatten_cons,List.map_cons,List.sum_cons]
      omega
  have h := ruralDivisions_aux_tapePart [] ((List.ofFn a).take k).flatten
    ((List.ofFn a).drop k).flatten
  rw [List.nil_append,← List.flatten_append,List.take_append_drop] at h
  refine h.trans ((step _).trans ?_)
  simp [List.map_ofFn,List.sum_ofFn,Function.comp_def]

/-- A computed flat array together with its decoding theorem. -/
def ruralDivisions_aux_encoded (G : ruralDivisions_aux_env Ω) (x : Ω → Value) :=
  ∃ a : Ω → List ℕ, (∀ i, GraphRAM.Layout (x i) (a i)) ∧
    ruralDivisions_aux_P G (fun i ↦ ruralDivisions_aux_tape (a i))

theorem ruralDivisions_aux_encoded.spec {a : Ω → List ℕ}
    (data : ruralDivisions_aux_encoded G x) (h : ∀ i, GraphRAM.Layout (x i) (a i)) :
    ruralDivisions_aux_P G (fun i ↦ Value.ofList Value.idx (a i)) := by
  obtain ⟨l,good,run⟩ := data
  exact run.congr fun i ↦ congrArg ruralDivisions_aux_tape (ruralDivisions_aux_uniqueLayout (good i) (h i))

theorem ruralDivisions_aux_P.encodeIndex (one : ruralDivisions_aux_P G (fun _ ↦ .idx 1))
    (h : ruralDivisions_aux_P G (fun i ↦ .idx (n i))) :
    ruralDivisions_aux_encoded G (fun i ↦ .idx (n i)) :=
  ⟨fun i ↦ [2,n i],fun _ ↦ .idx _,one.writeFirst (one.nat 2) (one.writeFirst h one.emptyTape)⟩

theorem ruralDivisions_aux_encoded.pair (h : ruralDivisions_aux_encoded G x)
    (k : ruralDivisions_aux_encoded G y) (one : ruralDivisions_aux_P G (fun _ ↦ .idx 1)) :
    ruralDivisions_aux_encoded G (fun i ↦ .pair (x i) (y i)) := by
  obtain ⟨a,ha,ca⟩ := h
  obtain ⟨b,hb,cb⟩ := k
  exact ⟨fun i ↦ 3 :: (a i ++ b i),fun i ↦ .pair (ha i) (hb i),
    one.writeFirst (one.nat 3) (ca.append cb)⟩

theorem ruralDivisions_aux_P.encodeVector (one : ruralDivisions_aux_P G (fun _ ↦ .idx 1))
    (h : ruralDivisions_aux_P G (fun i ↦ .idx (n i)))
    (body : ∀ W : ruralDivisions_aux_env (Steps n), LocalLift W G Sigma.fst →
      ruralDivisions_aux_P W (fun i ↦ .idx i.2.val) →
      ruralDivisions_aux_encoded W (fun i ↦ v i.1 i.2)) :
    ruralDivisions_aux_encoded G (fun i ↦ .vec (n i) (v i)) := by
  obtain ⟨W,l,r,en,es⟩ := localExtend G (@Sigma.fst Ω (fun i ↦ Fin (n i)))
    (fun i ↦ .idx i.2.val) ((h.count.pull Sigma.fst).mono fun i ↦ i.2.isLt)
  obtain ⟨a,layout,letters⟩ := body W l r.poly
  let rows i (j : Fin (n i)) := a ⟨i,j⟩
  let state i k := ruralDivisions_aux_tape ((List.ofFn (rows i)).take k).flatten
  have run : ruralDivisions_aux_P G (fun i ↦ state i (n i)) := by
    apply h.loop (a := state) (by simpa [state] using one.emptyTape)
    · have time := letters.size
      rw [en] at time
      have sum : Time G.N (fun i ↦ ∑ j : Fin (n i), (ruralDivisions_aux_tape (rows i j)).words) :=
        Small.sum (f := fun i j ↦ (ruralDivisions_aux_tape (rows i j)).words) time h.count
      exact ((sum.add (.const 1)).pull Sigma.fst).mono fun i ↦
        ruralDivisions_aux_tapeBound (rows i.1) i.2.val
    intro H lift idx data
    apply idx.share
    intro U k idx'
    have lift' : LocalLift U W id :=
      ⟨k.dim.trans (lift.dim.trans en.symm),((lift.src.pull k).pair idx').congr fun i ↦ (es i).symm⟩
    unfold state at data
    exact ((data.pull k).append (letters.pull lift')).congr fun i ↦ by
      simp [state,List.take_succ_eq_append_getElem (show i.2.val < (List.ofFn (rows i.1)).length by simp),
        List.flatten_append,rows]
  refine ⟨fun i ↦ 4 :: n i :: (List.ofFn (rows i)).flatten,
    fun i ↦ .vec (a := rows i) (fun j ↦ layout ⟨i,j⟩),?_⟩
  exact one.writeFirst (one.nat 4) (one.writeFirst h (run.congr fun i ↦ by
    simp [state,List.take_of_length_le (show (List.ofFn (rows i)).length ≤ n i by simp)]))

end
end
end Disk
end GroupOptimization.DeltaModularIP
end
