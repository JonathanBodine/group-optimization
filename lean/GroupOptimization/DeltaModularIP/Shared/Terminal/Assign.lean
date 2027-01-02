import GroupOptimization.DeltaModularIP.Shared.Relations.GroupNested

/-! # A modular clique with no small nonspanning cut -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Terminal

open Finset Matrix Module Binary Function Clique Relations Block
open scoped Classical

variable {E M V R : Type}

def only (S : Set E) : Space E := center ⊤ Sᶜ

def Rigid (A : Space E) (g : Bits E →ₗ[ZMod 2] Bits R) :=
  ∀ S : Set E, A ⊔ only S ≠ ⊤ →
    3 ≤ finrank (ZMod 2) (((A ⊔ only S) ⊓ only Sᶜ).map g)

def terminal (M V : Type) : Bits M →ₗ[ZMod 2] Bits (M ⊕ V) where
  toFun z := Sum.elim z 0
  map_add' _ _ := by ext (_|_) <;> simp
  map_smul' _ _ := by ext (_|_) <;> simp

def Renders (A : Space E) (f : Bits E →ₗ[ZMod 2] Bits M)
    (h : Bits E →ₗ[ZMod 2] Bits (M ⊕ V)) :=
  ∀ x z, h x = terminal M V z ↔ x ∈ A ∧ f x = z

def Simple (z : Bits M) := z = 0 ∨ ∃ a b, z = pair a b

/-- The missing complete list at the terminals is understood to be
adjoined. A test holds those columns together on the S side. -/
def GraphicCore : Prop :=
  ∀ {E M R : Type} [Fintype E] [Fintype M] [Fintype R]
    (A : Space E) (f : Bits E →ₗ[ZMod 2] Bits M) (g : Bits E →ₗ[ZMod 2] Bits R),
    4 ≤ Fintype.card M → Pair.Mapping A f → LinearMap.ker g = A ⊓ LinearMap.ker f →
    Rigid A g → ∃ (V : Type) (_ : Fintype V)
      (h : Bits E →ₗ[ZMod 2] Bits (M ⊕ V)),
      Renders A f h ∧ ∀ e, Simple (h (Pi.single e 1))

end GroupOptimization.DeltaModularIP.Shared.Terminal

end

/-! # Representing a finite column set relative to the public subspace -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Terminal

open Finset Matrix Module Binary Function Clique Relations Block
open scoped Classical

variable {K : Type} [AddCommGroup K] [Module (ZMod 2) K]
    {E M V : Type} {S X Y : Set K} {Q B : Submodule (ZMod 2) K}
    {t : K →ₗ[ZMod 2] Bits M} {x y : K}

abbrev lin (S : Set K) := Submodule.span (ZMod 2) S

def whole (S : Set K) (Q : Submodule (ZMod 2) K) := Q ⊔ lin S

def boundary (X Y : Set K) (Q : Submodule (ZMod 2) K) := lin X ⊓ whole Y Q

def Strong (S : Set K) (Q : Submodule (ZMod 2) K) :=
  ∀ X ⊆ S, whole (S \ X) Q ≠ whole S Q →
    3 ≤ finrank (ZMod 2) (boundary X (S \ X) Q)

def Traces (S : Set K) (Q : Submodule (ZMod 2) K) (t : K →ₗ[ZMod 2] Bits M) :=
  ∀ X ⊆ S, Generated ((lin X ⊓ Q).map t)

def even (M : Type) [Fintype M] : Space M :=
  LinearMap.ker (parity Set.univ)

structure Public [Fintype M] (Q : Submodule (ZMod 2) K)
    (t : K →ₗ[ZMod 2] Bits M) : Prop where
  large : 4 ≤ Fintype.card M
  inj : Set.InjOn t (Q : Set K)
  full : Q.map t = even M

def Drawing (S : Set K) (Q : Submodule (ZMod 2) K) (t : K →ₗ[ZMod 2] Bits M) :=
  ∃ (V : Type) (_ : Fintype V) (h : K →ₗ[ZMod 2] Bits (M ⊕ V)),
    Set.InjOn h (whole S Q : Set K) ∧ (∀ x ∈ Q, h x = terminal M V (t x)) ∧
      ∀ x ∈ S, Simple (h x)

def Ambient : Prop :=
  ∀ {K : Type} [AddCommGroup K] [Module (ZMod 2) K] [Fintype K] {M : Type} [Fintype M]
    (S : Set K) (Q : Submodule (ZMod 2) K) (t : K →ₗ[ZMod 2] Bits M),
    Public Q t → Traces S Q t → Strong S Q → Drawing S Q t

end GroupOptimization.DeltaModularIP.Shared.Terminal

end

/-! # Changing from the relation presentation to the column presentation -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Terminal

open Finset Matrix Module Binary Function Clique Relations Block
open scoped Classical

variable {K : Type} [AddCommGroup K] [Module (ZMod 2) K]
    {E M V : Type} {S X Y : Set K} {Q B : Submodule (ZMod 2) K}
    {t : K →ₗ[ZMod 2] Bits M} {x y : K}

def columns (m : Bits E →ₗ[ZMod 2] K) : Set K := Set.range fun e ↦ m (Pi.single e 1)

structure Encodes (A : Space E) (f : Bits E →ₗ[ZMod 2] Bits M)
    (Q : Submodule (ZMod 2) K) (t : K →ₗ[ZMod 2] Bits M)
    (m : Bits E →ₗ[ZMod 2] K) : Prop where
  mem : ∀ x, m x ∈ Q ↔ x ∈ A
  read : ∀ x ∈ A, t (m x) = f x
  ker : LinearMap.ker m = A ⊓ LinearMap.ker f

end GroupOptimization.DeltaModularIP.Shared.Terminal

end

/-! # Encoding a relation by columns

The quotient coordinate records membership in the original space.
The other coordinate records the prescribed terminal reading.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Terminal

open Relations
open scoped Classical

theorem encode :
    open Finset Matrix Module Binary Function Clique Block in
    ∀ {E M : Type} [Fintype E] [Fintype M] (A : Space E) (f : Bits E →ₗ[ZMod 2] Bits M),
      4 ≤ Fintype.card M → Pair.Mapping A f →
        ∃ (K : Type) (_ : AddCommGroup K) (_ : Module (ZMod 2) K) (_ : Fintype K)
          (Q : Submodule (ZMod 2) K) (t : K →ₗ[ZMod 2] Bits M) (m : Bits E →ₗ[ZMod 2] K),
          Public Q t ∧ Encodes A f Q t m := by
  intro E M _ _ A f large pair
  let K := Bits M × (Bits E ⧸ A)
  let Q : Submodule (ZMod 2) K := (even M).prod ⊥
  let t : K →ₗ[ZMod 2] Bits M := LinearMap.fst _ _ _
  let m : Bits E →ₗ[ZMod 2] K := f.prod A.mkQ
  have public_mem (x : K) : x ∈ Q ↔ x.1 ∈ even M ∧ x.2 = 0 := Iff.rfl
  refine ⟨K,inferInstance,inferInstance,Fintype.ofFinite _,Q,t,m,
    ⟨large,?_,?_⟩,⟨?_,fun _ _ ↦ rfl,?_⟩⟩
  · intro x hx y hy eq
    exact Prod.ext eq (((public_mem x).mp hx).2.trans ((public_mem y).mp hy).2.symm)
  · ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ((public_mem x).mp hx).1
    intro hz
    exact ⟨(z,0),(public_mem _).mpr ⟨hz,rfl⟩,rfl⟩
  · intro x
    rw [public_mem]
    change f x ∈ even M ∧ A.mkQ x = 0 ↔ x ∈ A
    rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
    refine ⟨And.right,fun hx ↦ ⟨LinearMap.mem_ker.mpr ?_,hx⟩⟩
    simpa [parity] using pair.1 x hx
  ext x
  rw [LinearMap.mem_ker,Submodule.mem_inf,LinearMap.mem_ker]
  change (f x,A.mkQ x) = (0,0) ↔ _
  rw [Prod.mk.injEq,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero,and_comm]

end GroupOptimization.DeltaModularIP.Shared.Terminal

/-! # A family of intersecting pairs of rank at least three is a star

A pair avoiding one endpoint of a fixed pair must use the other.
If both endpoints can be avoided, the three resulting pairs form a
triangle. Every pair meeting all three is supported on that triangle.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Terminal

open Relations Module Function
open scoped Classical

namespace Star

variable {M : Type} {a b : M} {x : Bits M}

theorem end_at (h : Simple x) (ha : a ∈ support x) : ∃ c, x = pair c a := by
  rcases h with rfl|⟨u,v,rfl⟩
  · exact (ha rfl).elim
  rcases mem_pair.mp ha with ⟨rfl,_⟩|⟨rfl,_⟩
  · exact ⟨v,add_comm ..⟩
  exact ⟨u,rfl⟩

theorem meets [Fintype M] (ne : a ≠ b) (nz : x ≠ 0) (h : Simple (x + pair a b)) :
    a ∈ support x ∨ b ∈ support x := by
  by_contra! avoid
  have za : x a = 0 := not_ne_iff.mp avoid.1
  have zb : x b = 0 := not_ne_iff.mp avoid.2
  have sub : support (pair a b) ⊆ support (x + pair a b) := by
    rw [support_pair ne]
    rintro i (rfl|rfl)
    · simp [mem_support,za,pair,ne]
    · simp [mem_support,zb,pair,ne.symm]
  have le : (support (x + pair a b)).ncard ≤ 2 := by
    rcases h with eq|⟨u,v,eq⟩
    · simp [eq]
    by_cases uv : u = v
    · simp [eq,uv,self_pair]
    rw [eq,support_pair uv,Set.ncard_pair uv]
  have eq := Set.eq_of_subset_of_ncard_le sub (by rwa [support_pair ne,Set.ncard_pair ne])
  exact nz (add_right_cancel ((bits_equal eq).symm.trans (zero_add _).symm))

theorem rank_le [Fintype M] {D : Set (Bits M)} (one : ∀ x ∈ D, Simple x)
    (S : Set M) (size : S.ncard ≤ 3) (sub : ∀ x ∈ D, support x ⊆ S) :
    finrank (ZMod 2) (lin D) ≤ 2 := by
  have bound : lin D ≤ Pair.onSet (even M) S := by
    apply Submodule.span_le.mpr
    intro x hx
    refine Pair.mem_onSet.mpr ⟨LinearMap.mem_ker.mpr ?_,sub x hx⟩
    rcases one x hx with rfl|⟨u,v,rfl⟩
    · exact map_zero _
    exact parity_pair_zero.mpr (by simp)
  refine (Submodule.finrank_mono bound).trans
    (((Pair.supported_onSet (even M) S).finrank_even_le ?_).trans ?_)
  · intro x hx
    have hz : parity Set.univ x = 0 := LinearMap.mem_ker.mp (Pair.mem_onSet.mp hx).1
    simpa [parity] using hz
  rw [Nat.card_coe_set_eq]
  omega

end Star

theorem star {M : Type} [Fintype M] (D : Set (Bits M)) (one : ∀ x ∈ D, Simple x)
    (two : ∀ x ∈ D, ∀ y ∈ D, Simple (x+y)) (big : 3 ≤ finrank (ZMod 2) (lin D)) :
    ∃ c : M, ∀ x ∈ D, ∃ a, x = pair a c := by
  have exists_pair : ∃ x ∈ D, x ≠ 0 := by
    by_contra! zero
    have low := Star.rank_le one ∅ (by simp) (fun x hx ↦ by simp [zero x hx])
    omega
  obtain ⟨x,hx,nz⟩ := exists_pair
  obtain ⟨a,b,rfl⟩ := (one x hx).resolve_left nz
  have ab : a ≠ b := by rintro rfl; exact nz (self_pair _)
  by_contra! fail
  have miss (i : M) : ∃ y ∈ D, y ≠ 0 ∧ i ∉ support y := by
    obtain ⟨y,hy,no⟩ := fail i
    exact ⟨y,hy,fun h ↦ no i (h.trans (self_pair _).symm),fun hit ↦
      (Star.end_at (one _ hy) hit).elim fun c hc ↦ no c hc⟩
  obtain ⟨y,hy,ny,ya⟩ := miss a
  obtain ⟨z,hz,nz,zb⟩ := miss b
  have yb := (Star.meets ab ny (two _ hy _ hx)).resolve_left ya
  have za := (Star.meets ab nz (two _ hz _ hx)).resolve_right zb
  obtain ⟨c,rfl⟩ := Star.end_at (one _ hy) yb
  have cb : c ≠ b := by rintro rfl; exact ny (self_pair _)
  have ca : c ≠ a := by rintro rfl; exact ya (mem_pair.mpr (.inl ⟨rfl,cb⟩))
  have zc := (Star.meets cb nz (two _ hz _ hy)).resolve_right zb
  obtain ⟨d,rfl⟩ := Star.end_at (one _ hz) za
  have cd : c = d := (mem_pair.mp zc).elim And.left (fun h ↦ (ca h.1).elim)
  subst d
  have small : ({c,a,b} : Set M).ncard ≤ 3 :=
    (Set.ncard_insert_le ..).trans (by rw [Set.ncard_pair ab])
  have low : finrank (ZMod 2) (lin D) ≤ 2 := by
    apply Star.rank_le one _ small
    intro w hw m hm
    obtain ⟨l,rfl⟩ := Star.end_at (one _ hw) hm
    have n : pair l m ≠ 0 := fun eq ↦ hm (congrFun eq m)
    have p := Star.meets ab n (two _ hw _ hx)
    have q := Star.meets cb n (two _ hw _ hy)
    have r := Star.meets ca n (two _ hw _ hz)
    simp only [mem_pair,Set.mem_insert_iff,Set.mem_singleton_iff] at p q r ⊢
    grind
  omega

end GroupOptimization.DeltaModularIP.Shared.Terminal

/-! # A component seeing an entire interface and every simultaneous reading -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Terminal

open Finset Matrix Module Binary Function Clique Relations Block
open scoped Classical

variable {K : Type} [AddCommGroup K] [Module (ZMod 2) K]
    {E M V : Type} {S X Y : Set K} {Q B : Submodule (ZMod 2) K}
    {t : K →ₗ[ZMod 2] Bits M} {x y : K}

def IsLine (X : Set K) (B : Submodule (ZMod 2) K) (x : K) :=
  ∃ D ⊆ X, lin D ⊓ B = lin {x}

end GroupOptimization.DeltaModularIP.Shared.Terminal

end

/-! # Order three separations with the terminal clique on one side -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Terminal

open Finset Matrix Module Binary Function Clique Relations Block
open scoped Classical

variable {K : Type} [AddCommGroup K] [Module (ZMod 2) K]
    {E M V : Type} {S X Y : Set K} {Q B : Submodule (ZMod 2) K}
    {t : K →ₗ[ZMod 2] Bits M} {x y : K}

structure Split [Fintype K] (S X Y : Set K) (Q B : Submodule (ZMod 2) K) : Prop where
  sub : X ⊆ S
  rest : Y = S \ X
  meet : B = boundary X Y Q
  rank : finrank (ZMod 2) B = 3
  left : lin X ≠ whole S Q
  right : whole Y Q ≠ whole S Q

end GroupOptimization.DeltaModularIP.Shared.Terminal

end

/-! # A rank-three clique on its active coordinates -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Terminal

open Finset Matrix Module Binary Function Clique Relations Block
open scoped Classical

def liveBits {M : Type} (H : Space M) : Set M := {a | ∃ x ∈ H, x a ≠ 0}

end GroupOptimization.DeltaModularIP.Shared.Terminal

end

/-! # Even words on the active terminals

Restriction to active coordinates preserves rank. If every pair occurs,
the pairs with a fixed endpoint already span the whole even space.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Terminal

open Relations Binary Function Finset Module
open scoped Classical

theorem finrank_even (M : Type) [Fintype M] [Nonempty M] :
    finrank (ZMod 2) (even M) + 1 = Fintype.card M := by
  obtain ⟨a⟩ := ‹Nonempty M›
  let p := parity (Set.univ : Set M)
  have full : LinearMap.range p = ⊤ := by
    apply top_unique
    intro t _
    exact ⟨Pi.single a t,by simp [p,parity_single]⟩
  have eq := p.finrank_range_add_finrank_ker
  rw [full,finrank_top,finrank_self,add_comm] at eq
  exact eq.trans (finrank_pi (R := ZMod 2) (ι := M))

theorem even_le_of_pairs {M : Type} [Fintype M] [Nonempty M] {U : Space M}
    (pairs : ∀ a b, pair a b ∈ U) : even M ≤ U := by
  obtain ⟨a⟩ := ‹Nonempty M›
  intro x hx
  have zero : ∑ m, x m = 0 := by
    have h : parity Set.univ x = 0 := LinearMap.mem_ker.mp hx
    simpa [parity] using h
  have eq : ∑ m, x m • pair m a = x := by
    simp only [pair,smul_add,sum_add_distrib,← sum_smul,zero,zero_smul,add_zero]
    funext j
    rw [Finset.sum_apply,sum_eq_single_of_mem j (mem_univ _)]
    · simp
    intro m _ ne
    rw [Pi.smul_apply,Pi.single_eq_of_ne ne.symm,smul_zero]
  exact eq ▸ U.sum_mem fun m _ ↦ U.smul_mem _ (pairs m a)

theorem fourActive :
    open Matrix Clique Block in
    ∀ {M : Type} [Fintype M] (H : Space M), H ≤ even M → finrank (ZMod 2) H = 3 →
      (∀ a ∈ liveBits H, ∀ b ∈ liveBits H, pair a b ∈ H) →
        (liveBits H).ncard = 4 ∧ H.map (restrictCoords (ZMod 2) (liveBits H)) = even ↥(liveBits H) := by
  intro M _ H sub rank pairs
  have ne : H ≠ ⊥ := by
    intro eq
    rw [eq,finrank_bot] at rank
    contradiction
  obtain ⟨x,hx,nx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ne
  obtain ⟨a,ha⟩ := Function.ne_iff.mp nx
  have : Nonempty ↥(liveBits H) := ⟨⟨a,x,hx,ha⟩⟩
  let f := restrictCoords (ZMod 2) (liveBits H)
  have inj : Injective (f.domRestrict H) := by
    intro u v eq
    apply Subtype.ext
    funext m
    by_cases hm : m ∈ liveBits H
    · exact congrFun eq ⟨m,hm⟩
    have zero (y : H) : y.val m = 0 := by_contra fun nz ↦ hm ⟨y,y.property,nz⟩
    rw [zero,zero]
  have full : H.map f = even ↥(liveBits H) := by
    apply le_antisymm
    · rintro _ ⟨y,hy,rfl⟩
      apply LinearMap.mem_ker.mpr
      have zero : parity Set.univ y = 0 := LinearMap.mem_ker.mp (sub hy)
      have eq : ∑ i, f y i = ∑ m, y m := by
        refine Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _ ?_ (fun _ ↦ rfl)
        intro m hm
        exact by_contra fun nz ↦ hm ⟨⟨m,y,hy,nz⟩,rfl⟩
      change parity Set.univ (f y) = 0
      simpa [parity,eq] using zero
    apply even_le_of_pairs
    intro i j
    refine ⟨_,pairs _ i.property _ j.property,?_⟩
    funext m
    simp [f,pair,Pi.single_apply,Subtype.ext_iff]
  refine ⟨?_,full⟩
  have dim := LinearMap.finrank_range_of_inj inj
  rw [LinearMap.range_domRestrict,full,rank] at dim
  rw [← Nat.card_coe_set_eq,Nat.card_eq_fintype_card,← finrank_even,dim]

end GroupOptimization.DeltaModularIP.Shared.Terminal

/-! # Every order-three boundary away from the public clique carries its own four-terminal clique -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Terminal

open Finset Matrix Module Binary Function Clique Relations Block
open scoped Classical

variable {K : Type} [AddCommGroup K] [Module (ZMod 2) K]
    {E M V : Type} {S X Y : Set K} {Q B : Submodule (ZMod 2) K}
    {t : K →ₗ[ZMod 2] Bits M} {x y : K}

structure Interface [Fintype M] (X : Set K) (B : Submodule (ZMod 2) K)
    (t : K →ₗ[ZMod 2] Bits M) : Prop where
  card : Fintype.card M = 4
  pub : Public B t
  traces : Traces X B t
  strong : Strong X B
  lines : ∀ x ∈ B, Simple (t x) → IsLine X B x

end GroupOptimization.DeltaModularIP.Shared.Terminal

end

/-! # The four independent points outside a rank-four separation -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Terminal

open Finset Matrix Module Binary Function Clique Relations Block
open scoped Classical

variable {K : Type} [AddCommGroup K] [Module (ZMod 2) K]
    {E M V : Type} {S X Y : Set K} {Q B : Submodule (ZMod 2) K}
    {t : K →ₗ[ZMod 2] Bits M} {x y : K}
    {H : Submodule (ZMod 2) K} {T : Set K}

def outside (S : Set K) (H : Submodule (ZMod 2) K) := S \ (H : Set K)

def Sums (T : Set K) (x : K) := ∃ a ∈ T, ∃ b ∈ T, x = a+b

structure Spokes [Fintype K] (S : Set K) (Q H : Submodule (ZMod 2) K) : Prop where
  public_le : Q ≤ H
  sub : H ≤ whole S Q
  hyper : finrank (ZMod 2) (whole S Q) = finrank (ZMod 2) H + 1
  card : (outside S H).ncard = 4
  rank : finrank (ZMod 2) (lin (outside S H)) = 4
  pairs : ∀ x ∈ S, x ∈ H → x ∈ lin (outside S H) → Sums (outside S H) x

end GroupOptimization.DeltaModularIP.Shared.Terminal

end

/-! # Detecting order-three cuts by deleting a column -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Terminal

open Finset Matrix Module Binary Function Clique Relations Block
open scoped Classical

variable {K : Type} [AddCommGroup K] [Module (ZMod 2) K]
    {E M V : Type} {S X Y : Set K} {Q B : Submodule (ZMod 2) K}
    {t : K →ₗ[ZMod 2] Bits M} {x y : K}
    {H : Submodule (ZMod 2) K} {T : Set K}

def rk (U : Submodule (ZMod 2) K) := finrank (ZMod 2) U

structure Fails (S : Set K) (Q : Submodule (ZMod 2) K) (X Y : Set K) : Prop where
  sub : X ⊆ S
  rest : Y = S \ X
  gap : whole Y Q ≠ whole S Q
  low : rk (boundary X Y Q) ≤ 2

def ProperTriple (S : Set K) (Q : Submodule (ZMod 2) K) (X Y : Set K) : Prop :=
  rk (boundary X Y Q) = 2 ∧ rk (lin X) = 3 ∧ (outside S (whole Y Q)).ncard = 3

def Weak (S : Set K) (Q : Submodule (ZMod 2) K) :=
  ∀ X Y, Fails S Q X Y → ProperTriple S Q X Y

def Short [Fintype K] (S : Set K) (Q : Submodule (ZMod 2) K) :=
  ∀ X Y B, Split S X Y Q B → rk (lin X) = 4

end GroupOptimization.DeltaModularIP.Shared.Terminal

end

/-! # Rank bookkeeping for restoring a deleted column -/

namespace GroupOptimization.DeltaModularIP.Shared.Terminal.Deletion

open Module

variable {K : Type} [AddCommGroup K] [Module (ZMod 2) K] [Fintype K]
    {S X Y : Set K} {Q : Submodule (ZMod 2) K}

omit [Fintype K] in
theorem singleton (x : K) : rk (lin {x}) ≤ 1 := by
  unfold rk lin
  by_cases zero : x = 0
  · rw [Submodule.span_singleton_eq_bot.mpr zero,finrank_bot]
    exact Nat.zero_le _
  exact (finrank_span_singleton zero).le

theorem join_one (x : K) (V : Submodule (ZMod 2) K) :
    rk (lin {x} ⊔ V) ≤ rk V + 1 := by
  have le := singleton x
  have dim := Submodule.finrank_sup_add_finrank_inf_eq (lin {x}) V
  unfold rk at *
  omega

theorem left (x : K) (X : Set K) : rk (lin (insert x X)) ≤ rk (lin X) + 1 := by
  rw [← Set.singleton_union,lin,Submodule.span_union]
  exact join_one x _

theorem right (x : K) (Y : Set K) (Q : Submodule (ZMod 2) K) :
    rk (whole (insert x Y) Q) ≤ rk (whole Y Q) + 1 := by
  rw [← Set.singleton_union,whole,lin,Submodule.span_union,sup_left_comm]
  exact join_one x _

theorem cut (Q : Submodule (ZMod 2) K) (sub : X ⊆ S) (rest : Y = S \ X) :
    rk (whole S Q) + rk (boundary X Y Q) = rk (lin X) + rk (whole Y Q) := by
  have eq : lin X ⊔ whole Y Q = whole S Q := by
    rw [whole,sup_left_comm,lin,lin,← Submodule.span_union,rest,Set.union_sdiff_cancel sub]
    rfl
  rw [← eq]
  exact Submodule.finrank_sup_add_finrank_inf_eq _ _

theorem restore (str : Strong S Q) (sub : X ⊆ S) (rest : Y = S \ X)
    (small : rk (lin X) + rk (whole Y Q) ≤ rk (whole S Q) + 3)
    (proper : rk (lin X) < rk (whole S Q)) (gap : whole Y Q ≠ whole S Q) :
    ∃ U V B, Split S U V Q B := by
  refine ⟨X,Y,boundary X Y Q,sub,rest,rfl,?_,fun eq ↦ proper.ne (congrArg rk eq),gap⟩
  have upper := cut Q sub rest
  subst Y
  have lower : 3 ≤ rk (boundary X (S \ X) Q) := str X sub gap
  change rk (boundary X (S \ X) Q) = 3
  omega

end GroupOptimization.DeltaModularIP.Shared.Terminal.Deletion

/-! # Restoring a deleted column to obtain an order-three split

Deletion preserves rank by the singleton test. If strong connectivity
fails after deletion, the sum of the two shore ranks exceeds total rank
by at most two. At total rank at least five one shore has room for an
additional column without spanning. Restore the column on that shore.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Terminal

theorem deleteRank :
    open Finset Matrix Module Binary Function Clique Relations Block in
    open scoped Classical in
    ∀ {K : Type} [AddCommGroup K] [Module (ZMod 2) K] [Fintype K]
      (S : Set K) (Q : Submodule (ZMod 2) K) (x : K),
      Strong S Q → x ∈ S → whole (S \ {x}) Q = whole S Q := by
  intro K _ _ _ S Q x strong hx
  by_contra gap
  have bound := strong {x} (Set.singleton_subset_iff.mpr hx) gap
  have one : rk (boundary {x} (S \ {x}) Q) ≤ 1 :=
    (Submodule.finrank_mono (show boundary {x} (S \ {x}) Q ≤ lin {x} from inf_le_left)).trans
      (Deletion.singleton x)
  exact (by decide : ¬ 3 ≤ (1 : ℕ)) (bound.trans one)

theorem deleteSplit :
    open Finset Matrix Module Binary Function Clique Relations Block in
    open scoped Classical in
    ∀ {K : Type} [AddCommGroup K] [Module (ZMod 2) K] [Fintype K]
      (S : Set K) (Q : Submodule (ZMod 2) K) (x : K),
      Strong S Q → 3 ≤ rk Q → 5 ≤ rk (whole S Q) → x ∈ S → ¬ Strong (S \ {x}) Q →
        ∃ X Y B, Split S X Y Q B := by
  intro K _ _ _ S Q x strong pub large hx fail
  have preserved := deleteRank S Q x strong hx
  unfold Strong at fail
  push Not at fail
  obtain ⟨X,sub,gap,low⟩ := fail
  let Y := (S \ {x}) \ X
  have xy := Deletion.cut Q sub (show Y = _ from rfl)
  change rk (boundary X Y Q) < 3 at low
  change whole Y Q ≠ whole (S \ {x}) Q at gap
  rw [preserved] at xy gap
  have xs : X ⊆ S := sub.trans Set.sdiff_subset
  have left : rk (lin X) < rk (whole S Q) := by
    have floor : rk Q ≤ rk (whole Y Q) :=
      Submodule.finrank_mono (show Q ≤ whole Y Q from le_sup_left)
    omega
  by_cases room : rk (lin X) + 1 < rk (whole S Q)
  · have rest : Y = S \ insert x X := by
      ext i
      simp only [Y,Set.mem_sdiff,Set.mem_insert_iff,Set.mem_singleton_iff]
      tauto
    have inc := Deletion.left x X
    exact Deletion.restore strong (Set.insert_subset hx xs) rest (by omega) (by omega) gap
  have outside : x ∉ X := fun h ↦ (sub h).2 rfl
  have rest : insert x Y = S \ X := by
    ext i
    by_cases eq : i = x
    · simp [eq,hx,outside]
    simp [Y,eq]
  have inc := Deletion.right x Y Q
  have proper : rk (whole (insert x Y) Q) < rk (whole S Q) := by omega
  exact Deletion.restore strong xs rest (by omega) left (fun eq ↦ proper.ne (congrArg rk eq))

end GroupOptimization.DeltaModularIP.Shared.Terminal

/-! # The span transverse to a public hyperplane -/

namespace GroupOptimization.DeltaModularIP.Shared.Terminal.Near

open Relations Function Module
open scoped Classical

variable {K : Type} [AddCommGroup K] [Module (ZMod 2) K] {M : Type}
    {S : Set K} {Q : Submodule (ZMod 2) K} {t : K →ₗ[ZMod 2] Bits M}

theorem member {x : K} (hx : x ∈ S) : x ∈ whole S Q :=
  (show lin S ≤ whole S Q from le_sup_right) (Submodule.subset_span hx)

theorem complement (S : Set K) (Q : Submodule (ZMod 2) K) :
    whole (S \ (S \ (Q : Set K))) Q = Q := by
  apply sup_eq_left.mpr
  apply Submodule.span_le.mpr
  exact fun x hx ↦ by_contra fun n ↦ hx.2 ⟨hx.1,n⟩

/-- A single bit distinguishes the public subspace from the other coset. -/
theorem functional [Fintype K] {a : K} (ha : a ∈ S) (out : a ∉ Q)
    (dim : finrank (ZMod 2) (whole S Q) ≤ finrank (ZMod 2) Q + 1) :
    ∃ χ : K →ₗ[ZMod 2] ZMod 2, ∀ x ∈ whole S Q, χ x = 0 ↔ x ∈ Q := by
  obtain ⟨χ,nz,ker⟩ := Submodule.exists_le_ker_of_notMem out
  refine ⟨χ,fun x hx ↦ ⟨fun zero ↦ ?_,fun h ↦ LinearMap.mem_ker.mp (ker h)⟩⟩
  by_contra nx
  have le : Q ⊔ lin {x} ≤ whole S Q :=
    sup_le le_sup_left (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hx))
  have eq := Submodule.eq_of_le_of_finrank_le le
    (dim.trans_eq (Submodule.finrank_sup_span_singleton nx).symm)
  have incl : whole S Q ≤ LinearMap.ker χ := by
    rw [← eq]
    exact sup_le ker (Submodule.span_le.mpr
      (Set.singleton_subset_iff.mpr (LinearMap.mem_ker.mpr zero)))
  exact nz (LinearMap.mem_ker.mp (incl (member ha)))

/-- The boundary of the nonpublic columns injects into their translated span. -/
theorem rank [Fintype M] (pub : Public Q t) (str : Strong S Q) {a : K}
    (ha : a ∈ S) (out : a ∉ Q) (r : K →ₗ[ZMod 2] Bits M) (agree : ∀ x ∈ Q, r x = t x) :
    3 ≤ finrank (ZMod 2) (lin (r '' (S \ (Q : Set K)))) := by
  let X := S \ (Q : Set K)
  have low : 3 ≤ finrank (ZMod 2) ↥(lin X ⊓ Q) := by
    have eq : whole (S \ X) Q = Q := complement ..
    have bound := str X Set.sdiff_subset (by
      rw [eq]
      exact fun h ↦ out (h.symm ▸ (show a ∈ whole S Q from member ha)))
    rwa [boundary,eq] at bound
  let B := lin X ⊓ Q
  have inj : Injective (r.domRestrict B) := by
    intro x y he
    apply Subtype.ext
    apply pub.inj x.property.2 y.property.2
    rw [← agree _ x.property.2,← agree _ y.property.2]
    exact he
  have dim := LinearMap.finrank_range_of_inj inj
  rw [LinearMap.range_domRestrict] at dim
  have le : B.map r ≤ (lin X).map r := Submodule.map_mono inf_le_left
  rw [lin,Submodule.map_span] at le
  exact (low.trans_eq dim.symm).trans (Submodule.finrank_mono le)

end GroupOptimization.DeltaModularIP.Shared.Terminal.Near

/-! # Projecting away one column along a specified hyperplane -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Terminal

open Finset Matrix Module Binary Function Clique Relations Block
open scoped Classical

variable {K : Type} [AddCommGroup K] [Module (ZMod 2) K]
    {E M V : Type} {S X Y : Set K} {Q B : Submodule (ZMod 2) K}
    {t : K →ₗ[ZMod 2] Bits M} {x y : K}
    {H : Submodule (ZMod 2) K} {T : Set K}
    {p : K →ₗ[ZMod 2] K} {e : K}

structure Hyper (S : Set K) (Q H : Submodule (ZMod 2) K) : Prop where
  public_le : Q ≤ H
  sub : H ≤ whole S Q
  hyper : rk (whole S Q) = rk H + 1

structure Pivot (S : Set K) (Q H : Submodule (ZMod 2) K) (e : K) (p : K →ₗ[ZMod 2] K) : Prop
    extends Hyper S Q H where
  mem : e ∈ outside S H
  fixes : ∀ x ∈ H, p x = x
  shifts : ∀ x ∈ outside S H, p x = x + e
  onto : (whole S Q).map p = H
  ker : whole S Q ⊓ LinearMap.ker p = lin {e}

def drop (S : Set K) (e : K) (p : K →ₗ[ZMod 2] K) := p '' (S \ {e})

end GroupOptimization.DeltaModularIP.Shared.Terminal

end

/-! # The two cosets of a hyperplane and the chosen projection -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Terminal

open Finset Matrix Module Binary Function Clique Relations Block
open scoped Classical

variable {K : Type} [AddCommGroup K] [Module (ZMod 2) K]
    {E M V : Type} {S X Y : Set K} {Q B : Submodule (ZMod 2) K}
    {t : K →ₗ[ZMod 2] Bits M} {x y : K}
    {H : Submodule (ZMod 2) K} {T : Set K}
    {p : K →ₗ[ZMod 2] K} {e : K}

theorem twice (x : K) : x + x = 0 := by
  simpa only [add_smul,one_smul,zero_smul] using
    congrArg (fun a : ZMod 2 ↦ a • x) (double_zero 1)

theorem minus_eq (x : K) : -x = x := neg_eq_of_add_eq_zero_left (twice x)

theorem one_point (hx : x ∈ lin {e}) : x = 0 ∨ x = e := by
  obtain ⟨r,rfl⟩ := Submodule.mem_span_singleton.mp hx
  by_cases zero : r = 0
  · exact .inl (by rw [zero,zero_smul])
  exact .inr (by rw [nz_one zero,one_smul])

theorem Hyper.bit [Fintype K] (hyp : Hyper S Q H) (he : e ∈ outside S H) :
    ∃ χ : K →ₗ[ZMod 2] ZMod 2, ∀ x ∈ whole S Q, χ x = 0 ↔ x ∈ H := by
  have full : whole S H = whole S Q :=
    le_antisymm (sup_le hyp.sub le_sup_right) (sup_le_sup hyp.public_le le_rfl)
  have dim := hyp.hyper
  unfold rk at dim
  rw [← full] at dim ⊢
  exact Near.functional he.1 he.2 dim.le

theorem Hyper.cross [Fintype K] (hyp : Hyper S Q H) (he : e ∈ outside S H)
    (hx : x ∈ outside S H) : x + e ∈ H := by
  obtain ⟨χ,hχ⟩ := hyp.bit he
  have ne (z) (hz : z ∈ outside S H) : χ z = 1 :=
    nz_one (mt (hχ z (Near.member hz.1)).mp hz.2)
  apply (hχ _ ((whole S Q).add_mem (Near.member hx.1) (Near.member he.1))).mp
  rw [map_add,ne x hx,ne e he,double_zero]

theorem choosePivot :
    ∀ {K : Type} [AddCommGroup K] [Module (ZMod 2) K] [Fintype K]
      (S : Set K) (Q H : Submodule (ZMod 2) K) (e : K), Hyper S Q H → e ∈ outside S H →
        ∃ p : K →ₗ[ZMod 2] K, Pivot S Q H e p := by
  intro K _ _ _ S Q H e hyp he
  obtain ⟨χ,hχ⟩ := hyp.bit he
  have ne (z) (hz : z ∈ outside S H) : χ z = 1 :=
    nz_one (mt (hχ z (Near.member hz.1)).mp hz.2)
  let p := (LinearMap.id : K →ₗ[ZMod 2] K) + χ.smulRight e
  have val (x : K) : p x = x + χ x • e := rfl
  have fixes : ∀ x ∈ H, p x = x := by
    intro x hx
    rw [val,(hχ x (hyp.sub hx)).mpr hx,zero_smul,add_zero]
  have shifts : ∀ x ∈ outside S H, p x = x + e := by
    intro x hx
    rw [val,ne x hx,one_smul]
  refine ⟨p,hyp,he,fixes,shifts,le_antisymm ?_ ?_,le_antisymm ?_ ?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    rw [val]
    have mem := (whole S Q).add_mem hx ((whole S Q).smul_mem (χ x) (Near.member he.1))
    apply (hχ _ mem).mp
    rw [map_add,map_smul,ne _ he,smul_eq_mul,mul_one,double_zero]
  · exact fun x hx ↦ ⟨x,hyp.sub hx,fixes x hx⟩
  · intro x hx
    have eq := LinearMap.mem_ker.mp hx.2
    rw [val] at eq
    rw [eq_neg_of_add_eq_zero_left eq,minus_eq]
    exact Submodule.mem_span_singleton.mpr ⟨_,rfl⟩
  · apply Submodule.span_le.mpr
    exact Set.singleton_subset_iff.mpr ⟨Near.member he.1,LinearMap.mem_ker.mpr
      ((shifts e he).trans (twice e))⟩

end GroupOptimization.DeltaModularIP.Shared.Terminal

end

/-! # Dropping the contracted column and preserving all public traces -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Terminal

open Finset Matrix Module Binary Function Clique Relations Block
open scoped Classical

variable {K : Type} [AddCommGroup K] [Module (ZMod 2) K]
    {E M V : Type} {S X Y : Set K} {Q B : Submodule (ZMod 2) K}
    {t : K →ₗ[ZMod 2] Bits M} {x y : K}
    {H : Submodule (ZMod 2) K} {T : Set K}
    {p : K →ₗ[ZMod 2] K} {e : K}

theorem Pivot.zero (h : Pivot S Q H e p) : p e = 0 :=
  (h.shifts _ h.mem).trans (twice e)

theorem Pivot.nz (h : Pivot S Q H e p) : e ≠ 0 :=
  fun eq ↦ h.mem.2 (eq.symm ▸ H.zero_mem)

theorem Pivot.fixed (h : Pivot S Q H e p) : Q.map p = Q := by
  apply le_antisymm
  · rintro _ ⟨x,hx,rfl⟩
    rwa [h.fixes x (h.public_le hx)]
  exact fun x hx ↦ ⟨x,hx,h.fixes _ (h.public_le hx)⟩

theorem Pivot.map_insert (h : Pivot S Q H e p) (X : Set K) :
    (lin (insert e X)).map p = lin (p '' X) := by
  rw [lin,Submodule.map_span,Set.image_insert_eq,h.zero,Submodule.span_insert_zero,lin]

theorem projectSpan :
    ∀ {K : Type} [AddCommGroup K] [Module (ZMod 2) K] [Fintype K]
      (S : Set K) (Q H : Submodule (ZMod 2) K) (e : K) (p : K →ₗ[ZMod 2] K),
      Pivot S Q H e p → whole (drop S e p) Q = H := by
  intro K _ _ _ S Q H e p h
  have hs : (lin S).map p = lin (drop S e p) := by
    have eq : insert e (S \ {e}) = S := by
      ext x
      by_cases eq : x = e <;> simp [eq,h.mem.1]
    simpa only [eq,drop] using h.map_insert (S \ {e})
  have hall := h.onto
  rw [whole,Submodule.map_sup,h.fixed,hs] at hall
  exact hall

theorem Pivot.saturate (h : Pivot S Q H e p) {U : Submodule (ZMod 2) K}
    (sub : U ≤ whole S Q) (he : e ∈ U) (hx : x ∈ whole S Q) :
    p x ∈ U.map p ↔ x ∈ U := by
  refine ⟨?_,fun hit ↦ ⟨x,hit,rfl⟩⟩
  rintro ⟨y,hy,eq⟩
  have inc : lin {e} ≤ U := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr he)
  have mem : x - y ∈ lin {e} := h.ker.le ⟨Submodule.sub_mem _ hx (sub hy),
    LinearMap.mem_ker.mpr (by rw [map_sub,eq,sub_self])⟩
  exact (U.sub_mem_iff_left hy).mp (inc mem)

theorem pivotTraces :
    ∀ {K : Type} [AddCommGroup K] [Module (ZMod 2) K] [Fintype K] {M : Type} [Fintype M]
      (S : Set K) (Q H : Submodule (ZMod 2) K) (e : K) (p : K →ₗ[ZMod 2] K)
      (t : K →ₗ[ZMod 2] Bits M), Pivot S Q H e p → Traces S Q t → Traces (drop S e p) Q t := by
  intro K _ _ _ M _ S Q H e p t h tr X sub
  let D := (S \ {e}) ∩ (p ⁻¹' X)
  have hd : insert e D ⊆ S := Set.insert_subset h.mem.1 fun _ hz ↦ hz.1.1
  have im : p '' D = X := by
    apply Set.Subset.antisymm
    · exact fun _ ⟨_,hv,eq⟩ ↦ eq ▸ hv.2
    intro x hx
    obtain ⟨y,hy,rfl⟩ := sub hx
    exact ⟨y,⟨hy,hx⟩,rfl⟩
  suffices eq : lin X ⊓ Q = lin (insert e D) ⊓ Q by
    rw [eq]
    exact tr _ hd
  ext x
  simp only [Submodule.mem_inf]
  apply and_congr_left
  intro hq
  have iff := h.saturate (U := lin (insert e D)) ((Submodule.span_mono hd).trans le_sup_right)
    (Submodule.subset_span (Set.mem_insert _ _)) (h.sub (h.public_le hq))
  rwa [h.fixes _ (h.public_le hq),h.map_insert,im] at iff

end GroupOptimization.DeltaModularIP.Shared.Terminal

end

/-! # Replacing three points in an affine coset by the triangle of their sums -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Terminal

open Finset Matrix Module Binary Function Clique Relations Block
open scoped Classical

variable {K : Type} [AddCommGroup K] [Module (ZMod 2) K]
    {E M V : Type} {S X Y : Set K} {Q B : Submodule (ZMod 2) K}
    {t : K →ₗ[ZMod 2] Bits M} {x y : K}
    {H : Submodule (ZMod 2) K} {T : Set K}
    {p : K →ₗ[ZMod 2] K} {e : K}

def rim (S : Set K) (H : Submodule (ZMod 2) K) := lin (outside S H) ⊓ H

def replaceThree (S : Set K) (H : Submodule (ZMod 2) K) :=
  (S ∩ (H : Set K)) ∪ (rim S H : Set K)

structure Triple (S : Set K) (Q H : Submodule (ZMod 2) K) : Prop
    extends Hyper S Q H where
  span : whole (S ∩ (H : Set K)) Q = H
  card : (outside S H).ncard = 3
  rank : rk (lin (outside S H)) = 3
  plane : rk (rim S H) = 2
  pairs : ∀ x ∈ rim S H, Sums (outside S H) x

end GroupOptimization.DeltaModularIP.Shared.Terminal

end

/-! # Closing a failed cut on its hyperplane

Moving every point of the hyperplane to the second side preserves its span
and cannot increase the boundary rank. Weakness therefore gives the ranks
for this cut too. Its boundary consists of zero and the three pair sums.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Terminal

open Module
open scoped Classical

variable {K : Type} [AddCommGroup K] [Module (ZMod 2) K] [Fintype K]
    {S X Y : Set K} {Q H : Submodule (ZMod 2) K}

private theorem sums (hyp : Hyper S Q H) (card : (outside S H).ncard = 3)
    (plane : rk (rim S H) = 2) : ∀ x ∈ rim S H, Sums (outside S H) x := by
  obtain ⟨a,b,c,ab,ac,bc,shape⟩ := Set.ncard_eq_three.mp card
  have ha : a ∈ outside S H := by simp [shape]
  have hb : b ∈ outside S H := by simp [shape]
  have hc : c ∈ outside S H := by simp [shape]
  have add {u v} (hu : u ∈ outside S H) (hv : v ∈ outside S H) : u+v ∈ rim S H :=
    ⟨Submodule.add_mem _ (Submodule.subset_span hu) (Submodule.subset_span hv),
      hyp.cross hv hu⟩
  have nz {u v : K} (ne : u ≠ v) : 0 ≠ u+v := by
    intro eq
    exact ne ((eq_neg_of_add_eq_zero_left eq.symm).trans (minus_eq v))
  have three : ({a+b,a+c,b+c} : Set K).ncard = 3 := by
    refine Set.ncard_eq_three.mpr ⟨_,_,_,?_,?_,?_,rfl⟩
    · exact fun eq ↦ bc (add_left_cancel eq)
    · exact fun eq ↦ ac (add_left_cancel ((add_comm b a).trans eq))
    exact fun eq ↦ ab (add_right_cancel eq)
  have sub : ({0,a+b,a+c,b+c} : Set K) ⊆ rim S H := by
    rintro _ (rfl|rfl|rfl|rfl)
    · exact (rim S H).zero_mem
    · exact add ha hb
    · exact add ha hc
    exact add hb hc
  have count : (rim S H : Set K).ncard = 4 := by
    rw [← Nat.card_coe_set_eq,Nat.card_eq_fintype_card]
    change Fintype.card ↥(rim S H) = 4
    rw [Module.card_eq_pow_finrank (K := ZMod 2),ZMod.card,show
      finrank (ZMod 2) (rim S H) = 2 from plane]
    decide
  have eq := Set.eq_of_subset_of_ncard_le sub (by
    rw [count,Set.ncard_insert_of_notMem (by simp [nz ab,nz ac,nz bc]),three])
  intro x hx
  rcases eq.symm.subset hx with rfl|rfl|rfl|rfl
  · exact ⟨a,ha,a,ha,(twice a).symm⟩
  · exact ⟨a,ha,b,hb,rfl⟩
  · exact ⟨a,ha,c,hc,rfl⟩
  exact ⟨b,hb,c,hc,rfl⟩

theorem findTriple :
    open Finset Matrix Binary Function Clique Relations Block in
    ∀ {K : Type} [AddCommGroup K] [Module (ZMod 2) K] [Fintype K]
      (S : Set K) (Q : Submodule (ZMod 2) K) (X Y : Set K),
      Weak S Q → Fails S Q X Y → Triple S Q (whole Y Q) := by
  intro K _ _ _ S Q X Y weak fail
  obtain ⟨bd,dim,card⟩ := weak X Y fail
  have cut := Deletion.cut Q fail.sub fail.rest
  let H := whole Y Q
  have hyp : Hyper S Q H := by
    refine ⟨le_sup_left,sup_le_sup le_rfl (Submodule.span_mono ?_),?_⟩
    · rw [fail.rest]
      exact Set.sdiff_subset
    unfold H
    omega
  have span : whole (S ∩ (H : Set K)) Q = H := by
    apply le_antisymm (sup_le hyp.public_le (Submodule.span_le.mpr Set.inter_subset_right))
    refine sup_le_sup le_rfl (Submodule.span_mono ?_)
    intro y hy
    exact ⟨by rw [fail.rest] at hy; exact hy.1,Near.member hy⟩
  have sub : outside S H ⊆ X := by
    intro x hx
    by_contra no
    exact hx.2 (Near.member (show x ∈ Y by rw [fail.rest]; exact ⟨hx.1,no⟩))
  have eq : boundary (outside S H) (S ∩ (H : Set K)) Q = rim S H := by
    rw [boundary,span,rim]
  have smaller : Fails S Q (outside S H) (S ∩ (H : Set K)) := by
    refine ⟨Set.sdiff_subset,?_,by rw [span]; exact fail.gap,?_⟩
    · ext x
      simp only [outside,Set.mem_inter_iff,Set.mem_sdiff]
      tauto
    rw [eq]
    exact (Submodule.finrank_mono (inf_le_inf (Submodule.span_mono sub) le_rfl)).trans fail.low
  obtain ⟨plane,rank,_⟩ := weak _ _ smaller
  rw [eq] at plane
  exact ⟨hyp,span,card,rank,plane,sums hyp card plane⟩

end GroupOptimization.DeltaModularIP.Shared.Terminal

/-! # Splitting the common end of a star and restoring a triple -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Terminal

open Finset Matrix Module Binary Function Clique Relations Block
open scoped Classical

variable {K : Type} [AddCommGroup K] [Module (ZMod 2) K]
    {E M V : Type} {S X Y : Set K} {Q B : Submodule (ZMod 2) K}
    {t : K →ₗ[ZMod 2] Bits M} {x y : K}
    {H : Submodule (ZMod 2) K} {T : Set K}
    {p : K →ₗ[ZMod 2] K} {e : K}

def Centered (S : Set K) (H : Submodule (ZMod 2) K) (e : K) (h : K →ₗ[ZMod 2] Bits V) :=
  ∃ c : V, ∀ x ∈ outside S H, ∃ a, h (x+e) = pair a c

def DrawThrough (n : ℕ) :=
  ∀ {K : Type} [AddCommGroup K] [Module (ZMod 2) K] [Fintype K] {M : Type} [Fintype M]
    (S : Set K) (Q : Submodule (ZMod 2) K) (t : K →ₗ[ZMod 2] Bits M), rk (whole S Q) ≤ n →
    Public Q t → Traces S Q t → Strong S Q → Drawing S Q t

end GroupOptimization.DeltaModularIP.Shared.Terminal

end

/-! # Relabelling the vertices of a drawing -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Terminal

open Finset Matrix Module Binary Function Clique Relations Block
open scoped Classical

variable {K : Type} [AddCommGroup K] [Module (ZMod 2) K]
    {E M V : Type} {S X Y : Set K} {Q B : Submodule (ZMod 2) K}
    {t : K →ₗ[ZMod 2] Bits M} {x y : K}
    {H : Submodule (ZMod 2) K} {T : Set K}
    {p : K →ₗ[ZMod 2] K} {e : K}

variable {N : Type}

theorem Simple.rename [Fintype V] {z : Bits V} (s : Simple z) (g : V → N) :
    Simple (collapse g z) := by
  rcases s with rfl|⟨a,b,rfl⟩
  · exact .inl (map_zero _)
  exact .inr ⟨g a,g b,collapse_pair _ _ _⟩

theorem rename_at [Fintype V] {g : V → N} (inj : Injective g) (z : Bits V) (a : V) :
    collapse g z (g a) = z a := by
  have eq : fiber g (g a) = {a} := by
    ext b
    exact inj.eq_iff
  simp [collapse_apply,eq]

theorem rename_inj [Fintype V] {g : V → N} (inj : Injective g) :
    Injective (collapse g) := by
  intro x y eq
  exact funext fun a ↦ by rw [← rename_at inj x a,eq,rename_at inj]

theorem rename_unused [Fintype V] {g : V → N} {a : N}
    (h : ∀ b, g b ≠ a) (z : Bits V) : collapse g z a = 0 := by
  have eq : fiber g a = ∅ := Set.eq_empty_of_forall_notMem h
  simp [collapse_apply,eq]

theorem pair_chain (a b c : V) : pair a b + pair b c = pair a c := by
  unfold pair
  rw [← add_assoc,add_assoc _ (Pi.single b 1 : Bits V) (Pi.single b 1),twice,add_zero]

def older : M ⊕ V → M ⊕ (V ⊕ Unit) := Sum.map id Sum.inl

theorem older_inj : Injective (older (M := M) (V := V)) := by
  rintro (a|a) (b|b) <;> simp [older]

theorem older_misses (a : M ⊕ V) : older a ≠ .inr (.inr ()) := by
  cases a <;> simp [older]

theorem older_terminal [Fintype M] [Fintype V] (z : Bits M) :
    collapse older (terminal M V z) = terminal M (V ⊕ Unit) z := by
  funext x
  rcases x with i | (i|i)
  · exact rename_at older_inj _ (.inl i)
  · exact rename_at older_inj _ (.inr i)
  cases i
  exact rename_unused older_misses _

end GroupOptimization.DeltaModularIP.Shared.Terminal

end

/-! # Extending a drawing across a hyperplane by splitting a vertex -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Terminal

open Finset Matrix Module Binary Function Clique Relations Block
open scoped Classical

theorem branch :
    ∀ {K : Type} [AddCommGroup K] [Module (ZMod 2) K] [Fintype K]
      {M V : Type} [Fintype M] [Fintype V]
      (S : Set K) (Q H : Submodule (ZMod 2) K) (e : K) (t : K →ₗ[ZMod 2] Bits M)
      (h : K →ₗ[ZMod 2] Bits (M ⊕ V)),
      Hyper S Q H → e ∈ outside S H → Set.InjOn h (H : Set K) →
      (∀ x ∈ Q, h x = terminal M V (t x)) → (∀ x ∈ S, x ∈ H → Simple (h x)) →
      Centered S H e h → Drawing S Q t := by
  intro K _ _ _ M V _ _ S Q H e t h hyp he inj acts simple centered
  obtain ⟨c,star⟩ := centered
  obtain ⟨p,pivot⟩ := choosePivot S Q H e hyp he
  obtain ⟨χ,hχ⟩ := hyp.bit he
  let w : Bits (M ⊕ (V ⊕ Unit)) := pair (older c) (.inr (.inr ()))
  let f := (collapse older).comp (h.comp p) + χ.smulRight w
  have val (x) : f x = collapse older (h (p x)) + χ x • w := rfl
  have stay (x) (hx : x ∈ H) : f x = collapse older (h x) := by
    rw [val,pivot.fixes _ hx,(hχ _ (hyp.sub hx)).mpr hx,zero_smul,add_zero]
  refine ⟨V ⊕ Unit,inferInstance,f,?_,?_,?_⟩
  · have kill (x) (hx : x ∈ whole S Q) (zero : f x = 0) : x = 0 := by
      have inside : x ∈ H := by
        apply (hχ _ hx).mp
        have miss : (Sum.inr (.inr ()) : M ⊕ (V ⊕ Unit)) ≠ older c := (older_misses c).symm
        simpa [val,rename_unused older_misses,w,pair,miss] using congrFun zero (.inr (.inr ()))
      rw [stay _ inside,← map_zero (collapse older)] at zero
      exact inj inside H.zero_mem ((rename_inj older_inj zero).trans (map_zero h).symm)
    intro x hx y hy eq
    exact sub_eq_zero.mp (kill _ ((whole S Q).sub_mem hx hy) (by rw [map_sub,eq,sub_self]))
  · intro x hx
    rw [stay _ (hyp.public_le hx),acts _ hx,older_terminal]
  intro x hx
  by_cases inside : x ∈ H
  · rw [stay _ inside]
    exact (simple _ hx inside).rename _
  have out : x ∈ outside S H := ⟨hx,inside⟩
  obtain ⟨a,ha⟩ := star x out
  have bit := nz_one (mt (hχ x (Near.member hx)).mp inside)
  exact .inr ⟨older a,.inr (.inr ()),by
    rw [val,bit,one_smul,pivot.shifts _ out,ha,collapse_pair]
    exact pair_chain ..⟩

end GroupOptimization.DeltaModularIP.Shared.Terminal

end

/-! # Restoring three points from the triangle on their pair sums -/

namespace GroupOptimization.DeltaModularIP.Shared.Terminal

open Relations Function
open scoped Classical

private theorem common_end {V : Type} [Fintype V] {x y : Bits V}
    (hx : Simple x) (hy : Simple y) (sum : Simple (x+y)) (nx : x ≠ 0) (ny : y ≠ 0) :
    ∃ v, (∃ i, x = pair i v) ∧ ∃ j, y = pair j v := by
  obtain ⟨a,b,rfl⟩ := hy.resolve_left ny
  have ne : a ≠ b := by rintro rfl; exact ny (self_pair _)
  rcases Star.meets ne nx sum with ha|hb
  · exact ⟨a,Star.end_at hx ha,b,add_comm ..⟩
  exact ⟨b,Star.end_at hx hb,a,rfl⟩

theorem triangleDraw :
    open Finset Matrix Module Binary Clique Block in
    ∀ {K : Type} [AddCommGroup K] [Module (ZMod 2) K] [Fintype K] {M : Type} [Fintype M]
      (S : Set K) (Q H : Submodule (ZMod 2) K) (t : K →ₗ[ZMod 2] Bits M),
      Triple S Q H → Drawing (replaceThree S H) Q t → Drawing S Q t := by
  intro K _ _ _ M _ S Q H t triple drawing
  obtain ⟨V,inst,h,inj,agree,simple⟩ := drawing
  have incl : H ≤ whole (replaceThree S H) Q := by
    exact triple.span.ge.trans (sup_le_sup le_rfl (Submodule.span_mono Set.subset_union_left))
  have faithful : Set.InjOn h (H : Set K) := inj.mono incl
  obtain ⟨a,b,c,ab,ac,_,shape⟩ := Set.ncard_eq_three.mp triple.card
  have ha : a ∈ outside S H := by simp [shape]
  have hb : b ∈ outside S H := by simp [shape]
  have hc : c ∈ outside S H := by simp [shape]
  have edge {x y} (hx : x ∈ outside S H) (hy : y ∈ outside S H) : Simple (h (x+y)) :=
    simple _ (.inr ⟨Submodule.add_mem _ (Submodule.subset_span hx) (Submodule.subset_span hy),
      triple.cross hy hx⟩)
  have nz {x} (hx : x ∈ outside S H) (ne : a ≠ x) : h (x+a) ≠ 0 := by
    intro eq
    have zero := faithful (triple.cross ha hx) H.zero_mem (eq.trans (map_zero h).symm)
    exact ne ((eq_neg_of_add_eq_zero_right zero).trans (minus_eq x))
  have sum : Simple (h (b+a) + h (c+a)) := by
    rw [← map_add,add_add_add_comm,twice,add_zero]
    exact edge hb hc
  obtain ⟨v,bv,cv⟩ := common_end (edge hb ha) (edge hc ha) sum (nz hb ab) (nz hc ac)
  refine branch S Q H a t h triple.toHyper ha faithful agree
    (fun x hx mem ↦ simple x (.inl ⟨hx,mem⟩)) ⟨v,?_⟩
  rw [shape]
  rintro _ (rfl|rfl|rfl)
  · exact ⟨v,by rw [twice,map_zero,self_pair]⟩
  · exact bv
  exact cv

end GroupOptimization.DeltaModularIP.Shared.Terminal

/-! # Columns of a linear map on prescribed labels -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Terminal

open Finset Matrix Module Binary Function Clique Relations Block
open scoped Classical

variable {K : Type} [AddCommGroup K] [Module (ZMod 2) K]
    {E M V : Type} {S X Y : Set K} {Q B : Submodule (ZMod 2) K}
    {t : K →ₗ[ZMod 2] Bits M} {x y : K}

theorem mem_only {x : Bits E} {S : Set E} : x ∈ only S ↔ support x ⊆ S :=
  Pair.mem_onSet.trans (and_iff_right Submodule.mem_top)

theorem only_span [Fintype E] (S : Set E) :
    only S = lin ((fun e ↦ (Pi.single e 1 : Bits E)) '' S) := by
  apply le_antisymm
  · intro x hx
    have sub := mem_only.mp hx
    have eq : x = ∑ e, x e • (Pi.single e 1 : Bits E) := by
      funext i
      rw [Finset.sum_apply,Finset.sum_eq_single i]
      · simp
      · intro j _ ne
        simp [ne.symm]
      simp
    rw [eq]
    refine Submodule.sum_mem _ fun e _ ↦ ?_
    by_cases he : e ∈ S
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨e,he,rfl⟩)
    have zero : x e = 0 := by_contra fun nz ↦ he (sub nz)
    rw [zero,zero_smul]
    exact Submodule.zero_mem _
  apply Submodule.span_le.mpr
  rintro _ ⟨e,he,rfl⟩
  apply mem_only.mpr
  intro i hi
  by_cases eq : i = e
  · rwa [eq]
  exact False.elim (hi (Pi.single_eq_of_ne eq _))

theorem lin_columns [Fintype E] (m : Bits E →ₗ[ZMod 2] K) (S : Set E) :
    lin ((fun e ↦ m (Pi.single e 1)) '' S) = (only S).map m := by
  rw [only_span,lin,lin,Submodule.map_span,Set.image_image]

end GroupOptimization.DeltaModularIP.Shared.Terminal

end

/-! # Strict neighborhood inequalities for parity cells -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Terminal

open Finset Matrix Module Binary Function Clique Relations Block
open scoped Classical

variable {V : Type} {U T J S X Y : Set V} {N L : V → Set V} {u v : V}

def hood (N : V → Set V) (X : Set V) : Set V := {y | ∃ x ∈ X, y ∈ N x}

def Slack (U : Set V) (N : V → Set V) :=
  ∀ X ⊆ U, X.Nonempty → X.ncard + 1 ≤ (hood N X).ncard

def Thin (U : Set V) (N L : V → Set V) :=
  (∀ u ∈ U, L u ⊆ N u) ∧ Slack U L

def CutArc (N : V → Set V) (u v : V) (x : V) := if x = u then N x \ {v} else N x

def shift (u v : V) (x : V) := if x = u then v else x

def Fuse (N : V → Set V) (u v : V) (x : V) :=
  shift u v '' (if x = v then N x ∪ N u else N x)

end GroupOptimization.DeltaModularIP.Shared.Terminal

end

/-! # Assigning parity bits under a strict neighborhood inequality -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Terminal

open Finset Matrix Module Binary Function Clique Relations Block
open scoped Classical

variable {V : Type} {U T J S X Y : Set V} {N L : V → Set V} {u v : V}

structure Board (U T J : Set V) (N : V → Set V) (z : Bits V) : Prop where
  apart : Disjoint U T
  marks : J ⊆ support z
  bits : support z ⊆ U ∪ T
  targets : ∀ u ∈ U, N u ⊆ (U ∪ T) \ J
  loops : ∀ u ∈ U, u ∉ J → u ∈ N u
  slack : Slack U N

/-- Every source can be joined to its chosen terminal using only
arcs inside the fibers of the assignment. -/
def Bonds (U : Set V) (N : V → Set V) (g : V → V) : Space V :=
  lin {z | ∃ u ∈ U, ∃ v ∈ N u, g u = g v ∧ z = pair u v}

structure Placed [Fintype V] (U T J : Set V) (N : V → Set V) (z : Bits V) (g : V → V) :
    Prop where
  fixes : ∀ v ∈ T, g v = v
  sends : ∀ u ∈ U, g u ∈ T
  paths : ∀ u ∈ U, pair u (g u) ∈ Bonds U N g
  odd : J.ncard ≤ wt (collapse g z)

end GroupOptimization.DeltaModularIP.Shared.Terminal

end

/-! # Recording parity under vertex maps -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Terminal

open Finset Matrix Module Binary Function Clique Relations Block
open scoped Classical

variable {V : Type} {U T J S X Y : Set V} {N L : V → Set V} {u v : V}
variable {M W : Type} {z : Bits V} {g f : V → M}

theorem units_eq [Fintype V] (z : Bits V) :
    ∑ i : V, (Pi.single i (z i) : Bits V) = z := by
  funext x
  rw [Finset.sum_apply,Finset.sum_eq_single_of_mem x (mem_univ _),Pi.single_eq_same]
  exact fun i _ ne ↦ Pi.single_eq_of_ne ne.symm _

theorem send_comp [Fintype V] [Fintype M] (f : M → W) (g : V → M) (z : Bits V) :
    collapse (f ∘ g) z = collapse f (collapse g z) := by
  rw [← units_eq z]
  simp only [map_sum,collapse_single,Function.comp_apply]

theorem send_support [Fintype V] (g : V → M) (z : Bits V) :
    support (collapse g z) ⊆ g '' support z := by
  intro i hi
  by_contra hn
  apply hi
  rw [collapse_apply]
  refine sum_eq_zero fun a ha ↦ ?_
  exact by_contra fun ne ↦ hn ⟨a,ne,Set.mem_toFinset.mp ha⟩

theorem send_congr [Fintype V] (eq : ∀ i ∈ support z, g i = f i) :
    collapse g z = collapse f z := by
  rw [← units_eq z,map_sum,map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [collapse_single,collapse_single]
  by_cases h : z i = 0
  · simp [h]
  rw [eq i h]

theorem send_same [Fintype V] {g : V → V} (eq : ∀ i ∈ support z, g i = i) :
    collapse g z = z := by
  rw [send_congr (f := id) eq,← units_eq z]
  simp only [map_sum,collapse_single,id_eq]

theorem send_away [Fintype V] {v : M} (no : ∀ i ∈ support z, g i ≠ v) :
    collapse g z v = 0 := by
  by_contra ne
  obtain ⟨i,hi,hit⟩ := send_support g z ne
  exact no i hi hit

theorem send_fixes [Fintype V] {g : V → V} (fixes : g u = u)
    (no : ∀ i ∈ support z, g i = u → i = u) :
    collapse g z u = z u := by
  rw [collapse_apply,Finset.sum_eq_single_of_mem u (Set.mem_toFinset.mpr fixes)]
  exact fun i hi ne ↦ by_contra fun nz ↦ ne (no i nz (Set.mem_toFinset.mp hi))

theorem send_delta [Fintype V] {g : V → V} (B : Space V)
    (sub : ∀ i ∈ support z, pair i (g i) ∈ B) : z + collapse g z ∈ B := by
  rw [← units_eq z,map_sum,← Finset.sum_add_distrib]
  refine B.sum_mem fun i _ ↦ ?_
  rw [collapse_single]
  by_cases h : z i = 0
  · simp [h]
  rw [nz_one h]
  exact sub i h

end GroupOptimization.DeltaModularIP.Shared.Terminal

end

/-! # Lifting the connections inside a fiber through a contracted arc -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Terminal

open Finset Matrix Module Binary Function Clique Relations Block
open scoped Classical

variable {V : Type} {U T J S X Y : Set V} {N L : V → Set V} {u v : V}
variable {g : V → V}

theorem bond (hu : u ∈ U) (hv : v ∈ N u) (same : g u = g v) :
    pair u v ∈ Bonds U N g := Submodule.subset_span ⟨u,hu,v,hv,same,rfl⟩

theorem through {a b c : V} (B : Space V) (hab : pair a b ∈ B) (hbc : pair b c ∈ B) :
    pair a c ∈ B := (pair_chain a b c) ▸ B.add_mem hab hbc

theorem unfuse_bonds (hu : u ∈ U) (hv : v ∈ N u) (ne : u ≠ v) :
    Bonds (U \ {u}) (Fuse N u v) g ≤ Bonds U N (g ∘ shift u v) := by
  let f := g ∘ shift u v
  have fv : f v = g v := by simp [f,shift,ne.symm]
  have uv : pair u v ∈ Bonds U N f := bond hu hv (by simp [f,shift,ne.symm])
  have follow (x : V) : pair x (shift u v x) ∈ Bonds U N f := by
    by_cases eq : x = u
    · simpa [eq,shift] using uv
    simp [shift,eq,self_pair]
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨x,hx,_,⟨y,hy,rfl⟩,eq,rfl⟩
  have nx : x ≠ u := hx.2
  have fx : f x = f y := by simpa [f,shift,nx] using eq
  have edge : pair x y ∈ Bonds U N f := by
    split at hy
    next xy =>
      rcases hy with h|h
      · exact bond hx.1 h fx
      subst x
      have rev : pair v u ∈ Bonds U N f := by rw [show pair v u = pair u v from add_comm ..]; exact uv
      exact through _ rev (bond hu h (by rw [← fx,fv]; simp [f,shift]))
    next => exact bond hx.1 hy fx
  exact through _ edge (follow _)

theorem unfuse :
    ∀ {V : Type} [Fintype V] (U : Set V) (N : V → Set V) (T J : Set V) (z : Bits V) (u v : V) (g : V → V),
      Board U T J N z → u ∈ U → v ∈ N u → u ≠ v →
      Placed (U \ {u}) T J (Fuse N u v) (collapse (shift u v) z) g →
      Placed U T J N z (g ∘ shift u v) := by
  intro V _ U N T J z u v g board hu hv ne sol
  have next (x : V) (hx : x ∈ U) : shift u v x ∈ U \ {u} ∨ shift u v x ∈ T := by
    by_cases eq : x = u
    · rw [shift,ite_eq_left eq]
      exact (board.targets _ hu hv).1.imp_left fun h ↦ ⟨h,ne.symm⟩
    rw [shift,ite_eq_right eq]
    exact .inl ⟨hx,eq⟩
  refine ⟨?_,?_,?_,by rw [send_comp]; exact sol.odd⟩
  · intro x hx
    have nx : x ≠ u := fun h ↦ Set.disjoint_left.mp board.apart (h.symm ▸ hu) hx
    simpa [shift,nx] using sol.fixes x hx
  · intro x hx
    rcases next x hx with h|h
    · exact sol.sends _ h
    rwa [Function.comp_apply,sol.fixes _ h]
  intro x hx
  have first : pair x (shift u v x) ∈ Bonds U N (g ∘ shift u v) := by
    by_cases eq : x = u
    · subst x
      rw [shift,ite_eq_left rfl]
      exact bond hu hv (by simp [shift,ne.symm])
    rw [shift,ite_eq_right eq,self_pair]
    exact Submodule.zero_mem _
  apply through _ first
  change pair (shift u v x) (g (shift u v x)) ∈ _
  rcases next x hx with h|h
  · exact unfuse_bonds hu hv ne (sol.paths _ h)
  rw [sol.fixes _ h,self_pair]
  exact Submodule.zero_mem _

end GroupOptimization.DeltaModularIP.Shared.Terminal

end

/-! # Transfer of the boundary lower bound to a set of columns -/

namespace GroupOptimization.DeltaModularIP.Shared.Terminal

open Binary Module Relations
open scoped Classical

theorem orderTransfer :
    open Finset Matrix Function Clique Block in
    ∀ {K : Type} [AddCommGroup K] [Module (ZMod 2) K] [Fintype K] {E M : Type}
      [Fintype E] [Fintype M] (A : Space E) (f : Bits E →ₗ[ZMod 2] Bits M)
      (Q : Submodule (ZMod 2) K) (t : K →ₗ[ZMod 2] Bits M) (m : Bits E →ₗ[ZMod 2] K),
      Encodes A f Q t m → ∀ {R : Type} [Fintype R] (g : Bits E →ₗ[ZMod 2] Bits R),
      LinearMap.ker g = A ⊓ LinearMap.ker f → Rigid A g → Strong (columns m) Q := by
  intro K _ _ _ E M _ _ A f Q t m enc R _ g ker rigid X _ proper
  let col := fun e ↦ m (Pi.single e 1)
  let D := {e | col e ∉ X}
  have outside : (A ⊔ only D).map m ≤ whole (columns m \ X) Q := by
    rw [Submodule.map_sup, whole, ← lin_columns]
    refine sup_le_sup ?_ (Submodule.span_mono ?_)
    · rintro _ ⟨v, hv, rfl⟩
      exact (enc.mem v).mpr hv
    rintro _ ⟨e, he, rfl⟩
    exact ⟨⟨e, rfl⟩, he⟩
  have gap : A ⊔ only D ≠ ⊤ := by
    intro full
    apply proper
    refine le_antisymm (sup_le_sup_left (Submodule.span_mono Set.sdiff_subset) _) ?_
    refine sup_le le_sup_left (Submodule.span_le.mpr ?_)
    rintro _ ⟨e, rfl⟩
    rw [full] at outside
    exact outside ⟨Pi.single e 1, Submodule.mem_top, rfl⟩
  have inside : (only Dᶜ).map m ≤ lin X := by
    rw [← lin_columns]
    apply Submodule.span_mono
    rintro _ ⟨e, he, rfl⟩
    exact not_not.mp he
  let U := (A ⊔ only D) ⊓ only Dᶜ
  have sub : U.map m ≤ boundary X (columns m \ X) Q :=
    le_inf ((Submodule.map_mono inf_le_right).trans inside)
      ((Submodule.map_mono inf_le_left).trans outside)
  have equal : finrank (ZMod 2) (U.map g) = finrank (ZMod 2) (U.map m) := by
    have hg := finrank_map_add_finrank_inf_ker U g
    rw [ker, ← enc.ker] at hg
    exact Nat.add_right_cancel (hg.trans (finrank_map_add_finrank_inf_ker U m).symm)
  exact (rigid D gap).trans (equal.trans_le (Submodule.finrank_mono sub))

end GroupOptimization.DeltaModularIP.Shared.Terminal

/-! # Finding a private neighbor by double counting

If every neighbor occurred twice, the number of incidences would be
at least twice the neighborhood size. Each source contributes two,
contradicting strict neighborhood growth.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Terminal

open Finset
open scoped Classical

theorem leaf :
    open Matrix Module Binary Function Clique Relations Block in
    ∀ {V : Type} [Fintype V] (U : Set V) (N : V → Set V), Slack U N → U.Nonempty →
      (∀ u ∈ U, (N u).ncard = 2) →
      ∃ u ∈ U, ∃ v ∈ N u, ∀ x ∈ U, v ∈ N x → x = u := by
  intro V _ U N slack ne two
  by_contra! repeat_hit
  let count (u v : V) : ℕ := if v ∈ N u then 1 else 0
  have row (u : V) (hu : u ∈ U.toFinset) : ∑ v, count u v = 2 := by
    rw [← two u (Set.mem_toFinset.mp hu),Set.ncard_eq_toFinset_card]
    simp [count]
  have col (v : V) (hv : v ∈ (hood N U).toFinset) :
      2 ≤ ∑ u ∈ U.toFinset, count u v := by
    obtain ⟨u,hu,edge⟩ := Set.mem_toFinset.mp hv
    obtain ⟨x,hx,next,other⟩ := repeat_hit u hu v edge
    have sub : {x,u} ⊆ U.toFinset :=
      insert_subset (Set.mem_toFinset.mpr hx) (singleton_subset_iff.mpr (Set.mem_toFinset.mpr hu))
    have le := sum_le_sum_of_subset sub (f := fun j ↦ count j v)
    rw [sum_insert (by simpa using other),sum_singleton] at le
    simpa [count,edge,next] using le
  have all := (sum_le_sum col).trans (sum_le_sum_of_subset (subset_univ _))
  rw [sum_comm,sum_congr rfl row,sum_const,sum_const,smul_eq_mul,smul_eq_mul] at all
  have large : U.toFinset.card + 1 ≤ (hood N U).toFinset.card := by
    simpa only [← Nat.card_coe_set_eq,Nat.card_eq_fintype_card,Set.toFinset_card]
      using slack U Set.Subset.rfl ne
  omega

end GroupOptimization.DeltaModularIP.Shared.Terminal

/-! # Assigning source bits to produce odd neighbors

Decide the edge incident with a private neighbor first. Pass its
contribution to the initial parity vector in the smaller problem.
The private neighbor then stays odd, outside the smaller neighborhood.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Terminal

open Relations Finset Function
open scoped Classical

variable {V : Type} [Fintype V]

private noncomputable def entries (U : Set V) := univ.filter (· ∈ U)

private theorem in_entries {U : Set V} {i : V} : i ∈ entries U ↔ i ∈ U := by
  simp [entries]

private theorem contributions (U : Set V) (g : V → V) :
    collapse g (U.indicator (fun _ ↦ 1)) =
      ∑ i ∈ entries U, (Pi.single (g i) 1 : Bits V) := by
  have eq : U.indicator (fun _ ↦ (1 : ZMod 2)) =
      ∑ i ∈ entries U, (Pi.single i 1 : Bits V) := by
    funext i
    rw [Finset.sum_apply]
    by_cases hi : i ∈ U
    · rw [sum_eq_single_of_mem i (in_entries.mpr hi),Pi.single_eq_same,Set.indicator_of_mem hi]
      exact fun j _ ne ↦ Pi.single_eq_of_ne ne.symm _
    rw [Set.indicator_of_notMem hi]
    exact (sum_eq_zero fun j hj ↦ Pi.single_eq_of_ne
      (fun eq : i = j ↦ hi (eq.symm ▸ in_entries.mp hj)) _).symm
  rw [eq,map_sum]
  exact sum_congr rfl fun i _ ↦ collapse_single g i 1

private theorem set_choice (U : Set V) (g : V → V) {u : V} (out : u ∉ U) (w : V) :
    collapse (update g u w) ((insert u U).indicator (fun _ ↦ 1)) =
      Pi.single w 1 + collapse g (U.indicator (fun _ ↦ 1)) := by
  have ins : entries (insert u U) = insert u (entries U) := by ext; simp [in_entries]
  rw [contributions,contributions,ins,sum_insert (mt in_entries.mp out),update_self]
  congr 1
  refine sum_congr rfl fun i hi ↦ ?_
  have ne : i ≠ u := fun eq ↦ out (eq ▸ in_entries.mp hi)
  rw [update_of_ne ne]

/-- Each remaining nonterminal contributes one bit to a choice of two neighbors. -/
theorem assignOdd :
    open Matrix Module Binary Clique Block in
    ∀ {V : Type} [Fintype V] (U : Set V) (N : V → Set V) (z : Bits V),
      Slack U N → (∀ u ∈ U, (N u).ncard = 2) →
      ∃ g : V → V, (∀ u ∈ U, g u ∈ N u) ∧
        U.ncard ≤ (hood N U ∩ support (z + collapse g (U.indicator (fun _ ↦ 1)))).ncard := by
  intro V _ U N z slack two
  induction U using WellFounded.induction (measure (@Set.ncard V)).wf generalizing z with
  | h U ih =>
    rcases U.eq_empty_or_nonempty with rfl|ne
    · exact ⟨id,by simp,by simp⟩
    obtain ⟨u,hu,v,hv,unique⟩ := leaf U N slack ne two
    let T := U \ {u}
    have sub : T ⊆ U := Set.sdiff_subset
    have out : u ∉ T := fun h ↦ h.2 rfl
    have eq : insert u T = U := by
      ext i
      by_cases hi : i = u <;> simp [T,hi,hu]
    have avoid : v ∉ hood N T := by
      rintro ⟨i,hi,hvi⟩
      exact hi.2 (unique i hi.1 hvi)
    have choice : ∃ w ∈ N u, (z + Pi.single w 1 : Bits V) v ≠ 0 := by
      by_cases zero : z v = 0
      · exact ⟨v,hv,by simp [zero]⟩
      have other : ¬ N u ⊆ {v} := by
        intro le
        have := Set.ncard_le_ncard le
        rw [two u hu,Set.ncard_singleton] at this
        omega
      obtain ⟨w,hw,hwv⟩ := Set.not_subset.mp other
      exact ⟨w,hw,by rw [Pi.add_apply,Pi.single_eq_of_ne (Ne.symm (show w ≠ v from hwv)),add_zero]; exact zero⟩
    obtain ⟨w,hw,hit⟩ := choice
    let y : Bits V := z + Pi.single w 1
    have small : T.ncard < U.ncard := Set.ncard_lt_ncard ⟨sub,fun le ↦ out (le hu)⟩
    obtain ⟨g,ok,count⟩ := ih T small y (fun X h ↦ slack X (h.trans sub)) (fun i h ↦ two i (sub h))
    let r := y + collapse g (T.indicator (fun _ ↦ 1))
    have odd : r v ≠ 0 := by
      have zero : collapse g (T.indicator (fun _ ↦ 1)) v = 0 := by
        rw [contributions,Finset.sum_apply]
        refine sum_eq_zero fun i hi ↦ Pi.single_eq_of_ne ?_ _
        have mem := in_entries.mp hi
        exact fun e ↦ avoid ⟨i,mem,e.symm ▸ ok i mem⟩
      rw [show r = y + _ from rfl,Pi.add_apply,zero,add_zero]
      exact hit
    have result : z + collapse (update g u w) (U.indicator (fun _ ↦ 1)) = r := by
      rw [← eq,set_choice T g out,← add_assoc]
    refine ⟨update g u w,?_,?_⟩
    · intro i hi
      by_cases e : i = u
      · subst i
        rwa [update_self]
      rw [update_of_ne e]
      exact ok i ⟨hi,e⟩
    rw [result]
    have inc : insert v (hood N T ∩ support r) ⊆ hood N U ∩ support r := by
      refine Set.insert_subset ⟨⟨u,hu,hv⟩,odd⟩ ?_
      rintro i ⟨⟨a,ha,hi⟩,nz⟩
      exact ⟨⟨a,sub ha,hi⟩,nz⟩
    have le := Set.ncard_le_ncard inc
    rw [Set.ncard_insert_of_notMem (show v ∉ hood N T ∩ support r from fun h ↦ avoid h.1)] at le
    have size := Set.ncard_insert_of_notMem out
    rw [eq] at size
    exact size.trans_le ((Nat.add_le_add_right count 1).trans le)

end GroupOptimization.DeltaModularIP.Shared.Terminal

/-! # Tight neighborhoods witnessing the necessity of a single arc -/

namespace GroupOptimization.DeltaModularIP.Shared.Terminal.Pruning

variable {V : Type} [Fintype V] {U X Y : Set V} {N : V → Set V} {u v : V}

theorem witness (slack : Slack U N) (bad : ¬ Slack U (CutArc N u v)) :
    ∃ X ⊆ U, u ∈ X ∧ (hood N X).ncard = X.ncard + 1 ∧
      ∀ x ∈ X, v ∈ N x → x = u := by
  classical
  unfold Slack at bad
  push Not at bad
  obtain ⟨X, sub, ne, low⟩ := bad
  have high := slack X sub ne
  have miss : ¬ hood N X ⊆ hood (CutArc N u v) X :=
    fun le ↦ low.not_ge (high.trans (Set.ncard_le_ncard le))
  have inc : hood N X ⊆ insert v (hood (CutArc N u v) X) := by
    rintro y ⟨x, hx, hy⟩
    by_cases eq : y = v
    · exact .inl eq
    refine .inr ⟨x, hx, ?_⟩
    by_cases same : x = u <;> simp [CutArc, same, eq] at hy ⊢ <;> exact hy
  have bound := (Set.ncard_le_ncard inc).trans (Set.ncard_insert_le ..)
  obtain ⟨y, hy, out⟩ := Set.not_subset.mp miss
  obtain rfl : y = v := (inc hy).resolve_right out
  have priv (x) (hx : x ∈ X) (hm : y ∈ N x) : x = u := by
    by_contra diff
    exact out ⟨x, hx, by simpa [CutArc, diff] using hm⟩
  obtain ⟨x,hx,hm⟩ := hy
  exact ⟨X, sub, priv x hx hm ▸ hx, by omega, priv⟩

theorem tight_inter (slack : Slack U N) (xs : X ⊆ U) (ys : Y ⊆ U)
    (ne : (X ∩ Y).Nonempty) (tx : (hood N X).ncard = X.ncard + 1)
    (ty : (hood N Y).ncard = Y.ncard + 1) :
    (hood N (X ∩ Y)).ncard = (X ∩ Y).ncard + 1 := by
  have eq : hood N (X ∪ Y) = hood N X ∪ hood N Y := by
    ext i
    simp only [hood, Set.mem_ofPred_eq, Set.mem_union]
    grind
  have sub : hood N (X ∩ Y) ⊆ hood N X ∩ hood N Y := by
    rintro i ⟨x, hx, hi⟩
    exact ⟨⟨x,hx.1,hi⟩, ⟨x,hx.2,hi⟩⟩
  have lo := slack _ (Set.inter_subset_left.trans xs) ne
  have hi := slack _ (Set.union_subset xs ys)
    (ne.mono (Set.inter_subset_left.trans Set.subset_union_left))
  rw [eq] at hi
  have a := Set.ncard_le_ncard sub
  have b := Set.ncard_union_add_ncard_inter X Y
  have c := Set.ncard_union_add_ncard_inter (hood N X) (hood N Y)
  omega

end GroupOptimization.DeltaModularIP.Shared.Terminal.Pruning

/-! # Pruning a strict Hall family to pairs -/

namespace GroupOptimization.DeltaModularIP.Shared.Terminal

open scoped Classical

namespace Pruning

variable {V : Type} [Fintype V] {U : Set V} {N : V → Set V} {u : V}

/-- In a minimal tight set containing u, every essential neighbor of u is private. -/
theorem degree (slack : Slack U N) (hu : u ∈ U)
    (essential : ∀ v ∈ N u, ¬ Slack U (CutArc N u v)) : (N u).ncard = 2 := by
  have lower : 2 ≤ (N u).ncard := by
    have eq : hood N {u} = N u := by ext; simp [hood]
    have le := slack {u} (Set.singleton_subset_iff.mpr hu) (Set.singleton_nonempty _)
    rwa [eq, Set.ncard_singleton] at le
  have pos : 0 < (N u).ncard := by omega
  obtain ⟨v, hv⟩ := (Set.ncard_pos (N u).toFinite).mp pos
  let F := {X : Set V | X ⊆ U ∧ u ∈ X ∧ (hood N X).ncard = X.ncard + 1}
  obtain ⟨Y, ys, yu, yt, _⟩ := witness slack (essential v hv)
  obtain ⟨X, ⟨xs, xu, xt⟩, least⟩ :=
    Set.exists_min_image F Set.ncard F.toFinite ⟨Y, ys, yu, yt⟩
  have priv (w) (hw : w ∈ N u) (x) (hx : x ∈ X) (hit : w ∈ N x) : x = u := by
    obtain ⟨Z, zs, zu, zt, unique⟩ := witness slack (essential w hw)
    have ti := tight_inter slack xs zs ⟨u,xu,zu⟩ xt zt
    have eq : X ∩ Z = X := Set.eq_of_subset_of_ncard_le Set.inter_subset_left
      (least _ ⟨Set.inter_subset_left.trans xs, ⟨xu,zu⟩, ti⟩)
    exact unique x ((show x ∈ X ∩ Z from eq.symm ▸ hx).2) hit
  have alone : X ⊆ {u} := by
    intro x hx
    by_contra ne
    have low := slack (X \ {u}) (Set.sdiff_subset.trans xs) ⟨x,hx,ne⟩
    have dis : Disjoint (N u) (hood N (X \ {u})) := by
      apply Set.disjoint_left.mpr
      rintro w hw ⟨y,hy,hit⟩
      exact hy.2 (priv w hw y hy.1 hit)
    have incl : N u ∪ hood N (X \ {u}) ⊆ hood N X := by
      rintro w (hw | ⟨y,hy,hit⟩)
      · exact ⟨u,xu,hw⟩
      exact ⟨y,hy.1,hit⟩
    have upper := Set.ncard_le_ncard incl
    rw [Set.ncard_union_eq dis] at upper
    rw [Set.ncard_sdiff_singleton_of_mem xu] at low
    omega
  have eq := Set.Subset.antisymm alone (Set.singleton_subset_iff.mpr xu)
  rw [eq, Set.ncard_singleton, show hood N {u} = N u by ext; simp [hood]] at xt
  exact xt

end Pruning

theorem prune :
    open Finset Matrix Module Binary Function Clique Relations Block in
    ∀ {V : Type} [Fintype V] (U : Set V) (N : V → Set V), Slack U N →
      ∃ L, Thin U N L ∧ ∀ u ∈ U, (L u).ncard = 2 := by
  intro V _ U N slack
  let F := {L : V → Set V | Thin U N L}
  have init : N ∈ F := ⟨fun _ _ ↦ Set.Subset.rfl, slack⟩
  obtain ⟨L, thin, least⟩ := Set.exists_min_image F
    (fun L ↦ ∑ x, (L x).ncard) F.toFinite ⟨N,init⟩
  refine ⟨L, thin, fun u hu ↦ Pruning.degree thin.2 hu ?_⟩
  intro v hv ok
  have sub (x) : CutArc L u v x ⊆ L x := by
    unfold CutArc
    split
    · exact Set.sdiff_subset
    exact Set.Subset.rfl
  have better := least (CutArc L u v) ⟨fun x hx ↦ (sub x).trans (thin.1 x hx), ok⟩
  apply better.not_gt
  apply Finset.sum_lt_sum (fun x _ ↦ Set.ncard_le_ncard (sub x))
  refine ⟨u,Finset.mem_univ _,Set.ncard_lt_ncard ⟨sub u, ?_⟩⟩
  intro incl
  have h := incl hv
  simp [CutArc] at h

end GroupOptimization.DeltaModularIP.Shared.Terminal

/-! # Uncrossing two failed covers in a linear linking problem

The target uses the original total rank throughout. Thus discarding a
column must still allow the final selection to span modulo Q.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Terminal.Linking

open Module

variable {K : Type} [AddCommGroup K] [Module (ZMod 2) K] [Fintype K]
    {A Q : Submodule (ZMod 2) K} {M H : Set K} {k : ℕ} {e : K}

/-- The unprocessed columns are M. Columns in H are already on both sides. -/
def Bound (A Q : Submodule (ZMod 2) K) (M H : Set K) (k : ℕ) : Prop :=
  ∀ U V : Submodule (ZMod 2) K, A ≤ U → Q ≤ V → lin H ≤ U → lin H ≤ V →
    (∀ x ∈ M, x ∈ U ∨ x ∈ V) →
    k + finrank (ZMod 2) (lin H) ≤ finrank (ZMod 2) U + finrank (ZMod 2) V

theorem insert_rank (ne : e ≠ 0) (H : Set K) :
    finrank (ZMod 2) (lin (insert e H)) ≤ finrank (ZMod 2) (lin H) + 1 := by
  have r := Submodule.finrank_sup_add_finrank_inf_eq (lin {e}) (lin H)
  rw [show finrank (ZMod 2) (lin {e}) = 1 from finrank_span_singleton ne] at r
  rw [lin, Submodule.span_insert]
  unfold lin at *
  omega

theorem Bound.step (h : Bound A Q (insert e M) H k) :
    Bound A Q M H k ∨ (e ∉ whole H Q ∧ Bound A Q M (insert e H) k) := by
  by_cases del : Bound A Q M H k
  · exact .inl del
  right
  unfold Bound at del
  push Not at del
  obtain ⟨U,V,au,qv,hu,hv,uv,duv⟩ := del
  have out : e ∉ whole H Q := by
    intro he
    apply duv.not_ge
    apply h _ _ au qv hu hv
    rintro x (rfl | hx)
    · exact .inr ((show whole H Q ≤ V from sup_le qv hv) he)
    exact uv x hx
  refine ⟨out, ?_⟩
  intro D F ad qf hd hf df
  have ed : e ∈ D := hd (Submodule.subset_span (Set.mem_insert _ _))
  have ef : e ∈ F := hf (Submodule.subset_span (Set.mem_insert _ _))
  have inc : lin H ≤ lin (insert e H) := Submodule.span_mono (Set.subset_insert _ _)
  have left := h (U ⊓ D) (V ⊔ F) (le_inf au ad) (qv.trans le_sup_left)
    (le_inf hu (inc.trans hd)) (hv.trans le_sup_left) (by
      rintro x (rfl | hx)
      · exact .inr (Submodule.mem_sup_right ef)
      rcases uv x hx with u | v
      · rcases df x hx with d | f
        · exact .inl ⟨u,d⟩
        exact .inr (Submodule.mem_sup_right f)
      exact .inr (Submodule.mem_sup_left v))
  have right := h (U ⊔ D) (V ⊓ F) (au.trans le_sup_left) (le_inf qv qf)
    (hu.trans le_sup_left) (le_inf hv (inc.trans hf)) (by
      rintro x (rfl | hx)
      · exact .inl (Submodule.mem_sup_right ed)
      rcases uv x hx with u | v
      · exact .inl (Submodule.mem_sup_left u)
      rcases df x hx with d | f
      · exact .inl (Submodule.mem_sup_right d)
      exact .inr ⟨v,f⟩)
  have r := insert_rank (show e ≠ 0 from fun eq ↦ out (eq.symm ▸ (whole H Q).zero_mem)) H
  have a := Submodule.finrank_sup_add_finrank_inf_eq U D
  have b := Submodule.finrank_sup_add_finrank_inf_eq V F
  omega

end GroupOptimization.DeltaModularIP.Shared.Terminal.Linking

/-! # Linking a column interface while spanning modulo the public subspace -/

namespace GroupOptimization.DeltaModularIP.Shared.Terminal

open Module

variable {K : Type} [AddCommGroup K] [Module (ZMod 2) K] [Fintype K]
    {A Q : Submodule (ZMod 2) K} {M H S : Set K} {k : ℕ}

namespace Linking

theorem start (order : ∀ X ⊆ S, finrank (ZMod 2) A ≤
    finrank (ZMod 2) ↥(whole X A ⊓ whole (S \ X) Q)) :
    Bound A Q S ∅ (finrank (ZMod 2) A + finrank (ZMod 2) (whole S Q)) := by
  intro U V au qv _ _ cover
  let X := {x ∈ S | x ∈ U}
  have left : whole X A ≤ U :=
    sup_le au (Submodule.span_le.mpr fun _ h ↦ h.2)
  have right : whole (S \ X) Q ≤ V := by
    refine sup_le qv (Submodule.span_le.mpr fun x hx ↦ ?_)
    exact (cover x hx.1).resolve_left fun h ↦ hx.2 ⟨hx.1,h⟩
  have all : whole S Q ≤ U ⊔ V := by
    refine sup_le (qv.trans le_sup_right) (Submodule.span_le.mpr fun x hx ↦ ?_)
    exact (cover x hx).elim Submodule.mem_sup_left Submodule.mem_sup_right
  have first := (order X (fun _ h ↦ h.1)).trans
    (Submodule.finrank_mono (inf_le_inf left right))
  rw [lin, Submodule.span_empty, finrank_bot, add_zero, add_comm,
    ← Submodule.finrank_sup_add_finrank_inf_eq U V]
  exact Nat.add_le_add (Submodule.finrank_mono all) first

theorem Bound.finish (h : Bound A Q M H k)
    (ind : finrank (ZMod 2) Q + finrank (ZMod 2) (lin H) ≤ finrank (ZMod 2) (whole H Q)) :
    ∃ I ⊆ M ∪ H, Bound A Q ∅ I k ∧
      finrank (ZMod 2) Q + finrank (ZMod 2) (lin I) ≤ finrank (ZMod 2) (whole I Q) := by
  induction M, Set.toFinite M using Set.Finite.induction_on generalizing H with
  | empty => exact ⟨H, Set.subset_union_right, h, ind⟩
  | @insert e M _ _ ih =>
    rcases h.step with del | ⟨out, con⟩
    · obtain ⟨I, sub, ok⟩ := ih del ind
      exact ⟨I, sub.trans (Set.union_subset_union_left _ (Set.subset_insert e M)), ok⟩
    have grow : finrank (ZMod 2) (whole H Q) < finrank (ZMod 2) (whole (insert e H) Q) := by
      by_contra! bad
      have le : whole H Q ≤ whole (insert e H) Q :=
        sup_le_sup le_rfl (Submodule.span_mono (Set.subset_insert _ _))
      apply out
      rw [Submodule.eq_of_le_of_finrank_le le bad]
      exact Submodule.mem_sup_right (Submodule.subset_span (Set.mem_insert _ _))
    have r := insert_rank (show e ≠ 0 from fun eq ↦ out (eq.symm ▸ (whole H Q).zero_mem)) H
    obtain ⟨I, sub, ok⟩ := ih con (by omega)
    rw [show M ∪ insert e H = insert e M ∪ H by ext; simp; tauto] at sub
    exact ⟨I, sub, ok⟩

theorem disjoint_of_rank (h : finrank (ZMod 2) Q + finrank (ZMod 2) (lin H) ≤
    finrank (ZMod 2) (whole H Q)) : Disjoint (lin H) Q := by
  have := Submodule.finrank_sup_add_finrank_inf_eq Q (lin H)
  unfold whole at h
  exact Disjoint.symm (disjoint_iff.mpr (Submodule.finrank_eq_zero.mp (by omega)))

end Linking

theorem link :
    open Finset Matrix Binary Function Clique Relations Block in
    open scoped Classical in
    ∀ {K : Type} [AddCommGroup K] [Module (ZMod 2) K] [Fintype K]
      (S : Set K) (A Q : Submodule (ZMod 2) K), A ≤ whole S Q →
      (∀ X ⊆ S, finrank (ZMod 2) A ≤ finrank (ZMod 2) ↥(whole X A ⊓ whole (S \ X) Q)) →
        ∃ I ⊆ S, Disjoint (lin I) A ∧ Disjoint (lin I) Q ∧ whole I Q = whole S Q := by
  intro K _ _ _ S A Q _ order
  obtain ⟨I, sub, bound, ind⟩ :=
    (Linking.start order).finish (by rw [whole, lin, Submodule.span_empty, finrank_bot,
      add_zero, sup_bot_eq])
  rw [Set.union_empty] at sub
  have last := bound (whole I A) (whole I Q) le_sup_left le_sup_left le_sup_right
    le_sup_right (fun _ h ↦ h.elim)
  have le : whole I Q ≤ whole S Q := sup_le_sup le_rfl (Submodule.span_mono sub)
  have q := Submodule.finrank_mono le
  have a := Submodule.finrank_sup_add_finrank_inf_eq A (lin I)
  change finrank (ZMod 2) (whole I A) + _ = _ at a
  exact ⟨I, sub, Linking.disjoint_of_rank (by omega), Linking.disjoint_of_rank ind,
    Submodule.eq_of_le_of_finrank_le le (by omega)⟩

end GroupOptimization.DeltaModularIP.Shared.Terminal

/-! # The neighbor bound in a drawing -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Terminal

open Finset Matrix Module Binary Function Clique Relations Block
open scoped Classical

variable {K : Type} [AddCommGroup K] [Module (ZMod 2) K]
    {E M V : Type} {S X Y : Set K} {Q B : Submodule (ZMod 2) K}
    {t : K →ₗ[ZMod 2] Bits M} {x y : K}
    {h : K →ₗ[ZMod 2] Bits (M ⊕ V)} {U : Set (M ⊕ V)}

structure Sketch (S : Set K) (Q : Submodule (ZMod 2) K) (t : K →ₗ[ZMod 2] Bits M)
    (h : K →ₗ[ZMod 2] Bits (M ⊕ V)) : Prop where
  inj : Set.InjOn h (whole S Q : Set K)
  acts : ∀ x ∈ Q, h x = terminal M V (t x)
  edges : ∀ x ∈ S, Simple (h x)

def roots (M V : Type) : Set (M ⊕ V) := Set.range Sum.inl

def covered (S : Set K) (f : K →ₗ[ZMod 2] Bits V) := {v | ∃ x ∈ S, v ∈ support (f x)}

def free (S : Set K) (h : K →ₗ[ZMod 2] Bits (M ⊕ V)) := covered S h \ roots M V

def incident (S : Set K) (f : K →ₗ[ZMod 2] Bits V) (U : Set V) :=
  {x ∈ S | ∃ u ∈ U, u ∈ support (f x)}

def gate (S : Set K) (f : K →ₗ[ZMod 2] Bits V) (U : Set V) :=
  covered (incident S f U) f \ U

end GroupOptimization.DeltaModularIP.Shared.Terminal

end

/-! # Choosing a minimum space of sums in the graphic core -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Terminal

open Finset Matrix Module Binary Function Clique Relations Block
open scoped Classical

variable {E C J M V R : Type}

def piece (X : Space E) (c : E → J) (j : J) := center X (c ⁻¹' {j})ᶜ

structure Stage (A : Space E) (p : E → C) (g : Bits E →ₗ[ZMod 2] Bits R)
    (X : Space E) (c : E → J) : Prop where
  contains : A ≤ X
  refines : Refines c p
  split : Clique.Independent X c
  small : ∀ j, finrank (ZMod 2) ((piece X c j).map g) ≤ 2

def Least (A : Space E) (p : E → C) (g : Bits E →ₗ[ZMod 2] Bits R) (X : Space E) :=
  ∀ {J : Type} [Fintype J] (Y : Space E) (c : E → J), Stage A p g Y c → Y ≤ X → X ≤ Y

abbrev Marker (X : Space E) (c : E → J) := Σ j, ↥(piece X c j)

def load [Fintype E] [Fintype J] (X : Space E) (c : E → J) :
    Bits (Marker X c) →ₗ[ZMod 2] Bits E :=
  ∑ a : Marker X c, (LinearMap.proj a : Bits (Marker X c) →ₗ[ZMod 2] ZMod 2).smulRight a.2.val

def Extending : Prop :=
  ∀ {E C M : Type} [Fintype E] [Fintype C] [Fintype M]
    (tag : E → C) (A : Space E) (f : Bits E →ₗ[ZMod 2] Bits M),
    4 ≤ Fintype.card M → Clique.Independent A tag → Pair.Mapping A f →
    ∃ (J V : Type) (_ : Fintype J) (_ : Fintype V) (c : E → J)
      (X : Space E) (u : Bits E →ₗ[ZMod 2] Bits (M ⊕ V)),
      Refines c tag ∧ (∀ x z, x ∈ X ∧ u x = terminal M V z ↔ x ∈ A ∧ f x = z) ∧
      Pair.Cells X c u

end GroupOptimization.DeltaModularIP.Shared.Terminal

end

/-! # Rooted maps certified by physical columns -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Terminal

open Finset Matrix Module Binary Function Clique Relations Block
open scoped Classical

variable {K : Type} [AddCommGroup K] [Module (ZMod 2) K]
    {E M V : Type} {S X Y : Set K} {Q B : Submodule (ZMod 2) K}
    {t : K →ₗ[ZMod 2] Bits M} {x y : K}
    {h : K →ₗ[ZMod 2] Bits (M ⊕ V)} {U : Set (M ⊕ V)}

def internal [Fintype V] (S : Set K) (f : K →ₗ[ZMod 2] Bits V) (g : V → V) :=
  {x ∈ S | collapse g (f x) = 0}

structure Rooted [Fintype M] [Fintype V] (S : Set K) (h : K →ₗ[ZMod 2] Bits (M ⊕ V))
    (g : M ⊕ V → M ⊕ V) : Prop where
  fixes : ∀ v ∈ roots M V, g v = v
  sends : ∀ u ∈ free S h, g u ∈ roots M V
  path : ∀ u ∈ free S h, pair u (g u) ∈ (lin (internal S h g)).map h

def moves (S : Set K) (f : K →ₗ[ZMod 2] Bits V) (J : Set V) (u : V) :=
  insert u (gate S f {u}) \ J

def CanSend [Fintype M] [Fintype V] (S : Set K) (h : K →ₗ[ZMod 2] Bits (M ⊕ V)) (z : Bits (M ⊕ V)) :=
  ∃ g, Rooted S h g ∧ 3 ≤ wt (collapse g z)

end GroupOptimization.DeltaModularIP.Shared.Terminal

end

/-! # Preservation of a parity board under deletion and identification -/

namespace GroupOptimization.DeltaModularIP.Shared.Terminal.ParityBoard

open Relations Function
open scoped Classical

variable {V : Type} [Fintype V] {U T J : Set V} {N : V → Set V} {u v : V}
    {z : Bits V} {g : V → V}

theorem neighbor (b : Board U T J N z) (hu : u ∈ U) : ∃ v ∈ N u, u ≠ v := by
  have low := b.slack {u} (Set.singleton_subset_iff.mpr hu) (Set.singleton_nonempty _)
  rw [Set.ncard_singleton,show hood N {u} = N u by ext; simp [hood]] at low
  by_contra! all
  have sub : N u ⊆ {u} := fun v hv ↦ (all v hv).symm
  have high := Set.ncard_le_ncard sub
  rw [Set.ncard_singleton] at high
  omega

omit [Fintype V] in
theorem cut_sub (N : V → Set V) (u v x : V) : CutArc N u v x ⊆ N x := by
  unfold CutArc
  split
  · exact Set.sdiff_subset
  exact Set.Subset.rfl

theorem fewer (hv : v ∈ N u) :
    (∑ x, (CutArc N u v x).ncard) < ∑ x, (N x).ncard := by
  apply Finset.sum_lt_sum (fun x _ ↦ Set.ncard_le_ncard (cut_sub N u v x))
  refine ⟨u,Finset.mem_univ _,Set.ncard_lt_ncard ⟨cut_sub N u v u,?_⟩⟩
  intro sub
  have bad := sub hv
  simp [CutArc] at bad

omit [Fintype V] in
theorem cut (b : Board U T J N z) (ne : u ≠ v) (sl : Slack U (CutArc N u v)) :
    Board U T J (CutArc N u v) z := by
  refine ⟨b.apart,b.marks,b.bits,fun x hx ↦ (cut_sub N u v x).trans (b.targets x hx),?_,sl⟩
  intro x hx nj
  have loop := b.loops x hx nj
  by_cases eq : x = u
  · subst x
    simp [CutArc,loop,ne]
  simpa [CutArc,eq] using loop

theorem restore (p : Placed U T J (CutArc N u v) z g) : Placed U T J N z g := by
  have sub : Bonds U (CutArc N u v) g ≤ Bonds U N g := by
    apply Submodule.span_mono
    rintro x ⟨a,ha,c,hc,eq,hx⟩
    exact ⟨a,ha,c,cut_sub N u v a hc,eq,hx⟩
  exact ⟨p.fixes,p.sends,fun x hx ↦ sub (p.paths x hx),p.odd⟩

theorem fuse (b : Board U T J N z) (hu : u ∈ U) (nj : u ∉ J) (hv : v ∈ N u)
    (ne : u ≠ v) (sl : Slack (U \ {u}) (Fuse N u v)) :
    Board (U \ {u}) T J (Fuse N u v) (collapse (shift u v) z) := by
  have tv := b.targets u hu hv
  have stays (x) (hx : x ∈ U ∪ T) (nx : x ≠ u) : x ∈ (U \ {u}) ∪ T :=
    hx.imp_left fun mem ↦ ⟨mem,nx⟩
  have moves (x) (hx : x ∈ U ∪ T) : shift u v x ∈ (U \ {u}) ∪ T := by
    unfold shift
    split
    · exact stays _ tv.1 ne.symm
    exact stays _ hx (by assumption)
  refine ⟨b.apart.mono_left Set.sdiff_subset,?_,?_,?_,?_,sl⟩
  · intro j hj
    have ju : j ≠ u := by rintro rfl; exact nj hj
    have vj : v ≠ j := by rintro rfl; exact tv.2 hj
    rw [mem_support,send_fixes (by simp [shift,ju]) (by
      intro i _ eq
      by_cases e : i = u
      · simp [shift,e,vj] at eq
      simpa [shift,e] using eq)]
    exact b.marks hj
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := send_support _ _ hy
    exact moves x (b.bits hx)
  · rintro x hx _ ⟨y,hy,rfl⟩
    have ty : y ∈ (U ∪ T) \ J := by
      split at hy
      · exact hy.elim (fun h ↦ b.targets x hx.1 h) (fun h ↦ b.targets u hu h)
      exact b.targets x hx.1 hy
    refine ⟨moves y ty.1,?_⟩
    unfold shift
    split
    · exact tv.2
    exact ty.2
  intro x hx no
  have loop := b.loops x hx.1 no
  refine ⟨x,?_,by simp [shift,show x ≠ u from hx.2]⟩
  split
  · exact .inl loop
  exact loop

end GroupOptimization.DeltaModularIP.Shared.Terminal.ParityBoard

/-! # Deleting an arc or identifying its ends

If identification loses slack on a set, both endpoints belong to its
original neighborhood. Compare this neighborhood with the reduced one
on a witness to failed deletion. Their union still covers the required
neighbors, and their intersection contains the loop even for disjoint
witnesses.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Terminal

open scoped Classical

variable {V : Type} [Fintype V] {U S T : Set V} {N : V → Set V} {u v : V}

private theorem failed_fusion (sl : Slack U N) (sub : S ⊆ U) (ne : S.Nonempty)
    (bad : (hood (Fuse N u v) S).ncard ≤ S.ncard) :
    (hood N S).ncard ≤ S.ncard + 1 ∧ u ∈ hood N S ∧ v ∈ hood N S := by
  have moves (y) (hy : y ∈ hood N S) : shift u v y ∈ hood (Fuse N u v) S := by
    obtain ⟨x,hx,hit⟩ := hy
    refine ⟨x,hx,y,?_,rfl⟩
    split
    · exact .inl hit
    exact hit
  have incl : hood N S ⊆ insert u (hood (Fuse N u v) S) := by
    intro y hy
    by_cases eq : y = u
    · exact .inl eq
    exact .inr (by simpa [shift,eq] using moves y hy)
  have le := (Set.ncard_insert_le u (hood (Fuse N u v) S)).trans (Nat.add_le_add_right bad 1)
  have eq := Set.eq_of_subset_of_ncard_le incl (le.trans (sl S sub ne))
  have hu := eq.symm.subset (Set.mem_insert u _)
  have hv : v ∈ hood (Fuse N u v) S := by simpa [shift] using moves u hu
  exact ⟨(Set.ncard_le_ncard incl).trans le,hu,eq.symm.subset (.inr hv)⟩

private theorem failed_deletion (sl : Slack U N) (sub : T ⊆ U) (ne : T.Nonempty)
    (loop : u ∈ N u) (uv : u ≠ v) (bad : (hood (CutArc N u v) T).ncard ≤ T.ncard) :
    u ∈ hood (CutArc N u v) T := by
  have inside : u ∈ T := by
    by_contra out
    have incl : hood N T ⊆ hood (CutArc N u v) T := by
      rintro y ⟨x,hx,hit⟩
      have neq : x ≠ u := by rintro rfl; exact out hx
      exact ⟨x,hx,by simpa [CutArc,neq] using hit⟩
    exact Nat.not_succ_le_self _ ((sl T sub ne).trans ((Set.ncard_le_ncard incl).trans bad))
  exact ⟨u,inside,by simp [CutArc,loop,uv]⟩

theorem cutFuse :
    open Finset Matrix Module Binary Function Clique Relations Block in
    ∀ {V : Type} [Fintype V] (U : Set V) (N : V → Set V) (u v : V),
      Slack U N → u ∈ U → u ∈ N u → v ∈ N u → u ≠ v →
        Slack U (CutArc N u v) ∨ Slack (U \ {u}) (Fuse N u v) := by
  intro V _ U N u v sl _ loop _ uv
  by_contra! lost
  unfold Slack at lost
  push Not at lost
  obtain ⟨⟨T,t,nt,bt⟩,⟨S,s,ns,bs⟩⟩ := lost
  have sub : S ⊆ U := s.trans Set.sdiff_subset
  have cut : (hood (CutArc N u v) T).ncard ≤ T.ncard := by omega
  have ut := failed_deletion sl t nt loop uv cut
  obtain ⟨bound,us,vs⟩ := failed_fusion (u := u) (v := v) sl sub ns (by omega)
  have join : hood N (S ∪ T) ⊆ hood N S ∪ hood (CutArc N u v) T := by
    rintro y ⟨x,hx|hx,hit⟩
    · exact .inl ⟨x,hx,hit⟩
    by_cases eq : y = v
    · exact .inl (eq.symm ▸ vs)
    refine .inr ⟨x,hx,?_⟩
    unfold CutArc
    split
    · exact ⟨hit,eq⟩
    exact hit
  have upper := (sl _ (Set.union_subset sub t) ns.inl).trans (Set.ncard_le_ncard join)
  have lower : (S ∩ T).ncard + 1 ≤ (hood N S ∩ hood (CutArc N u v) T).ncard := by
    rcases (S ∩ T).eq_empty_or_nonempty with empty|nonempty
    · rw [empty,Set.ncard_empty]
      exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨u,us,ut⟩
    refine (sl _ (Set.inter_subset_left.trans sub) nonempty).trans (Set.ncard_le_ncard ?_)
    rintro y ⟨x,⟨hx,tx⟩,hit⟩
    have neq : x ≠ u := (s hx).2
    exact ⟨⟨x,hx,hit⟩,x,tx,by simpa [CutArc,neq] using hit⟩
  have sources := Set.ncard_union_add_ncard_inter S T
  have targets := Set.ncard_union_add_ncard_inter (hood N S) (hood (CutArc N u v) T)
  omega

end GroupOptimization.DeltaModularIP.Shared.Terminal

/-! # Assigning the last marked nonterminals to terminal neighbors -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Terminal

open Finset Matrix Module Binary Function Clique Relations Block
open scoped Classical

theorem lastAssign :
    ∀ {V : Type} [Fintype V] (U : Set V) (N : V → Set V) (T J : Set V) (z : Bits V),
      Board U T J N z → U ⊆ J → ∃ g, Placed U T J N z g := by
  intro V _ U N T J z board sub
  obtain ⟨L,⟨thin,slack⟩,degree⟩ := prune U N board.slack
  have allowed (u) (hu : u ∈ U) (v) (hv : v ∈ L u) : v ∈ T ∧ v ∉ J := by
    have hit := board.targets u hu (thin u hu hv)
    exact ⟨hit.1.resolve_left (fun h ↦ hit.2 (sub h)),hit.2⟩
  let b : Bits V := U.indicator (fun _ ↦ 1)
  let w := z + b
  have off (x) (hx : x ∉ U) : b x = 0 := Set.indicator_of_notMem hx _
  have stay : support w ⊆ T := by
    intro x hx
    by_cases inside : x ∈ U
    · have h : z x = 1 := nz_one (board.marks (sub inside))
      exact (hx (show w x = 0 by
        change z x + b x = 0
        rw [h,show b x = 1 from Set.indicator_of_mem inside _,double_zero])).elim
    exact (board.bits (show z x ≠ 0 by simpa [w,mem_support,off _ inside] using hx)).resolve_left inside
  obtain ⟨f,hf,count⟩ := assignOdd U L w slack degree
  let g := fun x ↦ if x ∈ U then f x else x
  have fixes (x) (hx : x ∈ T) : g x = x :=
    ite_eq_right (fun hu ↦ Set.disjoint_left.mp board.apart hu hx)
  have sends (x) (hx : x ∈ U) : g x = f x := ite_eq_left hx
  have dest (x) (hx : x ∈ U) := (allowed x hx _ (hf x hx)).1
  refine ⟨g,fixes,fun x hx ↦ by rw [sends _ hx]; exact dest _ hx,?_,?_⟩
  · intro x hx
    have mem : g x ∈ T := by rw [sends _ hx]; exact dest _ hx
    exact bond hx (thin _ hx (by rw [sends _ hx]; exact hf _ hx)) (fixes _ mem).symm
  have agree : collapse g b = collapse f b := send_congr fun x hx ↦
    sends _ (by_contra fun no ↦ hx (off x no))
  have eq : collapse g z = w + collapse f b := by
    have part : z = w + b := by rw [show w = z + b from rfl,add_assoc,twice,add_zero]
    rw [part,map_add,agree,send_same (fun x hx ↦ fixes x (stay hx))]
  unfold wt
  rw [eq]
  let R := J \ U
  have avoid : Disjoint R (hood L U) := by
    apply Set.disjoint_left.mpr
    rintro x hx ⟨u,hu,hx'⟩
    exact (allowed u hu x hx').2 hx.1
  have still : R ⊆ support (w + collapse f b) := by
    intro x hx
    have zero : collapse f b x = 0 := by
      refine send_away fun i hi hit ↦ ?_
      have mem : i ∈ U := by_contra fun no ↦ hi (off i no)
      exact (allowed i mem _ (hf i mem)).2 (hit.symm ▸ hx.1)
    change w x + collapse f b x ≠ 0
    rw [zero,add_zero,show w x = z x + b x from rfl,off x hx.2,add_zero]
    exact board.marks hx.1
  have union : R ∪ U = J := Set.sdiff_union_of_subset sub
  have sum : R.ncard + U.ncard = J.ncard := by
    rw [← Set.ncard_union_eq Set.disjoint_sdiff_left,union]
  change U.ncard ≤ (hood L U ∩ support (w + collapse f b)).ncard at count
  rw [← sum]
  refine le_trans (Nat.add_le_add_left count _) ?_
  rw [← Set.ncard_union_eq (avoid.mono_right Set.inter_subset_left)]
  exact Set.ncard_le_ncard (Set.union_subset still Set.inter_subset_right)

end GroupOptimization.DeltaModularIP.Shared.Terminal

end

/-! # Detecting an extra column by its odd terminal cells -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Terminal

open Finset Matrix Module Binary Function Clique Relations Block
open scoped Classical

variable {K : Type} [AddCommGroup K] [Module (ZMod 2) K]
    {E M V : Type} {S X Y : Set K} {Q B : Submodule (ZMod 2) K}
    {t : K →ₗ[ZMod 2] Bits M} {x y : K}
    {h : K →ₗ[ZMod 2] Bits (M ⊕ V)} {U : Set (M ⊕ V)}

structure Sends [Fintype V] (S : Set K) (h : K →ₗ[ZMod 2] Bits V)
    (D T : Set V) (g : V → V) : Prop where
  fixes : ∀ v ∈ T, g v = v
  sends : ∀ v ∈ D, g v ∈ T
  path : ∀ v ∈ D, pair v (g v) ∈ (lin (internal S h g)).map h

def Inner [Fintype M] [Fintype V] (S : Set K) (h : K →ₗ[ZMod 2] Bits (M ⊕ V))
    (x : K) (g : M ⊕ V → M ⊕ V) :=
  Sends S h (support (h x)) (roots M V) g ∧ 3 ≤ wt (collapse g (h x))

end GroupOptimization.DeltaModularIP.Shared.Terminal

end

/-! # Gluing compatible drawings at a public clique -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Terminal

open Finset Matrix Module Binary Function Clique Relations Block
open scoped Classical

def Glue : Prop :=
  ∀ {K : Type} [AddCommGroup K] [Module (ZMod 2) K] [Fintype K]
    {M N : Type} [Fintype M] [Fintype N] (S X Y : Set K) (Q B : Submodule (ZMod 2) K)
    (t : K →ₗ[ZMod 2] Bits M) (v : K →ₗ[ZMod 2] Bits N),
    Split S X Y Q B → Public B v → Drawing X B v →
    ∀ {V : Type} [Fintype V] (h : K →ₗ[ZMod 2] Bits (M ⊕ V)), Sketch Y Q t h →
      (∀ x ∈ B, Simple (v x) → Simple (h x)) → Drawing S Q t

end GroupOptimization.DeltaModularIP.Shared.Terminal

end

/-! # Projecting a boundary onto the terminal space

On the sum of the public space and the auxiliary columns, read the
public summand alone. The projection is injective on the boundary.
Every boundary trace then equals the original public trace after
adjoining the auxiliary columns.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Terminal

open Relations

namespace Projection

variable {K : Type} [AddCommGroup K] [Module (ZMod 2) K] {M : Type}
    {I X : Set K} {Q B : Submodule (ZMod 2) K}
    {t u : K →ₗ[ZMod 2] Bits M}

theorem extend (t : K →ₗ[ZMod 2] Bits M) (dis : Disjoint (lin I) Q) :
    ∃ u : K →ₗ[ZMod 2] Bits M, (∀ x ∈ Q, u x = t x) ∧ lin I ≤ LinearMap.ker u := by
  let F := Q.subtype.coprod (lin I).subtype
  have ker : LinearMap.ker F = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    rintro ⟨x,y⟩ (eq : x.val + y.val = 0)
    have mem : y.val ∈ Q := by
      rw [eq_neg_of_add_eq_zero_right eq]
      exact Q.neg_mem x.property
    have both : y.val ∈ lin I ⊓ Q := ⟨y.property,mem⟩
    rw [dis.eq_bot,Submodule.mem_bot] at both
    exact Prod.ext (Subtype.ext ((add_zero x.val).symm.trans (both ▸ eq))) (Subtype.ext both)
  obtain ⟨G,left⟩ := F.exists_leftInverse_of_injective ker
  let u := t.comp (Q.subtype.comp ((LinearMap.fst (ZMod 2) Q (lin I)).comp G))
  have read (x : Q) (y : lin I) : u (x.val + y.val) = t x.val := by
    change t (G (F (x,y))).1.val = _
    rw [show G (F (x,y)) = (x,y) from DFunLike.congr_fun left (x,y)]
  refine ⟨u,fun x hx ↦ ?_,fun y hy ↦ LinearMap.mem_ker.mpr ?_⟩
  · simpa using read ⟨x,hx⟩ 0
  simpa using read 0 ⟨y,hy⟩

theorem traces (meet : B = boundary X I Q) (read : ∀ x ∈ Q, u x = t x)
    (zero : lin I ≤ LinearMap.ker u) {R : Set K} (sub : R ⊆ X) :
    (lin R ⊓ B).map u = (lin (R ∪ I) ⊓ Q).map t := by
  rw [show lin (R ∪ I) = lin R ⊔ lin I from Submodule.span_union _ _]
  apply le_antisymm
  · rintro _ ⟨x,⟨hx,hb⟩,rfl⟩
    rw [meet] at hb
    obtain ⟨q,hq,i,hi,rfl⟩ := Submodule.mem_sup.mp hb.2
    refine ⟨q,⟨Submodule.mem_sup.mpr ⟨_,hx,-i,(lin I).neg_mem hi,by abel⟩,hq⟩,?_⟩
    rw [map_add,LinearMap.mem_ker.mp (zero hi),add_zero,read q hq]
  rintro _ ⟨q,⟨h,mem⟩,rfl⟩
  obtain ⟨x,hx,i,hi,rfl⟩ := Submodule.mem_sup.mp h
  have hb : x ∈ B := by
    rw [meet]
    exact ⟨Submodule.span_mono sub hx,
      Submodule.mem_sup.mpr ⟨_,mem,-i,(lin I).neg_mem hi,by abel⟩⟩
  refine ⟨x,⟨hx,hb⟩,?_⟩
  rw [← read _ mem,map_add,LinearMap.mem_ker.mp (zero hi),add_zero]

theorem injective [Fintype M] (pub : Public Q t) (meet : B = boundary X I Q)
    (dis : Disjoint (lin I) B) (read : ∀ x ∈ Q, u x = t x) (zero : lin I ≤ LinearMap.ker u) :
    Set.InjOn u (B : Set K) := by
  intro x hx y hy eq
  have mem : x - y ∈ B := B.sub_mem hx hy
  have both : x - y ∈ lin I ⊓ B := by
    refine ⟨?_,mem⟩
    rw [meet] at mem
    obtain ⟨q,hq,i,hi,same⟩ := Submodule.mem_sup.mp mem.2
    have vanish : t q = 0 := by
      have h := congrArg u same
      rw [map_add,map_sub,eq,sub_self,LinearMap.mem_ker.mp (zero hi),add_zero,read q hq] at h
      exact h
    have hq0 : q = 0 := pub.inj hq Q.zero_mem (vanish.trans (map_zero _).symm)
    rwa [← same,hq0,zero_add]
  rw [dis.eq_bot,Submodule.mem_bot] at both
  exact sub_eq_zero.mp both

end Projection

theorem projectTraces :
    open Finset Matrix Module Binary Function Clique Block in
    open scoped Classical in
    ∀ {K : Type} [AddCommGroup K] [Module (ZMod 2) K] [Fintype K] {M : Type} [Fintype M]
      (S X I : Set K) (Q B : Submodule (ZMod 2) K) (t : K →ₗ[ZMod 2] Bits M),
      Public Q t → Traces S Q t → X ⊆ S → I ⊆ S → B = boundary X I Q →
      Disjoint (lin I) B → Disjoint (lin I) Q →
        ∃ u : K →ₗ[ZMod 2] Bits M, Set.InjOn u (B : Set K) ∧ B.map u ≤ even M ∧
          Traces X B u ∧ (∀ x ∈ Q, u x = t x) ∧ lin I ≤ LinearMap.ker u := by
  intro K _ _ _ M _ S X I Q B t pub tr xs isub meet db dq
  obtain ⟨u,read,zero⟩ := Projection.extend t dq
  refine ⟨u,Projection.injective pub meet db read zero,?_,?_,read,zero⟩
  · have bx : B ≤ lin X := by rw [meet]; exact inf_le_left
    rw [← inf_eq_right.mpr bx,Projection.traces meet read zero Set.Subset.rfl,← pub.full]
    exact Submodule.map_mono inf_le_right
  intro R sub
  rw [Projection.traces meet read zero sub]
  exact tr _ (Set.union_subset (sub.trans xs) isub)

end GroupOptimization.DeltaModularIP.Shared.Terminal

/-! # Matching planes and a choice of five boundary edges -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Terminal

open Finset Matrix Module Binary Function Clique Relations Block
open scoped Classical

variable {K : Type} [AddCommGroup K] [Module (ZMod 2) K]
    {E M V : Type} {S X Y : Set K} {Q B : Submodule (ZMod 2) K}
    {t : K →ₗ[ZMod 2] Bits M} {x y : K}
    {h : K →ₗ[ZMod 2] Bits (M ⊕ V)} {U : Set (M ⊕ V)}
    {N W : Type} {v : K →ₗ[ZMod 2] Bits N} {w d : K}

def special (B : Submodule (ZMod 2) K) (v : K →ₗ[ZMod 2] Bits N) (w : K) :=
  w ∈ B ∧ w ≠ 0 ∧ v w = (fun _ ↦ 1) ∧ ∀ x ∈ B, Simple (v x) ↔ x ≠ w

def five (B : Submodule (ZMod 2) K) (w d : K) :=
  {x ∈ B | x ≠ 0 ∧ x ≠ w ∧ x ≠ d}

def Plane (X : Set K) (B : Submodule (ZMod 2) K) (w : K) (P : Submodule (ZMod 2) K) :=
  P ≤ B ∧ rk P = 2 ∧ w ∈ P ∧ ∃ A ⊆ X, lin A ⊓ B = P

def Repeated (X : Set K) (B : Submodule (ZMod 2) K) (w : K) :=
  ∀ x ∈ B, x ≠ 0 → x ≠ w → ∃ P, Plane X B w P ∧ x ∉ P

def Choice (X : Set K) (Q B : Submodule (ZMod 2) K) (w d : K) :=
  d ∈ B ∧ d ≠ 0 ∧ d ≠ w ∧
  (∀ P, P ≤ B → rk P = 2 → w ∈ P → d ∉ P → Plane X B w P) ∧
  (∀ P, P ≤ B → rk P = 2 → w ∉ P → d ∉ P → P ≤ Q → B ≤ Q)

end GroupOptimization.DeltaModularIP.Shared.Terminal

end

/-! # Counting points in the union of two binary planes -/

namespace GroupOptimization.DeltaModularIP.Shared.Terminal.Five

open Module
open scoped Classical

variable {K : Type} [AddCommGroup K] [Module (ZMod 2) K] [Fintype K]
    {B P R : Submodule (ZMod 2) K} {w : K}

theorem card (B : Submodule (ZMod 2) K) : (B : Set K).ncard = 2 ^ rk B := by
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  change Fintype.card ↥B = _
  rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card]
  rfl

theorem smaller (dim : rk B = 3) (sub : P ≤ B) (proper : P ≠ B) : rk P ≤ 2 := by
  by_contra! high
  exact proper (Submodule.eq_of_le_of_finrank_le sub
    (show rk B ≤ rk P by omega))

theorem extend (dim : rk B = 3) (plane : rk P = 2)
    (more : P ≤ R) (le : R ≤ B) (ne : R ≠ P) : R = B := by
  by_contra out
  have low := smaller dim le out
  exact ne (Submodule.eq_of_le_of_finrank_le more (low.trans plane.ge)).symm

theorem union_planes (dim : rk B = 3) (ps : P ≤ B) (rs : R ≤ B)
    (pd : rk P = 2) (rd : rk R = 2) (ne : P ≠ R) :
    ((P : Set K) ∪ (R : Set K)).ncard = 6 := by
  have full : P ⊔ R = B := by
    apply extend dim pd le_sup_left (sup_le ps rs)
    intro eq
    apply ne
    exact (Submodule.eq_of_le_of_finrank_le (le_sup_right.trans eq.le)
      (show rk P ≤ rk R by omega)).symm
  have sum : rk (P ⊔ R) + rk (P ⊓ R) = rk P + rk R :=
    Submodule.finrank_sup_add_finrank_inf_eq P R
  rw [full] at sum
  have inter : rk (P ⊓ R) = 1 := by omega
  have ci : ((P : Set K) ∩ (R : Set K)).ncard = 2 := by
    change (↑(P ⊓ R) : Set K).ncard = 2
    rw [card, inter, pow_one]
  have count := Set.ncard_union_add_ncard_inter (P : Set K) (R : Set K)
  rw [ci,card,card,pd,rd] at count
  omega

theorem other (P : Submodule (ZMod 2) K) (dim : 2 ≤ rk P) (w : K) :
    ∃ x ∈ P, x ≠ 0 ∧ x ≠ w := by
  by_contra! no
  have sub : (P : Set K) ⊆ {0,w} := by
    intro x hx
    by_cases eq : x = 0
    · exact .inl eq
    exact .inr (no x hx eq)
  have high : 2^2 ≤ (P : Set K).ncard := by
    rw [card]
    exact Nat.pow_le_pow_right (by decide) dim
  have small := (Set.ncard_le_ncard sub).trans (Set.ncard_insert_le ..)
  rw [Set.ncard_singleton] at small
  omega

omit [Fintype K] in
theorem covered (sub : (B : Set K) ⊆ (P : Set K) ∪ (R : Set K)) : B ≤ P ∨ B ≤ R := by
  by_cases left : B ≤ P
  · exact .inl left
  obtain ⟨x,hx,nx⟩ := Set.not_subset.mp
    (show ¬ (B : Set K) ⊆ (P : Set K) from left)
  have rx := (sub hx).resolve_left nx
  right
  intro y hy
  rcases sub hy with py | ry
  · rcases sub (B.add_mem hx hy) with pxy | rxy
    · exact (nx ((P.add_mem_iff_left py).mp pxy)).elim
    exact (R.add_mem_iff_right rx).mp rxy
  exact ry

end GroupOptimization.DeltaModularIP.Shared.Terminal.Five

/-! # Lifting a failed cut through a one-column projection -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Terminal

open Finset Matrix Module Binary Function Clique Relations Block
open scoped Classical

variable {K : Type} [AddCommGroup K] [Module (ZMod 2) K]
    {E M V : Type} {S X Y : Set K} {Q B : Submodule (ZMod 2) K}
    {t : K →ₗ[ZMod 2] Bits M} {x y : K}
    {H : Submodule (ZMod 2) K} {T : Set K}
    {p : K →ₗ[ZMod 2] K} {e : K}

def TwoSum (S : Set K) (H : Submodule (ZMod 2) K) :=
  ∃ x ∈ S, x ≠ 0 ∧ Sums (outside S H) x

end GroupOptimization.DeltaModularIP.Shared.Terminal

end
