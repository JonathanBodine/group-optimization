import GroupOptimization.DeltaModularIP.Shared.Flow.Equality
import GroupOptimization.DeltaModularIP.Shared.Flow.MeshBridge
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.RingTheory.Localization.FractionRing

/-! # Every state in a nontrivial fence lies on the given sheet -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Mesh

open Finset Matrix Module Cap
open scoped Classical

open Relation DirectedPaths

variable {U I V : Type} {f : I → Dart V} {D : Digraph (State V)}
    {A B C : Set V} {x y z : State V} {R X : Finset V}
    {h w m n b c s k : ℕ} {M : Mesh f h w}

open FenceClosure

private theorem meshLine {a : Set (State V)} (edges : ∀ ⦃x y⦄, D.Adj x y → x ∈ a ∧ y ∈ a)
    (L : DirPath D) {u v : State V} (hu : u ∈ L.verts) (hv : v ∈ L.verts) (ne : u ≠ v) :
    ∀ x ∈ L.verts, x ∈ a := by
  obtain ⟨⟨L,nonempty,chain⟩,_⟩ := L
  change u ∈ L at hu
  change v ∈ L at hv
  match L with
  | [] => exact (nonempty rfl).elim
  | [_] => exact (ne ((List.mem_singleton.mp hu).trans (List.mem_singleton.mp hv).symm)).elim
  | p :: q :: W =>
    apply chain.induction (fun x ↦ x ∈ a) _ (fun _ _ e _ ↦ (edges e).2)
    exact fun _ ↦ (edges (List.isChain_cons_cons.mp chain).1).1

private theorem crossed {a : Set (State V)} (edges : ∀ ⦃x y⦄, D.Adj x y → x ∈ a ∧ y ∈ a)
    (L : DirPath D) (P : Linkage D n) (size : 2 ≤ n)
    (meet : ∀ i, ∃ x ∈ L.verts, x ∈ (P.paths i).verts) : ∀ x ∈ L.verts, x ∈ a := by
  obtain ⟨x,hx,tx⟩ := meet ⟨0,by omega⟩
  obtain ⟨y,hy,ty⟩ := meet ⟨1,by omega⟩
  exact meshLine edges L hx hy (fun e ↦ P.disjoint (by simp) tx (e.symm ▸ ty))

theorem on_sheet {a : Set (State V)} (edges : ∀ ⦃x y⦄, D.Adj x y → x ∈ a ∧ y ∈ a)
    (hs : 2 ≤ s) (F : AlternatingFence D (2*s) s) (v : State V)
    (hv : F.UsesVertex v) : v ∈ a := by
  have meet (i j) : ∃ x ∈ (F.rows.paths i).verts, x ∈ (F.cols.paths j).verts := by
    have hit : (F.contact i j).start ∈ (F.contact i j).verts := List.head_mem _
    exact ⟨_,(F.onRow i j).sublist.subset hit,(F.onCol i j).sublist.subset hit⟩
  rcases hv with ⟨i,hi⟩|⟨j,hj⟩
  · exact crossed edges _ _ hs (meet i) _ hi
  apply crossed edges _ F.rows (by omega) _ _ hj
  intro i
  obtain ⟨x,l,r⟩ := meet i j
  exact ⟨x,r,l⟩

end GroupOptimization.DeltaModularIP.Shared.Flow.Mesh

end

/-! # Passing from anchored fence columns to a disjoint physical grid -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow

open Finset Matrix Module Cap
open scoped Classical

open Relation DirectedPaths

variable {U I V : Type} {f : I → Dart V} {D : Digraph (State V)}
    {A B C : Set V} {x y z : State V} {R X : Finset V}
    {h w m n b c s k : ℕ} {M : Mesh f h w}

private theorem reverse_arc (a : (directed f).Adj x y) :
    (directed f).Adj (mate y) (mate x) := by
  obtain ⟨i,e⟩ := a
  refine ⟨i,?_⟩
  rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact Or.inr ⟨rfl,rfl⟩
  exact Or.inl ⟨mate_twice _,mate_twice _⟩

private theorem go_back (sub : D ≤ inside f R) {B : Set (State V)}
    (h : FenceClosure.Route D B x y) (sheet : ∀ v ∈ B, v.1 = y.1 → v = y) :
    Transit f (insert x.1 ((Prod.fst '' B) \ {y.1})) (mate y) (mate x) := by
  let A := insert x.1 ((Prod.fst '' B) \ {y.1})
  have aux {z} (p : FenceClosure.Route D B x z) :
      Transit f A (mate y) (mate x) ∨ (z.1 ∈ A ∧ Transit f A (mate z) (mate x)) := by
    induction p with
    | refl => exact Or.inr ⟨Set.mem_insert _ _,.refl⟩
    | @tail v w _ e ih =>
      rcases ih with good|⟨mem,back⟩
      · exact Or.inl good
      have now : Transit f A (mate w) (mate x) :=
        back.head ⟨reverse_arc (sub e.1).2.2,mem⟩
      by_cases eq : w.1 = y.1
      · exact Or.inl (sheet w e.2 eq ▸ now)
      exact Or.inr ⟨Or.inr ⟨⟨_,e.2,rfl⟩,eq⟩,now⟩
  exact (aux h).elim id And.right

theorem boardMesh :
    ∀ {I V : Type} (f : I → Dart V) (R : Finset V) (s b c : ℕ), 2 ≤ s →
      Board f R b c s → ∃ M : Mesh f (2*s) s, FixedMesh M R b c := by
  rintro I V f R s b c hs ⟨D,sub,⟨A,sheet,edges⟩,F,anchor⟩
  obtain ⟨N,roots,cover⟩ := meshModel F
  let M : Mesh f (2*s) s := {
    cell := fun i ↦ Prod.fst '' N.bag i
    root := N.root
    mem := fun i ↦ ⟨_,N.mem i,rfl⟩
    separate := by
      rintro v i j ⟨x,hx,rfl⟩ ⟨y,hy,same⟩
      have ax := Mesh.on_sheet edges hs F x (cover i x hx)
      have ay := Mesh.on_sheet edges hs F y (cover j y hy)
      have eq := (mate_cases same).resolve_right (fun e ↦ sheet x ax (e ▸ ay))
      exact N.unique hx (eq ▸ hy)
    step := by
      intro i j e
      have lift {x y} (p : FenceClosure.Route D (N.bag j) x y) :
          Transit f (Prod.fst '' N.bag j) x y := by
        induction p with
        | refl => exact .refl
        | tail _ h ih => exact ih.tail ⟨(sub h.1).2.2,_,h.2,rfl⟩
      exact lift (N.route e)
    retreat := by
      intro i j e
      apply go_back sub (N.route e)
      intro v hv eq
      have ay := Mesh.on_sheet edges hs F _ (cover j _ (N.mem j))
      have ax := Mesh.on_sheet edges hs F _ (cover j _ hv)
      exact (mate_cases eq).resolve_right (fun h ↦ sheet _ ay (h ▸ ax)) }
  refine ⟨M,fun X size T center ↦ le_trans (card_le_card ?_) (anchor X size T center)⟩
  intro j hj
  obtain ⟨i,notin⟩ := (mem_filter.mp hj).2
  have h : N.root (i,j) ∈ (F.cols.paths j).verts := by
    rw [roots]
    exact (F.onCol i j).sublist.subset (List.getLast_mem _)
  exact mem_filter.mpr ⟨mem_univ _,_,h,notin⟩

end GroupOptimization.DeltaModularIP.Shared.Flow

end

/-! # From a mesh network construction to physical feedback -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow

open Finset Matrix Module Cap
open scoped Classical

theorem networkReduction :
    MeshNetwork → NoBoard := by
  intro build p a
  obtain ⟨q,exclude⟩ := networkBound p a
  obtain ⟨b,s,hs,make⟩ := build a (p+a+1) q (by omega)
  refine ⟨b,s,hs,?_⟩
  intro I V _ _ f R pack lim persistent fence
  obtain ⟨M,stable⟩ := boardMesh f R s b 78 hs fence
  exact exclude f pack lim (make f R lim persistent M stable)

end GroupOptimization.DeltaModularIP.Shared.Flow

end

/-! # Bounded physical feedback in a signed directed lift -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow

open Finset Matrix Module Cap
open scoped Classical

theorem meshNetwork : MeshNetwork := by
  intro a k q pos
  obtain ⟨l,t,make⟩ := oneNetwork a q
  obtain ⟨b,s,hs,arr⟩ := meshArrangement k l t pos
  exact ⟨b,s,hs,fun f R lim stable M fixed ↦ make f k lim (arr f R stable M fixed)⟩

theorem noBoard : NoBoard := networkReduction meshNetwork

theorem longPath : LongPath := boardReduction noBoard

theorem noCenter : NoCenter := pathReduction longPath

theorem physicalFeedback : PhysicalFeedback := criticalReduction noCenter

end GroupOptimization.DeltaModularIP.Shared.Flow

end

/-! # Pinning private blocks and splitting in the mixed system -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow

open Finset Matrix Module Cap
open scoped Classical

theorem wingPin : WingPin := pinWings physicalFeedback

end GroupOptimization.DeltaModularIP.Shared.Flow

end

/-! # Separating the geometric and algebraic parts of the port argument -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Equality

open Finset GainGraphs
open scoped Classical

variable {V I G : Type} [AddCommGroup G] {w : ℕ}

/-- The terminal state is the departure reading in the exterior. -/
def Leaves (f : I → Dart V) (τ : Terminals V w) : Prop :=
  ∀ z x y, (directed f).Adj x y → x.1 = (τ z).1 → x = τ z

/-- A witness may use arbitrary exterior edges, including cycles disjoint from the ports. -/
def OpenWord (f : I → Dart V) (γ : I → G) (τ : Terminals V w) (k : ℕ) (g : G) : Prop :=
  ∃ (E : Finset I) (P : Finset (Bool × Fin w)),
    (P.filter fun i ↦ i.1).card = (P.filter fun i ↦ !i.1).card ∧ P.card ≤ 4*k ∧
    (∑ i ∈ E, Values f i) = (∑ z ∈ P, atom (τ z)) ∧ (∑ i ∈ E, γ i) = g

/-- A walk may repeat edges, and its terminal indices need not be distinct. -/
def Passage (f : I → Dart V) (γ : I → G) (τ : Terminals V w) (X : Finset V)
    (d e : Bool) (g : G) : Prop :=
  ∃ (a b : Fin w) (W : Walk (gainLift f γ)), W.start = τ (d,a) ∧
    W.finish = mate (τ (e,b)) ∧ W.Avoids (both X) ∧ W.gain = g

def detected (f : I → Dart V) (γ : I → G) (τ : Terminals V w) (X : Finset V) : AddSubgroup G :=
  AddSubgroup.closure {g | Passage f γ τ X true false g ∨
    ∃ a b, Passage f γ τ X true true a ∧ Passage f γ τ X false false b ∧ a + b = g}

def Detects (f : I → Dart V) (γ : I → G) (τ : Terminals V w) (b : ℕ)
    (H : AddSubgroup G) : Prop :=
  ∀ X : Finset V, X.card ≤ b →
    (∀ d, ∃ a, Passage f γ τ X d d a) ∧ H ≤ detected f γ τ X

def PortCut : Prop :=
  ∀ p h : ℕ, ∃ b : ℕ, ∀ {V I G : Type} [Fintype V] [Fintype I] [AddCommGroup G] [Fintype G]
    {w : ℕ} (f : I → Dart V) (γ : I → G) (τ : Terminals V w) (H : AddSubgroup G),
    Fintype.card G ≤ h → (lift (Set.range f)).Pack univ p → Separated τ → Leaves f τ →
    Detects f γ τ b H → (∀ g, OpenWord f γ τ h g → g ∈ H) →
    ∀ g ∈ H, OpenWord f γ τ h g

def PortGeometry : Prop :=
  ∀ p h b : ℕ, ∃ t : ℕ, ∀ {V I G : Type} [Fintype V] [Fintype I] [AddCommGroup G] [Fintype G]
    (f : I → Dart V) (γ : I → G) (R : Finset V) (H : AddSubgroup G),
    Fintype.card G ≤ h → (lift (Set.range f)).Pack univ p → gains f γ R ≤ H →
    (∀ X : Finset V, X.card ≤ t → ∃ S, Hub f (R \ X) S ∧ H ≤ gains f γ (sites S)) →
    ∃ (V' I' : Type) (_ : Fintype V') (_ : Fintype I') (w : ℕ)
      (f' : I' → Dart V') (γ' : I' → G) (τ : Terminals V' w),
      (lift (Set.range f')).Pack univ p ∧ Separated τ ∧ Leaves f' τ ∧ Detects f' γ' τ b H ∧
      ∀ g, OpenWord f' γ' τ h g → Realized f γ R g

end GroupOptimization.DeltaModularIP.Shared.Flow.Equality

end

/-! # The signed matching model on individual states -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Equality

open Wick Finset
open scoped Classical

variable {K V I G : Type} [AddCommGroup G] {w : ℕ}

abbrev Port (w : ℕ) := Bool × Fin w
abbrev Probe (w : ℕ) (K : Type) := Bool × (Fin w → K)
abbrev Label (w : ℕ) (K V : Type) := Probe w K ⊕ State V

/-- A matching edge at a site, a physical edge, or a connection from
a test vector to a hole. The weight of a test vector may be arbitrary. -/
inductive Bond (f : I → Dart V) (γ : I → G) (τ : Terminals V w) :
    Label w K V → Label w K V → G → Prop
  | stay (x) : Bond f γ τ (.inr x) (.inr (mate x)) 0
  | step (i) : Bond f γ τ (.inr (f i).tail) (.inr (mate (f i).head)) (γ i)
  | hole (d v i) : Bond f γ τ (.inl (d,v)) (.inr (mate (τ (d,i)))) 0
  | flip {x y g} : Bond f γ τ x y g → Bond f γ τ y x g

def states (L : List V) : List (State V) := L.flatMap fun v ↦ [(v,true),(v,false)]

end GroupOptimization.DeltaModularIP.Shared.Flow.Equality

end

/-! # Bordering an invertible skew matrix -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Equality

open Matrix Finset Wick
open scoped Classical

variable {U V K : Type} [Field K] [Fintype V] {w : ℕ}

def border (T : Matrix V V K) (D : U → V → K) : U ⊕ V → U ⊕ V → K
  | .inl _, .inl _ => 0
  | .inl u, .inr y => -D u y
  | .inr x, .inl v => D v x
  | .inr x, .inr y => T x y

def hole (τ : Terminals V w) (z : Port w) := mate (τ z)

def plugs (τ : Terminals V w) (u : Probe w K) : State V → K :=
  ∑ i, u.2 i • Pi.single (hole τ (u.1,i)) 1

def block (R : Matrix (Port w) (Port w) K) (x y : Probe w K) : K :=
  x.2 ⬝ᵥ R.submatrix (Prod.mk x.1) (Prod.mk y.1) *ᵥ y.2

end GroupOptimization.DeltaModularIP.Shared.Flow.Equality

end

/-! # Independent variables for physical and matching edges -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Equality

open GainGraphs Matrix Finset Wick
open scoped Classical

variable {V I G : Type} [AddCommGroup G] {w : ℕ}

def leftEnd (f : I → Dart V) : I ⊕ V → State V
  | .inl i => (f i).tail
  | .inr v => (v,true)

def rightEnd (f : I → Dart V) : I ⊕ V → State V
  | .inl i => mate (f i).head
  | .inr v => (v,false)

def charge (γ : I → G) : I ⊕ V → G
  | .inl i => γ i
  | .inr _ => 0

abbrev Pol (V I : Type) := MvPolynomial (I ⊕ V) ℂ
abbrev Fn (V I : Type) := FractionRing (Pol V I)

def char (V I : Type) (j : AddChar G ℂ) (g : G) : Fn V I :=
  algebraMap (Pol V I) (Fn V I) (MvPolynomial.C (j g))

def alt {U R : Type} [CommRing R] (x y : U) (c : R) : Matrix U U R :=
  of fun a b ↦ (if x = a ∧ y = b then c else 0) - (if x = b ∧ y = a then c else 0)

def adjacency {R : Type} [CommRing R] [Fintype V] [Fintype I]
    (f : I → Dart V) (c : I ⊕ V → R) : Matrix (State V) (State V) R :=
  ∑ e, alt (leftEnd f e) (rightEnd f e) (c e)

def poly [Fintype V] [Fintype I] (f : I → Dart V) (c : I ⊕ V → ℂ) :
    Matrix (State V) (State V) (Pol V I) :=
  adjacency f (fun e ↦ MvPolynomial.X e * MvPolynomial.C (c e))

def generic [Fintype V] [Fintype I] (f : I → Dart V) (c : I ⊕ V → ℂ) :
    Matrix (State V) (State V) (Fn V I) :=
  (poly f c).map (algebraMap (Pol V I) (Fn V I))

def twist (γ : I → G) (j : AddChar G ℂ) (e : I ⊕ V) : ℂ :=
  j (charge γ e)

def response [Fintype V] [Fintype I] (f : I → Dart V) (γ : I → G) (τ : Terminals V w)
    (j : AddChar G ℂ) : Matrix (Port w) (Port w) (Fn V I) :=
  (generic f (twist γ j))⁻¹.submatrix (hole τ) (hole τ)

end GroupOptimization.DeltaModularIP.Shared.Flow.Equality

end

/-! # A matching gives a binary open word -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Equality

open Wick Finset
open scoped Classical

variable {K V I G : Type} [AddCommGroup G] {w : ℕ} {f : I → Dart V}
  {γ : I → G} {τ : Terminals V w}

private abbrev Load (V : Type) := (V → ℤ) × (Bool → ℕ)
private def unitSide (d b : Bool) := if d = b then 1 else 0
private def weight : Label w K V → Load V
  | .inl (d,_) => (0,unitSide d)
  | .inr x => (atom x,0)

private def phys (f : I → Dart V) (i : I) : Load V := (Values f i,0)
private def port (τ : Terminals V w) (z : Port w) : Load V := (-atom (τ z),unitSide z.1)

private lemma opposite (x : State V) : atom (mate x) = -atom x := by
  obtain ⟨u,b⟩ := x
  ext v
  cases b <;> by_cases h : v = u <;> simp [mate,atom,sgn,h]

private lemma classify {x y : Label w K V} {g : G} (b : Bond f γ τ x y g) :
    (weight x + weight y = 0 ∧ g = 0) ∨
    (∃ i, weight x + weight y = phys f i ∧ g = γ i ∧
      (.inr (f i).tail = x ∨ .inr (f i).tail = y)) ∨
    (∃ z, weight x + weight y = port τ z ∧ g = 0 ∧
      (.inr (mate (τ z)) = x ∨ .inr (mate (τ z)) = y)) := by
  induction b with
  | stay x => exact Or.inl ⟨by simp [weight,opposite],rfl⟩
  | step i =>
    exact Or.inr (Or.inl ⟨i,by simp [weight,phys,Values,Dart.val,opposite,sub_eq_add_neg],
      rfl,Or.inl rfl⟩)
  | hole d v i => exact Or.inr (Or.inr ⟨(d,i),by simp [weight,port,opposite],rfl,Or.inr rfl⟩)
  | flip _ ih =>
    rw [add_comm]
    exact ih.imp_right (fun h ↦ h.imp (fun ⟨i,a,b,c⟩ ↦ ⟨i,a,b,c.symm⟩)
      (fun ⟨i,a,b,c⟩ ↦ ⟨i,a,b,c.symm⟩))

private lemma paired {L : List (Label w K V)} {g : G} (r : Paired (Bond f γ τ) L g)
    (single : ∀ x : State V, L.count (.inr x) ≤ 1) :
    ∃ (E : Finset I) (P : Finset (Port w)),
      (∀ i ∈ E, .inr (f i).tail ∈ L) ∧ (∀ z ∈ P, .inr (mate (τ z)) ∈ L) ∧
      (L.map weight).sum = (∑ i ∈ E, phys f i) + (∑ z ∈ P, port τ z) ∧
      (∑ i ∈ E, γ i) = g := by
  induction r with
  | nil => exact ⟨∅,∅,by simp⟩
  | @pair x y L M a b edge _ ih =>
    have h (v : State V) := single v
    simp only [List.count_cons,List.count_append,beq_iff_eq] at h
    have safe (v : State V) : (L ++ M).count (Sum.inr v) ≤ 1 := by
      rw [List.count_append]
      have := h v
      omega
    have fresh (v : State V) (e : .inr v = x ∨ .inr v = y) : Sum.inr v ∉ L ++ M := by
      intro t
      have pos := List.count_pos_iff.mpr t
      rw [List.count_append] at pos
      rcases e with rfl|rfl <;> have := h v <;> simp at this <;> omega
    have old {z} (hz : z ∈ L ++ M) : z ∈ x :: (L ++ y :: M) := by
      simp at hz ⊢
      tauto
    have inL {z} (hz : z = x ∨ z = y) : z ∈ x :: (L ++ y :: M) := by
      simp
      tauto
    obtain ⟨E,P,u,v,wt,gn⟩ := ih safe
    have eq : ((x :: (L ++ y :: M)).map weight).sum =
        weight x + weight y + ((∑ i ∈ E, phys f i) + (∑ z ∈ P, port τ z)) := by
      rw [← wt]
      simp only [List.map_cons,List.map_append,List.sum_cons,List.sum_append]
      abel
    rcases classify edge with ⟨c,rfl⟩ | ⟨i,c,rfl,t⟩ | ⟨z,c,rfl,t⟩
    · exact ⟨E,P,fun j hj ↦ old (u j hj),fun j hj ↦ old (v j hj),
        by rw [eq,c,zero_add],by rw [gn,zero_add]⟩
    · have hi : i ∉ E := fun m ↦ fresh _ t (u i m)
      refine ⟨insert i E,P,?_,fun j hj ↦ old (v j hj),?_,?_⟩
      · intro j hj
        rcases mem_insert.mp hj with rfl|m
        · exact inL t
        · exact old (u j m)
      · rw [eq,c,sum_insert hi,add_assoc]
      · rw [sum_insert hi,gn]
    · have hz : z ∉ P := fun m ↦ fresh _ t (v z m)
      refine ⟨E,insert z P,fun j hj ↦ old (u j hj),?_,?_,by rw [gn,zero_add]⟩
      · intro j hj
        rcases mem_insert.mp hj with rfl|m
        · exact inL t
        · exact old (v j m)
      · rw [eq,c,sum_insert hz]
        abel

@[simp] lemma states_mem (L : List V) (x : State V) : x ∈ states L ↔ x.1 ∈ L := by
  obtain ⟨v,b⟩ := x
  cases b <;> simp [states]

lemma states_nodup {L : List V} (nd : L.Nodup) : (states L).Nodup := by
  induction L with
  | nil => simp [states]
  | cons v L ih =>
    have ⟨no,tail⟩ := List.nodup_cons.mp nd
    change ((v,true) :: (v,false) :: states L).Nodup
    simp [no,ih tail]

private lemma once (M : List (Probe w K)) {L : List V} (nd : L.Nodup) (x : State V) :
    (M.map Sum.inl ++ (states L).map Sum.inr).count (Sum.inr x) ≤ 1 := by
  have no : (M.map Sum.inl).count (Sum.inr x) = 0 := List.count_eq_zero_of_not_mem (by simp)
  rw [List.count_append,no,zero_add]
  exact List.nodup_iff_count_le_one.mp ((states_nodup nd).map Sum.inr_injective) _

private lemma load (L : List V) (M : List (Probe w K)) :
    ((M.map Sum.inl ++ (states L).map Sum.inr).map weight).sum =
      ((0 : V → ℤ),fun d ↦ (M.filter (fun z ↦ z.1 == d)).length) := by
  induction L with
  | nil =>
    induction M with
    | nil => rfl
    | cons z M ih =>
      rw [List.map_cons,List.cons_append,List.map_cons,List.sum_cons,ih]
      obtain ⟨b,v⟩ := z
      ext d
      · simp [weight]
      · cases b <;> cases d <;> simp [weight,unitSide,add_comm]
  | cons v L ih =>
    change ((M.map Sum.inl ++ (Sum.inr (v,true) :: Sum.inr (v,false) ::
      (states L).map Sum.inr)).map weight).sum = _
    rw [← ih]
    have op : atom (v,false) = -atom (v,true) := opposite (v,true)
    simp [weight,op]
    ext <;> simp

theorem matchPort :
    ∀ {K V I G : Type} [AddCommGroup G] {w h : ℕ} (f : I → Dart V) (γ : I → G)
      (τ : Terminals V w) (L : List V) (M : List (Probe w K)) (g : G),
      L.Nodup → Test Prod.fst M → M.length ≤ 4*h →
      Paired (Bond f γ τ) (M.map Sum.inl ++ (states L).map Sum.inr) g → OpenWord f γ τ h g := by
  intro K V I G _ w h f γ τ L M g nd test len pair
  obtain ⟨E,P,_,_,wt,gn⟩ := paired pair (once M nd)
  rw [load] at wt
  have value := congrArg Prod.fst wt
  simp [phys,port,Prod.fst_sum] at value
  have count (d : Bool) := congrArg (fun z ↦ z.2 d) wt
  have trueCount := count true
  have falseCount := count false
  simp [phys,port,unitSide,Prod.snd_sum,Finset.sum_apply] at trueCount falseCount
  have size := card_filter_add_card_filter_not (s := P) (fun z ↦ z.1)
  have bound (N : List (Probe w K)) : (N.filter Prod.fst).length + (N.filter (fun x ↦ !x.1)).length = N.length := by
    induction N with
    | nil => rfl
    | cons z N ih => obtain ⟨b,v⟩ := z; cases b <;> simp <;> omega
  have sm := bound M
  unfold Test at test
  simp at size
  have equality := trueCount.symm.trans (test.trans falseCount)
  have size' := (congrArg₂ (· + ·) trueCount falseCount).symm.trans sm
  exact ⟨E,P,by simp; exact equality,by rw [← size]; exact size'.le.trans len,by exact sub_eq_zero.mp (by simpa [sub_eq_add_neg] using value.symm),gn⟩

end GroupOptimization.DeltaModularIP.Shared.Flow.Equality

end

/-! # Nonvanishing at the reference matching -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Equality

open Matrix Finset Wick
open scoped Classical

variable {V I G R S : Type} [AddCommGroup G] [CommRing R] [CommRing S]
  [Fintype V] [Fintype I] (f : I → Dart V)

theorem adjacency_map (c : I ⊕ V → R) (g : R →+* S) :
    (adjacency f c).map g = adjacency f (fun e ↦ g (c e)) := by
  ext x y
  simp only [adjacency,Matrix.map_apply,Matrix.sum_apply,alt,of_apply,map_sum,map_sub]
  exact sum_congr rfl fun _ _ ↦ by split_ifs <;> simp

theorem generic_eq (c : I ⊕ V → ℂ) :
    generic f c = adjacency f (fun e ↦ algebraMap (Pol V I) (Fn V I)
      (MvPolynomial.X e * MvPolynomial.C (c e))) := adjacency_map f _ _

theorem generic_skew (c : I ⊕ V → ℂ) :
    (generic f c)ᵀ = -generic f c := by
  rw [generic_eq]
  ext x y
  simp only [adjacency,transpose_apply,Matrix.neg_apply,Matrix.sum_apply,alt,of_apply]
  rw [← sum_neg_distrib]
  apply sum_congr rfl
  intro i _
  rw [neg_sub]

private def setting : I ⊕ V → ℂ := Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)

private def canonical (V : Type) : Matrix (State V) (State V) ℂ :=
  of fun x y ↦ if mate x = y then (if x.2 then 1 else -1) else 0

private theorem ref_eq (c : I ⊕ V → ℂ) (one : ∀ v, c (.inr v) = 1) :
    (poly f c).map (MvPolynomial.eval setting) = canonical V := by
  rw [poly,adjacency_map]
  ext ⟨v,a⟩ ⟨u,b⟩
  cases a <;> cases b <;> simp [adjacency,Matrix.sum_apply,Fintype.sum_sum_type,alt,
    leftEnd,rightEnd,setting,one,canonical,mate,ite_and,Finset.sum_ite_eq',sum_sub_distrib]
  by_cases h : v = u
  · simp [h]
  simp [h,Ne.symm h]

private theorem ref_inv (V : Type) [Fintype V] : canonical V * -canonical V = 1 := by
  ext ⟨v,a⟩ ⟨u,b⟩
  rw [Matrix.mul_apply,sum_eq_single (mate (v,a))]
  · cases a <;> cases b <;> by_cases h : v = u <;> simp [canonical,mate,Matrix.one_apply,h]
  · intro z _ h
    simp [canonical,Ne.symm h]
  · simp

theorem generic_unit (c : I ⊕ V → ℂ) (one : ∀ v, c (.inr v) = 1) :
    IsUnit (generic f c).det := by
  apply isUnit_iff_ne_zero.mpr
  intro z
  replace z := ((algebraMap (Pol V I) (Fn V I)).map_det (poly f c)).trans z
  have hp := (IsFractionRing.injective (Pol V I) (Fn V I)).eq_iff.mp
    (z.trans (map_zero _).symm)
  have ev := (MvPolynomial.eval setting).map_det (poly f c)
  rw [hp,map_zero] at ev
  change 0 = ((poly f c).map (MvPolynomial.eval setting)).det at ev
  rw [ref_eq f c one] at ev
  have eq := congrArg Matrix.det (ref_inv V)
  rw [det_mul,← ev,zero_mul,det_one] at eq
  exact zero_ne_one eq

omit [Fintype V] in
private theorem ref_pf (L : List V) (nd : L.Nodup) :
    pf (fun x y ↦ canonical V x y) (states L) = 1 := by
  induction L with
  | nil => rfl
  | cons v L ih =>
    have ⟨no,tail⟩ := List.nodup_cons.mp nd
    change pf _ ((v,true) :: (v,false) :: states L) = 1
    rw [pf_cons,contract,ih tail,contract_zero]
    · simp [canonical,mate]
    intro x hx
    have ne : mate (v,true) ≠ x := fun eq ↦ no (by rw [← eq] at hx; exact (states_mem _ _).mp hx)
    simp [canonical,ne]

theorem generic_pf (c : I ⊕ V → ℂ) (one : ∀ v, c (.inr v) = 1)
    (L : List V) (nd : L.Nodup) :
    pf (fun x y ↦ generic f c x y) (states L) ≠ 0 := by
  let φ := algebraMap (Pol V I) (Fn V I)
  let ε : Pol V I →+* ℂ := MvPolynomial.eval setting
  let R := fun a b ↦ ∃ p : Pol V I, φ p = a ∧ ε p = b
  have ok := pf_rel R ⟨1,map_one _,map_one _⟩ ⟨0,map_zero _,map_zero _⟩
    (fun ⟨p,h,k⟩ ⟨q,u,v⟩ ↦ ⟨p*q,by rw [map_mul,h,u],by rw [map_mul,k,v]⟩)
    (fun ⟨p,h,k⟩ ⟨q,u,v⟩ ↦ ⟨p-q,by rw [map_sub,h,u],by rw [map_sub,k,v]⟩)
    id (fun x y ↦ generic f c x y) (fun x y ↦ canonical V x y)
    (fun x y ↦ ⟨poly f c x y,rfl,congrArg (fun T ↦ T x y) (ref_eq f c one)⟩) (states L)
  obtain ⟨p,a,b⟩ := ok
  rw [List.map_id,ref_pf L nd] at b
  intro z
  have hp := (IsFractionRing.injective (Pol V I) (Fn V I)).eq_iff.mp
    ((a.trans z).trans (map_zero _).symm)
  simp [hp] at b

end GroupOptimization.DeltaModularIP.Shared.Flow.Equality

end

/-! # Eliminating the state block -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Equality

open Matrix Finset Wick
open scoped Classical

variable {U V K : Type} [Field K] [Fintype V]

private abbrev BlockPair (V K : Type) := (V → K) × (V → K)

private def augmented (T : Matrix V V K) :
    BlockPair V K →ₗ[K] BlockPair V K →ₗ[K] K :=
  LinearMap.mk₂ K (fun x y ↦ x.1 ⬝ᵥ (T *ᵥ y.1 + y.2) - x.2 ⬝ᵥ y.1)
    (by intros; simp [add_dotProduct]; ring)
    (by intros; simp [smul_dotProduct,mul_sub,mul_add])
    (by intros; simp [mulVec_add,dotProduct_add]; ring)
    (by intros; simp [mulVec_smul,dotProduct_smul,mul_sub,mul_add])

private def point (x : V) : BlockPair V K := (Pi.single x 1,0)

private def embed (D : U → V → K) : U ⊕ V → BlockPair V K
  | .inl u => (0,D u)
  | .inr x => point x

private lemma skew (T : Matrix V V K) (sk : Tᵀ = -T) :
    Skew (fun x y ↦ augmented T x y) := by
  intro x y
  change x.1 ⬝ᵥ (T *ᵥ y.1 + y.2) - x.2 ⬝ᵥ y.1 =
    -(y.1 ⬝ᵥ (T *ᵥ x.1 + x.2) - y.2 ⬝ᵥ x.1)
  rw [dotProduct_add,dotProduct_add,dotProduct_mulVec,← mulVec_transpose,sk,neg_mulVec,
    neg_dotProduct,dotProduct_comm _ y.1,dotProduct_comm _ y.2,dotProduct_comm x.2]
  ring

private lemma entries (T : Matrix V V K) (D : U → V → K) (x y : U ⊕ V) :
    augmented T (embed D x) (embed D y) = border T D x y := by
  cases x <;> cases y <;> simp [augmented,embed,border,point]

private lemma span (L : List V) (all : ∀ x, x ∈ L) (v : V → K) :
    (v,(0 : V → K)) ∈ Submodule.span K {x | x ∈ L.map point} := by
  have eq : (v,(0 : V → K)) = ∑ i, v i • point i := by
    ext j <;> simp [point,Prod.fst_sum,Prod.snd_sum,Finset.sum_apply,Pi.single_apply]
  rw [eq]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _
    (Submodule.subset_span (List.mem_map.mpr ⟨i,all i,rfl⟩))

theorem borderSchur :
    ∀ {U V K : Type} [Field K] [CharZero K] [Fintype V] [DecidableEq V] (T : Matrix V V K)
      (D : U → V → K) (L : List V), Tᵀ = -T → IsUnit T.det → (∀ x, x ∈ L) →
      ∀ M : List U, pf (border T D) (M.map Sum.inl ++ L.map Sum.inr) =
        pf (fun u v ↦ D u ⬝ᵥ T⁻¹ *ᵥ D v) M * pf (fun x y ↦ T x y) L := by
  intro U V K _ _ _ _ T D L sk unit all M
  let E := fun u ↦ ((0 : V → K),D u)
  let C := fun u ↦ (-(T⁻¹ *ᵥ D u),D u)
  have orth (x : BlockPair V K) (u : U) : augmented T x (C u) =
      x.2 ⬝ᵥ T⁻¹ *ᵥ D u := by
    simp [augmented,C,mulVec_neg,mulVec_mulVec,T.mul_nonsing_inv unit]
  have eq := wickSchur (augmented T) (skew T sk) (L.map point)
    (M.map fun u ↦ (E u,C u)) (by
      intro p hp
      obtain ⟨u,_,rfl⟩ := List.mem_map.mp hp
      simpa [E,C] using span L all (T⁻¹ *ᵥ D u)) (by
      intro x hx y hy
      obtain ⟨_,hp,rfl⟩ := List.mem_map.mp hx
      obtain ⟨u,_,rfl⟩ := List.mem_map.mp hp
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp hy
      rw [skew T sk]
      simp [orth,point])
  have aux (x y) : augmented T (point x) (point y) = T x y :=
    entries T D (.inr x) (.inr y)
  rw [show border T D = fun x y ↦ augmented T (embed D x) (embed D y) from
    funext fun x ↦ funext fun y ↦ (entries _ _ x y).symm,
    ← pf_map (embed D) (fun x y ↦ augmented T x y)]
  simp only [List.map_map,Function.comp_def,List.map_append,embed] at eq ⊢
  rw [eq,pf_map,pf_map]
  simp only [orth,aux]
  rfl

theorem plug_block {w : ℕ} (τ : Terminals V w) (T : Matrix (State V) (State V) K)
    (u v : Probe w K) : plugs τ u ⬝ᵥ T *ᵥ plugs τ v =
        block (T.submatrix (hole τ) (hole τ)) u v := by
  unfold plugs block
  rw [sum_dotProduct]
  simp only [smul_dotProduct,single_dotProduct,one_mul,mulVec_sum,mulVec_smul]
  simp [dotProduct,mulVec,Finset.sum_apply,mul_comm]

end GroupOptimization.DeltaModularIP.Shared.Flow.Equality

end

/-! # Codimension losses for bilinear tests -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Equality

open Matrix Finset
open scoped Classical

variable {K I J E H : Type} [Field K] [Fintype I] [Fintype J] [Fintype E] [Fintype H]

private theorem complement (D : Matrix E I K) :
    ∃ P : Matrix I I K, P.rank ≤ Fintype.card E ∧ D * (1 - P) = 0 := by
  let S := LinearMap.ker D.mulVecLin
  obtain ⟨Q,hQ⟩ := S.exists_isCompl
  let p := Q.projection S hQ.symm
  have hp : LinearMap.ker p = S := Submodule.ker_projection hQ.symm
  refine ⟨p.toMatrix',?_,?_⟩
  · have eq := p.finrank_range_add_finrank_ker
    rw [hp] at eq
    have eq' := D.mulVecLin.finrank_range_add_finrank_ker
    change Module.finrank K (LinearMap.range (Matrix.toLin' p.toMatrix')) ≤ _
    rw [Matrix.toLin'_toMatrix']
    have h : Module.finrank K (LinearMap.range p) = D.rank :=
      Nat.add_right_cancel (eq.trans eq'.symm)
    rw [h]
    exact rank_le_card_height D
  · apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul,map_sub,Matrix.toLin'_toMatrix',map_zero]
    apply LinearMap.ext
    intro x
    simp only [LinearMap.comp_apply,LinearMap.sub_apply,Matrix.toLin'_one,
      LinearMap.id_apply,LinearMap.zero_apply]
    change x - p x ∈ S
    have eq : x - p x = S.projection Q hQ x :=
      sub_eq_iff_eq_add.mpr (Submodule.projection_add_projection_eq_self hQ x).symm
    rw [eq]
    exact Submodule.projection_apply_mem _ _

omit [Fintype I] in
theorem rank_add (A B : Matrix I J K) : (A+B).rank ≤ A.rank + B.rank := by
  have inc : LinearMap.range (A+B).mulVecLin ≤
      LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin := by
    rintro _ ⟨x,rfl⟩
    rw [mulVecLin_apply,add_mulVec]
    exact Submodule.add_mem_sup ⟨x,rfl⟩ ⟨x,rfl⟩
  exact (Submodule.finrank_mono inc).trans ((Nat.le_add_right _ _).trans
    (Submodule.finrank_sup_add_finrank_inf_eq _ _).le)

omit [Fintype I] in
theorem rank_scale (A : Matrix I J K) (c : K) : (c • A).rank ≤ A.rank := by
  have inc : LinearMap.range (c • A).mulVecLin ≤ LinearMap.range A.mulVecLin := by
    rintro _ ⟨x,rfl⟩
    exact ⟨c • x,by simp⟩
  exact Submodule.finrank_mono inc

omit [Fintype I] in
theorem rank_diff (A B : Matrix I J K) : (A-B).rank ≤ A.rank + B.rank := by
  simpa [sub_eq_add_neg] using
    (rank_add A ((-1:K) • B)).trans (Nat.add_le_add_left (rank_scale B (-1)) _)

theorem rank_restrict (A : Matrix I J K) (D : Matrix E I K) (B : Matrix H J K)
    (zero : ∀ x y, D *ᵥ x = 0 → B *ᵥ y = 0 → x ⬝ᵥ A *ᵥ y = 0) :
    A.rank ≤ Fintype.card E + Fintype.card H := by
  obtain ⟨P,hP,left⟩ := complement D
  obtain ⟨Q,hQ,right⟩ := complement B
  have van : (1-P)ᵀ * (A * (1-Q)) = 0 := by
    ext i j
    exact zero ((1-P).col i) ((1-Q).col j)
      (congrArg (fun T ↦ T.col i) left) (congrArg (fun T ↦ T.col j) right)
  rw [transpose_sub,transpose_one,Matrix.sub_mul,Matrix.one_mul,sub_eq_zero] at van
  have eq : A = Pᵀ * (A * (1-Q)) + A*Q := by
    rw [← van,Matrix.mul_sub,Matrix.mul_one,sub_add_cancel]
  calc
    _ = _ := congrArg Matrix.rank eq
    _ ≤ _ := (rank_add _ _).trans (Nat.add_le_add
      ((rank_mul_le_left _ _).trans ((rank_transpose _).le.trans hP))
      ((rank_mul_le_right _ _).trans hQ))

end GroupOptimization.DeltaModularIP.Shared.Flow.Equality

end

/-! # A missing gain forces a collision between two boundary kernels -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Equality

open Matrix Finset Wick
open scoped Classical

variable {V I G : Type} [AddCommGroup G] {w : ℕ}

@[simp] theorem char_zero (V I : Type) (j : AddChar G ℂ) :
    char V I j 0 = 1 := by simp [char]

@[simp] theorem char_one (V I : Type) (g : G) :
    char V I 1 g = 1 := by simp [char]

theorem char_add (V I : Type) (j : AddChar G ℂ) (a b : G) :
    char V I j (a+b) = char V I j a * char V I j b := by
  simp [char,AddChar.map_add_eq_mul]

theorem baseline (γ : I → G) (j : AddChar G ℂ) (v : V) :
    twist γ j (.inr v) = 1 := j.map_zero_eq_one

variable [Fintype G] (f : I → Dart V) (γ : I → G) (τ : Terminals V w)

private lemma plug_kill (u : Probe w (Fn V I)) (x : State V) (a : AddChar G ℂ → Fn V I)
    (z : Bond f γ τ (.inl u) (.inr x) 0 → ∑ j, a j * char V I j 0 = 0) :
    (∑ j, a j) * plugs τ u x = 0 := by
  by_cases e : ∃ i, x = hole τ (u.1,i)
  · obtain ⟨i,rfl⟩ := e
    have zero := z (.hole u.1 u.2 i)
    simp only [char_zero,mul_one] at zero
    rw [zero,zero_mul]
  push Not at e
  simp [plugs,Finset.sum_apply,e]

variable [Fintype V] [Fintype I]

private theorem eval : Evaluation (char V I (G := G))
    (fun j ↦ border (generic f (twist γ j)) (plugs τ)) (Bond f γ τ) := by
  refine ⟨?_,char_add V I,char_zero V I⟩
  intro x y a nz
  by_contra fail
  push Not at fail
  apply nz
  cases x with
  | inl u =>
    cases y with
    | inl v => simp [border]
    | inr y =>
      simp only [border,mul_neg,sum_neg_distrib,← sum_mul]
      rw [plug_kill f γ τ u y a (fail 0),neg_zero]
  | inr x =>
    cases y with
    | inl u =>
      simp only [border,← sum_mul]
      exact plug_kill f γ τ u x a (fun h ↦ fail 0 h.flip)
    | inr y =>
      simp only [border,generic_eq,adjacency,Matrix.sum_apply,Finset.mul_sum]
      rw [sum_comm]
      refine sum_eq_zero fun e _ ↦ ?_
      let X := algebraMap (Pol V I) (Fn V I) (MvPolynomial.X e)
      have bond : Bond (K := Fn V I) f γ τ (.inr (leftEnd f e)) (.inr (rightEnd f e))
          (charge γ e) := by
        cases e with
        | inl i => exact .step i
        | inr v => exact .stay (v,true)
      have kill (h : Bond (K := Fn V I) f γ τ (.inr x) (.inr y) (charge γ e)) :
          ∑ j, a j * (X * char V I j (charge γ e)) = 0 := by
        simp_rw [mul_left_comm (a _) X]
        rw [← Finset.mul_sum,fail _ h,mul_zero]
      simp only [alt,of_apply,map_mul,mul_sub,sum_sub_distrib]
      apply sub_eq_zero.mpr
      trans (0 : Fn V I)
      · by_cases t : leftEnd f e = x ∧ rightEnd f e = y
        · simp only [t, and_self,ite_true]
          exact kill (t.1 ▸ t.2 ▸ bond)
        simp [t]
      · symm
        by_cases t : leftEnd f e = y ∧ rightEnd f e = x
        · simp only [t,and_self,ite_true]
          exact kill (t.1 ▸ t.2 ▸ bond.flip)
        simp [t]

omit [Fintype G] in
private theorem law {K : Type} [Field K] [CharZero K] (T : Matrix (State V) (State V) K)
    (sk : Tᵀ = -T) (u : IsUnit T.det) (L : List V) (all : ∀ v, v ∈ L)
    (M : List (Probe w K)) :
    pf (border T (plugs τ)) (M.map Sum.inl ++ (states L).map Sum.inr) =
      pf (block (T⁻¹.submatrix (hole τ) (hole τ))) M *
      pf (border T (plugs τ)) ((states L).map Sum.inr) := by
  rw [borderSchur T (plugs τ) (states L) sk u (fun x ↦ (states_mem _ _).mpr (all _)) M,
    pf_map Sum.inr]
  simp only [plug_block,border]

theorem missingComparison :
    open GainGraphs in
    ∀ {V I G : Type} [Fintype V] [Fintype I] [AddCommGroup G] [Fintype G]
      {w h : ℕ} (f : I → Dart V) (γ : I → G) (τ : Terminals V w) (H : AddSubgroup G),
      Fintype.card G ≤ h → (∀ g, OpenWord f γ τ h g → g ∈ H) →
      (∃ a ∈ H, ¬OpenWord f γ τ h a) →
      ∃ (i : AddChar G ℂ) (P : List (Probe w (Fn V I))),
        (∃ g ∈ H, char V I i g ≠ 1) ∧ P.length ≤ 4*h ∧
        ∀ M, Test Prod.fst M → M.length ≤ 4 →
          (∀ x ∈ M, Free (fun j ↦ block (response f γ τ j)) P x) →
          pf (block (response f γ τ 1)) M = pf (block (response f γ τ i)) M := by
  intro V I G _ _ _ _ w h f γ τ H size sub missing
  obtain ⟨a,ha,absent⟩ := missing
  let L := (univ : Finset V).toList
  have nd : L.Nodup := nodup_toList _
  refine Wick.compare (eval f γ τ) ?_ 1 (char_one V I) H a ha
    ((states L).map Sum.inr) Sum.inl (fun j ↦ block (response f γ τ j)) Prod.fst h
    (by rwa [AddChar.card_eq]) ?_ ?_ ?_
  · intro g ne
    simp [char,← map_sum,AddChar.sum_apply_eq_ite,ne]
  · rw [pf_map]
    exact generic_pf f _ (baseline γ _) L nd
  · exact fun j ↦ law τ _ (generic_skew f (twist γ j)) (generic_unit f _ (baseline γ j)) L (by simp [L])
  · intro M ok len g wit
    have word := matchPort f γ τ L M g nd ok len wit
    exact ⟨sub g word,fun eq ↦ absent (eq ▸ word)⟩

end GroupOptimization.DeltaModularIP.Shared.Flow.Equality

end

/-! # Anchored fence in the presence of paired components -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow

open Finset Matrix Module Cap DirectedPaths LinkageWall FenceClosure
open scoped Classical

variable {I V : Type} {f : I → Dart V} {D G H : Digraph (State V)}
  {x y : State V} {S T : Finset (State V)} {R X : Finset V} {u : State V → ℤ}
  {n r m b c z K : ℕ} {P : Linkage D m} {Q : Linkage D r}
  {p k : ℕ} {B : ℕ → ℕ} {L : Fin r → List (State V)}
  {d t : ℕ} {A : Finset V}

namespace MarkedSegments
variable {M : List (State V)} {L : Fin t → List (State V)}

private theorem survivesHub (C : Equality.Hub f (R \ X) T) (block : Block A n M)
    (walk : Trail f R M) (avoid : Disjoint (used M) (X ∪ (A \ sites T))) :
    ∀ x ∈ M, x ∈ T := by
  have clean (x) (hx : x ∈ M) : x.1 ∉ X ∪ (A \ sites T) :=
    disjoint_left.mp avoid (List.mem_toFinset.mpr (List.mem_map.mpr ⟨x, hx, rfl⟩))
  have onMark (x) (hx : x ∈ M) (hm : x.1 ∈ A) : x ∈ T := by
    apply stable_full C.stable
    by_contra miss
    exact clean x hx (mem_union_right _ (mem_sdiff.mpr ⟨hm, miss⟩))
  exact C.between M walk.1 block.ne
    (fun x hx ↦ mem_sdiff.mpr ⟨walk.2.2 x hx, fun hit ↦ clean x hx (mem_union_left _ hit)⟩)
    (onMark _ (List.head_mem _) block.start) (onMark _ (List.getLast_mem _) block.stop)

theorem safeHub (robust : HubRobust f R A d) (small : b < d)
    (ok : ∀ i, Block A n (L i) ∧ Trail f R (L i))
    (dis : Pairwise fun i j ↦ Disjoint (used (L i)) (used (L j))) :
    HubSafePaths f R b 3 L := by
  intro X size T C
  let bad := X ∪ (A \ sites T)
  let lost := univ.filter fun i ↦ ∃ x ∈ L i, x ∉ T
  have hit (i : lost) : ∃ v : bad, v.val ∈ used (L i) := by
    obtain ⟨_, x, hx, miss⟩ := mem_filter.mp i.property
    have meet : ¬ Disjoint (used (L i)) bad :=
      fun avoid ↦ miss (survivesHub C (ok i).1 (ok i).2 avoid x hx)
    obtain ⟨v, hv, hb⟩ := not_disjoint_iff.mp meet
    exact ⟨⟨v, hb⟩, hv⟩
  choose site mem using hit
  have inj : Function.Injective site := by
    intro i j eq
    by_contra ne
    exact disjoint_left.mp (dis (fun h ↦ ne (Subtype.ext h))) (mem i) (eq.symm ▸ mem j)
  have le : lost.card ≤ bad.card := by simpa using Fintype.card_le_of_injective site inj
  have bound := robust.2 X (size.trans_lt small) T C
  exact le.trans ((card_union_le ..).trans (by omega))

end MarkedSegments

open MarkedSegments

theorem markedHubSegments :
    ∀ {I V : Type} (f : I → Dart V) (R A : Finset V) (b n d t : ℕ),
      0 < n → b < d → t*n ≤ d → HubRobust f R A d →
        ∀ M, Trail f R M → A ⊆ used M →
        ∃ (L : Fin t → List (State V)) (S : Fin t → Finset (State V)), HubSegments f R A b n L S := by
  intro I V f R A b n d t pos small size robust M walk sub
  obtain ⟨L, ok, dis⟩ := intervals t pos walk
    (size.trans (robust.1.symm.trans_le (length_marks sub)))
  have insideM (x) (hx : x ∈ forward L) : x ∈ M := by
    obtain ⟨i, _, mem⟩ := mem_biUnion.mp hx
    exact (ok i).2.2 x (List.mem_toFinset.mp mem)
  let S (i) := (marks A (L i)).toFinset
  refine ⟨L, S, ⟨⟨?_, dis⟩, safeHub robust small (fun i ↦ ⟨(ok i).1, (ok i).2.1⟩) dis,
    ?_, ?_, ?_, ?_⟩⟩
  · intro i
    obtain ⟨block, trail, _⟩ := ok i
    exact ⟨block.ne, trail.1.imp_of_mem_imp fun x y hx hy edge ↦
      ⟨trail.2.2 x hx, trail.2.2 y hy, edge⟩, trail.2.1⟩
  · intro x hx hm
    exact mate_distinct x (List.inj_on_of_nodup_map walk.2.1 (insideM _ hm) (insideM _ hx) rfl)
  · exact fun _ _ hx ↦ List.mem_toFinset.mpr (mem_marks.mp (List.mem_toFinset.mp hx)).1
  · intro i v hv
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hv
    exact (mem_marks.mp (List.mem_toFinset.mp hx)).2
  intro i
  have nd : (L i).Nodup := List.Nodup.of_map _ (ok i).2.1.2.1
  have simple : (marks A (L i)).Nodup := nd.filter _
  exact (ok i).1.many.trans_eq (List.toFinset_card_of_nodup simple).symm

theorem markedHubAnchors (robust : HubRobust f R A d) (small : b < d)
    (marks : sites S ⊆ A) {P : Linkage (inside f R) n}
    (left : P.starts ⊆ S) (right : P.ends ⊆ S.image mate) :
    HubAnchored f R b 4 P := by
  intro X hx T center
  let Y := both (X ∪ (A \ sites T))
  have loss := robust.2 X (hx.trans_lt small) T center
  have size : Y.card ≤ 4 * X.card := by
    have := card_union_le X (A \ sites T)
    simp only [Y,both,card_product,card_univ,Fintype.card_bool]
    omega
  have on {x : State V} (hm : x.1 ∈ A) (out : x ∉ Y) : x ∈ T := by
    apply stable_full center.stable
    exact by_contra fun miss ↦ out (in_both.mpr (mem_union_right _ (mem_sdiff.mpr ⟨hm,miss⟩)))
  refine le_trans (card_le_card ?_) ((Access.hits P Y).trans size)
  intro i hi
  obtain ⟨v,mv,lost⟩ := (mem_filter.mp hi).2
  refine mem_filter.mpr ⟨mem_univ _,fun ok ↦ lost ?_⟩
  have start : (P.paths i).start ∈ S := left (mem_image_of_mem _ (mem_univ i))
  have stop : (P.paths i).finish ∈ S.image mate := right (mem_image_of_mem _ (mem_univ i))
  obtain ⟨w,hw,eq⟩ := mem_image.mp stop
  have initial := on (marks (mem_image_of_mem Prod.fst start)) (ok _ (List.head_mem _))
  have last : (P.paths i).finish ∈ T :=
    on (marks (mem_image.mpr ⟨w,hw,show (mate w).1 = _ from congrArg Prod.fst eq⟩)) (ok _ (List.getLast_mem _))
  have insideR : ∀ x ∈ (P.paths i).verts, x.1 ∈ R := by
    apply (P.paths i).chain.induction (fun x ↦ x.1 ∈ R) _ (fun _ _ e _ ↦ e.2.1)
    exact fun _ ↦ (mem_sdiff.mp (center.sub (mem_image_of_mem _ initial))).1
  apply center.between _ ((P.paths i).chain.imp (fun _ _ a ↦ a.2.2)) (P.paths i).nonempty
    _ initial last v mv
  intro x mx
  exact mem_sdiff.mpr ⟨insideR x mx, fun bad ↦ ok x mx (in_both.mpr (mem_union_left _ bad))⟩

namespace Homes
open Tracks
variable {J : Fin t → List (State V)} {F : Fin t → Finset (State V)}

theorem rerouteHub (light : HubPhysicalLight f R b 3 z B)
    (parts : HubSegments f R A b n J F) (linked : Linked f R A) (i : Fin t) :
    ∃ P : Linkage (inside f R) n, P.starts ⊆ F i ∧ P.ends ⊆ (F i).image mate ∧
      (crowded P J z).card ≤ B n := by
  have sh := parts.sheet.shrink ((parts.onPath i).trans (on_segment J i))
  have size : n ≤ ((F i).image mate).card := by
    rw [← sh.opposite.card_sites,same_sites,sh.card_sites]
    exact parts.size i
  have req := linked _ _ sh sh.opposite (parts.marks i)
    (by rw [same_sites]; exact parts.marks i) n (parts.size i) size
  exact light _ le_rfl (inside_display _ _) J parts.paths parts.safe _ _ sh req

theorem selectedHub (parts : HubSegments f R A b n J F)
    (robust : HubRobust f R A d) (small : b < d)
    (e : Fin r ↪ Fin t) (i : Fin r) (size : k + r*z ≤ n)
    (P : Linkage (inside f R) n) (hs : P.starts ⊆ F (e i)) (ht : P.ends ⊆ (F (e i)).image mate)
    (few : ∀ j, i ≠ j → e j ∉ crowded P J z) :
    ∃ T ⊆ (J (e i)).toFinset, HubEntry f R b 8 T ∧
        Joins (exterior (inside f R) (forward (J ∘ e))) T (T.image mate) k := by
  have light (j) (ne : i ≠ j) : j ∉ crowded P (J ∘ e) z := fun h ↦
    few j ne (mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩)
  obtain ⟨g,avoid⟩ := spare P (J ∘ e) i light size
  have home := parts.onPath (e i)
  have anc := markedHubAnchors robust small (parts.marks (e i)) hs ht
  obtain ⟨l,r'⟩ := pick_ends P g
  apply trimHubRequest f R b k _ _ (parts.sheet.shrink (forward_select _ e))
    (on_segment (J ∘ e) i) (pick P g) (l.trans (hs.trans home))
    (r'.trans (ht.trans (image_mono _ home))) (anc.pick g)
  · exact fun a _ hx ↦ home_only (fun j ne ↦ avoid j ne a) hx rfl
  exact fun a _ hx ↦ home_only (fun j ne ↦ avoid j ne a) hx rfl

end Homes

theorem forcedHubBoard :
    ∀ p b s, 2 ≤ s → ∃ d, b < d ∧ ∀ {V I : Type} [Fintype V] (f : I → Dart V)
      (R : Finset V), (lift (Set.range f)).Pack univ p → ∀ L A, Trail f R L → A ⊆ used L →
        Linked f R A → HubRobust f R A d → HubBoard f R b 78 s := by
  intro p b s hs
  obtain ⟨z,K,hz,light⟩ := hubLight s hs
  let r := p+1
  obtain ⟨k,hk,offers⟩ := simultaneousHub p (2*z) K r
  let n := k + r*(2*z)
  obtain ⟨t,_,select⟩ := independentSet r (K n)
  let d := b+1+t*n
  have small : b < d := by dsimp [d]; omega
  refine ⟨d,small,?_⟩
  intro V I inst f R pack M A trail sub linked robust
  by_contra missing
  have first := hubReadings f R b 3 _ _ (light f R b 6
    (fun h ↦ missing (by
      obtain ⟨D,reg,sh,F,anc⟩ := h
      exact ⟨D,reg,sh,F,fun X sz T C ↦ (anc X sz T C).trans
        (Nat.mul_le_mul_right _ (by decide))⟩)))
  have second := hubReadings f R b 17 _ _ (light f R b 34 missing)
  obtain ⟨L,S,parts⟩ := markedHubSegments f R A b n d t (by dsimp [n]; omega)
    small (by dsimp [d]; omega) robust M trail sub
  choose P l h cost using Homes.rerouteHub first parts linked
  obtain ⟨e,avoid⟩ := select (fun i ↦ crowded (P i) L (2*z)) cost
  choose T inHome entry req using fun i ↦ Homes.selectedHub parts robust small e i
    (k := k) (z := 2*z) le_rfl (P (e i)) (l _) (h _) (avoid i)
  have paths : PhysicalPaths (inside f R) (L ∘ e) :=
    ⟨fun i ↦ parts.paths.1 (e i),fun _ _ ne ↦ parts.paths.2 (e.injective.ne ne)⟩
  have sh := parts.sheet.shrink (forward_select L e)
  have samples := offers f R b 8 pack second (exterior (inside f R) (forward (L ∘ e)))
    (fun _ _ a ↦ a.1) (exterior_display (inside_display _ _) _) T
    (fun i ↦ ⟨sh.shrink ((inHome i).trans (on_segment (L ∘ e) i)),entry i,req i⟩)
  exact (Nat.not_succ_le_self p) (plainReturn f R p r _ paths pack T inHome samples)

theorem hubFence :
    ∀ p b s : ℕ, 2 ≤ s → ∃ d, ∀ {V I : Type} [Fintype V] (f : I → Dart V)
      (R : Finset V), (lift (Set.range f)).Pack univ p →
        HubPersistent f R d → HubBoard f R b 78 s := by
  intro p b s hs
  obtain ⟨d,large,get⟩ := forcedHubBoard p b s hs
  refine ⟨(p+1)*(2*d*(d+1)),?_⟩
  intro V I _ f R pack keep
  have size : d ≤ (p+1)*(2*d*(d+1)) := by
    exact (show d ≤ 2*d by omega).trans ((Nat.le_mul_of_pos_right _ (by omega)).trans
      (Nat.le_mul_of_pos_left _ (by omega)))
  obtain ⟨L,A,trail,sub,robust⟩ := hubMarks f R p d (by omega) pack keep
  have stable : HubPersistent f R d := fun X sz ↦ keep X (sz.trans size)
  exact get f R pack L A trail sub (hubLinks _ _ _ _ stable robust) robust

end GroupOptimization.DeltaModularIP.Shared.Flow

end

/-! # Reduction to a self-mate component with persistent lift gains -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Equality

open Finset GainGraphs Packing
open scoped Classical

private def Bound (p h n d : ℕ) :=
  ∀ {V I G : Type} [Fintype V] [Fintype I] [AddCommGroup G] [Fintype G]
    (f : I → Dart V) (γ : I → G) (R : Finset V) (k : ℕ), Fintype.card G ≤ h →
    (lift (Set.range f)).Pack univ p → LocalLimit f R k →
    k + (gains f γ R : Set G).ncard ≤ n → Solved f γ R d

private theorem induction_bound (key : HubEquality) (p h n : ℕ) : ∃ d, Bound p h n d := by
  obtain ⟨t,escape⟩ := key p h
  obtain ⟨b,ordinary⟩ := cleanCut h
  induction n with
  | zero =>
    refine ⟨0,?_⟩
    intro V I G _ _ _ _ f γ R k _ _ _ le
    have pos := (Set.ncard_pos (gains f γ R : Set G).toFinite).mpr ⟨_,(gains f γ R).zero_mem⟩
    omega
  | succ n ih =>
    obtain ⟨d,previous⟩ := ih
    refine ⟨t + 2*d + b,?_⟩
    intro V I G _ _ _ _ f γ R k size pack lim le
    have smaller (A : Finset V) (incl : A ⊆ R) (j : ℕ) (hj : LocalLimit f A j)
        (drop : j < k) : Solved f γ A d := by
      apply previous f γ A j size pack hj
      have low := Set.ncard_le_ncard (show (gains f γ A : Set G) ⊆ gains f γ R from gains_mono incl)
      omega
    by_cases ok : ∀ g ∈ gains f γ R, Realized f γ R g
    · exact ⟨∅,by simp,by simpa using ok⟩
    have fail : ¬ ∀ X : Finset V, X.card ≤ t →
        ∃ S, Hub f (R \ X) S ∧ gains f γ R ≤ gains f γ (sites S) :=
      fun all ↦ ok (escape f γ R _ size pack le_rfl all)
    push Not at fail
    obtain ⟨X,small,fail⟩ := fail
    by_cases regular : Clean f (R \ X)
    · exact (ordinary f γ _ size regular).prepend (by omega)
    obtain ⟨S,block,conflict⟩ := dirty regular
    have left := block.sub.trans sdiff_subset
    have right : (R \ X) \ sites S ⊆ R := sdiff_subset.trans sdiff_subset
    by_cases one : Clean f ((R \ X) \ sites S)
    · have strict : (gains f γ (sites S) : Set G) ⊂ gains f γ R :=
        ⟨gains_mono left,fail S (hub block conflict one)⟩
      have dec := Set.ncard_lt_ncard strict
      have a := previous f γ _ k size pack (lim.mono left) (by omega)
      exact (a.split block (ordinary f γ _ size one)).prepend (by omega)
    obtain ⟨U,other,opposite⟩ := dirty one
    have sep := (subset_sdiff.mp other.sub).2
    obtain ⟨j,lt,lower⟩ := lim.beside left (other.sub.trans right)
      (negative_of_conflict other.strong subset_rfl opposite) sep
    obtain ⟨j',lt',lower'⟩ := lim.beside right left
      (negative_of_conflict block.strong subset_rfl conflict) disjoint_sdiff_self_right
    exact ((smaller _ left j lower lt).split block
      (smaller _ right j' lower' lt')).prepend (by omega)

theorem hubReduction :
    open BrambleWall in
    HubEquality → FlowEquality := by
  intro key p h
  obtain ⟨d,solve⟩ := induction_bound key p h (p+h)
  refine ⟨d,?_⟩
  intro V I G _ _ _ _ f γ size pack missing
  have lim : LocalLimit f univ p :=
    fun n g hg ↦ negative_limit pack n g fun i ↦ (hg i).2
  have card : (gains f γ univ : Set G).ncard ≤ h :=
    (Set.ncard_le_card _).trans (by rwa [Nat.card_eq_fintype_card])
  obtain ⟨X,small,all⟩ := solve f γ univ p size pack lim (Nat.add_le_add_left card _)
  refine ⟨X,gains f γ (univ \ X),small,?_,fun C avoid ↦ ?_⟩
  · intro top
    obtain ⟨a,miss⟩ := missing
    obtain ⟨S,bal,gain,_⟩ := all a (by rw [top]; trivial)
    exact miss S bal gain
  apply cycle_mem
  intro v hv
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
  exact mem_sdiff.mpr ⟨mem_univ _,fun he ↦ disjoint_left.mp avoid hx (in_both.mpr he)⟩

end GroupOptimization.DeltaModularIP.Shared.Flow.Equality

end

/-! # Every balanced binary selection decomposes into closed walks -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Equality

open Finset GainGraphs PackingTransversals
open scoped Classical

variable {V I G : Type} [AddCommGroup G] {f : I → Dart V} {γ : I → G}
    {R : Finset V} {E : Finset I} {x y : State V}

private theorem positive (x y : State V) (ne : x ≠ y) :
    0 < sgn x.2 * (atom x - atom y) x.1 := by
  obtain ⟨u,b⟩ := x
  obtain ⟨v,c⟩ := y
  cases b <;> cases c <;> by_cases h : u = v <;> simp_all [atom,sgn]

omit [AddCommGroup G] in
private theorem arrive (bal : ∑ i ∈ E, Values f i = atom x - atom y) (ne : x ≠ y) :
    ∃ e : I × Bool, e.1 ∈ E ∧ (gainLift f γ).head e = y := by
  have pos := positive y x ne.symm
  rw [show atom y - atom x = -∑ i ∈ E, Values f i by rw [bal,neg_sub],
    Pi.neg_apply,Finset.sum_apply,← sum_neg_distrib,mul_sum] at pos
  obtain ⟨i,hi,h⟩ : ∃ i ∈ E, 0 < sgn y.2 * -(Values f i y.1) := by
    by_contra! bad
    exact pos.not_ge (sum_nonpos bad)
  have eq : y = (f i).head ∨ y = mate (f i).tail := by
    obtain ⟨u,b⟩ := y
    have diff := (f i).diff
    cases b <;> cases ht : (f i).tail.2 <;> cases hh : (f i).head.2 <;>
      by_cases a : u = (f i).tail.1 <;> by_cases c : u = (f i).head.1 <;>
      simp [Values,Dart.val,atom,mate,sgn,a,c,ht,hh,Prod.ext_iff] at h ⊢ <;> grind
  rcases eq with rfl | rfl
  · exact ⟨(i,true),hi,rfl⟩
  exact ⟨(i,false),hi,rfl⟩

private theorem complete [Fintype I] (E : Finset I)
    (inside : ∀ i ∈ E, (f i).tail.1 ∈ R ∧ (f i).head.1 ∈ R)
    (x y : State V) (L : List (I × Bool)) (path : Follows (gainLift f γ) y L x)
    (start : y.1 ∈ R) (ends : ∀ e ∈ L, ((gainLift f γ).head e).1 ∈ R)
    (bal : ∑ i ∈ E, Values f i = atom x - atom y) :
    (∑ i ∈ E, γ i) + (L.map (gainLift f γ).gain).sum ∈ gains f γ R := by
  induction E using Finset.strongInductionOn generalizing x y L with
  | _ E ih =>
    have step (e : I × Bool) (he : e.1 ∈ E) (P : List (I × Bool)) (v : State V)
        (p : Follows (gainLift f γ) ((gainLift f γ).head e) P v)
        (z : ∀ i ∈ P, ((gainLift f γ).head i).1 ∈ R)
        (h : ∑ i ∈ E, Values f i = atom v - atom ((gainLift f γ).head e)) :
        (∑ i ∈ E, γ i) + (P.map (gainLift f γ).gain).sum ∈ gains f γ R := by
      have atEnds : ((gainLift f γ).tail e).1 ∈ R ∧ ((gainLift f γ).head e).1 ∈ R := by
        rcases e with ⟨i,_|_⟩
        · exact (inside _ he).symm
        exact inside _ he
      have less : ∑ i ∈ E.erase e.1, Values f i = atom v - atom ((gainLift f γ).tail e) := by
        rw [← add_sum_erase _ _ he,Values,(reading f γ e).value] at h
        rw [eq_sub_of_add_eq' h]
        abel
      have closed := ih _ (erase_ssubset he) (fun i hi ↦ inside i (mem_of_mem_erase hi))
        v _ (e :: P) ⟨rfl,p⟩ atEnds.1 (fun i hi ↦ (List.mem_cons.mp hi).elim
          (fun eq ↦ eq ▸ atEnds.2) (z i)) less
      rw [← add_sum_erase _ γ he,add_comm (γ e.1),add_assoc]
      exact closed
    by_cases same : x = y
    · subst y
      have cyc := trappedWalk (D := gainLift f γ) (gains_le.mp (le_refl (gains f γ R)))
        ⟨x,x,L,path⟩ rfl (by
          intro v hv
          rcases List.mem_cons.mp hv with rfl | hv
          · exact in_both.mpr start
          obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hv
          exact in_both.mpr (ends i hi))
      apply (gains f γ R).add_mem _ cyc
      rcases E.eq_empty_or_nonempty with h | ⟨i,hi⟩
      · simp [h]
      simpa using step (i,true) hi [] (f i).head rfl (by simp)
        (by simpa [gainLift] using bal)
    obtain ⟨e,he,head⟩ := arrive (γ := γ) bal same
    exact step e he L x (by rwa [head]) ends (by rwa [head])

theorem Realized.gain_mem [Fintype I] {g : G} (h : Realized f γ R g) : g ∈ gains f γ R := by
  obtain ⟨E,bal,rfl,inside⟩ := h
  rcases E.eq_empty_or_nonempty with h | ⟨i,hi⟩
  · simp [h]
  simpa using complete (f := f) (γ := γ) E inside (f i).tail (f i).tail [] rfl
    (inside _ hi).1 (by simp) (by rw [bal,sub_self])

theorem portReduction :
    PortCut → PortGeometry → HubEquality := by
  intro cut geo p h
  obtain ⟨b,test⟩ := cut p h
  obtain ⟨t,find⟩ := geo p h b
  refine ⟨t,?_⟩
  intro V I G _ _ _ _ f γ R H size pack le persist
  obtain ⟨V',I',_,_,_,f',γ',τ,limit,sep,leaf,detect,extend⟩ :=
    find f γ R H size pack le persist
  exact fun g hg ↦ extend _ (test f' γ' τ H size limit sep leaf detect
    (fun a ha ↦ le (extend a ha).gain_mem) g hg)

theorem flowFromPorts (cut : PortCut) (geo : PortGeometry) : FlowEquality :=
  hubReduction (portReduction cut geo)

end GroupOptimization.DeltaModularIP.Shared.Flow.Equality

end

/-! # The reciprocal normalization of the two port classes -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Equality

open Matrix Finset Wick
open scoped Classical

variable {K : Type} [Field K] {w : ℕ}

def scale (s : K) (d : Bool) := if d then s else 1

def scales (s : K) (w : ℕ) : Matrix (Port w) (Port w) K :=
  diagonal fun i ↦ scale s i.1

def residual (A B : Matrix (Port w) (Port w) K) (s : K) :=
  s • A - scales s w * B * scales s w

def principal (A : Matrix (Port w) (Port w) K) (d : Bool) :=
  A.submatrix (Prod.mk d) (Prod.mk d)

end GroupOptimization.DeltaModularIP.Shared.Flow.Equality

end

/-! # Linkages give lower bounds on port transfer ranks -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Equality

open Matrix Finset DirectedPaths
open scoped Classical

variable {K U : Type} [Field K]

def CleanMinor (B : Matrix U U K) (S T : Finset U) :=
  ∀ x : U → K, (∀ i, i ∉ T → x i = 0) → (∀ i ∈ S, ∑ j ∈ T, B i j * x j = 0) →
    ∀ i, x i = 0

end GroupOptimization.DeltaModularIP.Shared.Flow.Equality

end

/-! # Blocking all bad edges with both ends accessible from ports -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Equality

open Finset DirectedPaths
open scoped Classical

variable {U V I : Type}

inductive Access (D : Digraph U) (S X : Finset U) : U → Prop
  | start {v} : v ∈ S → v ∉ X → Access D S X v
  | step {u v} : Access D S X u → D.Adj u v → v ∉ X → Access D S X v

def Cuts (D : Digraph U) (S T X : Finset U) := ∀ y ∈ T, ¬Access D S X y

def Essential [DecidableEq U] (D : Digraph U) (S T X : Finset U) :=
  Cuts D S T X ∧ ∀ v ∈ X, ¬Cuts D S T (X.erase v)

def ends (f : I → Dart V) (A : Finset (I ⊕ V)) :=
  A.image (leftEnd f) ∪ A.image (rightEnd f)

def guardCost (d p : ℕ) := 6*d + 2*d*(2*d+1) + 7*(p+1) + 1

end GroupOptimization.DeltaModularIP.Shared.Flow.Equality

end

/-! # Blocking edges with dependent transfer columns -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Equality

open Matrix Finset Module
open scoped Classical

variable {K U I V : Type} [Field K]

def Independent (W : Submodule K (U → K)) (x y : U → K) :=
  ∀ a b : K, a • x + b • y ∈ W → a = 0 ∧ b = 0

def plane (K : Type) [Field K] (x y : U → K) : Submodule K (U → K) :=
  Submodule.span K {x,y}

def space [Fintype I] (A : Matrix U I K) := LinearMap.range A.mulVecLin

def Clears [Fintype U] (f : I → Dart V) (s : U → State V) (P : Matrix U (State V) K)
    (W : Submodule K (U → K)) (X : Finset V) :=
  ∀ e, Access (directed f) (univ.image s) (both X) (leftEnd f e) →
    Access (directed f) (univ.image s) (both X) (rightEnd f e) →
    Independent W (P.col (leftEnd f e)) (P.col (rightEnd f e))

end GroupOptimization.DeltaModularIP.Shared.Flow.Equality

end

/-! # Access from a source set and minimum cuts -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Equality

open DirectedPaths Finset
open scoped Classical

variable {U : Type} {D : Digraph U} {S T X Y : Finset U} {v : U}

theorem Access.out (a : Access D S X v) : v ∉ X := by
  cases a <;> assumption

theorem Access.shrink (a : Access D S X v) (le : Y ⊆ X) : Access D S Y v := by
  induction a with
  | start s h => exact .start s (mt (@le _) h)
  | step _ e h ih => exact .step ih e (mt (@le _) h)

theorem Access.avoid [DecidableEq U] (a : Access D S X v) (safe : ∀ u ∈ Y, ¬Access D S X u) :
    Access D S (X ∪ Y) v := by
  induction a with
  | start s h => exact .start s (fun bad ↦ safe _ ((mem_union.mp bad).resolve_left h) (.start s h))
  | step p e h ih => exact .step ih e (fun bad ↦
      safe _ ((mem_union.mp bad).resolve_left h) (.step p e h))

private theorem walk_of (a : Access D S X v) :
    ∃ s ∈ S, WalkAvoiding D s v X := by
  induction a with
  | @start w mem out =>
    exact ⟨w,mem,⟨[w],by simp,by simp⟩,rfl,rfl,by simpa [DirWalk.Avoids]⟩
  | @step u w _ e out ih =>
    obtain ⟨s,h,p,rfl,rfl,avoid⟩ := ih
    let q : DirWalk D := ⟨p.verts ++ [w],by simp,by
      rw [List.isChain_append]
      refine ⟨p.chain,by simp,?_⟩
      simp [List.getLast?_eq_getLast_of_ne_nil p.nonempty]
      exact e⟩
    refine ⟨_,h,q,?_,?_,?_⟩
    · simp [DirWalk.start,q,List.head_append_of_ne_nil p.nonempty]
    · simp [DirWalk.finish,q]
    intro x hx
    rcases List.mem_append.mp hx with m|m
    · exact avoid x m
    exact (List.mem_singleton.mp m).symm ▸ out

theorem Access.of_walk {s} (m : s ∈ S) (w : WalkAvoiding D s v X) :
    Access D S X v := by
  obtain ⟨p,rfl,rfl,avoid⟩ := w
  obtain ⟨L,ne,chain⟩ := p
  change L.head ne ∈ S at m
  change ∀ i ∈ L, i ∉ X at avoid
  change Access D S X (L.getLast ne)
  suffices h : Access D S X (L.head ne) → Access D S X (L.getLast ne) from
    h (.start m (avoid _ (List.head_mem _)))
  clear m
  induction L with
  | nil => contradiction
  | cons x L ih =>
    cases L with
    | nil => exact id
    | cons y L =>
      obtain ⟨e,c⟩ := List.isChain_cons_cons.mp chain
      have safe (z) (hz : z ∈ y :: L) := avoid z (List.mem_cons_of_mem _ hz)
      exact fun a ↦ ih (by simp) c safe (.step a e (safe _ (by simp)))

theorem accessMenger [Fintype U] {k : ℕ} :
    Joins D S T k ↔ ∀ X, Cuts D S T X → k ≤ X.card := by
  rw [Joins,setMenger]
  constructor
  · intro h x cut
    by_contra! lt
    obtain ⟨s,hs,t,ht,w⟩ := h x lt
    exact cut t ht (.of_walk hs w)
  intro lower x lt
  by_contra fail
  apply lt.not_ge
  exact lower x fun t ht a ↦ by
    obtain ⟨s,hs,w⟩ := walk_of a
    exact fail ⟨s,hs,t,ht,w⟩

end GroupOptimization.DeltaModularIP.Shared.Flow.Equality

end

/-! # Two columns modulo a subspace -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Equality

open Matrix Finset Module
open scoped Classical

variable {K U I : Type} [Field K] {W Q : Submodule K (U → K)}
  {x y z : U → K}

theorem Independent.swap (h : Independent W x y) : Independent W y x :=
  fun a b m ↦ (h b a (by rwa [add_comm])).symm

theorem Independent.left (h : Independent W x y) : x ∉ W := fun m ↦
  one_ne_zero (h 1 0 (by simpa)).1

theorem Independent.mono (h : Independent Q x y) (le : W ≤ Q) : Independent W x y :=
  fun a b m ↦ h a b (le m)

theorem plane_mem : z ∈ plane K x y ↔ ∃ a b : K, a • x + b • y = z :=
  Submodule.mem_span_pair

theorem plane_left : x ∈ plane K x y := Submodule.subset_span (by simp)
theorem plane_right : y ∈ plane K x y := Submodule.subset_span (by simp)

theorem plane_le (a : x ∈ W) (b : y ∈ W) : plane K x y ≤ W :=
  Submodule.span_le.mpr (Set.insert_subset_iff.mpr ⟨a,Set.singleton_subset_iff.mpr b⟩)

theorem solve_mem {c d : K} (m : c • x + d • y ∈ W) (nc : c ≠ 0) (my : y ∈ W) :
    x ∈ W := by
  have h := W.smul_mem c⁻¹ (W.sub_mem m (W.smul_mem d my))
  simpa [smul_smul,nc] using h

theorem dependent (h : ¬ Independent W x y) :
    ∃ Q : Submodule K (U → K), W ≤ Q ∧ x ∈ Q ∧ y ∈ Q ∧
      ∃ u : U → K, Q = W ⊔ Submodule.span K {u} := by
  unfold Independent at h
  push Not at h
  obtain ⟨a,b,m,ne⟩ := h
  by_cases ha : a = 0
  · let Q := W ⊔ Submodule.span K {x}
    have hx : x ∈ Q := Submodule.mem_sup_right (Submodule.subset_span (by simp))
    exact ⟨Q,le_sup_left,hx,solve_mem (W := Q) (Submodule.mem_sup_left
      (by rw [add_comm]; exact m)) (ne ha) hx,x,rfl⟩
  let Q := W ⊔ Submodule.span K {y}
  have hy : y ∈ Q := Submodule.mem_sup_right (Submodule.subset_span (by simp))
  exact ⟨Q,le_sup_left,solve_mem (Submodule.mem_sup_left m) ha hy,hy,y,rfl⟩

theorem col_mem [Fintype I] (A : Matrix U I K) (i : I) : A.col i ∈ space A :=
  ⟨Pi.single i 1,by ext; simp⟩

theorem space_le [Fintype I] (A : Matrix U I K) (h : ∀ i, A.col i ∈ W) : space A ≤ W := by
  rintro _ ⟨v,rfl⟩
  have eq : A.mulVecLin v = ∑ i, v i • A.col i := by
    ext
    simp [mulVec,dotProduct,Finset.sum_apply,mul_comm]
  rw [eq]
  exact Submodule.sum_mem _ fun i _ ↦ W.smul_mem _ (h i)

theorem finrank_span_singleton_le (x : U → K) : finrank K (Submodule.span K {x}) ≤ 1 := by
  by_cases h : x = 0
  · rw [Submodule.span_singleton_eq_bot.mpr h]; simp
  exact (finrank_span_singleton h).le

variable [Fintype U]

theorem dim_sum (W Q : Submodule K (U → K)) :
    finrank K (W ⊔ Q : Submodule K (U → K)) ≤ finrank K W + finrank K Q :=
  (Nat.le_add_right _ _).trans (Submodule.finrank_sup_add_finrank_inf_eq _ _).le

theorem dim_plane (x y : U → K) : finrank K (plane K x y) ≤ 2 := by
  rw [plane,← Set.singleton_union,Submodule.span_union]
  exact (dim_sum _ _).trans (Nat.add_le_add (finrank_span_singleton_le _)
    (finrank_span_singleton_le _))

end GroupOptimization.DeltaModularIP.Shared.Flow.Equality

end

/-! # The symmetric remainder of an assigned minor -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Equality

open Matrix Finset
open scoped Classical

variable {V I : Type} (f : I → Dart V)

theorem shows : Displays f (directed f) := by
  refine ⟨le_rfl,?_⟩
  rintro _ _ ⟨i,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
  · exact ⟨i,Or.inr ⟨rfl,rfl⟩⟩
  exact ⟨i,Or.inl (by simp [mate])⟩

theorem edge_distinct {x y} (h : Edge (directed f) x y) : x ≠ y := by
  rintro rfl
  rcases h with eq | ⟨i,⟨u,v⟩|⟨u,v⟩⟩
  · obtain ⟨a,b⟩ := x; cases b <;> simp [mate] at eq
  · have e := congrArg Prod.fst v
    exact (f i).diff ((congrArg Prod.fst u.symm).trans e)
  have e := congrArg Prod.fst u
  exact (f i).diff ((congrArg Prod.fst v.symm).trans e)

def Based (A : Finset (State V)) (B : Matrix (State V) (State V) ℂ) : Prop :=
  Bᵀ = -B ∧ ∀ i j, B i j ≠ 0 → i ∈ A ∧ j ∈ A ∧ Edge (directed f) i j

variable [Fintype V]

theorem clean_pairs (S : Finset (State V)) (h : Pairs (Edge (directed f)) S) :
    ∃ B, Based f S B ∧ CleanMinor B S S := by
  obtain ⟨σ,pair⟩ := h
  let order := Fintype.equivFin (State V)
  let c := fun i j ↦ if order i < order j then (1 : ℂ) else -1
  let B := Matrix.of fun i j ↦ if i ∈ S ∧ σ i = j then c i j else 0
  have reverse (i j) (h : i ∈ S ∧ σ i = j) : j ∈ S ∧ σ j = i :=
    h.2 ▸ And.intro (pair i h.1).1 (pair i h.1).2.2
  refine ⟨B,⟨?_,?_⟩,?_⟩
  · ext i j
    by_cases m : i ∈ S ∧ σ i = j
    · have ne := order.injective.ne (edge_distinct f (pair i m.1).2.1)
      rw [m.2] at ne
      rcases lt_or_gt_of_ne ne with a|a
      · simp [B,m,reverse i j m,c,a,a.not_gt]
      simp [B,m,reverse i j m,c,a,a.not_gt]
    have no := mt (reverse j i) m
    simp [B,m,no]
  · intro i j nz
    have h : i ∈ S ∧ σ i = j := by by_contra no; simp [B,no] at nz
    exact ⟨h.1,(reverse _ _ h).1,h.2 ▸ (pair i h.1).2.1⟩
  · intro x out van i
    by_cases hi : i ∈ S
    · have ⟨mem,_,eq⟩ := pair i hi
      have z := van _ mem
      rw [sum_eq_single i] at z
      · by_cases t : order (σ i) < order i <;> simpa [B,mem,eq,c,t] using z
      · intro j _ ne
        simp [B,eq,Ne.symm ne]
      simp [hi]
    exact out i hi

end GroupOptimization.DeltaModularIP.Shared.Flow.Equality

end

/-! # The smallest source side of a minimum separator -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Equality

open DirectedPaths Finset
open scoped Classical

namespace Cut

variable {U : Type} [DecidableEq U] [Fintype U]
  {D : Digraph U} {S T X R W : Finset U} {k : ℕ}

def front (D : Digraph U) (S R : Finset U) :=
  univ.filter fun x ↦ x ∈ S ∨ ∃ y ∈ R, D.Adj y x

def rim (D : Digraph U) (S R : Finset U) := front D S R \ R
def seen (D : Digraph U) (S X : Finset U) := univ.filter (Access D S X)

@[simp] theorem front_mem {x} :
    x ∈ front D S R ↔ x ∈ S ∨ ∃ y ∈ R, D.Adj y x := by simp [front]

omit [DecidableEq U] in
@[simp] theorem seen_mem {x} : x ∈ seen D S X ↔ Access D S X x := by simp [seen]

theorem stopped {x} (a : Access D S (rim D S R) x) : x ∈ R := by
  induction a with
  | start h out =>
    exact by_contra fun no ↦ out (mem_sdiff.mpr ⟨front_mem.mpr (Or.inl h),no⟩)
  | step _ e out ih =>
    exact by_contra fun no ↦ out (mem_sdiff.mpr
      ⟨front_mem.mpr (Or.inr ⟨_,ih,e⟩),no⟩)

theorem rim_subset : rim D S (seen D S X) ⊆ X := by
  intro x hx
  obtain ⟨f,no⟩ := mem_sdiff.mp hx
  by_contra out
  apply no
  rw [seen_mem]
  rcases front_mem.mp f with h|⟨y,hy,edge⟩
  · exact .start h out
  exact .step (seen_mem.mp hy) edge out

theorem lower (bound : ∀ X, Cuts D S T X → k ≤ X.card) (h : Disjoint R T) :
    k ≤ (rim D S R).card :=
  bound _ fun _ ht a ↦ disjoint_left.mp h (stopped a) ht

omit [DecidableEq U] in
theorem disjoint (cut : Cuts D S T X) : Disjoint (seen D S X) T :=
  disjoint_left.mpr fun _ hx ht ↦ cut _ ht (seen_mem.mp hx)

theorem submod :
    (rim D S (R ∩ W)).card + (rim D S (R ∪ W)).card ≤
      (rim D S R).card + (rim D S W).card := by
  let F := fun L ↦ front D S L ∪ L
  have mono {A B} (h : A ⊆ B) : F A ⊆ F B := by
    intro x hx
    rcases mem_union.mp hx with p|m
    · exact mem_union_left _ (front_mem.mpr ((front_mem.mp p).imp_right
        (fun ⟨y,hy,e⟩ ↦ ⟨y,h hy,e⟩)))
    exact mem_union_right _ (h m)
  have le : F (R ∪ W) ⊆ F R ∪ F W := by
    intro x hx
    simp only [F,mem_union,front_mem] at hx ⊢
    rcases hx with (m|⟨y,a|b,e⟩)|(a|b)
    · exact Or.inl (Or.inl (Or.inl m))
    · exact Or.inl (Or.inl (Or.inr ⟨y,a,e⟩))
    · exact Or.inr (Or.inl (Or.inr ⟨y,b,e⟩))
    · exact Or.inl (Or.inr a)
    exact Or.inr (Or.inr b)
  have i : F (R ∩ W) ⊆ F R ∩ F W :=
    subset_inter (mono inter_subset_left) (mono inter_subset_right)
  have eq (A) : (rim D S A).card + A.card = (F A).card := card_sdiff_add_card _ _
  have := card_union_add_card_inter (F R) (F W)
  have := card_union_add_card_inter R W
  have := card_le_card le
  have := card_le_card i
  have := eq R
  have := eq W
  have := eq (R ∩ W)
  have := eq (R ∪ W)
  omega

def Smallest (D : Digraph U) (S T R : Finset U) (k : ℕ) : Prop :=
  Disjoint R T ∧ (rim D S R).card = k ∧
    ∀ W, Disjoint W T → (rim D S W).card ≤ k → R ⊆ W

theorem smallest (bound : ∀ X, Cuts D S T X → k ≤ X.card)
    (some : ∃ X, Cuts D S T X ∧ X.card ≤ k) :
    ∃ R, Smallest D S T R k := by
  let F := univ.filter fun L ↦ Disjoint L T ∧ (rim D S L).card ≤ k
  obtain ⟨X,cut,size⟩ := some
  have non : F.Nonempty := ⟨seen D S X, mem_filter.mpr
    ⟨mem_univ _,disjoint cut,(card_le_card rim_subset).trans size⟩⟩
  obtain ⟨R,hR,min⟩ := exists_min_image F card non
  obtain ⟨_,avoid,le⟩ := mem_filter.mp hR
  refine ⟨R,avoid,le.antisymm (lower bound avoid),?_⟩
  intro W safe lim
  have hi := Disjoint.mono_left (inter_subset_left (s₂ := W)) avoid
  have hu := lower bound (disjoint_union_left.mpr ⟨avoid,safe⟩)
  have sub : (rim D S (R ∩ W)).card ≤ k := by
    have edge := submod (D := D) (S := S) (R := R) (W := W)
    omega
  have eq := eq_of_subset_of_card_le inter_subset_left
    (min (R ∩ W) (mem_filter.mpr ⟨mem_univ _,hi,sub⟩))
  exact eq ▸ (inter_subset_right (s₁ := R) (s₂ := W))

theorem shields (bound : ∀ X, Cuts D S T X → k ≤ X.card) :
    ∃ Y : Finset U, Y.card ≤ k ∧ ∀ X, Cuts D S T X → X.card ≤ k →
      ∀ x ∈ X, ¬Access D S Y x := by
  by_cases h : ∃ X, Cuts D S T X ∧ X.card ≤ k
  · obtain ⟨R,_,size,min⟩ := smallest bound h
    refine ⟨rim D S R,size.le,?_⟩
    intro X cut le x hx a
    exact (seen_mem.mp (min _ (disjoint cut)
      ((card_le_card rim_subset).trans le) (stopped a))).out hx
  exact ⟨∅,by simp,fun X cut le ↦ (h ⟨X,cut,le⟩).elim⟩

end Cut
end GroupOptimization.DeltaModularIP.Shared.Flow.Equality

end

/-! # Bounding the rank of the normalized difference -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Equality

open Matrix Finset Wick
open scoped Classical

variable {K J : Type} [Field K] {w : ℕ}

private def tests (A : J → Matrix (Port w) (Port w) K) (P : List (Probe w K)) (d : Bool) :
    Matrix (J × Fin P.length) (Fin w) K :=
  of fun i ↦ (P.get i.2).2 ᵥ* (A i.1).submatrix (Prod.mk (P.get i.2).1) (Prod.mk d)

private theorem free (A : J → Matrix (Port w) (Port w) K) (P : List (Probe w K))
    (d : Bool) (x : Fin w → K) (h : tests A P d *ᵥ x = 0) :
    Free (fun j ↦ block (A j)) P (d,x) := by
  intro j y hy
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hy
  simp only [block]
  rw [dotProduct_mulVec]
  exact congrFun h (j,i)

private def bothTests (A : J → Matrix (Port w) (Port w) K) (P : List (Probe w K)) :
    Matrix (Bool × J × Fin P.length) (Port w) K :=
  of fun i j ↦ if j.1 = i.1 then tests A P i.1 i.2 j.2 else 0

private theorem bothFree (A : J → Matrix (Port w) (Port w) K) (P : List (Probe w K))
    (x : Port w → K) (h : bothTests A P *ᵥ x = 0) (d : Bool) :
    Free (fun j ↦ block (A j)) P (d,fun i ↦ x (d,i)) := by
  apply free
  ext i
  have z := congrFun h (d,i)
  simpa [bothTests,mulVec,dotProduct,Fintype.sum_prod_type,ite_mul] using z

theorem residual_apply (A B : Matrix (Port w) (Port w) K) (s : K) (i j : Port w) :
    residual A B s i j = s * A i j - scale s i.1 * B i j * scale s j.1 := by
  simp [residual,scales]

private theorem residual_block (A B : Matrix (Port w) (Port w) K) (s : K)
    (x y : Probe w K) :
    block (residual A B s) x y =
      s * block A x y - scale s x.1 * block B x y * scale s y.1 := by
  simp only [block,dotProduct,mulVec,submatrix_apply,residual_apply,
    Finset.mul_sum,Finset.sum_mul,← sum_sub_distrib]
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
  ring

private theorem whole (A : Matrix (Port w) (Port w) K) (x y : Port w → K)
    (van : ∀ d e, block A (d,fun i ↦ x (d,i)) (e,fun j ↦ y (e,j)) = 0) :
    x ⬝ᵥ A *ᵥ y = 0 := by
  simp only [dotProduct,mulVec,Fintype.sum_prod_type,Finset.mul_sum]
  apply sum_eq_zero
  intro d _
  rw [sum_comm]
  apply sum_eq_zero
  intro e _
  simpa only [block,dotProduct,mulVec,submatrix_apply,Finset.mul_sum] using van d e

theorem responseRank :
    ∀ {K J : Type} [Field K] [Fintype J] {w h : ℕ}
      (A : J → Matrix (Port w) (Port w) K) (e i : J) (P : List (Probe w K)),
      Fintype.card J ≤ h → P.length ≤ 4*h →
      (∀ M, Test Prod.fst M → M.length ≤ 4 →
        (∀ x ∈ M, Free (fun j ↦ block (A j)) P x) →
        pf (block (A e)) M = pf (block (A i)) M) →
      (∀ d, 8*h*h < (principal (A e) d).rank) →
      ∃ s : K, s ≠ 0 ∧ (residual (A e) (A i) s).rank ≤ 16*h*h := by
  intro K J _ _ w h A e i P size len eq big
  have card : Fintype.card (J × Fin P.length) ≤ 4*h*h := by
    rw [Fintype.card_prod,Fintype.card_fin,Nat.mul_comm]
    exact Nat.mul_le_mul len size
  have visible (d) : ∃ x y, Free (fun j ↦ block (A j)) P x ∧
      Free (fun j ↦ block (A j)) P y ∧ x.1 = d ∧ y.1 = d ∧ block (A e) x y ≠ 0 := by
    by_contra failed
    push Not at failed
    have bound := rank_restrict (principal (A e) d) (tests A P d) (tests A P d)
      (fun x y hx hy ↦ failed _ _ (free _ _ _ _ hx) (free _ _ _ _ hy) rfl rfl)
    have : 8*h*h = 4*h*h + 4*h*h := by ring
    exact (big d).not_ge (bound.trans ((Nat.add_le_add card card).trans this.ge))
  obtain ⟨s,ne,ratio⟩ := wickRatio Prod.fst (block (A e)) (block (A i)) _ eq visible
  refine ⟨s,ne,(rank_restrict _ (bothTests A P) (bothTests A P) ?_).trans ?_⟩
  · intro x y hx hy
    apply whole
    intro d b
    rw [residual_block,ratio _ _ (bothFree A P x hx d) (bothFree A P y hy b)]
    cases d <;> cases b <;> simp [scale] <;> field_simp <;> ring
  · rw [Fintype.card_prod,Fintype.card_bool]
    have : 16*h*h = 2*(4*h*h) + 2*(4*h*h) := by ring
    rw [this]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ card) (Nat.mul_le_mul_left _ card)

end GroupOptimization.DeltaModularIP.Shared.Flow.Equality

end

/-! # Covering every essential cut with at most one unit of slack -/

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Equality

open Finset DirectedPaths
open scoped Classical

namespace Cut

variable {U : Type} [DecidableEq U] [Fintype U]
  {D : Digraph U} {S T X R : Finset U} {k : ℕ}

private theorem escapes (avoid : Disjoint R T) (cut : Essential D S T X)
    {x : U} (hx : x ∈ X) (mem : x ∈ R) :
    ∃ b ∈ rim D S R, b ∉ front D S (seen D S X) := by
  by_contra! no
  have stays (v) (h : Access D S (X.erase x) v) : v ∈ R ∨ Access D S X v := by
    have tr {u} (f : u ∈ front D S R) (out : u ∉ X.erase x) : u ∈ R ∨ Access D S X u := by
      by_cases m : u ∈ R
      · exact Or.inl m
      right
      have free : u ∉ X := fun h ↦ out (mem_erase.mpr ⟨fun eq ↦ m (eq ▸ mem),h⟩)
      rcases front_mem.mp (no _ (mem_sdiff.mpr ⟨f,m⟩)) with start|⟨y,hy,e⟩
      · exact .start start free
      exact .step (seen_mem.mp hy) e free
    induction h with
    | start s out => exact tr (front_mem.mpr (Or.inl s)) out
    | @step u v _ e out ih =>
      rcases ih with r|a
      · exact tr (front_mem.mpr (Or.inr ⟨_,r,e⟩)) out
      by_cases eq : v = x
      · exact Or.inl (eq ▸ mem)
      exact Or.inr (.step a e fun h ↦ out (mem_erase.mpr ⟨eq,h⟩))
  exact cut.2 x hx fun t ht a ↦ (stays t a).elim
    (fun r ↦ disjoint_left.mp avoid r ht) (cut.1 t ht)

private theorem addTarget
    (small : Smallest D S T R k) (b : U) (hb : b ∈ rim D S R) :
    ∃ Y : Finset U, Y.card ≤ k+1 ∧ ∀ X, Cuts D S T X → X.card ≤ k+1 →
      b ∉ front D S (seen D S X) → ∀ x ∈ X, ¬Access D S Y x := by
  by_cases start : b ∈ S
  · exact ⟨∅,by simp,fun _ _ _ no ↦ (no (front_mem.mpr (Or.inl start))).elim⟩
  obtain ⟨r,hr,adj⟩ := (front_mem.mp (mem_sdiff.mp hb).1).resolve_left start
  have ext (X) (cut : Cuts D S (insert r T) X) : Cuts D S T X :=
    fun x hx ↦ cut _ (mem_insert_of_mem hx)
  have more (X) (cut : Cuts D S (insert r T) X) : k+1 ≤ X.card := by
    apply Nat.succ_le_of_lt
    by_contra! le
    have inc := small.2.2 _ (disjoint (ext X cut)) ((card_le_card rim_subset).trans le)
    exact cut r (mem_insert_self ..) (seen_mem.mp (inc hr))
  obtain ⟨Y,le,ok⟩ := shields more
  refine ⟨Y,le,fun X cut size no ↦ ok X ?_ size⟩
  intro y hy
  rcases mem_insert.mp hy with rfl|m
  · exact fun a ↦ no (front_mem.mpr (Or.inr ⟨_,seen_mem.mpr a,adj⟩))
  exact cut _ m

end Cut

open Cut

theorem nearCuts :
    ∀ {U : Type} [Fintype U] [DecidableEq U] (D : Digraph U) (S T : Finset U) (k : ℕ),
      (∀ X, Cuts D S T X → k ≤ X.card) →
      ∃ Z : Finset U, Z.card ≤ k + k*(k+1) + (k+1) ∧
        ∀ X, Essential D S T X → X.card ≤ k+1 → ∀ x ∈ X, ¬Access D S Z x := by
  intro U _ _ D S T k lower
  by_cases h : ∃ X, Cuts D S T X ∧ X.card ≤ k
  · obtain ⟨R,min⟩ := smallest lower h
    choose! Y size shields using addTarget min
    refine ⟨rim D S R ∪ (rim D S R).biUnion Y,?_,?_⟩
    · apply (card_union_le _ _).trans
      have count := card_biUnion_le (s := rim D S R) (t := Y)
      have lim := count.trans (sum_le_sum size)
      simp [min.2.1] at lim ⊢
      omega
    intro X cut le x hx a
    obtain ⟨b,hb,no⟩ := escapes min.1 cut hx (stopped (a.shrink subset_union_left))
    exact shields b hb X cut.1 le no x hx
      (a.shrink ((subset_biUnion_of_mem Y hb).trans subset_union_right))
  obtain ⟨Y,size,ok⟩ := shields (D := D) (S := S) (T := T) (k := k+1)
    (fun X cut ↦ Nat.succ_le_of_lt (lt_of_not_ge (fun le ↦ h ⟨X,cut,le⟩)))
  exact ⟨Y,by omega,fun X cut ↦ ok X cut.1⟩

end GroupOptimization.DeltaModularIP.Shared.Flow.Equality

/-! # Specialization to a triangular assignment on the open paths -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Equality

open Matrix Finset DirectedPaths
open scoped Classical

variable {V I : Type} {f : I → Dart V} {A : Finset (State V)}
  {B : Matrix (State V) (State V) ℂ} {y z : State V}

private theorem extend (base : Based f (A.erase y) B) (hy : y ∈ A) (hz : z ∈ A)
    (step : Edge (directed f) y z) :
    Based f A (B + alt y z 1) := by
  constructor
  · rw [transpose_add,base.1,neg_add]
    congr 1
    ext i j
    simp [alt,neg_sub]
  intro i j nz
  by_cases e : B i j = 0
  · by_cases a : y = i ∧ z = j
    · obtain ⟨rfl,rfl⟩ := a; exact ⟨hy,hz,step⟩
    by_cases b : y = j ∧ z = i
    · obtain ⟨rfl,rfl⟩ := b; exact ⟨hz,hy,(shows f).symmetric step⟩
    simp [alt,e,a,b] at nz
  obtain ⟨hi,hj,h⟩ := base.2 _ _ e
  exact ⟨(mem_erase.mp hi).2,(mem_erase.mp hj).2,h⟩

private theorem clean_insert (base : Based f (A.erase y) B) {S T : Finset (State V)}
    (h : CleanMinor B (S.erase y) (T.erase z)) (hy : y ∈ S) (out : y ∉ T) (hz : z ∈ T) :
    CleanMinor (B + alt y z 1) S T := by
  intro x off van
  have zero (j) : B y j = 0 := by
    by_contra no
    exact notMem_erase _ _ (base.2 _ _ no).1
  have ne : z ≠ y := fun e ↦ out (e ▸ hz)
  have xz : x z = 0 := by
    have e := van y hy
    simpa [zero,alt,ne,hz] using e
  apply h x
  · intro i hi
    by_cases e : i = z
    · exact e.symm ▸ xz
    exact off _ (fun m ↦ hi (mem_erase.mpr ⟨e,m⟩))
  intro i hi
  obtain ⟨neq,mem⟩ := mem_erase.mp hi
  have eq := van _ mem
  rw [← add_sum_erase T _ hz] at eq
  simp only [xz,mul_zero,zero_add] at eq
  refine Eq.trans (sum_congr rfl fun j hj ↦ ?_) eq
  have ny : y ≠ j := fun t ↦ out (t.symm ▸ (mem_erase.mp hj).2)
  simp [alt,Ne.symm neq,ny]

theorem skewMinor :
    ∀ {V I : Type} [Fintype V] (f : I → Dart V) (p : ℕ),
      (lift (Set.range f)).Pack univ p →
      ∀ A X Y, X ⊆ A → Y ⊆ A → PartialCover (Edge (directed f)) A X Y →
      ∃ (D : Finset (State V)) (B : Matrix (State V) (State V) ℂ),
        D.card ≤ p ∧ D ⊆ (A \ X) ∩ (A \ Y) ∧ Bᵀ = -B ∧
        (∀ i j, B i j ≠ 0 → i ∈ A ∧ j ∈ A ∧ Edge (directed f) i j) ∧
        CleanMinor B ((A \ X) \ D) ((A \ Y) \ D) := by
  intro V I _ f p pack A X Y sx sy cov
  induction A using Finset.strongInductionOn generalizing Y with
  | _ A ih =>
    have dec : (fun a b : State V ↦ Classical.propDecidable (a = b)) =
        (inferInstance : DecidableEq (State V)) := Subsingleton.elim _ _
    obtain ⟨σ,bij,edge⟩ := cov
    rw [dec] at edge
    rw [← coe_sdiff,← coe_sdiff] at bij
    by_cases sub : Y ⊆ X
    · have eq : A \ X = A \ Y := eq_of_subset_of_card_le (fun z hz ↦ mem_sdiff.mpr ⟨(mem_sdiff.mp hz).1,fun a ↦ (mem_sdiff.mp hz).2 (sub a)⟩)
        (card_bij (fun x _ ↦ σ x) (fun _ m ↦ bij.mapsTo m)
          (fun _ h _ k ↦ bij.injOn h k) (fun _ m ↦ by
            obtain ⟨x,hx,e⟩ := bij.surjOn m
            exact ⟨x,hx,e⟩)).ge
      rw [← eq] at bij ⊢
      obtain ⟨D,incl,size,pairs⟩ := portRounding f _ (shows f) p pack _ ⟨σ,bij,edge⟩
      obtain ⟨B,hB,clean⟩ := clean_pairs f _ pairs
      refine ⟨D,B,size,by simpa using incl,hB.1,?_,clean⟩
      intro i j nz
      obtain ⟨a,b,c⟩ := hB.2 i j nz
      exact ⟨sdiff_subset (sdiff_subset a),sdiff_subset (sdiff_subset b),c⟩
    obtain ⟨y,hy,out⟩ := not_subset.mp sub
    have m := sy hy
    have dom : y ∈ A \ X := mem_sdiff.mpr ⟨m,out⟩
    obtain ⟨hv,miss⟩ := mem_sdiff.mp (show σ y ∈ A \ Y from bij.mapsTo dom)
    have ne : σ y ≠ y := fun h ↦ miss (h.symm ▸ hy)
    have small := @PartialCover.remove (State V) (Edge (directed f)) A X Y y σ
    rw [dec] at small
    have smaller := small bij edge dom hy
    have sx' : X ⊆ A.erase y := fun z hz ↦
      mem_erase.mpr ⟨fun h ↦ out (h ▸ hz),sx hz⟩
    have sy' : insert (σ y) (Y.erase y) ⊆ A.erase y :=
      insert_subset (mem_erase.mpr ⟨ne,hv⟩) (erase_subset_erase _ sy)
    obtain ⟨D,B,size,incl,sk,allowed,clean⟩ := ih _ (erase_ssubset m) _ sx' sy' smaller
    have hB : Based f (A.erase y) B := ⟨sk,allowed⟩
    have more := extend hB m hv (edge _ dom)
    have yn : y ∉ D := fun e ↦ notMem_erase _ _ (sdiff_subset (mem_inter.mp (incl e)).1)
    have zn : σ y ∉ D := fun e ↦ (mem_sdiff.mp (mem_inter.mp (incl e)).2).2 (mem_insert_self ..)
    refine ⟨D,_,size,?_,more.1,more.2,clean_insert hB ?_ (mem_sdiff.mpr ⟨dom,yn⟩)
      (fun a ↦ (mem_sdiff.mp (sdiff_subset a)).2 hy)
      (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hv,miss⟩,zn⟩)⟩
    · intro i hi
      specialize incl hi
      simp only [mem_inter,mem_sdiff,mem_erase,mem_insert] at incl ⊢
      tauto
    have r : ((A \ X) \ D).erase y = (A.erase y \ X) \ D := by
      ext; simp [and_assoc]
    have c : ((A \ Y) \ D).erase (σ y) = (A.erase y \ insert (σ y) (Y.erase y)) \ D := by
      ext i
      by_cases h : i = y
      · simp [h,hy]
      simp [h,and_assoc,and_left_comm]
    rwa [r,c]

end GroupOptimization.DeltaModularIP.Shared.Flow.Equality

end

/-! # Specializing the variables to a prescribed supported skew matrix -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Equality

open Matrix Finset
open scoped Classical

variable {V I K : Type} [Fintype V] [Fintype I] (f : I → Dart V)

private def build : (I ⊕ V → ℂ) →+ Matrix (State V) (State V) ℂ where
  toFun := adjacency f
  map_zero' := by ext; simp [adjacency,Matrix.sum_apply,alt]
  map_add' := by
    intro a b
    ext x y
    simp only [adjacency,Matrix.add_apply,Matrix.sum_apply,← sum_add_distrib]
    apply sum_congr rfl
    intro e _
    simp only [alt,of_apply,Pi.add_apply]
    split_ifs <;> ring

private theorem contains (e : I ⊕ V) (a : ℂ) :
    alt (leftEnd f e) (rightEnd f e) a ∈ (build f).range := by
  refine ⟨Pi.single e a,?_⟩
  change adjacency f _ = _
  rw [adjacency,sum_eq_single e]
  · rw [Pi.single_eq_same]
  · intro j _ ne
    ext
    simp [alt,ne]
  simp

private theorem make (x y : State V) (edge : Edge (directed f) x y) (a : ℂ) :
    alt x y a ∈ (build f).range := by
  have flip (x y : State V) : alt x y a = alt y x (-a) := by
    ext
    simp only [alt,of_apply,and_comm]
    split_ifs <;> ring
  rcases edge with rfl|⟨i,⟨rfl,e⟩|⟨rfl,e⟩⟩
  · obtain ⟨v,b⟩ := x
    cases b
    · rw [flip]
      exact contains f (.inr v) _
    exact contains f (.inr v) _
  · have eq : y = mate (f i).head := by rw [← e]; simp [mate]
    rw [eq]
    exact contains f (.inl i) _
  have eq : y = (f i).tail := by simpa [mate] using congrArg mate e
  rw [eq,flip]
  exact contains f (.inl i) _

theorem realize {A : Finset (State V)} {B : Matrix (State V) (State V) ℂ}
    (h : Based f A B) (c : I ⊕ V → ℂ) (nz : ∀ i, c i ≠ 0) :
    ∃ e : I ⊕ V → ℂ, (poly f c).map (MvPolynomial.eval e) = B := by
  have eq : B = ∑ x, ∑ y, alt x y (B x y / 2) := by
    ext x y
    have e : B y x = -B x y := congrArg (fun N ↦ N x y) h.1
    simp [Matrix.sum_apply,alt,sum_sub_distrib,ite_and,sum_ite_eq']
    rw [sum_eq_single y,sum_eq_single x]
    · simp [e]; ring
    · intro z _ h; simp [h]
    · simp
    · intro z _ h; simp [h]
    · simp
  have mem : B ∈ (build f).range := by
    rw [eq]
    refine AddSubgroup.sum_mem _ fun i _ ↦ AddSubgroup.sum_mem _ fun j _ ↦ ?_
    by_cases z : B i j = 0
    · have van : alt i j (B i j / 2) = 0 := by ext; simp [alt,z]
      rw [van]
      exact AddSubgroup.zero_mem _
    exact make f i j (h.2 i j z).2.2 _
  obtain ⟨a,eq'⟩ := mem
  refine ⟨fun i ↦ a i / c i,?_⟩
  rw [poly,adjacency_map]
  simpa [div_mul_cancel₀ _ (nz _),build] using eq'

end GroupOptimization.DeltaModularIP.Shared.Flow.Equality

end

/-! # Lifting a clean specialization -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Equality

open Matrix Finset
open scoped Classical

variable {U I V K : Type} [Field K] {S T : Finset U}

theorem clean_iff (B : Matrix U U K) :
    CleanMinor B S T ↔ ∀ x : T → K, (B.submatrix ((↑) : S → U) ((↑) : T → U)) *ᵥ x = 0 → x = 0 := by
  constructor
  · intro clean x zero
    let u : U → K := fun i ↦ if h : i ∈ T then x ⟨i,h⟩ else 0
    have eq := clean u (fun i hi ↦ by simp [u,hi]) (by
      intro i hi
      have e := congrFun zero ⟨i,hi⟩
      rw [← sum_attach]
      rw [Finset.attach_eq_univ]
      simpa [u,mulVec,dotProduct] using e)
    ext i
    simpa [u] using eq i
  · intro clean x off van i
    by_cases hi : i ∈ T
    · have eq := clean (fun j ↦ x j) (by
        ext j
        have e := van j j.property
        rw [← sum_attach] at e
        rw [Finset.attach_eq_univ] at e
        exact e)
      exact congrFun eq ⟨i,hi⟩
    exact off i hi

theorem clean_det (B : Matrix U U K) (e : T ≃ S) :
    CleanMinor B S T ↔ (B.submatrix (fun x ↦ (e x).val) ((↑) : T → U)).det ≠ 0 := by
  rw [clean_iff,Ne,← exists_mulVec_eq_zero_iff]
  constructor
  · rintro h ⟨x,nz,hx⟩
    apply nz
    apply h
    ext i
    obtain ⟨j,rfl⟩ := e.surjective i
    exact congrFun hx j
  · intro h x hx
    by_contra nz
    exact h ⟨x,nz,funext fun j ↦ congrFun hx (e j)⟩

theorem clean_generic (B : Matrix U U (Pol V I)) (a : I ⊕ V → ℂ)
    (sz : S.card = T.card) (h : CleanMinor (B.map (MvPolynomial.eval a)) S T) :
    CleanMinor (B.map (algebraMap (Pol V I) (Fn V I))) S T := by
  let e : T ≃ S := Fintype.equivOfCardEq (by simpa using sz.symm)
  rw [clean_det _ e] at h ⊢
  let A := B.submatrix (fun x ↦ (e x).val) ((↑) : T → U)
  intro z
  replace z := ((algebraMap (Pol V I) (Fn V I)).map_det A).trans z
  have hp := (IsFractionRing.injective (Pol V I) (Fn V I)).eq_iff.mp
    (z.trans (map_zero _).symm)
  exact h (((MvPolynomial.eval a).map_det A).symm.trans (by rw [hp,map_zero]))

end GroupOptimization.DeltaModularIP.Shared.Flow.Equality

end

/-! # Bounding the nullity of a complementary block -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Equality

open Matrix Finset Module
open scoped Classical

variable {K U I J L : Type} [Field K] [Fintype U] [Fintype I] [Fintype J] [Fintype L]

omit [Fintype I] in
private theorem rank_of_common (M : Matrix I J K) (N : Matrix L J K)
    (h : ∀ x, M *ᵥ x = 0 → N *ᵥ x = 0 → x = 0) :
    Fintype.card J ≤ M.rank + Fintype.card L := by
  let f := M.mulVecLin.rangeRestrict.prod N.mulVecLin
  have inj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot]
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    exact h x (congrArg (fun p ↦ p.1.val) hx) (congrArg Prod.snd hx)
  have bound := LinearMap.finrank_le_finrank_of_injective inj
  rw [Module.finrank_pi,Module.finrank_prod,Module.finrank_pi] at bound
  exact bound

theorem nullity [DecidableEq U] (A : Matrix U U K) (unit : IsUnit A.det)
    (X Y D : Finset U) (clean : CleanMinor A ((univ \ X) \ D) ((univ \ Y) \ D)) :
    X.card ≤ (A⁻¹.submatrix ((↑) : Y → U) ((↑) : X → U)).rank + D.card := by
  rw [← Fintype.card_coe X,← Fintype.card_coe D]
  apply rank_of_common _ (A⁻¹.submatrix ((↑) : D → U) ((↑) : X → U))
  intro x yzero dzero
  let v : U → K := (A⁻¹.submatrix id ((↑) : X → U)) *ᵥ x
  have av : A *ᵥ v = (1 : Matrix U U K).submatrix id ((↑) : X → U) *ᵥ x := by
    unfold v
    rw [mulVec_mulVec]
    congr 1
    rw [← A.mul_nonsing_inv unit]
    rfl
  have support (i : U) (hi : i ∉ (univ \ Y) \ D) : v i = 0 := by
    by_cases hd : i ∈ D
    · exact congrFun dzero ⟨i,hd⟩
    by_cases hy : i ∈ Y
    · exact congrFun yzero ⟨i,hy⟩
    exact (hi (by simp [hd,hy])).elim
  have z : v = 0 := by
    apply funext
    apply clean v support
    intro i hi
    have no := (mem_sdiff.mp (mem_sdiff.mp hi).1).2
    rw [sum_subset (subset_univ _) (fun j _ hj ↦ by rw [support j hj,mul_zero])]
    change (A *ᵥ v) i = 0
    rw [av]
    apply sum_eq_zero
    intro j _
    have diff : i ≠ j.val := fun e ↦ no (e.symm ▸ j.property)
    simp [diff]
  rw [z,mulVec_zero] at av
  ext i
  have h := congrFun av.symm i
  simpa [mulVec,dotProduct,Matrix.one_apply,Subtype.val_injective.eq_iff,ite_mul] using h

end GroupOptimization.DeltaModularIP.Shared.Flow.Equality

end

/-! # Transfer rank from disjoint access paths -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow

open Matrix Finset DirectedPaths LinkCover
open scoped Classical

namespace LooseCover

open private partial_of_inj from GroupOptimization.DeltaModularIP.Shared.Flow.ClipMinimal

theorem rectangular {V : Type} [Fintype V] {D : Digraph (State V)}
    {S T : Finset (State V)} {n : ℕ} (joins : Joins D S T n) :
    ∃ X Y : Finset (State V), X ⊆ T ∧ Y ⊆ S.image mate ∧
      X.card = n ∧ Y.card = n ∧ PartialCover (Edge D) univ X Y := by
  obtain ⟨X,Y,right,left,sizeX,sizeY,L,next,step⟩ := choose_steps joins
  have inj : Function.Injective (mate (V := V)) :=
    Function.LeftInverse.injective (g := mate) mate_twice
  refine ⟨X,Y.image mate,right,image_mono _ left,sizeX,
    by rw [card_image_of_injective _ inj,sizeY],?_⟩
  apply partial_of_inj (σ := mate ∘ next)
  · rw [card_image_of_injective _ inj,sizeX,sizeY]
  · intro x hx mem
    obtain ⟨y,hy,eq⟩ := mem_image.mp mem
    exact (step x hx).2 (inj eq ▸ hy)
  · intro x hx y hy eq
    exact (step x hx).1.injective ((inj eq).symm ▸ (step y hy).1)
  intro x hx
  rcases (step x hx).1.adj with same | edge
  · exact Or.inl (congrArg mate same.symm)
  exact Or.inr (by simpa only [Function.comp_apply,mate_twice] using edge)

end LooseCover

namespace Equality

private theorem restrict_le {K V U W : Type} [Field K] [DecidableEq V] [Fintype U] [Fintype W]
    (A : Matrix V V K) (s : U → V) (t : W → V) (X Y : Finset V)
    (right : X ⊆ univ.image t) (left : Y ⊆ univ.image s) :
    (A.submatrix ((↑) : Y → V) ((↑) : X → V)).rank ≤ (A.submatrix s t).rank := by
  choose r _ hr using fun i : X ↦ mem_image.mp (right i.property)
  choose l _ hl using fun j : Y ↦ mem_image.mp (left j.property)
  have eq : (A.submatrix s t).submatrix l r = A.submatrix ((↑) : Y → V) ((↑) : X → V) := by
    ext
    simp [hr,hl]
  rw [← eq]
  exact rank_submatrix_le _ _ _

theorem linkRank :
    ∀ {V I U W : Type} [Fintype V] [Fintype I] [Fintype U] [Fintype W]
      (f : I → Dart V) (p n : ℕ) (c : I ⊕ V → ℂ) (s : U → State V) (t : W → State V),
      (lift (Set.range f)).Pack univ p → (∀ e, c e ≠ 0) → (∀ v, c (.inr v) = 1) →
      Joins (directed f) (univ.image s) (univ.image t) n →
      n ≤ ((generic f c)⁻¹.submatrix (mate ∘ s) t).rank + p := by
  intro V I U W _ _ _ _ f p n c s t pack nz base joins
  obtain ⟨X,Y,right,left,sx,sy,cov⟩ := LooseCover.rectangular joins
  obtain ⟨D,B,size,sub,sk,allowed,clean⟩ := skewMinor f p pack _ X Y
    (subset_univ _) (subset_univ _) cov
  obtain ⟨a,e⟩ := realize f (A := univ) (B := B) ⟨sk,allowed⟩ c nz
  rw [← e] at clean
  have lifted := clean_generic (poly f c) a (by
    rw [card_sdiff_of_subset (sub.trans inter_subset_left),
        card_sdiff_of_subset (sub.trans inter_subset_right),
        card_sdiff_of_subset (subset_univ _),card_sdiff_of_subset (subset_univ _),sx,sy]) clean
  rw [image_image] at left
  rw [← sx]
  exact (nullity _ (generic_unit f c base) X Y D lifted).trans
    (Nat.add_le_add (restrict_le _ _ _ X Y right left) size)

end Equality
end GroupOptimization.DeltaModularIP.Shared.Flow

end

/-! # Surviving switches force large principal responses -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Equality

open Matrix Finset GainGraphs
open scoped Classical

variable {V I G : Type} [AddCommGroup G] {w : ℕ}
  {f : I → Dart V} {γ : I → G} {τ : Terminals V w} {x y : State V}

omit [AddCommGroup G] in
private theorem reach {S X : Finset (State V)} (L : List (I × Bool))
    (h : Follows (gainLift f γ) x L y) (a : Access (directed f) S X x)
    (safe : ∀ e ∈ L, (gainLift f γ).head e ∉ X) : Access (directed f) S X y := by
  induction L generalizing x with
  | nil => obtain rfl : x = y := h; exact a
  | cons e L ih =>
    obtain ⟨rfl,h⟩ := h
    exact ih h (.step a ⟨_,reading f γ e⟩ (safe _ List.mem_cons_self))
      (fun _ m ↦ safe _ (List.mem_cons_of_mem _ m))

theorem large [Fintype I] [Fintype V] {p b : ℕ} {H : AddSubgroup G}
    (pack : (lift (Set.range f)).Pack univ p) (detect : Detects f γ τ b H)
    (d : Bool) : b < (principal (response f γ τ 1) d).rank + p := by
  let s := τ ∘ Prod.mk d
  let t := hole τ ∘ Prod.mk d
  have joins : Joins (directed f) (univ.image s) (univ.image t) (b+1) := by
    rw [accessMenger]
    intro X block
    by_contra! lt
    obtain ⟨g,u,v,W,start,finish,free,_⟩ :=
      (detect (sites X) (card_image_le.trans (by omega))).1 d
    have safe (x) (m : x ∈ W.verts) : x ∉ X :=
      fun e ↦ free x m (both_sites X e)
    have a : Access (directed f) (univ.image s) X W.start :=
      .start (mem_image.mpr ⟨u,mem_univ _,start.symm⟩) (safe _ (start_mem_verts _))
    exact block _ (mem_image.mpr ⟨v,mem_univ _,finish.symm⟩)
      (reach _ W.follows a (fun _ h ↦ safe _ (head_mem_verts W h)))
  exact linkRank f p _ (twist γ 1) s t pack (by simp [twist]) (baseline γ _) joins

end GroupOptimization.DeltaModularIP.Shared.Flow.Equality

end

/-! # Site packing of obstructions with a common point of access -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Equality

open DirectedPaths Finset
open scoped Classical

variable {U : Type}

def Dom [DecidableEq U] (D : Digraph U) (S X : Finset U) (w v : U) :=
  Access D S X v ∧ ¬ Access D S (insert w X) v

end GroupOptimization.DeltaModularIP.Shared.Flow.Equality

end

/-! # Projected infinitesimal identities for skew responses -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Equality

open Matrix Finset
open scoped Classical

variable {K U : Type} [Field K]

def wedge (x y : U → K) := vecMulVec x y - vecMulVec y x

def Kills [Fintype U] (W : Submodule K (U → K)) (u : U → K) :=
  ∀ z ∈ W, z ⬝ᵥ u = 0

def Rule [Fintype U] (W : Submodule K (U → K)) (s : K) (x y a b : U → K) :=
  ∀ u, Kills W u → (s • wedge x y - wedge a b) *ᵥ u ∈ W

end GroupOptimization.DeltaModularIP.Shared.Flow.Equality

end

/-! # Laminarity of dominated regions -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Equality

open DirectedPaths Finset
open scoped Classical

variable {U : Type} [DecidableEq U] {D : Digraph U} {S X : Finset U} {a b x y : U}

theorem Dom.prev (h : Dom D S X a y) (u : Access D S X x) (e : D.Adj x y) (ne : y ≠ a) :
    Dom D S X a x :=
  ⟨u,fun t ↦ h.2 (.step t e (fun m ↦ h.1.out ((mem_insert.mp m).resolve_left ne)))⟩

theorem Dom.root (h : Dom D S X a y) : Access D S X a := by
  by_contra no
  apply h.2
  have t (i) (m : i ∈ ({a} : Finset U)) : ¬Access D S X i := (mem_singleton.mp m).symm ▸ no
  simpa [union_comm] using h.1.avoid t

theorem Dom.chain (xdom : Dom D S X a x) (ydom : Dom D S X b x) :
    Dom D S X a b ∨ Dom D S X b a := by
  have h := xdom.1
  induction h with
  | @start x s out =>
    by_cases eq : x = a
    · exact Or.inr (eq ▸ ydom)
    exact (xdom.2 (.start s (by simp [eq,out]))).elim
  | @step x y h e out ih =>
    by_cases ea : y = a
    · exact Or.inr (ea ▸ ydom)
    by_cases eb : y = b
    · exact Or.inl (eb ▸ xdom)
    exact ih (xdom.prev h e ea) (ydom.prev h e eb)

theorem Dom.trans (ab : Dom D S X a b) (by' : Dom D S X b y) : Dom D S X a y := by
  refine ⟨by'.1,fun reach ↦ by'.2 ?_⟩
  clear by'
  induction reach with
  | @start x s out =>
    refine .start s (fun m ↦ ?_)
    exact (mem_insert.mp m).elim (fun eq ↦ ab.2 (eq ▸ Access.start s out))
      (fun h ↦ out (mem_insert_of_mem h))
  | @step x y h e out ih =>
    refine .step ih e (fun m ↦ ?_)
    exact (mem_insert.mp m).elim (fun eq ↦ ab.2 (eq ▸ Access.step h e out))
      (fun t ↦ out (mem_insert_of_mem t))

private theorem pair_order (h : Access D S X x) (ne : a ≠ b) :
    Access D S (insert b X) a ∨ Access D S (insert a X) b ∨
      (Access D S (insert a X) x ∧ Access D S (insert b X) x) := by
  induction h with
  | @start x s out =>
    by_cases e : x = a
    · subst x; exact Or.inl (.start s (by simp [out,ne]))
    by_cases f : x = b
    · subst x; exact Or.inr (Or.inl (.start s (by simp [out,Ne.symm ne])))
    exact Or.inr (Or.inr ⟨.start s (by simp [e,out]),.start s (by simp [f,out])⟩)
  | @step x y _ edge out ih =>
    rcases ih with i|i|⟨u,v⟩
    · exact Or.inl i
    · exact Or.inr (Or.inl i)
    by_cases e : y = a
    · subst y; exact Or.inl (.step v edge (by simp [out,ne]))
    by_cases f : y = b
    · subst y; exact Or.inr (Or.inl (.step u edge (by simp [out,Ne.symm ne])))
    exact Or.inr (Or.inr ⟨.step u edge (by simp [e,out]),.step v edge (by simp [f,out])⟩)

theorem Dom.antisymm (ab : Dom D S X a b) (ba : Dom D S X b a) : a = b := by
  by_contra ne
  rcases pair_order ab.1 ne with t|t|t
  · exact ba.2 t
  · exact ab.2 t
  exact ab.2 t.1

theorem Dom.self (h : Access D S X a) : Dom D S X a a :=
  ⟨h,fun p ↦ p.out (mem_insert_self ..)⟩

def topDom (D : Digraph U) (S X W : Finset U) :=
  W.filter fun a ↦ ∀ b ∈ W, Dom D S X b a → b = a

theorem mem_topDom {W : Finset U} :
    a ∈ topDom D S X W ↔ a ∈ W ∧ ∀ b ∈ W, Dom D S X b a → b = a := mem_filter

theorem topDom_covers [Fintype U] {W : Finset U} (m : a ∈ W) (h : Access D S X a) :
    ∃ b ∈ topDom D S X W, Dom D S X b a := by
  let T := W.filter fun b ↦ Dom D S X b a
  let L := fun b ↦ univ.filter fun v ↦ Dom D S X b v
  obtain ⟨b,hb,max⟩ := exists_max_image T (fun u ↦ (L u).card)
    ⟨a,mem_filter.mpr ⟨m,.self h⟩⟩
  obtain ⟨mem,dom⟩ := mem_filter.mp hb
  refine ⟨b,mem_topDom.mpr ⟨mem,?_⟩,dom⟩
  intro c hc cb
  have cm : c ∈ T := mem_filter.mpr ⟨hc,cb.trans dom⟩
  have sub : L b ⊆ L c := fun x e ↦ mem_filter.mpr
    ⟨mem_univ _,cb.trans (mem_filter.mp e).2⟩
  have eq := eq_of_subset_of_card_le sub (max c cm)
  have mc : c ∈ L c := mem_filter.mpr ⟨mem_univ _,.self cb.root⟩
  rw [← eq] at mc
  exact cb.antisymm (mem_filter.mp mc).2

theorem topDom_unique {W : Finset U} (ma : a ∈ topDom D S X W)
    (mb : b ∈ topDom D S X W) (ha : Dom D S X a x) (hb : Dom D S X b x) : a = b := by
  rcases ha.chain hb with t|t
  · exact (mem_filter.mp mb).2 _ (mem_filter.mp ma).1 t
  exact ((mem_filter.mp ma).2 _ (mem_filter.mp mb).1 t).symm

end GroupOptimization.DeltaModularIP.Shared.Flow.Equality

end
