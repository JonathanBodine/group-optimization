import GroupOptimization.DeltaModularIP.Shared.Flow.Restrict
import GroupOptimization.DeltaModularIP.Shared.FlowPrivate.One
import GroupOptimization.DeltaModularIP.Shared.FlowScalar.Array
import GroupOptimization.DeltaModularIP.Shared.Terrain.FarmRound

/-! # Numbered slots for all gadgets, with signed public terminals -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Tables.Glue

open Finset Matrix GroupSFM GroupSFM.Machine FlowPrivate Terminals ResiduePatterns
open FlowScalar Cone Terrain.Sorted.Farm
open scoped Classical

variable {n s : ℕ} {G : Type} [AddCommGroup G]
    {A : Fin s → Path n} {T : Fin s → Menu G} {D : Fin s → Gadget}

def sizes (D : Fin s → Gadget) (i : Fin s) := 3 + (D i).n
def widths (D : Fin s → Gadget) (i : Fin s) := (D i).m

abbrev V (n : ℕ) (D : Fin s → Gadget) := Fin (full n (sizes D)).n
abbrev E (D : Fin s → Gadget) := Fin (blocks (widths D)).n

def pub (D : Fin s → Gadget) (v : Fin n) : V n D := (full n (sizes D)).e.symm (.inl v)
def priv (n : ℕ) (D : Fin s → Gadget) (i : Fin s) (j : Fin (sizes D i)) : V n D :=
  (full n (sizes D)).e.symm (.inr ⟨i,j⟩)

def addr (D : Fin s → Gadget) (i : Fin s) (j : Fin (D i).m) : E D :=
  (blocks (widths D)).e.symm ⟨i,j⟩

def part {H : Type} (x : E D → H) (i : Fin s) (j : Fin (D i).m) := x (addr D i j)

def pack {H : Type} (D : Fin s → Gadget) (y : ∀ i, Fin (D i).m → H) (e : E D) :=
  let p := (blocks (widths D)).e e
  y p.1 p.2

@[simp] theorem part_pack {H : Type} (y : ∀ i, Fin (D i).m → H) (i) :
    part (pack D y) i = y i := by
  funext j
  unfold part pack addr
  rw [Equiv.apply_symm_apply]

theorem edges {H : Type} [AddCommMonoid H] (D : Fin s → Gadget) (f : E D → H) :
    ∑ e, f e = ∑ i, ∑ j : Fin (D i).m, f (addr D i j) := by
  rw [← (blocks (widths D)).e.symm.sum_comp f,Fintype.sum_sigma]
  rfl

@[simp] theorem pub_priv (v : Fin n) (i j) : pub D v ≠ priv n D i j := by
  simp [pub,priv]

@[simp] theorem priv_priv (i : Fin s) (j k : Fin (sizes D i)) :
    priv n D i j = priv n D i k ↔ j = k := by simp [priv]

def place (A : Fin s → Path n) (D : Fin s → Gadget) (i : Fin s) (k : Fin 3) : State (V n D) :=
  match A i k with
  | some (v,b) => (pub D v,b)
  | none => (priv n D i (k.castAdd (D i).n),true)

def slot (A : Fin s → Path n) (D : Fin s → Gadget) (i : Fin s)
    (j : Fin (3+(D i).n)) : State (V n D) :=
  Fin.addCases (place A D i) (fun k ↦ (priv n D i (k.natAdd 3),true)) j

@[simp] theorem first (i : Fin s) (j : Fin 3) :
    slot A D i (j.castAdd (D i).n) = place A D i j := by simp [slot]

@[simp] theorem last (i : Fin s) (j : Fin (D i).n) :
    slot A D i (j.natAdd 3) = (priv n D i (j.natAdd 3),true) := by simp [slot]

structure Setup (A : Fin s → Path n) (D : Fin s → Gadget) : Prop where
  inj : ∀ i, Function.Injective fun j ↦ (slot A D i j).1
  loopless : ∀ i j, (D i).tail j ≠ (D i).head j

theorem setup {r} (h : Valid A T r) (ok : ∀ i, (D i).Valid (T i)) : Setup A D := by
  refine ⟨?_,fun i ↦ (ok i).loopless⟩
  intro i j l eq
  induction j using Fin.addCases <;> induction l using Fin.addCases <;>
    simp only [first,last] at eq
  · rename_i j l
    unfold place at eq
    split at eq <;> split at eq
    · simp only [pub,Equiv.apply_eq_iff_eq,Sum.inl.injEq] at eq
      subst_vars
      rw [h.separate i j l _ _ _ (by assumption) (by assumption)]
    · exact (pub_priv _ _ _ eq).elim
    · exact (pub_priv _ _ _ eq.symm).elim
    exact (priv_priv ..).mp eq
  · unfold place at eq
    split at eq
    · exact (pub_priv _ _ _ eq).elim
    exact (priv_priv ..).mp eq
  · unfold place at eq
    split at eq
    · exact (pub_priv _ _ _ eq.symm).elim
    exact (priv_priv ..).mp eq
  exact (priv_priv ..).mp eq

def Setup.localArc (h : Setup A D) (i : Fin s) (j : Fin (D i).m) : Dart (V n D) :=
  ⟨slot A D i ((D i).head j),slot A D i ((D i).tail j),
    fun eq ↦ h.loopless i j ((h.inj i eq).symm)⟩

def Setup.graph (h : Setup A D) := pack D h.localArc

@[simp] theorem Setup.graph_at (h : Setup A D) (i j) :
    h.graph (addr D i j) = h.localArc i j := congrFun (part_pack h.localArc i) j

end GroupOptimization.DeltaModularIP.Shared.Flow.Tables.Glue

end

/-! # Expressing global flux by signed terminal contributions -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Tables.Glue

open Finset Matrix GroupSFM GroupSFM.Machine FlowPrivate Terminals ResiduePatterns
open FlowScalar Cone Terrain.Sorted.Farm
open scoped Classical

variable {n s : ℕ} {G : Type} [AddCommGroup G]
    {A : Fin s → Path n} {T : Fin s → Menu G} {D : Fin s → Gadget}

def extend (D : Fin s → Gadget) (d : Fin n → ℤ) (v : V n D) :=
  Sum.elim d (fun _ ↦ 0) ((full n (sizes D)).e v)

@[simp] theorem extend_pub (d : Fin n → ℤ) (v) : extend D d (pub D v) = d v := by
  simp [extend,pub]

@[simp] theorem extend_priv (d : Fin n → ℤ) (i j) : extend D d (priv n D i j) = 0 := by
  simp [extend,priv]

def boundary (A : Fin s → Path n) (D : Fin s → Gadget) (i : Fin s) (q : Triple) :=
  ∑ k, q k • atom (place A D i k)

def target (A : Fin s → Path n) (D : Fin s → Gadget) (d : Fin n → ℤ) :=
  extend D d - ∑ i, boundary A D i (D i).base

def piece (A : Fin s → Path n) (D : Fin s → Gadget) (i : Fin s) (x : Fin (D i).m → ℤ) :=
  ∑ v, net (D i).tail (D i).head x v • atom (slot A D i v)

theorem piece_eq (h : Setup A D) (i : Fin s) (x : Fin (D i).m → ℤ) :
    piece A D i x = ∑ j, x j • Values h.graph (addr D i j) := by
  ext v
  simp only [piece,net,inc,FlowScalar.unit,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun j _ ↦ ?_
  simp [sub_mul,sum_sub_distrib,ite_mul,Values,Dart.val,Setup.localArc,mul_sub]

theorem global (h : Setup A D) (x : E D → ℤ) :
    flux h.graph x = ∑ i, piece A D i (part x i) := by
  unfold flux
  rw [edges D]
  exact sum_congr rfl fun i _ ↦ (piece_eq h i _).symm

theorem place_extend {i : Fin s} {q : Triple} (miss : ∀ j, A i j = none → q j = 0) :
    boundary A D i q = extend D (emit (A i) q) := by
  funext v
  obtain ⟨u,rfl⟩ := (full n (sizes D)).e.symm.surjective v
  rcases u with u|⟨l,k⟩
  · change boundary A D i q (pub D u) = extend D (emit (A i) q) (pub D u)
    rw [extend_pub]
    simp only [boundary,emit,Finset.sum_apply]
    refine sum_congr rfl fun j _ ↦ ?_
    cases hj : A i j with
    | none => simp [miss j hj]
    | some p =>
      rcases p with ⟨w,b⟩
      simp [place,hj,atom,Terminals.pin,Gain.Reading.unit,sgn,Stable.Box.act,pub]
  change boundary A D i q (priv n D l k) = extend D (emit (A i) q) (priv n D l k)
  rw [extend_priv,boundary,Finset.sum_apply]
  refine sum_eq_zero fun j _ ↦ ?_
  cases hj : A i j with
  | none => simp [miss j hj]
  | some p => simp [place,hj,atom,priv,pub]

theorem piece_allowed (i : Fin s) {x : Fin (D i).m → ℤ} (hx : (D i).Allowed x) :
    piece A D i x + boundary A D i (D i).base = boundary A D i ((D i).key x) := by
  unfold piece
  rw [Fin.sum_univ_add]
  simp only [hx.2,zero_smul,sum_const_zero,add_zero,first,boundary,Gadget.key,
    add_smul,sum_add_distrib]
  exact add_comm ..

theorem slot_priv (i l : Fin s) (j : Fin (D i).n) (k : Fin (3+(D l).n)) :
    atom (slot A D l k) (priv n D i (j.natAdd 3)) =
      if (⟨l,k⟩ : Index (sizes D)) = ⟨i,j.natAdd 3⟩ then 1 else 0 := by
  induction k using Fin.addCases with
  | left k =>
    have ne : (⟨l,k.castAdd (D l).n⟩ : Index (sizes D)) ≠ ⟨i,j.natAdd 3⟩ := by
      intro e
      have e' := congrArg (fun u : Index (sizes D) ↦ u.2.val) e
      simp at e'
      omega
    rw [ite_eq_right ne,first]
    unfold place
    split
    · simp [atom,priv,pub]
    simp [atom,priv,ne.symm]
  | right k => simp [atom,sgn,priv,eq_comm]

theorem base_zero (i l : Fin s) (j : Fin (D i).n) :
    boundary A D l (D l).base (priv n D i (j.natAdd 3)) = 0 := by
  rw [boundary,Finset.sum_apply]
  refine sum_eq_zero fun k _ ↦ ?_
  have ne : (⟨l,k.castAdd (D l).n⟩ : Index (sizes D)) ≠ ⟨i,j.natAdd 3⟩ := by
    intro e
    have eq := congrArg (fun u : Index (sizes D) ↦ u.2.val) e
    simp at eq
    omega
  rw [Pi.smul_apply,← first (D := D),slot_priv,ite_eq_right ne,smul_zero]

theorem private_net (h : Setup A D) {x : E D → ℤ} {d : Fin n → ℤ}
    (ok : flux h.graph x = target A D d) (i : Fin s) (j : Fin (D i).n) :
    net (D i).tail (D i).head (part x i) (j.natAdd 3) = 0 := by
  rw [global,target] at ok
  let v := priv n D i (j.natAdd 3)
  have e := congrFun ok v
  simp only [v,Pi.sub_apply,Finset.sum_apply,base_zero,sum_const_zero,sub_zero,
    piece,Pi.smul_apply,smul_eq_mul,slot_priv,mul_ite,mul_one,mul_zero] at e
  let a := fun p : Index (sizes D) ↦ net (D p.1).tail (D p.1).head (part x p.1) p.2
  have eq : ∑ p : Index (sizes D), (if p = ⟨i,j.natAdd 3⟩ then a p else 0) = 0 := by
    rw [Fintype.sum_sigma]
    exact e.trans (extend_priv d i (j.natAdd 3))
  simpa [a] using eq

theorem extend_sum (D : Fin s → Gadget) (z : Fin s → Fin n → ℤ) :
    ∑ i, extend D (z i) = extend D (∑ i, z i) := by
  funext v
  obtain ⟨u,rfl⟩ := (full n (sizes D)).e.symm.surjective v
  rcases u with v|⟨i,j⟩ <;> simp [extend,Finset.sum_apply]

theorem extend_inj (D : Fin s → Gadget) :
    Function.Injective (extend (n := n) D) := by
  intro x y h
  exact funext fun j ↦ by simpa using congrFun h (pub D j)

end GroupOptimization.DeltaModularIP.Shared.Flow.Tables.Glue

end

/-! # Feasibility and relative price of integral routes -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Tables.Glue

open Finset Matrix GroupSFM GroupSFM.Machine FlowPrivate Terminals ResiduePatterns
open FlowScalar Cone Terrain.Sorted.Farm
open scoped Classical

variable {n s : ℕ} {G : Type} [AddCommGroup G]
    {A : Fin s → Path n} {T : Fin s → Menu G} {D : Fin s → Gadget}
variable {r : ℕ} {x y : Pick T} {u v : E D → ℤ} {d : Fin n → ℤ}

def weights (D : Fin s → Gadget) := pack D fun i ↦ (D i).cost

def Realizes (D : Fin s → Gadget) (T : Fin s → Menu G) (u : E D → ℤ) (x : Pick T) :=
  ∀ i, (D i).Allowed (part u i) ∧ (D i).key (part u i) = (T i).q (x i)

def Read (D : Gadget) (M : Menu G) (u : Fin D.m → ℤ) (j : Fin M.size) :=
  D.key u = M.q j ∧ M.c j ≤ D.price u

structure Base (D : Fin s → Gadget) (T : Fin s → Menu G) (u : E D → ℤ) (x : Pick T) : Prop where
  valid : Realizes D T u x
  cheap : ∀ i, (T i).c (x i) ≤ (D i).price (part u i)

theorem bit_iff {z : ℤ} : Bit z ↔ z = 0 ∨ z = 1 := by unfold Bit; omega

omit [AddCommGroup G] in
theorem Realizes.binary (h : Realizes D T u x) : bits u := by
  intro j
  obtain ⟨⟨i,k⟩,rfl⟩ := (blocks (widths D)).e.symm.surjective j
  exact bit_iff.mp ((h i).1.1 k)

theorem Setup.allowed (p : Setup A D) (bit : bits u) (ok : flux p.graph u = target A D d)
    (i) : (D i).Allowed (part u i) :=
  ⟨fun _ ↦ bit_iff.mpr (bit _),private_net p ok i⟩

theorem Realizes.at_node (h : Realizes D T u x) (ok : Valid A T r) (i) :
    piece A D i (part u i) + boundary A D i (D i).base =
      extend D (emit (A i) ((T i).q (x i))) := by
  rw [piece_allowed _ (h i).1,(h i).2]
  exact place_extend fun k e ↦ ok.missing _ _ e _

theorem Realizes.equations (h : Realizes D T u x) (p : Setup A D) (ok : Valid A T r) :
    flux p.graph u = target A D d ↔ total A T x = d := by
  rw [target,eq_sub_iff_add_eq,global,← sum_add_distrib]
  simp_rw [h.at_node ok]
  rw [extend_sum,(extend_inj D).eq_iff]
  rfl

omit [AddCommGroup G] in
theorem route (ok : ∀ i, (D i).Valid (T i)) (y : Pick T) :
    ∃ v : E D → ℤ, Realizes D T v y ∧ ∀ i, (D i).price (part v i) ≤ (T i).c (y i) := by
  choose f a b c using fun i ↦ (ok i).route (y i)
  exact ⟨pack D f,fun i ↦ by rw [part_pack]; exact ⟨a i,b i⟩,fun i ↦ by rw [part_pack]; exact c i⟩

theorem prices (D : Fin s → Gadget) (u : E D → ℤ) :
    ∑ i, (D i).price (part u i) = (∑ i, (D i).offset) + weights D ⬝ᵥ u := by
  rw [dotProduct,edges D]
  have he (i j) : weights D (addr D i j) = (D i).cost j :=
    congrFun (part_pack (fun i ↦ (D i).cost) i) j
  simp only [Gadget.price,part,he,sum_add_distrib]

omit [AddCommGroup G] in
theorem Base.compare (base : Base D T u x)
    (le : ∀ i, (D i).price (part v i) ≤ (T i).c (y i)) :
    weights D ⬝ᵥ v - weights D ⬝ᵥ u ≤ cost T y - cost T x := by
  have a := sum_le_sum (s := univ) fun i _ ↦ base.cheap i
  have b := sum_le_sum (s := univ) fun i _ ↦ le i
  rw [prices] at a b
  unfold cost
  omega

theorem piece_change (h : Realizes D T u x) (g : Realizes D T v y) (ok : Valid A T r) (i) :
    piece A D i (part v i) - piece A D i (part u i) =
      extend D (emit (A i) ((T i).q (y i) - (T i).q (x i))) := by
  have he := congrArg₂ (· - ·) (g.at_node ok i) (h.at_node ok i)
  rw [add_sub_add_right_eq_sub] at he
  rw [he]
  ext j
  simp only [emit,extend,Pi.sub_apply,sub_smul,sum_sub_distrib]
  cases (full n (sizes D)).e j <;> simp

end GroupOptimization.DeltaModularIP.Shared.Flow.Tables.Glue

end

/-! # Projecting unbalanced shores by extending a signing on each table -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Tables.Glue

open Finset Matrix GroupSFM GroupSFM.Machine FlowPrivate Terminals ResiduePatterns
open FlowScalar Cone Terrain.Sorted.Farm
open scoped Classical

variable {n s : ℕ} {G : Type} [AddCommGroup G]
    {A : Fin s → Path n} {T : Fin s → Menu G} {D : Fin s → Gadget}
variable {r : ℕ} {x y : Pick T} {u v : E D → ℤ} {d : Fin n → ℤ}

def project (S : Finset (V n D)) := univ.filter fun v ↦ pub D v ∈ S

@[simp] theorem mem_project {S : Finset (V n D)} {v} :
    v ∈ project S ↔ pub D v ∈ S := by simp [project]

@[simp] theorem project_compl (S : Finset (V n D)) : project Sᶜ = (project S)ᶜ := by
  ext; simp

variable {S : Finset (V n D)}

private theorem signs (b : balance A (project S)) :
    ∃ (c : Fin n → Bool) (t : Fin s → Bool), ∀ i k v a, A i k = some (v,a) →
      pub D v ∈ S → (c v == a) = t i := by
  obtain ⟨c,h⟩ := b
  have one (i) : ∃ z : Bool, ∀ k v a, A i k = some (v,a) → pub D v ∈ S → (c v == a) = z := by
    by_cases ex : ∃ k v a, A i k = some (v,a) ∧ pub D v ∈ S
    · obtain ⟨k,v,a,e,m⟩ := ex
      exact ⟨c v == a,fun l w b g u ↦ h i l k w b v a g e (mem_project.mpr u) (mem_project.mpr m)⟩
    exact ⟨true,fun k v a e m ↦ (ex ⟨k,v,a,e,m⟩).elim⟩
  choose t ht using one
  exact ⟨c,t,ht⟩

theorem project_balanced (p : Setup A D) (u : E D → ℤ) (b : balance A (project S)) :
    balanced (Moves.orient p.graph u) S := by
  obtain ⟨c,t,h⟩ := signs b
  let η (v : V n D) := sgn (Sum.elim c (fun i : Index (sizes D) ↦ t i.1) ((full n (sizes D)).e v))
  have sign (i) (j : Fin (3+(D i).n)) (inS : (slot A D i j).1 ∈ S) :
      η ⬝ᵥ atom (slot A D i j) = sgn (t i) := by
    rw [dot_atom]
    induction j using Fin.addCases with
    | left k =>
      simp only [first,place] at inS ⊢
      cases he : A i k with
      | none => simp [η,priv,sgn]
      | some z =>
        obtain ⟨v,a⟩ := z
        have mem : pub D v ∈ S := by simpa [he] using inS
        rw [← h i k v a he mem]
        simp only [η,pub,Equiv.apply_symm_apply,Sum.elim_inl]
        cases a <;> cases c v <;> decide
    | right k => simp [η,priv,sgn]
  refine ⟨η,fun _ ↦ sgn_abs _,?_⟩
  intro e inside
  obtain ⟨⟨i,j⟩,rfl⟩ := (blocks (widths D)).e.symm.surjective e
  change Fin (D i).m at j
  change Cone.inside S (Moves.orient p.graph u (addr D i j)) at inside
  change η ⬝ᵥ (Moves.orient p.graph u (addr D i j)).val = 0
  by_cases h : u (addr D i j) = 0 <;>
    simp only [Cone.inside,Moves.orient,h,ite_true,ite_false,Setup.graph_at,
      Moves.reverse,Setup.localArc,Dart.val,dotProduct_sub] at inside ⊢ <;>
    rw [sign _ _ inside.1,sign _ _ inside.2,sub_self]

end GroupOptimization.DeltaModularIP.Shared.Flow.Tables.Glue

end

/-! # Conservation on a shore of a gadget with no crossing flip -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Tables.Glue

open Finset Matrix GroupSFM GroupSFM.Machine FlowPrivate Terminals ResiduePatterns
open FlowScalar Cone Terrain.Sorted.Farm
open scoped Classical

variable {n s : ℕ} {G : Type} [AddCommGroup G]
    {A : Fin s → Path n} {T : Fin s → Menu G} {D : Fin s → Gadget}
variable {r : ℕ} {x y : Pick T} {u v : E D → ℤ} {d : Fin n → ℤ}

private theorem test_net (D : Gadget) (z : Fin D.m → ℤ) (f : Fin (3+D.n) → ℤ)
    (hz : D.Allowed z) :
    ∑ k : Fin 3, f (k.castAdd D.n) * (D.key z k - D.base k) =
      ∑ j, (f (D.head j) - f (D.tail j)) * z j := by
  have eq : ∑ k, f k * net D.tail D.head z k =
      ∑ j, (f (D.head j) - f (D.tail j)) * z j := by
    simp only [net,Finset.mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun j _ ↦ ?_
    simp [inc,FlowScalar.unit,sub_mul,mul_sub,ite_mul,mul_ite,sum_sub_distrib]
  rw [Fin.sum_univ_add] at eq
  simpa [hz.2,Gadget.key] using eq

variable {S : Finset (V n D)} {p : Setup A D} {i : Fin s}

def quiet (p : Setup A D) (u v : E D → ℤ) (S : Finset (V n D)) (i : Fin s) :=
  ∀ j, crosses S (Moves.orient p.graph u (addr D i j)) → part v i j = part u i j

theorem quiet.flip (z : quiet p u v S i) : quiet p u v Sᶜ i := by
  intro j hj
  exact z j (by simp only [crosses,mem_compl] at *; tauto)

omit [AddCommGroup G] in
theorem quiet.many (hu : Realizes D T u x) (hv : Realizes D T v y)
    (z : quiet p u v S i) (h : touches A T x y (project S) i) :
    2 ≤ (univ.filter fun k ↦ (place A D i k).1 ∈ S).card := by
  let f (k : Fin (3+(D i).n)) : ℤ := if (slot A D i k).1 ∈ S then 1 else 0
  have eq : ∑ j, (f ((D i).head j) - f ((D i).tail j)) * part v i j =
      ∑ j, (f ((D i).head j) - f ((D i).tail j)) * part u i j := by
    refine sum_congr rfl fun j _ ↦ ?_
    by_cases b : (slot A D i ((D i).head j)).1 ∈ S ↔ (slot A D i ((D i).tail j)).1 ∈ S
    · simp [f,b]
    have cross : crosses S (Moves.orient p.graph u (addr D i j)) := by
      by_cases e : u (addr D i j) = 0 <;>
        simp [crosses,Moves.orient,e,Setup.localArc,Moves.reverse,b]
      exact fun e ↦ b e.symm
    rw [z j cross]
  rw [← test_net _ _ _ (hv i).1,← test_net _ _ _ (hu i).1,(hv i).2,(hu i).2] at eq
  simp only [f,first,ite_mul,one_mul,zero_mul,← sum_filter] at eq
  obtain ⟨k,w,a,e,m,b⟩ := h
  let J := univ.filter fun j ↦ (place A D i j).1 ∈ S
  have mem : k ∈ J := mem_filter.mpr ⟨mem_univ _,by simpa [place,e] using mem_project.mp m⟩
  by_contra! small
  have one : J = {k} := eq_singleton_iff_unique_mem.mpr
    ⟨mem,fun _ hi ↦ card_le_one.mp (show J.card ≤ 1 from Nat.le_of_lt_succ small) _ hi _ mem⟩
  dsimp [J] at one
  rw [one,sum_singleton,sum_singleton] at eq
  omega

omit [AddCommGroup G] in
theorem quiet.unsplit (hu : Realizes D T u x) (hv : Realizes D T v y)
    (z : quiet p u v S i) : i ∉ splitTables A T x y (project S) := by
  intro bad
  obtain ⟨l,r⟩ := (mem_filter.mp bad).2
  rw [← project_compl] at r
  have left := z.many hu hv l
  have right := z.flip.many hu hv r
  simp only [mem_compl] at right
  have eq := card_filter_add_card_filter_not (s := univ) (fun k ↦ (place A D i k).1 ∈ S)
  simp only [card_univ,Fintype.card_fin] at eq
  omega

omit [AddCommGroup G] in
theorem split_bound (p : Setup A D) (hu : Realizes D T u x) (hv : Realizes D T v y)
    (S : Finset (V n D)) :
    ((splitTables A T x y (project S)).card : ℤ) ≤
      load (Moves.orient p.graph u) (Moves.toggle u v) S := by
  let F := splitTables A T x y (project S)
  let c (e) := if crosses S (Moves.orient p.graph u e) then Moves.toggle u v e else 0
  have ge (e) : 0 ≤ c e := by
    have := Moves.toggle_bits u v hv.binary e
    unfold c
    split <;> omega
  rw [load,edges D]
  have value : (F.card:ℤ) = ∑ i, if i ∈ F then (1:ℤ) else 0 := by simp
  rw [value]
  refine sum_le_sum fun i _ ↦ ?_
  split
  · rename_i hi
    have ne : ¬ quiet p u v S i := fun z ↦ z.unsplit hu hv hi
    unfold quiet at ne
    push Not at ne
    obtain ⟨j,b,neq⟩ := ne
    have one : 1 ≤ c (addr D i j) := by
      unfold part at neq
      have := hu.binary (addr D i j)
      have := hv.binary (addr D i j)
      unfold c
      rw [ite_eq_left b]
      unfold Moves.toggle
      split <;> omega
    exact one.trans (single_le_sum (f := fun j ↦ c (addr D i j)) (fun _ _ ↦ ge _) (mem_univ j))
  exact sum_nonneg fun j _ ↦ ge _

end GroupOptimization.DeltaModularIP.Shared.Flow.Tables.Glue

end

/-! # Grouping edge losses by table and projecting the dual price -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Tables.Glue

open Finset Matrix GroupSFM GroupSFM.Machine FlowPrivate Terminals ResiduePatterns
open FlowScalar Cone Terrain.Sorted.Farm
open scoped Classical

variable {n s : ℕ} {G : Type} [AddCommGroup G]
    {A : Fin s → Path n} {T : Fin s → Menu G} {D : Fin s → Gadget}
variable {r : ℕ} {x y : Pick T} {u v : E D → ℤ} {d : Fin n → ℤ}

abbrev Cert (n : ℕ) (D : Fin s → Gadget) := Report (V n D) (E D)

def quote (t : Cert n D) : Quote n s where
  scale := t.scale
  price v := t.price (pub D v)
  R := ∑ i, ∑ j, t.loss (addr D i j)
  loss i := ∑ j, t.loss (addr D i j)
  count := (blocks (widths D)).n * (full n (sizes D)).n
  active l := t.active (finProdFinEquiv.symm l).1 (finProdFinEquiv.symm l).2
  shore l := project (t.shore (finProdFinEquiv.symm l).1 (finProdFinEquiv.symm l).2)

theorem price_extend (t : Cert n D) (d : Fin n → ℤ) :
    t.price ⬝ᵥ extend D d = (quote t).price ⬝ᵥ d := by
  rw [dotProduct,← (full n (sizes D)).e.symm.sum_comp (fun v ↦ t.price v * extend D d v),
    Fintype.sum_sum_type]
  simp [dotProduct,extend,quote,pub]

variable {p : Setup A D} {t : Cert n D}

theorem edge_bound (p : Setup A D)
    (h : t.Valid (Moves.orient p.graph u) (Moves.price (weights D) u))
    (hu : bits u) (hv : bits v) (e : E D) :
    t.price ⬝ᵥ (v e • Values p.graph e) - t.price ⬝ᵥ (u e • Values p.graph e) ≤
      t.scale * (weights D e * v e - weights D e * u e) + t.loss e := by
  have he := h.bound e
  have pos := h.nonneg e
  have change : Values (Moves.orient p.graph u) e =
      if u e = 0 then Values p.graph e else -Values p.graph e := by
    ext j
    rw [Moves.change]
    split <;> rfl
  rw [change] at he
  rcases hu e with a|a <;> rcases hv e with b|b <;> simp [a,b,Moves.price] at he ⊢ <;> linarith

theorem bound (h : t.Valid (Moves.orient p.graph u) (Moves.price (weights D) u))
    (ok : Valid A T r) (base : Base D T u x) (other : Realizes D T v y)
    (i : Fin s) (cheap : (D i).price (part v i) ≤ (T i).c (y i)) :
    -(quote t).loss i ≤ (quote t).scale * ((T i).c (y i) - (T i).c (x i)) -
      (quote t).price ⬝ᵥ emit (A i) ((T i).q (y i) - (T i).q (x i)) := by
  have diff := sum_le_sum (s := univ) fun j ↦ fun _ ↦
    edge_bound p h base.valid.binary other.binary (addr D i j)
  have he (j) : weights D (addr D i j) = (D i).cost j :=
    congrFun (part_pack (fun i ↦ (D i).cost) i) j
  simp only [sum_sub_distrib,sum_add_distrib,← Finset.mul_sum,← dotProduct_sum,he] at diff
  rw [← price_extend,← piece_change base.valid other ok,piece_eq p,piece_eq p,dotProduct_sub]
  have le := mul_le_mul_of_nonneg_left (sub_le_sub cheap (base.cheap i)) h.pos.le
  unfold Gadget.price at le
  simp only [quote,part] at le ⊢
  linarith

end GroupOptimization.DeltaModularIP.Shared.Flow.Tables.Glue

end

/-! # Soundness of the projected prices and two-table cuts -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Tables.Glue

open Finset Matrix GroupSFM GroupSFM.Machine FlowPrivate Terminals ResiduePatterns
open FlowScalar Cone Terrain.Sorted.Farm
open scoped Classical

variable {n s : ℕ} {G : Type} [AddCommGroup G]
    {A : Fin s → Path n} {T : Fin s → Menu G} {D : Fin s → Gadget}
variable {r : ℕ} {x y : Pick T} {u v : E D → ℤ} {d : Fin n → ℤ}

variable {p : Setup A D} {t : Cert n D} {yes : Prop}

theorem local_opt (opt : Optimal p.graph (target A D d) (weights D) u yes) (hy : yes)
    (z : E D → ℤ) (hz : bits z) (h : flux (Moves.orient p.graph u) z = 0) :
    0 ≤ Moves.price (weights D) u ⬝ᵥ z := by
  obtain ⟨b,e⟩ := opt.1 hy
  have le := (opt.2 _ (Moves.toggle_bits u z hz) (by
    rw [Moves.flux_add _ _ _ b,e,h,add_zero])).2
  rw [Moves.cost_add _ _ _ b] at le
  omega

theorem flip_flux (hu : bits u) (he : flux p.graph u = flux p.graph v) :
    flux (Moves.orient p.graph u) (Moves.toggle u v) = 0 := by
  have eq := Moves.flux_add p.graph u (Moves.toggle u v) hu
  rw [Moves.toggle_twice,he] at eq
  exact (add_left_cancel (eq.symm.trans (add_zero _).symm))

theorem flip_cost (hu : bits u) :
    Moves.price (weights D) u ⬝ᵥ Moves.toggle u v = weights D ⬝ᵥ v - weights D ⬝ᵥ u := by
  have eq := Moves.cost_add (weights D) u (Moves.toggle u v) hu
  rw [Moves.toggle_twice] at eq
  omega

theorem cover (ok : Valid A T r) (good : ∀ i, (D i).Valid (T i))
    (h : t.Valid (Moves.orient p.graph u) (Moves.price (weights D) u))
    (base : Base D T u x) (feas : total A T x = d)
    (y : Pick T) (hy : total A T y = d)
    (small : (quote t).scale * (cost T y - cost T x) < 2 * (quote t).R) :
    ∃ j, (quote t).active j ∧ (splitTables A T x y ((quote t).shore j)).card ≤ 2 := by
  obtain ⟨v,hv,le⟩ := route good y
  have eq := ((base.valid.equations p ok).mpr feas).trans ((hv.equations p ok).mpr hy).symm
  have hu := base.valid.binary
  rcases h.cover _ (Moves.toggle_bits u _ hv.binary) (flip_flux hu eq) with large|⟨i,j,b,bound⟩
  · rw [flip_cost hu,edges D] at large
    exact (small.not_ge (large.trans (mul_le_mul_of_nonneg_left (base.compare le) h.pos.le))).elim
  have few : (splitTables A T x y (project (t.shore i j))).card ≤ 2 := by
    exact_mod_cast (split_bound p base.valid hv _).trans bound
  refine ⟨finProdFinEquiv (i,j),?_⟩
  simpa [quote] using And.intro b few

theorem success (ok : Valid A T r) (good : ∀ i, (D i).Valid (T i))
    (opt : Optimal p.graph (target A D d) (weights D) u yes) (hy : yes)
    (h : t.Valid (Moves.orient p.graph u) (Moves.price (weights D) u))
    (base : Base D T u x) : Quoted A T d x (quote t) := by
  have feas := (base.valid.equations p ok).mp (opt.1 hy).2
  refine ⟨feas,?_,h.pos,fun i ↦ sum_nonneg (s := univ) fun j _ ↦ h.nonneg (addr D i j),rfl,?_,?_,
    cover ok good h base feas⟩
  · intro y ey
    obtain ⟨v,hv,le⟩ := route good y
    have b := (opt.2 v hv.binary ((hv.equations p ok).mpr ey)).2
    have c := base.compare le
    omega
  · intro i j
    let y : Pick T := Function.update x i j
    obtain ⟨v,hv,le⟩ := route good y
    have e : y i = j := Function.update_self ..
    simpa only [e] using bound h ok base hv i (le i)
  intro j a
  obtain ⟨left,right⟩ := h.hard _ _ a
  exact ⟨fun c ↦ left (project_balanced _ _ c),fun c ↦ right
    (project_balanced _ _ (by rwa [project_compl]))⟩

end GroupOptimization.DeltaModularIP.Shared.Flow.Tables.Glue

end

/-! # Running the scalar network construction on all menu entries -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Tables.Glue

open Finset Matrix GroupSFM GroupSFM.Machine FlowPrivate Terminals ResiduePatterns
open FlowScalar Cone Terrain.Sorted.Farm
open scoped Classical
open GroupConstrainedIP Certificates TrimodularIP.Margin
open private addressCode locate from GroupOptimization.DeltaModularIP.Shared.Terrain.FarmRound

variable {Ω : Type} {src : Ω → Value} {F : Env Ω} {n s p : Ω → ℕ}
    {D : ∀ i, Fin (s i) → Gadget} {A : ∀ i, Fin (s i) → Path (n i)}
    {L : ∀ i, Labelling.{0} (p i)} {T : ∀ i, Fin (s i) → Menu (L i).G}
    {j : ∀ i, Fin (s i)} {d : ∀ i, Fin (n i) → ℤ}

def data {s : ℕ} (D : Fin s → Gadget) : Value := .vec s fun i ↦ (D i).input

theorem batch {r : ℕ}
    (seed : Binary src (fun _ ↦ Seed.seed true))
    (m : Binary src (fun i ↦ menus (T i) (L i).e))
    (ok : ∀ i, Valid (A i) (T i) r) :
    ∃ D : ∀ i, Fin (s i) → Gadget, Binary src (fun i ↦ data (D i)) ∧
      ∀ i j, (D i j).Valid (T i j) := by
  let key := Binary.arg (fun i : Steps s ↦ src i.1) (fun i ↦ .idx i.2.val)
  have unit := key.fst.seq (seed.pull Sigma.fst)
  have all := key.fst.seq (m.pull Sigma.fst)
  have menu := Binary.map unit (all.pair key.snd) fun _ h ↦
    h.fst.get (i := fun i ↦ i.2) h.snd
  obtain ⟨U,enc,good⟩ := scalarPricing (e := fun i : Steps s ↦ (L i.1).e)
    (T := fun i ↦ T i.1 i.2) unit.finish menu.finish
    (fun i ↦ (ok i.1).nonempty i.2) (fun i ↦ (ok i.1).exchange i.2)
  have count := Binary.map seed m fun _ h ↦ h.len
  exact ⟨fun i j ↦ U ⟨i,j⟩,Binary.tab count (bitData_iff.mp enc),fun i j ↦ good ⟨i,j⟩⟩

theorem sizesCode (h : SP F (fun i ↦ data (D i))) :
    SP F (fun i ↦ Pricing.widths (sizes (D i))) :=
  h.len.vec fun K l j ↦ (Run.const K 3).add ((h.pull l).get (i := fun i ↦ i.2) j).fst

theorem widthsCode (h : SP F (fun i ↦ data (D i))) :
    SP F (fun i ↦ Pricing.widths (widths (D i))) :=
  h.len.vec fun _ l j ↦ ((h.pull l).get (i := fun i ↦ i.2) j).snd.fst.len

theorem lenCode (num : SP F (fun i ↦ .idx (n i)))
    (h : SP F (fun i ↦ data (D i))) :
    SP F (fun i ↦ .idx (full (n i) (sizes (D i))).n) :=
  num.add (totalCode (sizesCode h))

theorem edgeCode (f : ∀ i, E (D i) → Value) (h : SP F (fun i ↦ data (D i)))
    (grid : SP F (fun i ↦ .vec (s i) fun j ↦ .vec (D i j).m fun k ↦ f i (addr (D i) j k))) :
    SP F (fun i ↦ .vec (blocks (widths (D i))).n (f i)) := by
  have sizes := widthsCode h
  refine (totalCode sizes).vec fun _ l k ↦ ?_
  obtain ⟨hj,hk⟩ := locate (t := fun i ↦ i.2) (sizes.pull l) k
  refine (((grid.pull l).get hj).get hk).congr fun i ↦ ?_
  unfold addr
  rw [Sigma.eta,Equiv.symm_apply_apply]

theorem unpackCode {u : ∀ i, E (D i) → ℤ}
    (h : SP F (fun i ↦ data (D i))) (word : SP F (fun i ↦ .integerVector (u i)))
    (hj : SP F (fun i ↦ .idx (j i).val)) :
    SP F (fun i ↦ .integerVector (part (u i) (j i))) := by
  have m := widthsCode h
  refine (m.get hj).vector fun _ l k ↦ ?_
  exact (word.pull l).entry (j := fun i : Steps (fun i ↦ widths (D i) (j i)) ↦ addr (D i.1) (j i.1) i.2)
    (addressCode (m.pull l) (hj.pull l) k)

theorem weightsCode (h : SP F (fun i ↦ data (D i))) :
    SP F (fun i ↦ .integerVector (weights (D i))) := by
  refine edgeCode _ h (h.len.vec fun _ l j ↦ ?_)
  have cost := ((h.pull l).get (i := fun i ↦ i.2) j).snd.snd.snd.fst
  refine cost.congr fun i ↦ congrArg (Value.vec _) (funext fun k ↦ ?_)
  have he : weights (D i.1) (addr (D i.1) i.2 k) = (D i.1 i.2).cost k :=
    congrFun (part_pack (fun j ↦ (D i.1 j).cost) i.2) k
  simp [he]

end GroupOptimization.DeltaModularIP.Shared.Flow.Tables.Glue

end

/-! # Computing the signed unit vectors of the numbered slots -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Tables.Glue

open Finset Matrix GroupSFM GroupSFM.Machine FlowPrivate Terminals ResiduePatterns
open FlowScalar Cone Terrain.Sorted.Farm
open scoped Classical
open GroupConstrainedIP Certificates TrimodularIP.Margin
open private addressCode locate from GroupOptimization.DeltaModularIP.Shared.Terrain.FarmRound

variable {Ω : Type} {src : Ω → Value} {F : Env Ω} {n s p : Ω → ℕ}
    {D : ∀ i, Fin (s i) → Gadget} {A : ∀ i, Fin (s i) → Path (n i)}
    {L : ∀ i, Labelling.{0} (p i)} {T : ∀ i, Fin (s i) → Menu (L i).G}
    {j : ∀ i, Fin (s i)} {d : ∀ i, Fin (n i) → ℤ}

theorem extendCode (h : SP F (fun i ↦ data (D i)))
    (hd : SP F (fun i ↦ .integerVector (d i))) :
    SP F (fun i ↦ .integerVector (extend (D i) (d i))) := by
  refine fullCode (n := n) (fun i u ↦ .rat ((Sum.elim (d i) (fun _ ↦ (0:ℤ)) u : ℤ) : ℚ))
    (sizesCode h) hd (h.len.vec fun _ l j ↦ ?_)
  refine ((sizesCode h).pull l |>.get (i := fun i ↦ i.2) j).vec fun K _ _ ↦ ?_
  exact (Run.zeroQ K).congr fun _ ↦ by simp

theorem privateCode {k : ∀ i, Fin (sizes (D i) (j i))}
    (num : SP F (fun i ↦ .idx (n i))) (h : SP F (fun i ↦ data (D i)))
    (hj : SP F (fun i ↦ .idx (j i).val)) (hk : SP F (fun i ↦ .idx (k i).val)) :
    SP F (fun i ↦ .integerVector (atom (priv (n i) (D i) (j i) (k i),true))) := by
  have key : SP F (fun i ↦ .idx (priv (n i) (D i) (j i) (k i)).val) :=
    num.add (addressCode (sizesCode h) hj hk)
  refine (lenCode num h).vector fun K l v ↦ ?_
  refine ((v.eqFin (key.pull l)).ite (Run.oneQ K) (Run.zeroQ K)).congr fun i ↦ ?_
  simp [atom,sgn,apply_ite Value.rat]

theorem noneCode {a : ∀ i, Option (Stable.Clause.Literal (Fin (n i)))}
    (h : SP F (fun i ↦ .integerVector (pin (a i)))) :
    SP F (fun i ↦ .bit (decide (a i = none))) := by
  refine (h.len.all (R := fun i v ↦ pin (a i) v = 0) ?_).iff fun i ↦ ?_
  · intro K l v
    exact (((h.pull l).entry v).eqQ (Run.zeroQ K)).iff fun _ ↦ by simp
  cases a i with
  | none => simp [Terminals.pin]
  | some a =>
    rcases a with ⟨v,b⟩
    have ne : pin (some (v,b)) v ≠ 0 := by cases b <;> simp [Terminals.pin,Gain.Reading.unit,Stable.Box.act]
    simp only [Option.some_ne_none,iff_false]
    exact fun e ↦ ne (e v)

theorem public_eq {n s : ℕ} (D : Fin s → Gadget) (v : Fin n) (b : Bool) :
    extend D (pin (some (v,b))) = atom (pub D v,b) := by
  funext w
  obtain ⟨u,rfl⟩ := (full n (sizes D)).e.symm.surjective w
  cases u <;> simp [extend,atom,sgn,pub,Terminals.pin,Gain.Reading.unit,Stable.Box.act]

theorem placeCode {k : Ω → Fin 3}
    (num : SP F (fun i ↦ .idx (n i))) (h : SP F (fun i ↦ data (D i)))
    (ha : SP F (fun i ↦ paths (A i))) (hj : SP F (fun i ↦ .idx (j i).val))
    (hk : SP F (fun i ↦ .idx (k i).val)) :
    SP F (fun i ↦ .integerVector (atom (place (A i) (D i) (j i) (k i)))) := by
  have row : SP F (fun i ↦ .integerVector (pin (A i (j i) (k i)))) :=
    (ha.get hj).line hk
  have alt := privateCode (k := fun i ↦ (k i).castAdd (D i (j i)).n) num h hj hk
  refine ((noneCode row).ite alt (extendCode h row)).congr fun i ↦ ?_
  cases he : A i (j i) (k i) with
  | none => simp [place,he]
  | some a => rcases a with ⟨v,b⟩; simp [place,he,public_eq]

theorem slotCode (num : SP F (fun i ↦ .idx (n i))) (h : SP F (fun i ↦ data (D i)))
    (ha : SP F (fun i ↦ paths (A i))) (hj : SP F (fun i ↦ .idx (j i).val)) :
    SP F (fun i ↦ .vec (3+(D i (j i)).n) fun k ↦
      .integerVector (atom (slot (A i) (D i) (j i) k))) := by
  have left : SP F (fun i ↦ .vec 3 fun k ↦
      .integerVector (atom (place (A i) (D i) (j i) k))) :=
    (Run.const F 3).vec fun _ l k ↦ placeCode (num.pull l) (h.pull l) (ha.pull l) (hj.pull l) k
  have right : SP F (fun i ↦ .vec (D i (j i)).n fun k ↦
      .integerVector (atom (priv (n i) (D i) (j i) (k.natAdd 3),true))) :=
    (h.get hj).fst.vec fun K l k ↦ privateCode (k := fun i ↦ i.2.natAdd 3)
      (num.pull l) (h.pull l) (hj.pull l) ((Run.const K 3).add k)
  refine (left.appendArray right).congr fun i ↦ congrArg (Value.vec _) ?_
  funext k
  induction k using Fin.addCases <;> simp

end GroupOptimization.DeltaModularIP.Shared.Flow.Tables.Glue

end

/-! # Building the incidence matrix and right hand side -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Tables.Glue

open Finset Matrix GroupSFM GroupSFM.Machine FlowPrivate Terminals ResiduePatterns
open FlowScalar Cone Terrain.Sorted.Farm
open scoped Classical
open GroupConstrainedIP Certificates TrimodularIP.Margin
open private addressCode locate from GroupOptimization.DeltaModularIP.Shared.Terrain.FarmRound

variable {Ω : Type} {src : Ω → Value} {F : Env Ω} {n s p : Ω → ℕ}
    {D : ∀ i, Fin (s i) → Gadget} {A : ∀ i, Fin (s i) → Path (n i)}
    {L : ∀ i, Labelling.{0} (p i)} {T : ∀ i, Fin (s i) → Menu (L i).G}
    {j : ∀ i, Fin (s i)} {d : ∀ i, Fin (n i) → ℤ}

theorem graphProgram (P : ∀ i, Setup (A i) (D i))
    (num : SP F (fun i ↦ .idx (n i))) (h : SP F (fun i ↦ data (D i)))
    (ha : SP F (fun i ↦ paths (A i))) :
    SP F (fun i ↦ graphCode (P i).graph) := by
  have len := lenCode num h
  refine len.both (edgeCode (fun i e ↦ .integerVector (Values (P i).graph e)) h ?_)
  refine h.len.vec fun _ l j ↦ ?_
  have item := (h.pull l).get (i := fun i ↦ i.2) j
  have all := slotCode (num.pull l) (h.pull l) (ha.pull l) j
  refine item.snd.fst.len.vec fun _ r k ↦ ?_
  have a := (all.pull r).get (i := fun i ↦ (D i.1.1 i.1.2).head i.2)
    ((item.snd.snd.fst.pull r).get (i := fun i ↦ i.2) k)
  have b := (all.pull r).get (i := fun i ↦ (D i.1.1 i.1.2).tail i.2)
    ((item.snd.fst.pull r).get (i := fun i ↦ i.2) k)
  refine (len.pull (r.trans l)).vector fun _ t v ↦ ?_
  exact (((a.pull t).entry v).subQ ((b.pull t).entry v)).congr fun _ ↦
    by simp [Values,Dart.val,Setup.localArc]

theorem boundaryProgram {v : ∀ i, V (n i) (D i)}
    (num : SP F (fun i ↦ .idx (n i))) (h : SP F (fun i ↦ data (D i)))
    (ha : SP F (fun i ↦ paths (A i))) (hj : SP F (fun i ↦ .idx (j i).val))
    (hv : SP F (fun i ↦ .idx (v i).val)) :
    SP F (fun i ↦ .rat (boundary (A i) (D i) (j i) (D i (j i)).base (v i))) := by
  have base := (h.get hj).snd.snd.snd.snd.fst
  have terms : SP F (fun i ↦ .rats fun k ↦ ((D i (j i)).base k : ℚ) *
      (atom (place (A i) (D i) (j i) k) (v i) : ℚ)) := by
    refine base.len.vector fun _ l k ↦ ?_
    have col := placeCode (num.pull l) (h.pull l) (ha.pull l) (hj.pull l) k
    exact ((base.pull l).entry k).mulQ (col.entry (hv.pull l))
  exact terms.sumQArray.congr fun _ ↦ by simp [boundary,Finset.sum_apply]

theorem targetCode (hd : SP F (fun i ↦ .integerVector (d i)))
    (h : SP F (fun i ↦ data (D i))) (ha : SP F (fun i ↦ paths (A i))) :
    SP F (fun i ↦ .integerVector (target (A i) (D i) (d i))) := by
  have all := extendCode h hd
  refine all.len.vector fun K l v ↦ ?_
  have terms : SP K (fun i ↦ .rats fun j ↦
      (boundary (A i.1) (D i.1) j (D i.1 j).base i.2 : ℚ)) := by
    refine (h.len.pull l).vector fun _ r j ↦ ?_
    exact boundaryProgram (hd.len.pull (r.trans l)) (h.pull (r.trans l))
      (ha.pull (r.trans l)) j (v.pull r)
  exact (((all.pull l).entry v).subQ terms.sumQArray).congr fun _ ↦
    by simp [target,Finset.sum_apply]

end GroupOptimization.DeltaModularIP.Shared.Flow.Tables.Glue

end

/-! # Grouping edge losses and projecting every certificate shore -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Tables.Glue

open Finset Matrix GroupSFM GroupSFM.Machine FlowPrivate Terminals ResiduePatterns
open FlowScalar Cone Terrain.Sorted.Farm
open scoped Classical
open GroupConstrainedIP Certificates TrimodularIP.Margin
open private addressCode locate from GroupOptimization.DeltaModularIP.Shared.Terrain.FarmRound

variable {Ω : Type} {src : Ω → Value} {F : Env Ω} {n s p : Ω → ℕ}
    {D : ∀ i, Fin (s i) → Gadget} {A : ∀ i, Fin (s i) → Path (n i)}
    {L : ∀ i, Labelling.{0} (p i)} {T : ∀ i, Fin (s i) → Menu (L i).G}
    {j : ∀ i, Fin (s i)} {d : ∀ i, Fin (n i) → ℤ}

open Graphic.Grid

theorem projectCode {S : ∀ i, Finset (V (n i) (D i))}
    (num : SP F (fun i ↦ .idx (n i))) (mask : SP F (fun i ↦ .mask (S i))) :
    SP F (fun i ↦ .mask (project (S i))) := by
  refine num.mask fun _ l v ↦ ?_
  exact ((mask.pull l).mem (i := fun i : Steps n ↦ pub (D i.1) i.2) v).iff fun _ ↦ mem_project.symm

theorem quoteCode {t : ∀ i, Cert (n i) (D i)}
    (num : SP F (fun i ↦ .idx (n i))) (h : SP F (fun i ↦ data (D i)))
    (z : SP F (fun i ↦ (t i).encode)) :
    SP F (fun i ↦ (quote (t i)).encode) := by
  have price : SP F (fun i ↦ .integerVector (quote (t i)).price) := by
    refine num.vector fun _ l v ↦ ?_
    exact (z.fst.snd.pull l).entry (j := fun i : Steps n ↦ pub (D i.1) i.2) v
  have loss : SP F (fun i ↦ .integerVector (quote (t i)).loss) := by
    refine h.len.vector fun _ l j ↦ ?_
    have row := unpackCode (h.pull l) (z.snd.fst.pull l) j
    unfold Value.integerVector Value.rats at row
    exact row.sumQArray.congr fun _ ↦ by simp [quote,part]
  have R : SP F (fun i ↦ .rat (quote (t i)).R) := by
    unfold Value.integerVector Value.rats at loss
    exact loss.sumQArray.congr fun _ ↦ by simp [quote]
  have len := lenCode num h
  have flags : SP F (fun i ↦ .vec (blocks (widths (D i))).n fun j ↦
      .vec (full (n i) (sizes (D i))).n fun v ↦
      .pair (.bit (decide ((t i).active j v))) (.mask (project ((t i).shore j v)))) := by
    refine z.snd.snd.len.vec fun _ l j ↦ ?_
    have row := (z.snd.snd.pull l).get (i := fun i ↦ i.2) j
    refine row.len.vec fun _ r v ↦ ?_
    have cell := (row.pull r).get (i := fun i ↦ i.2) v
    exact cell.fst.both (projectCode (num.pull (r.trans l)) cell.snd)
  exact (z.fst.fst.both price).both ((R.both loss).both (flags.gridBlock len))

end GroupOptimization.DeltaModularIP.Shared.Flow.Tables.Glue

end

/-! # Decoding each binary route to a menu choice -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Tables.Glue

open Finset Matrix GroupSFM GroupSFM.Machine FlowPrivate Terminals ResiduePatterns
open FlowScalar Cone Terrain.Sorted.Farm
open scoped Classical
open GroupConstrainedIP Certificates TrimodularIP.Margin
open private addressCode locate from GroupOptimization.DeltaModularIP.Shared.Terrain.FarmRound

variable {Ω : Type} {src : Ω → Value} {F : Env Ω} {n s p : Ω → ℕ}
    {D : ∀ i, Fin (s i) → Gadget} {A : ∀ i, Fin (s i) → Path (n i)}
    {L : ∀ i, Labelling.{0} (p i)} {T : ∀ i, Fin (s i) → Menu (L i).G}
    {j : ∀ i, Fin (s i)} {d : ∀ i, Fin (n i) → ℤ}

variable {U : Ω → Gadget} {x : ∀ i, Fin (U i).m → ℤ}

private theorem unitCode {u v : ∀ i, Fin (n i)}
    (hu : SP F (fun i ↦ .idx (u i).val)) (hv : SP F (fun i ↦ .idx (v i).val)) :
    SP F (fun i ↦ .rat (FlowScalar.unit (u i) (v i))) := by
  refine ((hu.eqFin hv).ite (Run.oneQ F) (Run.zeroQ F)).congr fun i ↦ ?_
  by_cases e : u i = v i <;> simp [FlowScalar.unit,e]

private theorem keyCode (h : SP F (fun i ↦ (U i).input))
    (hx : SP F (fun i ↦ .integerVector (x i))) :
    SP F (fun i ↦ .integerVector ((U i).key (x i))) := by
  have base := h.snd.snd.snd.snd.fst
  refine base.len.vector fun K l k ↦ ?_
  have a : SP K (fun i ↦ .rats fun j ↦
      (inc (U i.1).tail (U i.1).head j (i.2.castAdd (U i.1).n) : ℚ) * (x i.1 j : ℚ)) := by
    refine (hx.len.pull l).vector fun _ r j ↦ ?_
    have u := (h.pull (r.trans l)).snd
    have left := (u.snd.fst.get (i := fun i ↦ i.2) j)
    have right := (u.fst.get (i := fun i ↦ i.2) j)
    have a := unitCode (v := fun i ↦ i.1.2.castAdd (U i.1.1).n) left (k.pull r)
    have b := unitCode (v := fun i ↦ i.1.2.castAdd (U i.1.1).n) right (k.pull r)
    exact ((a.subQ b).mulQ ((hx.pull (r.trans l)).entry j)).congr fun _ ↦ by simp [inc]
  exact (((base.pull l).entry k).addQ a.sumQArray).congr fun _ ↦ by simp [Gadget.key,net]

private theorem priceCode (h : SP F (fun i ↦ (U i).input))
    (hx : SP F (fun i ↦ .integerVector (x i))) :
    SP F (fun i ↦ .rat ((U i).price (x i))) := by
  have cost := h.snd.snd.snd
  exact (cost.snd.snd.addQ (cost.fst.dot hx)).congr fun _ ↦ by simp [Gadget.price,dotProduct]

variable {yes : Ω → Prop} {u : ∀ i, E (D i) → ℤ} {P : ∀ i, Setup (A i) (D i)}

private theorem selectCode {G : Ω → Type} {g : Ω → ℕ} {e : ∀ i, Fin (g i) ≃ G i}
    {M : ∀ i, Menu (G i)}
    (ex : ∀ i, ∃ k, yes i → Read (U i) (M i) (x i) k)
    (h : SP F (fun i ↦ (U i).input)) (hx : SP F (fun i ↦ .integerVector (x i)))
    (m : SP F (fun i ↦ (M i).input (e i))) (hy : SP F (fun i ↦ .bit (decide (yes i)))) :
    SP F (fun i ↦ .idx (Machine.pick (ex i)).val) := by
  have a := keyCode h hx
  have b := priceCode h hx
  refine m.len.selectIndex (R := fun i k ↦ yes i → Read (U i) (M i) (x i) k) ex fun _ l j ↦ ?_
  have item := (m.pull l).get (i := fun i ↦ i.2) j
  have matchKey := (a.len.pull l).all (R := fun i k ↦ (U i.1).key (x i.1) k = (M i.1).q i.2 k)
    fun _ r k ↦ ((((a.pull (r.trans l)).entry k).eqQ ((item.fst.pull r).entry k))).iff
      fun _ ↦ by simp
  exact ((hy.pull l).imp (matchKey.conj (item.snd.snd.leQ (b.pull l)))).iff
    fun _ ↦ by simp [Read,funext_iff]

theorem decode {r : ℕ} (seed : Binary src (fun _ ↦ Seed.seed true))
    (m : Binary src (fun i ↦ menus (T i) (L i).e))
    (h : Binary src (fun i ↦ data (D i)))
    (hu : Binary src (fun i ↦ .pair (.bit (decide (yes i))) (.integerVector (u i))))
    (ok : ∀ i, Valid (A i) (T i) r) (good : ∀ i j, (D i j).Valid (T i j))
    (opt : ∀ i, Optimal (P i).graph (target (A i) (D i) (d i)) (weights (D i)) (u i) (yes i)) :
    ∃ x : ∀ i, Pick (T i), Binary src (fun i ↦ output (T i) (yes i) (x i)) ∧
      ∀ i, yes i → Base (D i) (T i) (u i) (x i) := by
  have ex (i) (j : Fin (s i)) : ∃ k, yes i → Read (D i j) (T i j) (part (u i) j) k := by
    by_cases e : yes i
    · obtain ⟨bit,eq⟩ := (opt i).1 e
      obtain ⟨k,a,b⟩ := (good i j).read _ ((P i).allowed bit eq j)
      exact ⟨k,fun _ ↦ ⟨a.symm,b⟩⟩
    exact ⟨⟨0,(ok i).nonempty j⟩,fun c ↦ (e c).elim⟩
  refine ⟨fun i j ↦ Machine.pick (ex i j),hu.fst.pair ?_,?_⟩
  · refine Binary.map seed (m.pair (h.pair hu)) fun _ a ↦ a.fst.len.vec fun _ l j ↦ ?_
    have all := a.pull l
    exact selectCode (fun i ↦ ex i.1 i.2) (all.snd.fst.get j)
      (unpackCode all.snd.fst all.snd.snd.snd j) (all.fst.get j) all.snd.snd.fst
  intro i e
  obtain ⟨bit,eq⟩ := (opt i).1 e
  exact ⟨fun j ↦ ⟨(P i).allowed bit eq j,(pick_spec (ex i j) e).1⟩,
    fun j ↦ (pick_spec (ex i j) e).2⟩

end GroupOptimization.DeltaModularIP.Shared.Flow.Tables.Glue

end

/-! # Solving the glued transshipment and its residual pricing problem -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Tables.Glue

open Finset Matrix GroupSFM GroupSFM.Machine FlowPrivate Terminals ResiduePatterns
open FlowScalar Cone Terrain.Sorted.Farm
open scoped Classical
open GroupConstrainedIP Certificates TrimodularIP.Margin
open private addressCode locate from GroupOptimization.DeltaModularIP.Shared.Terrain.FarmRound

variable {Ω : Type} {src : Ω → Value} {F : Env Ω} {n s p : Ω → ℕ}
    {D : ∀ i, Fin (s i) → Gadget} {A : ∀ i, Fin (s i) → Path (n i)}
    {L : ∀ i, Labelling.{0} (p i)} {T : ∀ i, Fin (s i) → Menu (L i).G}
    {j : ∀ i, Fin (s i)} {d : ∀ i, Fin (n i) → ℤ}

open Moves
open private orientCode Moves.priceCode from GroupOptimization.DeltaModularIP.Shared.Flow.Tariff

variable {P : ∀ i, Setup (A i) (D i)} {yes : Ω → Prop} {u : ∀ i, E (D i) → ℤ}

theorem certificate (seed : Binary src (fun _ ↦ Seed.seed true))
    (num : Binary src (fun i ↦ .idx (n i))) (h : Binary src (fun i ↦ data (D i)))
    (graph : Binary src (fun i ↦ graphCode (P i).graph))
    (c : Binary src (fun i ↦ .integerVector (weights (D i))))
    (hu : Binary src (fun i ↦ .pair (.bit (decide (yes i))) (.integerVector (u i))))
    (opt : ∀ i, Optimal (P i).graph (target (A i) (D i) (d i)) (weights (D i)) (u i) (yes i)) :
    ∃ t : ∀ i, Cert (n i) (D i), Binary src (fun i ↦ (quote (t i)).encode) ∧
      ∀ i, yes i → (t i).Valid (orient (P i).graph (u i)) (Moves.price (weights (D i)) (u i)) := by
  let w := fun i ↦ if yes i then Moves.price (weights (D i)) (u i) else (0 : E (D i) → ℤ)
  have shifted := Binary.map seed (graph.pair hu.snd) fun _ z ↦ orientCode z.fst z.snd
  have cost : Binary src (fun i ↦ .integerVector (w i)) := by
    refine Binary.map seed (c.pair hu) fun K z ↦ ?_
    have empty : SP K (fun i ↦ .integerVector (0 : E (D i) → ℤ)) :=
      z.fst.len.vector fun H _ _ ↦ (Run.zeroQ H).congr fun _ ↦ by simp
    exact (z.snd.fst.ite (Moves.priceCode z.fst z.snd.snd) empty).congr fun i ↦
      by by_cases e : yes i <;> simp [w,e]
  have good (i z) (hz : bits z) (eq : flux (orient (P i).graph (u i)) z = 0) :
      0 ≤ w i ⬝ᵥ z := by
    by_cases e : yes i
    · simpa only [w,ite_eq_left e] using local_opt (opt i) e z hz eq
    simp [w,e]
  obtain ⟨t,z,a⟩ := Cone.certificates seed.finish shifted.finish cost.finish good
  refine ⟨t,?_,fun i e ↦ by simpa only [w,ite_eq_left e] using a i⟩
  exact Binary.map seed (num.pair (h.pair (bitData_iff.mp z))) fun _ x ↦
    quoteCode (t := t) x.fst x.snd.fst x.snd.snd

theorem solve (P : ∀ i, Setup (A i) (D i))
    (seed : Binary src (fun _ ↦ Seed.seed true))
    (b : Binary src (fun i ↦ .integerVector (d i)))
    (h : Binary src (fun i ↦ data (D i)))
    (a : Binary src (fun i ↦ paths (A i))) :
    ∃ (yes : Ω → Prop) (u : ∀ i, E (D i) → ℤ) (t : ∀ i, Cert (n i) (D i)),
      Binary src (fun i ↦ .pair (.bit (decide (yes i))) (.integerVector (u i))) ∧
      Binary src (fun i ↦ (quote (t i)).encode) ∧
      (∀ i, Optimal (P i).graph (target (A i) (D i) (d i)) (weights (D i)) (u i) (yes i)) ∧
      ∀ i, yes i → (t i).Valid (orient (P i).graph (u i)) (Moves.price (weights (D i)) (u i)) := by
  have num := Binary.map seed b fun _ x ↦ x.len
  have graph := Binary.map seed (num.pair (h.pair a)) fun _ x ↦
    graphProgram P x.fst x.snd.fst x.snd.snd
  have goal := Binary.map seed (b.pair (h.pair a)) fun _ x ↦ targetCode x.fst x.snd.fst x.snd.snd
  have c := Binary.map seed h fun _ x ↦ Glue.weightsCode x
  obtain ⟨yes,u,hu,opt⟩ := Cone.optimize seed.finish graph.finish goal.finish c.finish
  obtain ⟨t,ht,g⟩ := certificate seed num h graph c (bitData_iff.mp hu) opt
  exact ⟨yes,u,t,bitData_iff.mp hu,ht,opt,g⟩

end GroupOptimization.DeltaModularIP.Shared.Flow.Tables.Glue

end

/-! # Scalar optimization and cut certificates for signed tables -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Tables

open GroupSFM GroupSFM.Machine GroupConstrainedIP TrimodularIP.Margin
open Glue
open scoped Classical

theorem flowGlue : FlowGlue := by
  intro r g Ω src n s p L A T d hs _ ha hm hd _ ok
  have seed : Binary src (fun _ ↦ Seed.seed true) := bitData_iff.mp hs
  have menu := bitData_iff.mp hm
  obtain ⟨D,h,good⟩ := batch seed menu ok
  let P := fun i ↦ setup (ok i) (good i)
  obtain ⟨yes,u,t,hu,ht,opt,valid⟩ :=
    solve P seed (bitData_iff.mp hd) h (bitData_iff.mp ha)
  obtain ⟨x,hx,base⟩ := Glue.decode seed menu h hu ok good opt
  refine ⟨yes,x,fun i ↦ quote (t i),bitData_iff.mpr (hx.pair ht),fun i ↦ ⟨?_,?_⟩⟩
  · exact fun e ↦ success (ok i) (good i) (opt i) e (valid i e) (base i e)
  intro y hy
  obtain ⟨v,hv,_⟩ := route (good i) y
  exact ((opt i).2 v hv.binary ((hv.equations (P i) (ok i)).mpr hy)).1

end GroupOptimization.DeltaModularIP.Shared.Flow.Tables

end

/-! # Enumerating the menu entries that realize unit transfers -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Tables

open Finset GainGraphs GroupSFM GroupSFM.Machine
open scoped Classical

namespace Atlas

open GroupConstrainedIP FlowPrivate Terminals ResiduePatterns Stable
open Terrain.Sorted.Farm

variable {G : Type} [AddCommGroup G] {g r n m : ℕ} {J : Instance G}

def widths (J : Instance G) (j : Fin J.s) := (J.T j).size

def all (J : Instance G) :=
  (blocks (widths J)).prod ((Numbering.fin 3).prod (.fin 3))

def keep (J : Instance G) := univ.filter fun k : Fin (all J).n ↦
  let z := (all J).e k
  z.2.1 ≠ z.2.2 ∧ J.move z.1.1 z.1.2 = rootKey z.2.1 z.2.2

def row (J : Instance G) (k : Fin (keep J).card) :=
  (all J).e ((keep J).orderEmbOfFin rfl k)

omit [AddCommGroup G] in
theorem row_ok (J : Instance G) (k : Fin (keep J).card) :
    (row J k).2.1 ≠ (row J k).2.2 ∧
    J.move (row J k).1.1 (row J k).1.2 = rootKey (row J k).2.1 (row J k).2.2 :=
  (mem_filter.mp ((keep J).orderEmbOfFin_mem rfl k)).2

theorem realize (h : J.Ready r) (k : Fin (keep J).card) :
    ∃ d : Dart (Fin J.n), J.A (row J k).1.1 (row J k).2.1 = some d.tail ∧
      J.A (row J k).1.1 (row J k).2.2 = some d.head := by
  obtain ⟨ne,eq⟩ := row_ok J k
  have live (a) (ha : rootKey (row J k).2.1 (row J k).2.2 a ≠ 0) :
      ∃ v, J.A (row J k).1.1 a = some v := by
    cases e : J.A (row J k).1.1 a with
    | some v => exact ⟨_,rfl⟩
    | none =>
      rw [← eq] at ha
      exact (ha (sub_eq_zero.mpr ((h.valid.missing _ _ e _).trans
        (h.valid.missing _ _ e _).symm))).elim
  obtain ⟨v,hv⟩ := live (row J k).2.1 (by simp [rootKey,ne])
  obtain ⟨w,hw⟩ := live (row J k).2.2 (by simp [rootKey,ne.symm])
  have d : v.1 ≠ w.1 := by
    intro he
    exact ne (h.valid.separate _ _ _ _ v.2 w.2 hv (by rw [he]; exact hw))
  exact ⟨⟨v,w,d⟩,hv,hw⟩

def roots (h : J.Ready r) : J.Roots (Fin (keep J).card) where
  table k := (row J k).1.1
  item k := (row J k).1.2
  plus k := (row J k).2.1
  minus k := (row J k).2.2
  dart k := (realize h k).choose
  key k := (row_ok J k).2
  atPlus k := (realize h k).choose_spec.1
  atMinus k := (realize h k).choose_spec.2

theorem full (h : J.Ready r) : (roots h).Full := by
  intro i j a b ne eq
  let z := (all J).e.symm (⟨i,j⟩,a,b)
  have mem : z ∈ keep J := by
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    dsimp only [z]
    rw [Equiv.apply_symm_apply]
    exact ⟨ne,eq⟩
  obtain ⟨k,hk⟩ := ((keep J).range_orderEmbOfFin rfl).ge mem
  have read : row J k = (⟨i,j⟩,a,b) := by
    unfold row
    rw [hk]
    exact Equiv.apply_symm_apply ..
  refine ⟨k,?_⟩
  exact ⟨congrArg (fun y ↦ y.1.1) read,congrArg (fun y ↦ y.1.2.val) read,
    congrArg (fun y ↦ y.2.1) read,congrArg (fun y ↦ y.2.2) read⟩

end Atlas
end GroupOptimization.DeltaModularIP.Shared.Flow.Tables

end

/-! # Selecting all the unit transfers in the numbered list -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Tables

open Finset GainGraphs GroupSFM GroupSFM.Machine
open scoped Classical

namespace Atlas

open GroupConstrainedIP FlowPrivate Terminals ResiduePatterns Stable
open Terrain.Sorted.Farm

variable {G : Type} [AddCommGroup G] {g r n m : ℕ} {J : Instance G}

open TrimodularIP.Margin Certificates

variable {Ω : Type} {src : Ω → Value} {F : Env Ω}
  {e : Fin g ≃ G} {J : Ω → Instance G} {n m : Ω → ℕ}

open private locate from GroupOptimization.DeltaModularIP.Shared.Terrain.FarmRound

theorem pairParts {U V : Ω → Type} (L : ∀ i, Numbering (U i)) (R : ∀ i, Numbering (V i))
    (z : ∀ i, U i × V i) (a : SP F (fun i ↦ .idx (L i).n)) (b : SP F (fun i ↦ .idx (R i).n))
    (h : SP F (fun i ↦ ((L i).prod (R i)).key (z i))) :
    SP F (fun i ↦ (L i).key (z i).1) ∧ SP F (fun i ↦ (R i).key (z i).2) := by
  let x := fun i ↦ (L i).e.symm (z i).1
  let y := fun i ↦ (R i).e.symm (z i).2
  have k : SP F (fun i ↦ .idx (Graphic.Grid.pack (x i) (y i)).val) := h
  exact ⟨(a.gridRow b k).congr fun i ↦ congrArg (fun j ↦ Value.idx (j : Fin (L i).n).val)
      (Graphic.Grid.row_pack (x i) (y i)),
    (b.unpackVertex a k).congr fun i ↦ congrArg (fun j ↦ Value.idx (j : Fin (R i).n).val)
      (Graphic.Grid.col_pack (x i) (y i))⟩

omit [AddCommGroup G] in
theorem widthsCode (h : SP F (fun i ↦ (J i).input e)) :
    SP F (fun i ↦ Pricing.widths (widths (J i))) :=
  h.fst.snd.len.vec fun _ l j ↦ ((h.fst.snd.pull l).get (i := fun i ↦ i.2) j).len

omit [AddCommGroup G] in
theorem parts {u : ∀ i, Fin (all (J i)).n} (h : SP F (fun i ↦ (J i).input e))
    (k : SP F (fun i ↦ .idx (u i).val)) :
    let z := fun i ↦ (all (J i)).e (u i)
    SP F (fun i ↦ .idx (z i).1.1.val) ∧ SP F (fun i ↦ .idx (z i).1.2.val) ∧
    SP F (fun i ↦ .idx (z i).2.1.val) ∧ SP F (fun i ↦ .idx (z i).2.2.val) := by
  let z := fun i ↦ (all (J i)).e (u i)
  have a := widthsCode h
  obtain ⟨p,q⟩ := pairParts (fun i ↦ blocks (widths (J i)))
    (fun _ ↦ (Numbering.fin 3).prod (.fin 3)) z (totalCode a) (Run.const F 9)
    (WalkLP.atKey (fun i ↦ all (J i)) k)
  have b := locate (t := fun i ↦ (blocks (widths (J i))).e.symm (z i).1) a p
  simp only [Equiv.apply_symm_apply] at b
  exact ⟨b.1,b.2.congr (fun i ↦ congrArg (fun j : Index (widths (J i)) ↦ Value.idx j.2.val)
    (Equiv.apply_symm_apply _ _)),pairParts (fun _ ↦ .fin 3) (fun _ ↦ .fin 3) (fun i ↦ (z i).2)
    (Run.const F 3) (Run.const F 3) q⟩

private theorem checkRoot {x y : Ω → Triple} {a b : Ω → Fin 3}
    (u : SP F (fun i ↦ .integerVector (x i))) (v : SP F (fun i ↦ .integerVector (y i)))
    (p : SP F (fun i ↦ .idx (a i).val)) (q : SP F (fun i ↦ .idx (b i).val)) :
    SP F (fun i ↦ .bit (decide (a i ≠ b i ∧ x i - y i = rootKey (a i) (b i)))) := by
  refine (p.eqFin q).neg.conj (Q := fun _ _ ↦ True) ?_
  refine (u.len.all (R := fun i j ↦ x i j - y i j = rootKey (a i) (b i) j) ?_).iff
    fun _ ↦ funext_iff.symm
  intro K l j
  have c := (j.eqFin (p.pull l)).ite (Run.oneQ K) (Run.zeroQ K)
  have d := (j.eqFin (q.pull l)).ite (Run.oneQ K) (Run.zeroQ K)
  have f := Run.subQ ((u.pull l).entry j) ((v.pull l).entry j)
  have one : SP K (fun i ↦ .rat (if i.2 = a i.1 then 1 else 0)) :=
    c.congr fun _ ↦ by simp [apply_ite Value.rat]
  have two : SP K (fun i ↦ .rat (if i.2 = b i.1 then 1 else 0)) :=
    d.congr fun _ ↦ by simp [apply_ite Value.rat]
  exact (f.eqQ (one.subQ two)).iff fun i ↦ by
    by_cases h : i.2 = a i.1 <;> by_cases k : i.2 = b i.1 <;>
      simp [rootKey,h,k] <;> norm_cast

omit [AddCommGroup G] in
theorem maskCode (h : SP F (fun i ↦ (J i).input e)) :
    SP F (fun i ↦ .mask (keep (J i))) := by
  have total : SP F (fun i ↦ .idx (all (J i)).n) :=
    (totalCode (widthsCode h)).mul (Run.const F 9)
  refine total.mask fun _ l k ↦ ?_
  obtain ⟨j,u,p,q⟩ := parts (u := fun i ↦ i.2) (h.pull l) k
  have menu := (h.fst.snd.pull l).get j
  have x := (h.snd.fst.pull l).get j
  have m := menu.get (i := fun i ↦ (J i.1).x ((all (J i.1)).e i.2).1.1) x
  exact (checkRoot (menu.get u).fst m.fst p q).iff fun _ ↦ by rw [keep,mem_filter]; exact (and_iff_right (mem_univ _)).symm

end Atlas
end GroupOptimization.DeltaModularIP.Shared.Flow.Tables

end

/-! # Reading endpoints, marks and reduced costs from the selected rows -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Tables

open Finset GainGraphs GroupSFM GroupSFM.Machine
open scoped Classical

namespace Atlas

open GroupConstrainedIP FlowPrivate Terminals ResiduePatterns Stable
open Terrain.Sorted.Farm

variable {G : Type} [AddCommGroup G] {g r n m : ℕ} {J : Instance G}

open TrimodularIP.Margin Certificates

variable {Ω : Type} {src : Ω → Value} {F : Env Ω}
  {e : Fin g ≃ G} {J : Ω → Instance G} {n m : Ω → ℕ}

theorem atomCode {v : ∀ i, State (Fin (n i))}
    (h : SP F (fun i ↦ .integerVector (atom (v i)))) :
    SP F (fun i ↦ (number (n i)).key (v i)) := by
  have ex (i) : ∃ j, j = (v i).1 := ⟨_,rfl⟩
  have k := h.len.selectIndex (R := fun i j ↦ j = (v i).1) ex fun K l j ↦
    (((h.pull l).entry j).eqQ (Run.zeroQ K)).neg.iff fun i ↦ by
      by_cases eq : i.2 = (v i.1).1 <;> cases e : (v i.1).2 <;> simp [atom,sgn,eq,e]
  have a : SP F (fun i ↦ .idx (v i).1.val) := k.congr fun i ↦ by rw [pick_spec (ex i)]
  have pos := (h.entry a).eqQ (Run.oneQ F)
  refine (pos.ite (WalkLP.nodeKey a true) (WalkLP.nodeKey a false)).congr fun i ↦ ?_
  cases e : (v i).2 <;> norm_num [atom,sgn,e] <;> rw [← e] <;> rfl

def record {m : ℕ} {J : Instance G} (e : Fin g ≃ G) (R : J.Roots (Fin m)) (j : Fin m) : Value :=
  .pair (.pair ((number J.n).key (R.dart j).tail) ((number J.n).key (R.dart j).head))
    (.pair (.rat (R.w j)) (.groupIndex e (R.gain j)))

variable {R : ∀ i, (J i).Roots (Fin (m i))} {k : ∀ i, Fin (m i)}

theorem recordCode (h : SP F (fun i ↦ (J i).input e))
    (j : SP F (fun i ↦ .idx ((R i).table (k i)).val))
    (u : SP F (fun i ↦ .idx ((R i).item (k i)).val))
    (p : SP F (fun i ↦ .idx ((R i).plus (k i)).val))
    (q : SP F (fun i ↦ .idx ((R i).minus (k i)).val)) :
    SP F (fun i ↦ record e (R i) (k i)) := by
  have path := h.fst.fst.get j
  have a : SP F (fun i ↦ .integerVector (atom ((R i).dart (k i)).tail)) :=
    (path.line p).congr fun i ↦ by simp [pathMatrix,(R i).atPlus,Instance.pin_atom,Value.integerVector]
  have b : SP F (fun i ↦ .integerVector (atom ((R i).dart (k i)).head)) :=
    (path.line q).congr fun i ↦ by simp [pathMatrix,(R i).atMinus,Instance.pin_atom,Value.integerVector]
  have menu := h.fst.snd.get j
  have old := menu.get (i := fun i ↦ (J i).x ((R i).table (k i))) (h.snd.fst.get j)
  have new := menu.get u
  have quote := h.snd.snd.fst
  have diff := quote.fst.fst.mulQ (new.snd.snd.subQ old.snd.snd)
  have loss := quote.snd.fst.snd.entry j
  have price := (quote.fst.snd.dot a).subQ (quote.fst.snd.dot b)
  refine ((atomCode a).both (atomCode b)).both (Run.both (P := fun _ _ ↦ True) ?_
    (groupMap₂ e (· - ·) new.snd.fst old.snd.fst))
  refine ((diff.subQ price).addQ (loss.addQ loss)).congr fun i ↦ ?_
  simp [Instance.Roots.w,Instance.weight,(R i).contrib_eq,Values,Dart.val,
    dotProduct,Finset.sum_sub_distrib,mul_sub,two_mul]

theorem records (h : SP F (fun i ↦ (J i).input e)) (ok : ∀ i, (J i).Ready r) :
    SP F (fun i ↦ .vec (keep (J i)).card (record e (roots (ok i)))) := by
  have ix := (maskCode h).orderedIndices (r := fun i ↦ (keep (J i)).card) fun _ ↦ rfl
  refine ix.len.vec fun _ l k ↦ ?_
  have a := (ix.pull l).get (i := fun i ↦ i.2) k
  obtain ⟨j,u,p,q⟩ := parts (J := fun i : Steps (fun i ↦ (keep (J i)).card) ↦ J i.1)
    (u := fun i ↦ (keep (J i.1)).orderEmbOfFin rfl i.2) (h.pull l) a
  exact recordCode (J := fun i : Steps (fun i ↦ (keep (J i)).card) ↦ J i.1)
    (m := fun i ↦ (keep (J i.1)).card) (R := fun i ↦ roots (ok i.1)) (k := fun i ↦ i.2) (h.pull l) j u p q

end Atlas
end GroupOptimization.DeltaModularIP.Shared.Flow.Tables

end

/-! # Numbered quotient lifts, preserving individual arc occurrences -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Tables

open Finset GainGraphs GroupSFM GroupSFM.Machine
open scoped Classical

namespace Atlas

open GroupConstrainedIP FlowPrivate Terminals ResiduePatterns Stable
open Terrain.Sorted.Farm

variable {G : Type} [AddCommGroup G] {g r n m : ℕ} {J : Instance G}

abbrev Id (n : ℕ) := Fin (number n).n
variable (R : J.Roots (Fin m)) (H : AddSubgroup G)

def start (k : Id m) := (number J.n).e.symm (R.graph.tail ((number m).e k))
def stop (k : Id m) := (number J.n).e.symm (R.graph.head ((number m).e k))

def graph : GainMultidigraph (Id J.n) (Id m) (G ⧸ H) where
  tail := start R
  head := stop R
  gain k := (QuotientAddGroup.mk' H) (R.graph.gain ((number m).e k))

theorem upPath {x y} {l : List (Fin m × Bool)} (h : Follows R.graph x l y) :
    Follows (graph R H) ((number J.n).e.symm x) (l.map (number m).e.symm)
      ((number J.n).e.symm y) := by
  induction l generalizing x with
  | nil => exact congrArg _ (show x = y from h)
  | cons j l ih =>
    obtain ⟨eq,f⟩ := h
    simp only [List.map_cons,Follows,graph,start,stop,Equiv.apply_symm_apply,eq]
    exact ⟨trivial,ih f⟩

theorem downPath {x y} {l : List (Id m)} (h : Follows (graph R H) x l y) :
    Follows R.graph ((number J.n).e x) (l.map (number m).e) ((number J.n).e y) := by
  induction l generalizing x with
  | nil => exact congrArg _ (show x = y from h)
  | cons j l ih =>
    obtain ⟨eq,f⟩ := h
    subst x
    exact ⟨by simp [graph,start],by simpa only [graph,stop,Equiv.apply_symm_apply] using ih f⟩

def up (w : Walk R.graph) : Walk (graph R H) :=
  ⟨_,_,_,upPath R H w.follows⟩

def down (w : Walk (graph R H)) : Walk R.graph :=
  ⟨_,_,_,downPath R H w.follows⟩

theorem upGain (w : Walk R.graph) :
    (up R H w).gain = (QuotientAddGroup.mk' H) w.gain := by
  simp [up,Walk.gain,List.map_map,Function.comp_def,graph,map_list_sum]

theorem downGain (w : Walk (graph R H)) :
    (QuotientAddGroup.mk' H) (down R H w).gain = w.gain := by
  simp [down,Walk.gain,List.map_map,Function.comp_def,graph,map_list_sum]

def cycle (z : SimpleCycle (graph R H)) : SimpleCycle R.graph where
  toWalk := down R H z.toWalk
  closed := congrArg (number J.n).e z.closed
  nonempty := by simpa [down] using z.nonempty
  nodupVerts := by
    have h := z.nodupVerts.map (number J.n).e.injective
    simpa [down,List.map_map,Function.comp_def,graph,start] using h

theorem outside (z : SimpleCycle (graph R H)) (ne : z.gain ≠ 0) :
    (cycle R H z).gain ∉ H := by
  intro mem
  exact ne ((downGain R H z.toWalk).symm.trans ((QuotientAddGroup.eq_zero_iff _).mpr mem))

theorem apart (z : SimpleCycle (graph R H)) (X : Finset (State (Fin J.n)))
    (dis : Disjoint z.verts (X.map (number J.n).e.symm.toEmbedding)) :
    Disjoint (cycle R H z).verts X := by
  refine disjoint_left.mpr fun v hv hx ↦ ?_
  simp only [cycle,down,SimpleCycle.verts,List.mem_toFinset,List.map_map,List.mem_map] at hv
  obtain ⟨k,hk,rfl⟩ := hv
  refine disjoint_left.mp dis (show (graph R H).tail k ∈ z.verts from ?_) ?_
  · simp only [SimpleCycle.verts,List.mem_toFinset,List.mem_map]
    exact ⟨k,hk,rfl⟩
  exact Finset.mem_map.mpr ⟨_,hx,rfl⟩

end Atlas
end GroupOptimization.DeltaModularIP.Shared.Flow.Tables

end

/-! # Pulling back plans from the quotient graph -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Tables

open Finset GainGraphs GroupSFM GroupSFM.Machine
open scoped Classical

namespace Atlas

open GroupConstrainedIP FlowPrivate Terminals ResiduePatterns Stable
open Terrain.Sorted.Farm

variable {G : Type} [AddCommGroup G] {g r n m : ℕ} {J : Instance G}

variable (R : J.Roots (Fin m)) (H : AddSubgroup G)
  (y : Gain.Price (number n).n) (p : Orders.Plan (number n).n (G ⧸ H))

def liftSet (X : Finset (Id n)) := X.map (number n).e.toEmbedding

@[simp] theorem mem_lift {v : State (Fin n)} {X : Finset (Id n)} :
    v ∈ liftSet X ↔ (number n).e.symm v ∈ X := by
  simp [liftSet]

@[simp] theorem lift_empty : liftSet (n := n) ∅ = ∅ := by simp [liftSet]

@[simp] theorem lift_univ : liftSet (n := n) univ = univ := by ext; simp

def toll (k : Id n) := |(y.num k : ℚ) / y.den|

def restore : Atlas n G where
  y v := toll y ((number n).e.symm v)
  count := p.count
  state k := liftSet (p.state k)
  close v := liftSet (p.close ((number n).e.symm v))
  tag v u := (p.tag ((number n).e.symm v) ((number n).e.symm u)).out

theorem liftEdge {X Y} (h : p.Edge X Y) :
    (restore H y p).Edge (liftSet X) (liftSet Y) := by
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩,⟨sub,ne⟩,j,hj⟩ := h
  refine ⟨⟨a,congrArg liftSet ha⟩,⟨b,congrArg liftSet hb⟩,⟨?_,?_⟩, (number n).e j,?_⟩
  · exact fun _ h ↦ mem_lift.mpr (sub (mem_lift.mp h))
  · intro e
    exact ne fun u hu ↦ by simpa using e (show (number n).e u ∈ liftSet X by simpa)
  intro v hv
  simp only [restore,mem_lift,Equiv.symm_apply_apply]
  exact hj (by simpa using hv)

theorem hit_eq (W : List (Walk R.graph)) (X : Finset (Id J.n)) :
    hits R.graph W (liftSet X) = Orders.hits (graph R H) (W.map (up R H)) X := by
  have aux (l : List (State (Fin m))) :
      (l.filter fun j ↦ decide (crosses R.graph (liftSet X) j)).length =
        ((l.map (number m).e.symm).filter fun j ↦ decide (Orders.crosses (graph R H) X j)).length := by
    induction l with
    | nil => rfl
    | cons a l ih =>
      simp only [List.map_cons,List.filter_cons,Orders.crosses,crosses,mem_lift,
        graph,start,stop,Equiv.apply_symm_apply] at *
      split <;> simp only [List.length_cons,ih]
  have he : (W.map (up R H)).flatMap Walk.arcs =
      (W.flatMap Walk.arcs).map (number m).e.symm := by
    induction W <;> simp_all only [List.flatMap_nil,List.map_nil,List.map_cons,List.flatMap_cons,
      List.map_append,up]
  rw [hits,Orders.hits,he]
  exact aux _

theorem liftCover {M B : ℕ} (y : Gain.Price (number J.n).n)
    (p : Orders.Plan (number J.n).n (G ⧸ H)) (w : State (Fin m) → ℚ)
    (h : p.Covers (graph R H) (fun k ↦ w ((number m).e k)) M B) :
    (restore H y p).Covers R.graph w M B := by
  obtain ⟨⟨j,hj⟩,⟨k,hk⟩,pass⟩ := h
  refine ⟨⟨j,by simp [restore,hj]⟩,⟨k,by simp [restore,hk]⟩,?_⟩
  intro W len cost
  have eq : ((W.map (up R H)).flatMap Walk.arcs).map (fun k ↦ w ((number m).e k)) =
      (W.flatMap Walk.arcs).map w := by
    clear cost len
    induction W with
    | nil => rfl
    | cons a l ih =>
      simp only [List.map_cons,List.flatMap_cons,List.map_append]
      rw [ih]
      simp [up,List.map_map,Function.comp_def]
  have chain := pass (W.map (up R H)) (by simpa) (by rwa [eq])
  have go {X Y} (c : Relation.ReflTransGen
      (fun U V ↦ p.Edge U V ∧ Orders.hits (graph R H) (W.map (up R H)) U ≤ B) X Y) :
      Relation.ReflTransGen (fun U V ↦ (restore H y p).Edge U V ∧ hits R.graph W U ≤ B)
        (liftSet X) (liftSet Y) := by
    induction c with
    | refl => exact .refl
    | tail _ h ih => exact .tail ih ⟨liftEdge H y p h.1,(hit_eq R H W _).le.trans h.2⟩
  simpa using go chain

theorem four (f : Id m → ℚ) (l : List (Id m)) :
    (l.map fun j ↦ 4 * f j).sum = 4 * (l.map f).sum := by
  induction l <;> simp_all [mul_add]

theorem liftRoute (y : Gain.Price (number J.n).n)
    (p : Orders.Plan (number J.n).n (G ⧸ H)) (w : State (Fin m) → ℚ)
    (h : p.Routed (graph R H) (fun k ↦ 4 * w ((number m).e k))) :
    (restore H y p).Routed R.graph w H := by
  intro u v mem
  obtain ⟨a,b,as',af,bs,bf,la,lb,ga⟩ := h _ _ (mem_lift.mp mem)
  have aux (z : Walk (graph R H))
      (le : (z.arcs.map fun k ↦ 4 * w ((number m).e k)).sum ≤ 1/4) :
      ((down R H z).arcs.map w).sum ≤ 1/16 := by
    rw [four (fun k ↦ w ((number m).e k))] at le
    simp only [down,List.map_map,Function.comp_def]
    linarith
  refine ⟨down R H a, down R H b,?_,?_,?_,?_,aux _ la,aux _ lb,?_⟩
  · simp [down,as']
  · simp [down,af]
  · simp [down,bs]
  · simp [down,bf]
  apply (QuotientAddGroup.eq_zero_iff _).mp
  change QuotientAddGroup.mk' H _ = 0
  rw [map_sub,downGain,ga,sub_eq_zero]
  exact (Quotient.out_eq _).symm

end Atlas
end GroupOptimization.DeltaModularIP.Shared.Flow.Tables

end

/-! # Integer scaling and the vertex deletion alternative -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Tables

open Finset GainGraphs GroupSFM GroupSFM.Machine
open scoped Classical

namespace Atlas

open GroupConstrainedIP FlowPrivate Terminals ResiduePatterns Stable
open Terrain.Sorted.Farm

variable {G : Type} [AddCommGroup G] {g r n m : ℕ} {J : Instance G}

variable (R : J.Roots (Fin m)) (H : AddSubgroup G) {h : ℕ} (d : Fin h ≃ G ⧸ H)
  (y : Gain.Price (number J.n).n) (t : ℤ) (U C : ℕ)

def labels : Labelling.{0} (number m).n :=
  ⟨h,G ⧸ H,inferInstance,d,(graph R H).gain,0⟩

def bill (k : Id m) : ℤ := U * (C : ℤ) * R.w ((number m).e k).1

def mirror (k : Id n) := (number n).e.symm (mate ((number n).e k))

def length4 (k : Id m) : ℚ :=
  4 * ((bill R U C k : ℚ) / t + toll y (stop R k) + toll y (mirror (start R k)))

theorem length_eq (p : Orders.Plan (number J.n).n (G ⧸ H)) :
    length4 R y t U C = fun k ↦ 4 * (restore H y p).len R ((t : ℚ) / U / C) ((number m).e k) := by
  funext k
  simp only [length4,len,restore,bill,stop,start,mirror,Equiv.apply_symm_apply,
    Int.cast_mul,Int.cast_natCast,div_eq_mul_inv,mul_inv_rev,inv_inv]
  ring

theorem bill_nn (ok : J.Ready r) (k) : 0 ≤ bill R U C k :=
  mul_nonneg (by positivity) (Instance.weight_nonneg ok _ _)

theorem length_nn (ok : J.Ready r) (pos : 0 < t) : 0 ≤ length4 R y t U C := by
  intro k
  have := bill_nn R U C ok k
  change 0 ≤ 4 * _
  unfold toll
  positivity

theorem survive {K F c : ℕ} (pos : 0 < U) (hf : 0 < F)
    (h : Tolls.Robust (start R) (stop R) (labels R H d) (bill R U (K*F)) t F c) :
    Robust R H K c ((t : ℚ) / U) := by
  obtain ⟨S,cost,cycles⟩ := h
  refine ⟨S.map (number m).e.toEmbedding,?_,?_⟩
  · rw [Finset.sum_map,le_div_iff₀ (by positivity)]
    have bound : ∑ k ∈ S, (bill R U (K*F) k : ℚ) ≤ (F : ℚ) * t := by exact_mod_cast cost
    simp only [bill,Int.cast_mul,Int.cast_natCast,Nat.cast_mul,← Finset.mul_sum] at bound
    apply le_of_mul_le_mul_left _ (show 0 < (F:ℚ) by positivity)
    convert bound using 1
    simp only [Equiv.toEmbedding_apply]
    ring
  intro X hx
  obtain ⟨z,nz,dis,mem⟩ := cycles (X.map (number J.n).e.symm.toEmbedding) (by simpa)
  refine ⟨cycle R H z,outside R H z nz,apart R H z X dis,?_⟩
  intro j hj
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp (show j ∈ z.arcs.map (number m).e from hj)
  exact mem_map.mpr ⟨k,mem k hk,rfl⟩

end Atlas
end GroupOptimization.DeltaModularIP.Shared.Flow.Tables

end

/-! # Computing the quotient graph, including both orientations -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Tables

open Finset GainGraphs GroupSFM GroupSFM.Machine
open scoped Classical

namespace Atlas

open GroupConstrainedIP FlowPrivate Terminals ResiduePatterns Stable
open Terrain.Sorted.Farm

variable {G : Type} [AddCommGroup G] {g r n m : ℕ} {J : Instance G}

open TrimodularIP.Margin Certificates

variable {Ω : Type} {src : Ω → Value} {F : Env Ω}
  {e : Fin g ≃ G} {J : Ω → Instance G} {n m : Ω → ℕ}

variable {R : ∀ i, (J i).Roots (Fin (m i))} {h : ℕ} (H : AddSubgroup G)
  (d : Fin h ≃ G ⧸ H) (U C : ℕ)

theorem mateCode {v : ∀ i, State (Fin (n i))}
    (num : SP F (fun i ↦ .idx (n i)))
    (key : SP F (fun i ↦ (number (n i)).key (v i))) :
    SP F (fun i ↦ (number (n i)).key (mate (v i))) := by
  obtain ⟨x,b⟩ := WalkLP.nodeParts num key
  have test := (b.eqFin (WalkLP.side true)).iff (B := fun i ↦ (v i).2 = true)
    fun _ ↦ Numbering.binary.e.symm.injective.eq_iff
  refine (test.ite (WalkLP.nodeKey x false) (WalkLP.nodeKey x true)).congr fun i ↦ ?_
  cases he : (v i).2 <;> simp [mate,he] <;> rfl

theorem orientations (f : ∀ i, State (Fin (m i)) → Value)
    (a : SP F (fun i ↦ .vec (m i) fun j ↦ f i (j,true)))
    (b : SP F (fun i ↦ .vec (m i) fun j ↦ f i (j,false))) :
    SP F (fun i ↦ (number (m i)).table (f i)) := by
  refine NumberLP.prodTable (fun i ↦ .fin (m i)) (fun _ ↦ .binary) f (Run.const F 2)
    (a.len.vec fun _ l j ↦ ?_)
  refine Run.fixedVector fun k ↦ ?_
  cases Numbering.binary.e k
  · exact ((b.pull l).get (i := fun i ↦ i.2) j)
  exact ((a.pull l).get (i := fun i ↦ i.2) j)

theorem startCode (num : SP F (fun i ↦ .idx (J i).n))
    (a : SP F (fun i ↦ .vec (m i) (record e (R i)))) :
    SP F (fun i ↦ .vec (number (m i)).n fun k ↦ .idx (start (R i) k).val) := by
  refine orientations (m := m) (fun i j ↦ (number (J i).n).key ((R i).graph.tail j))
    (a.len.vec fun _ l j ↦ ?_) (a.len.vec fun _ l j ↦ ?_)
  · exact ((a.pull l).get (i := fun i ↦ i.2) j).fst.fst
  exact mateCode (n := fun i : Steps m ↦ (J i.1).n) (v := fun i ↦ ((R i.1).dart i.2).head) (num.pull l)
    ((a.pull l).get (i := fun i ↦ i.2) j).fst.snd

theorem stopCode (num : SP F (fun i ↦ .idx (J i).n))
    (a : SP F (fun i ↦ .vec (m i) (record e (R i)))) :
    SP F (fun i ↦ .vec (number (m i)).n fun k ↦ .idx (stop (R i) k).val) := by
  refine orientations (m := m) (fun i j ↦ (number (J i).n).key ((R i).graph.head j))
    (a.len.vec fun _ l j ↦ ?_) (a.len.vec fun _ l j ↦ ?_)
  · exact ((a.pull l).get (i := fun i ↦ i.2) j).fst.snd
  exact mateCode (n := fun i : Steps m ↦ (J i.1).n) (v := fun i ↦ ((R i.1).dart i.2).tail) (num.pull l)
    ((a.pull l).get (i := fun i ↦ i.2) j).fst.fst

theorem labelCode (a : SP F (fun i ↦ .vec (m i) (record e (R i)))) :
    SP F (fun i ↦ (labels (R i) H d).input) := by
  have table : SP F (fun _ ↦ .fixedTable d) :=
    Run.fixedVector fun _ ↦ Run.fixedVector fun _ ↦ Run.const F _
  have single : SP F (fun i ↦ .vec (m i) fun j ↦
      .groupIndex d (QuotientAddGroup.mk' H ((R i).gain j))) :=
    a.len.vec fun _ l j ↦ groupMap e d (QuotientAddGroup.mk' H)
      ((a.pull l).get (i := fun i ↦ i.2) j).snd.snd
  have both := orientations (fun i j ↦
    .groupIndex d (QuotientAddGroup.mk' H ((R i).gain j.1))) single single
  exact table.both (both.both (Run.const F (d.symm 0).val))

theorem billCode (a : SP F (fun i ↦ .vec (m i) (record e (R i)))) :
    SP F (fun i ↦ .integerVector (bill (R i) U C)) := by
  have single : SP F (fun i ↦ .vec (m i) fun j ↦
      .rat ((U:ℤ) * C * (R i).w j : ℤ)) := by
    refine a.len.vec fun K l j ↦ ?_
    have w := ((a.pull l).get (i := fun i ↦ i.2) j).snd.fst
    exact (((Run.const K U).castQ.mulQ (Run.const K C).castQ).mulQ w).congr fun _ ↦ by simp
  exact orientations (fun i j ↦ .rat ((U:ℤ) * C * (R i).w j.1 : ℤ)) single single

end Atlas
end GroupOptimization.DeltaModularIP.Shared.Flow.Tables

end

/-! # Charging closed walks and controlling the total toll -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Tables

open Finset GainGraphs GroupSFM GroupSFM.Machine
open scoped Classical

namespace Atlas

open GroupConstrainedIP FlowPrivate Terminals ResiduePatterns Stable
open Terrain.Sorted.Farm

variable {G : Type} [AddCommGroup G] {g r n m : ℕ} {J : Instance G}

variable (R : J.Roots (Fin m)) (H : AddSubgroup G) {h : ℕ} (d : Fin h ≃ G ⧸ H)
  (y : Gain.Price (number J.n).n) (t : ℤ) (U C : ℕ)

omit [AddCommGroup G] in
theorem paid (P : ℕ) (nn : ∀ v, 0 ≤ y.num v) (bound : ∑ v, y.num v ≤ ↑P * y.den) :
    ∑ v, toll y v ≤ P := by
  have pos : 0 < (y.den : ℚ) := by exact_mod_cast y.pos
  have a (v) : toll y v = (y.num v : ℚ) / y.den :=
    abs_of_nonneg (div_nonneg (by exact_mod_cast nn v) pos.le)
  simp_rw [a]
  rw [← Finset.sum_div,div_le_iff₀ pos]
  exact_mod_cast bound

def raw (k : Id m) : ℚ :=
  (bill R U C k : ℚ) / t + toll y (stop R k) + toll y (mirror (start R k))

theorem raw_bound (pos : 0 < t) (l : List (Id m)) :
    (((l.map fun k ↦ bill R U C k * y.den + t * y.num (stop R k)).sum : ℤ) : ℚ) ≤
      ((t : ℚ) * y.den) * (l.map (raw R y t U C)).sum := by
  have ht : 0 < (t : ℚ) := by exact_mod_cast pos
  have hd : 0 < (y.den : ℚ) := by exact_mod_cast y.pos
  induction l with
  | nil => simp
  | cons k l ih =>
    simp only [List.map_cons,List.sum_cons,Int.cast_add,Int.cast_mul]
    rw [mul_add]
    refine add_le_add ?_ (by simpa using ih)
    have le := add_le_add_right (le_abs_self ((y.num (stop R k) : ℚ) / y.den))
      ((bill R U C k : ℚ) / t)
    have aux : (bill R U C k : ℚ) / t + (y.num (stop R k) : ℚ) / y.den ≤ raw R y t U C k :=
      le.trans (le_add_of_nonneg_right (abs_nonneg _))
    apply le_trans _ (mul_le_mul_of_nonneg_left aux (by positivity : (0:ℚ) ≤ t * (y.den : ℚ)))
    exact le_of_eq (by field_simp)

theorem good {P M B : ℕ} (p : Orders.Plan (number J.n).n (G ⧸ H))
    (pos : 0 < t)
    (a : Tolls.Charges (start R) (stop R) (labels R H d) (bill R U C) t P y)
    (b : p.Covers (graph R H) (length4 R y t U C) M B)
    (c : p.Routed (graph R H) (length4 R y t U C)) :
    (restore H y p).Good R H ((t:ℚ)/U/C) P M B := by
  rw [length_eq R H y t U C p] at b c
  refine ⟨fun _ ↦ abs_nonneg _,?_,?_,liftCover R H y p _ b,liftRoute R H y p _ c⟩
  · exact ((number J.n).e.symm.sum_comp (toll y)).le.trans (paid y P a.1 a.2.1)
  intro w closed nonzero
  have nz : (up R H w).gain ≠ 0 := by
    rw [upGain]
    exact fun eq ↦ nonzero ((QuotientAddGroup.eq_zero_iff _).mp eq)
  have le := a.2.2 (up R H w) (congrArg (number J.n).e.symm closed) nz
  have lb := (Int.cast_le (R := ℚ)).mpr le
  rw [Int.cast_mul] at lb
  have q := lb.trans (raw_bound R y t U C pos (up R H w).arcs)
  have hd := y.pos
  have h : 1 ≤ ((up R H w).arcs.map (raw R y t U C)).sum :=
    le_of_mul_le_mul_left (by rw [mul_one]; exact q)
      (by positivity : 0 < (t:ℚ) * y.den)
  have eq : raw R y t U C = fun k ↦ (restore H y p).len R ((t:ℚ)/U/C) ((number m).e k) :=
    funext fun k ↦ mul_left_cancel₀ (by norm_num : (4:ℚ) ≠ 0)
      (congrFun (length_eq R H y t U C p) k)
  rw [eq] at h
  simpa only [up,List.map_map,Function.comp_def,Equiv.apply_symm_apply] using h

end Atlas
end GroupOptimization.DeltaModularIP.Shared.Flow.Tables

end

/-! # Computing symmetric arc lengths and reindexing the plan -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Tables

open Finset GainGraphs GroupSFM GroupSFM.Machine
open scoped Classical

namespace Atlas

open GroupConstrainedIP FlowPrivate Terminals ResiduePatterns Stable
open Terrain.Sorted.Farm

variable {G : Type} [AddCommGroup G] {g r n m : ℕ} {J : Instance G}

open TrimodularIP.Margin Certificates

variable {Ω : Type} {src : Ω → Value} {F : Env Ω}
  {e : Fin g ≃ G} {J : Ω → Instance G} {n m : Ω → ℕ}

variable {R : ∀ i, (J i).Roots (Fin (m i))} {h : ℕ} (H : AddSubgroup G)
  (d : Fin h ≃ G ⧸ H) (U C : ℕ)

theorem tollCode {y : ∀ i, Gain.Price (number (n i)).n}
    (a : SP F (fun i ↦ (y i).encode)) :
    SP F (fun i ↦ .rats (toll (y i))) := by
  refine a.snd.len.vector fun _ l j ↦ ?_
  exact (((a.snd.pull l).entry j).divQ (a.fst.pull l) fun i ↦ by
    exact_mod_cast (y i.1).pos.ne').absQ

theorem lengthCode {y : ∀ i, Gain.Price (number (J i).n).n} {t : Ω → ℤ}
    (num : SP F (fun i ↦ .idx (J i).n))
    (a : SP F (fun i ↦ .vec (number (m i)).n fun k ↦ .idx (start (R i) k).val))
    (b : SP F (fun i ↦ .vec (number (m i)).n fun k ↦ .idx (stop (R i) k).val))
    (cost : SP F (fun i ↦ .integerVector (bill (R i) U C)))
    (data : SP F (fun i ↦ (y i).encode))
    (ht : SP F (fun i ↦ .rat (t i))) (pos : ∀ i, 0 < t i) :
    SP F (fun i ↦ .rats (length4 (R i) (y i) (t i) U C)) := by
  have arr := tollCode (n := fun i ↦ (J i).n) data
  refine a.len.vector fun K l j ↦ ?_
  have first := (a.pull l).get (i := fun i ↦ i.2) j
  have last := (b.pull l).get (i := fun i ↦ i.2) j
  let X := Steps (fun i ↦ (number (m i)).n)
  have flipped := mateCode (n := fun i : X ↦ (J i.1).n) (num.pull l)
    (WalkLP.atKey (fun i : X ↦ number (J i.1).n) (j := fun i : X ↦ start (R i.1) i.2) first)
  have A := (arr.pull l).entry (j := fun i : X ↦ stop (R i.1) i.2) last
  have B := (arr.pull l).entry (j := fun i : X ↦ mirror (start (R i.1) i.2)) flipped
  have base := ((cost.pull l).entry j).divQ (ht.pull l) fun i ↦ by
    exact_mod_cast (pos i.1).ne'
  exact ((Run.const K 4).castQ.mulQ ((base.addQ A).addQ B)).congr fun _ ↦ by simp [length4]

theorem bits_eq {n : ℕ} (X : Finset (Id n)) :
    (number n).bits (liftSet X) = Value.mask X := by
  refine congrArg (Value.vec _) (funext fun _ ↦ ?_)
  simp

theorem input_eq {n : ℕ} (e : Fin g ≃ G) (y : Gain.Price (number n).n)
    (p : Orders.Plan (number n).n (G ⧸ H)) :
    (restore H y p).input e =
    .pair (.rats (toll y)) (.pair (.vec p.count fun j ↦ .mask (p.state j))
      (.pair (.vec (number n).n fun j ↦ .mask (p.close j))
        (.vec (number n).n fun j ↦ .vec (number n).n fun k ↦ .groupIndex e (p.tag j k).out))) := by
  simp only [input,restore,bits_eq,Numbering.table,Equiv.symm_apply_apply]
  rfl

theorem restoreCode {y : ∀ i, Gain.Price (number (n i)).n}
    {p : ∀ i, Orders.Plan (number (n i)).n (G ⧸ H)} (e : Fin g ≃ G)
    (a : SP F (fun i ↦ (y i).encode))
    (b : SP F (fun i ↦ (p i).input d)) :
    SP F (fun i ↦ (restore H (y i) (p i)).input e) := by
  simp_rw [input_eq]
  refine (tollCode (n := n) a).both (b.fst.both (b.snd.fst.both (Q := fun _ _ ↦ True) ?_))
  refine a.snd.len.vec fun _ l j ↦ (a.snd.len.pull l).vec fun _ r k ↦ ?_
  have row := (b.snd.snd.pull l).get (i := fun i ↦ i.2) j
  exact groupMap d e Quotient.out ((row.pull r).get (i := fun i ↦ i.2) k)

end Atlas
end GroupOptimization.DeltaModularIP.Shared.Flow.Tables

end

/-! # Finding a center and reading the atlas -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Tables.Atlas

open Finset GainGraphs GroupSFM GroupSFM.Machine ResiduePatterns
open scoped Classical

variable {G : Type} [AddCommGroup G] {n r g P M B : ℕ}
  {J : Instance G} {E : Type} {R : J.Roots E} {A : Atlas J.n G}
  {b : ℚ} {H : AddSubgroup G}
  {o x y z : State (Fin J.n)} {X Y : Finset (State (Fin J.n))}

namespace Code

open GroupConstrainedIP Stable TrimodularIP.Margin Certificates Terminals

variable {Ω : Type} {F : Env Ω} {n : Ω → ℕ} {e : Fin g ≃ G}
  {A : ∀ i, Atlas (n i) G}
  {X Y D : ∀ i, Finset (State (Fin (n i)))}
  {v : ∀ i, Fin (n i)} {o : ∀ i, State (Fin (n i))} {σ : Ω → G}

theorem nodeRead {f : ∀ i, State (Fin (n i)) → Value}
    (data : SP F (fun i ↦ (number (n i)).table (f i)))
    (key : SP F (fun i ↦ (number (n i)).key (o i))) :
    SP F (fun i ↦ f i (o i)) :=
  (data.get (i := fun i ↦ (number (n i)).e.symm (o i)) key).congr
    fun i ↦ by simp only [Equiv.apply_symm_apply]

theorem readBit {j : ∀ i, Fin (number (n i)).n}
    (data : SP F (fun i ↦ (number (n i)).bits (D i)))
    (key : SP F (fun i ↦ .idx (j i).val)) :
    SP F (fun i ↦ .bit (decide ((number (n i)).e (j i) ∈ D i))) :=
  (data.get key).congr fun _ ↦ congrArg Value.bit (decide_eq_decide.mpr Iff.rfl)

theorem test (data : SP F (fun i ↦ (number (n i)).bits (D i)))
    (key : SP F (fun i ↦ .idx (v i).val)) (a : Bool) :
    SP F (fun i ↦ .bit (decide ((v i,a) ∈ D i))) :=
  (readBit (j := fun i ↦ (number (n i)).e.symm (v i,a))
    data (WalkLP.nodeKey key a)).congr fun _ ↦ by simp

theorem difference (x : SP F (fun i ↦ (number (n i)).bits (X i)))
    (y : SP F (fun i ↦ (number (n i)).bits (Y i))) :
    SP F (fun i ↦ (number (n i)).bits (X i \ Y i)) := by
  refine x.len.vec fun _ l j ↦ ?_
  exact ((readBit (x.pull l) (j := fun i ↦ i.2) j).conj
    (readBit (y.pull l) (j := fun i ↦ i.2) j).neg).congr fun _ ↦
      congrArg Value.bit (decide_eq_decide.mpr mem_sdiff.symm)

def centers {n : ℕ} (A : Atlas n G) (D : Finset (State (Fin n))) (j : Fin (number n).n) :=
  D ⊆ A.close ((number n).e j)

omit [AddCommGroup G] in
theorem hasCenter {n : ℕ} {A : Atlas n G} {D : Finset (State (Fin n))}
    (h : ∃ o, D ⊆ A.close o) : ∃ j, centers A D j := by
  obtain ⟨x,h⟩ := h
  exact ⟨(number n).e.symm x,by simpa [centers]⟩

def center {n : ℕ} {A : Atlas n G} {D : Finset (State (Fin n))}
    (h : ∃ o, D ⊆ A.close o) := (number n).e (pick (hasCenter h))

omit [AddCommGroup G] in
theorem center_spec {n : ℕ} {A : Atlas n G} {D : Finset (State (Fin n))}
    (h : ∃ o, D ⊆ A.close o) : D ⊆ A.close (center h) := pick_spec (hasCenter h)

omit [AddCommGroup G] in
theorem centerCode (data : SP F (fun i ↦ (A i).input e))
    (bits : SP F (fun i ↦ (number (n i)).bits (D i)))
    (ex : ∀ i, ∃ o, D i ⊆ (A i).close o) :
    SP F (fun i ↦ (number (n i)).key (center (ex i))) := by
  refine WalkLP.atKey (L := fun i ↦ number (n i)) (j := fun i ↦ pick (hasCenter (ex i))) ?_
  refine bits.len.selectIndex (R := fun i ↦ centers (A i) (D i)) (fun i ↦ hasCenter (ex i)) ?_
  intro K l j
  have row := (data.snd.snd.fst.pull l).get (i := fun i ↦ i.2) j
  let T := Steps (fun i ↦ (number (n i)).n)
  refine (row.len.all (R := fun (i : T) k ↦ (number (n i.1)).e k ∈ D i.1 →
    (number (n i.1)).e k ∈ (A i.1).close ((number (n i.1)).e i.2)) ?_).iff ?_
  · intro _ u k
    exact ((readBit ((bits.pull l).pull u) (j := fun i ↦ i.2) k).neg.disj
      (readBit (D := fun i ↦ (A i.1.1).close ((number (n i.1.1)).e i.1.2)) (row.pull u) (j := fun i ↦ i.2) k)).iff fun _ ↦ imp_iff_not_or.symm
  intro i
  exact ⟨fun h v hv ↦ by
    obtain ⟨k,rfl⟩ := (number (n i.1)).e.surjective v
    exact h k hv,fun h _ hv ↦ h hv⟩

theorem paired (num : SP F (fun i ↦ .idx (n i)))
    (bits : SP F (fun i ↦ (number (n i)).bits (D i))) :
    SP F (fun i ↦ .bit (decide (Paired (D i)))) := by
  refine (num.any (R := fun i v ↦ (v,true) ∈ D i ∧ (v,false) ∈ D i) ?_).congr fun _ ↦ congrArg Value.bit (decide_eq_decide.mpr Iff.rfl)
  intro _ l k
  exact (test (bits.pull l) k true).conj (test (bits.pull l) k false)

end Code

end GroupOptimization.DeltaModularIP.Shared.Flow.Tables.Atlas

end

/-! # Reading affordable fresh placements and their signs -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Tables.Atlas

open Finset GainGraphs GroupSFM GroupSFM.Machine ResiduePatterns
open scoped Classical

variable {G : Type} [AddCommGroup G] {n r g P M B : ℕ}
  {J : Instance G} {E : Type} {R : J.Roots E} {A : Atlas J.n G}
  {b : ℚ} {H : AddSubgroup G}
  {o x y z : State (Fin J.n)} {X Y : Finset (State (Fin J.n))}

namespace Code

open GroupConstrainedIP Stable TrimodularIP.Margin Certificates Terminals

variable {Ω : Type} {F : Env Ω} {n : Ω → ℕ} {e : Fin g ≃ G}
  {A : ∀ i, Atlas (n i) G}
  {X Y D : ∀ i, Finset (State (Fin (n i)))}
  {v : ∀ i, Fin (n i)} {o : ∀ i, State (Fin (n i))} {σ : Ω → G}

omit [AddCommGroup G] in
theorem low (data : SP F (fun i ↦ (A i).input e))
    (key : SP F (fun i ↦ .idx (v i).val)) (a : Bool) :
    SP F (fun i ↦ .bit (decide ((A i).y (v i,a) < 1/16))) := by
  have toll := nodeRead (f := fun i x ↦ .rat ((A i).y x))
    (o := fun i ↦ (v i,a)) data.fst (WalkLP.nodeKey key a)
  exact (toll.ltQ ((Run.oneQ F).divQ (Run.const F 16).castQ
    fun _ ↦ by norm_num)).iff fun _ ↦ by norm_num

omit [AddCommGroup G] in
theorem fresh (data : SP F (fun i ↦ (A i).input e))
    (x : SP F (fun i ↦ (number (n i)).bits (X i)))
    (y : SP F (fun i ↦ (number (n i)).bits (Y i)))
    (key : SP F (fun i ↦ .idx (v i).val)) :
    SP F (fun i ↦ .bit (decide ((A i).Fresh (X i) (Y i) (v i)))) := by
  have tx := (test x key false).conj (test x key true)
  have ty := (test y key false).conj (test y key true)
  exact (tx.conj (ty.neg.conj ((low data key false).conj
    (low data key true)))).iff fun _ ↦ by simp [Fresh,Bool.forall_bool]

variable {T : ∀ i, Path (n i)} {k : Ω → Fin 3}

omit [AddCommGroup G] in
theorem oneSign (data : SP F (fun i ↦ (A i).input e))
    (x : SP F (fun i ↦ (number (n i)).bits (X i)))
    (y : SP F (fun i ↦ (number (n i)).bits (Y i)))
    (row : SP F (fun i ↦ .integerVector (pathMatrix (T i) (k i))))
    (key : SP F (fun i ↦ .idx (v i).val)) (d s : Bool) :
    SP F (fun i ↦ .bit (decide (T i (k i) = some (v i,s) ∧
      (A i).Fresh (X i) (Y i) (v i) ∧ ((v i,s) ∈ X i \ Y i ↔ d = true)))) := by
  have sign : SP F (fun _ ↦ .rat (Box.act s 1 : ℤ)) := by
    cases s
    · exact (Run.oneQ F).negQ.congr fun _ ↦ by simp [Box.act]
    exact (Run.oneQ F).congr fun _ ↦ by simp [Box.act]
  have atV := ((row.entry key).eqQ sign).iff
    (B := fun i ↦ T i (k i) = some (v i,s)) fun _ ↦ by simp [pathMatrix_some]
  have testS := test (difference x y) key s
  cases d
  · exact (atV.conj ((fresh data x y key).conj testS.neg)).iff fun _ ↦ by simp
  exact (atV.conj ((fresh data x y key).conj testS)).iff fun _ ↦ by simp

omit [AddCommGroup G] in
theorem flag (data : SP F (fun i ↦ (A i).input e))
    (x : SP F (fun i ↦ (number (n i)).bits (X i)))
    (y : SP F (fun i ↦ (number (n i)).bits (Y i)))
    (paths : SP F (fun i ↦ .integerMatrix (pathMatrix (T i))))
    (idx : SP F (fun i ↦ .idx (k i).val)) (d : Bool) :
    SP F (fun i ↦ .bit (decide ((A i).Flag (X i) (Y i) (T i) (k i) d))) := by
  have row := paths.get idx
  refine (row.len.any (R := fun i v ↦ ∃ s, T i (k i) = some (v,s) ∧
    (A i).Fresh (X i) (Y i) v ∧ ((v,s) ∈ X i \ Y i ↔ d = true)) ?_).iff fun _ ↦ Iff.rfl
  intro _ l j
  have each := oneSign (T := fun i : Steps n ↦ T i.1) (k := fun i : Steps n ↦ k i.1)
    (data.pull l) (x.pull l) (y.pull l) (row.pull l) j d
  exact ((each false).disj (each true)).iff fun _ ↦ by simp [Bool.exists_bool]

omit [AddCommGroup G] in
theorem maskCode (num : SP F (fun i ↦ .idx (n i)))
    (data : SP F (fun i ↦ (A i).input e))
    (x : SP F (fun i ↦ (number (n i)).bits (X i)))
    (y : SP F (fun i ↦ (number (n i)).bits (Y i)))
    (paths : SP F (fun i ↦ .integerMatrix (pathMatrix (T i)))) :
    SP F (fun i ↦ .mask ((A i).mask (X i) (Y i) (T i))) := by
  have pair := paired num (difference x y)
  refine paths.len.mask fun K l j ↦ ?_
  let O := Steps (fun _ : Ω ↦ 3)
  have part (d : Bool) : SP K (fun i : O ↦ .bit (decide (
      (A i.1).Flag (X i.1) (Y i.1) (T i.1) i.2 d ∧ (Paired (X i.1 \ Y i.1) ∨
      ∃ k, k ≠ i.2 ∧ (A i.1).Flag (X i.1) (Y i.1) (T i.1) k d)))) := by
    have ok := flag (T := fun i : O ↦ T i.1) (data.pull l) (x.pull l) (y.pull l)
      (paths.pull l) j d
    refine (ok.conj ((pair.pull l).disj ((Run.const K 3).any (R := fun (i : O) k ↦
      k ≠ i.2 ∧ (A i.1).Flag (X i.1) (Y i.1) (T i.1) k d) ?_))).iff fun _ ↦ Iff.rfl
    intro _ u k
    have f := u.trans l
    have ok' := flag (T := fun i : Steps (fun _ : O ↦ 3) ↦ T i.1.1)
      (data.pull f) (x.pull f) (y.pull f) (paths.pull f) k d
    exact ((k.eqFin (j.pull u)).neg.conj ok').iff fun _ ↦ Iff.rfl
  exact ((part false).disj (part true)).iff fun _ ↦ by simp [mask,Bool.exists_bool]

end Code

end GroupOptimization.DeltaModularIP.Shared.Flow.Tables.Atlas

end

/-! # Computing a common sum and the positive potentials -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Tables.Atlas

open Finset GainGraphs GroupSFM GroupSFM.Machine ResiduePatterns
open scoped Classical

variable {G : Type} [AddCommGroup G] {n r g P M B : ℕ}
  {J : Instance G} {E : Type} {R : J.Roots E} {A : Atlas J.n G}
  {b : ℚ} {H : AddSubgroup G}
  {o x y z : State (Fin J.n)} {X Y : Finset (State (Fin J.n))}

namespace Code

open GroupConstrainedIP Stable TrimodularIP.Margin Certificates Terminals

variable {Ω : Type} {F : Env Ω} {n : Ω → ℕ} {e : Fin g ≃ G}
  {A : ∀ i, Atlas (n i) G}
  {X Y D : ∀ i, Finset (State (Fin (n i)))}
  {v : ∀ i, Fin (n i)} {o : ∀ i, State (Fin (n i))} {σ : Ω → G}

theorem sumExists {n : ℕ} (e : Fin g ≃ G) (A : Atlas n G)
    (o : State (Fin n)) (D : Finset (State (Fin n))) :
    ∃ i, A.SumTag o D (e i) := by
  by_cases h : Paired D
  · obtain ⟨v,p,q⟩ := h
    exact ⟨e.symm (A.tag o (v,true) + A.tag o (v,false)),fun _ ↦
      ⟨v,p,q,(e.apply_symm_apply _).symm⟩⟩
  exact ⟨e.symm 0,fun p ↦ (h p).elim⟩

def chooseSum {n : ℕ} (e : Fin g ≃ G) (A : Atlas n G)
    (o : State (Fin n)) (D : Finset (State (Fin n))) := e (pick (sumExists e A o D))

theorem chooseSum_spec {n : ℕ} (e : Fin g ≃ G) (A : Atlas n G)
    (o : State (Fin n)) (D : Finset (State (Fin n))) :
    A.SumTag o D (chooseSum e A o D) := pick_spec (sumExists e A o D)

omit [AddCommGroup G] in
theorem readTag (data : SP F (fun i ↦ (A i).input e))
    (k : SP F (fun i ↦ (number (n i)).key (o i)))
    (j : SP F (fun i ↦ .idx (v i).val)) (d : Bool) :
    SP F (fun i ↦ .groupIndex e ((A i).tag (o i) (v i,d))) := by
  have row := nodeRead (f := fun i x ↦ (number (n i)).table
    fun y ↦ .groupIndex e ((A i).tag x y)) data.snd.snd.snd k
  exact nodeRead (f := fun i y ↦ .groupIndex e ((A i).tag (o i) y))
    (o := fun i ↦ (v i,d)) row (WalkLP.nodeKey j d)

theorem pairValue (num : SP F (fun i ↦ .idx (n i)))
    (data : SP F (fun i ↦ (A i).input e))
    (bits : SP F (fun i ↦ (number (n i)).bits (D i)))
    (k : SP F (fun i ↦ (number (n i)).key (o i)))
    (s : SP F (fun i ↦ .groupIndex e (σ i))) :
    SP F (fun i ↦ .bit (decide ((A i).SumTag (o i) (D i) (σ i)))) := by
  refine ((paired num bits).neg.disj (num.any
    (R := fun i v ↦ (v,true) ∈ D i ∧ (v,false) ∈ D i ∧
      (A i).tag (o i) (v,true) + (A i).tag (o i) (v,false) = σ i)
    ?_)).iff fun _ ↦ imp_iff_not_or.symm
  intro _ l j
  have p := readTag (data.pull l) (k.pull l) j true
  have q := readTag (data.pull l) (k.pull l) j false
  have eq := (groupMap₂ e (· + ·) p q).eq (s.pull l)
  exact (test (bits.pull l) j true).conj ((test (bits.pull l) j false).conj
    (eq.iff fun _ ↦ Fin.ext_iff.symm.trans e.symm.injective.eq_iff))

theorem common (num : SP F (fun i ↦ .idx (n i)))
    (data : SP F (fun i ↦ (A i).input e))
    (bits : SP F (fun i ↦ (number (n i)).bits (D i)))
    (k : SP F (fun i ↦ (number (n i)).key (o i))) :
    SP F (fun i ↦ .groupIndex e (chooseSum e (A i) (o i) (D i))) := by
  refine ((Run.const F g).selectIndex
    (R := fun i j ↦ (A i).SumTag (o i) (D i) (e j))
    (fun i ↦ sumExists e (A i) (o i) (D i)) ?_).congr fun _ ↦ by
      simp [Value.groupIndex,chooseSum]
  intro _ l j
  exact pairValue (σ := fun i ↦ e i.2) (num.pull l) (data.pull l)
    (bits.pull l) (k.pull l) (j.congr fun _ ↦ by simp [Value.groupIndex])

theorem potentials (num : SP F (fun i ↦ .idx (n i)))
    (data : SP F (fun i ↦ (A i).input e))
    (bits : SP F (fun i ↦ (number (n i)).bits (D i)))
    (k : SP F (fun i ↦ (number (n i)).key (o i)))
    (s : SP F (fun i ↦ .groupIndex e (σ i))) :
    SP F (fun i ↦ .labels e ((A i).potential (o i) (D i) (σ i))) := by
  refine num.vec fun _ l j ↦ ?_
  have p := readTag (data.pull l) (k.pull l) j true
  have q := readTag (data.pull l) (k.pull l) j false
  exact ((test (bits.pull l) j true).ite p
    (groupMap₂ e (· - ·) (s.pull l) q)).congr fun i ↦ by
      simp [potential,apply_ite (Value.groupIndex e)]

end Code

end GroupOptimization.DeltaModularIP.Shared.Flow.Tables.Atlas

end

/-! # Computing a single correction for an entire ordered piece -/

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Tables

open Finset GroupSFM GroupSFM.Machine
open TrimodularIP.Margin Atlas
open scoped Classical

theorem piece : Piece := by
  intro r G _ g e H P M B Ω src J E R A b X Y hs hj ha hx hy ready full pos good edge
  have seed : Binary src (fun _ ↦ Seed.seed true) := bitData_iff.mp hs
  have data := bitData_iff.mp hj
  have input := bitData_iff.mp ha
  have x := bitData_iff.mp hx
  have y := bitData_iff.mp hy
  let n := fun i ↦ (J i).n
  let D := fun i ↦ X i \ Y i
  have ex (i) : ∃ o, D i ⊆ (A i).close o := (edge i).2.2.2
  let o := fun i ↦ Code.center (ex i)
  let σ := fun i ↦ Code.chooseSum e (A i) (o i) (D i)
  let π := fun i ↦ (A i).potential (o i) (D i) (σ i)
  let U := fun i j ↦ (A i).mask (X i) (Y i) ((J i).A j)
  have num : Binary src (fun i ↦ .idx (n i)) :=
    Binary.map seed data fun _ h ↦ h.snd.snd.fst.fst.snd.len
  have bits := Binary.map seed (x.pair y) fun _ h ↦ Code.difference h.fst h.snd
  have key := Binary.map seed (input.pair bits) fun _ h ↦ Code.centerCode h.fst h.snd ex
  have args := (num.pair input).pair (bits.pair key)
  have common := Binary.map seed args fun _ h ↦
    Code.common h.fst.fst h.fst.snd h.snd.fst h.snd.snd
  have pots := Binary.map seed (args.pair common) fun _ h ↦
    Code.potentials h.fst.fst.fst h.fst.fst.snd h.fst.snd.fst h.fst.snd.snd h.snd
  refine ⟨π,σ,U,pots.finish,common.finish,?_,fun i ↦ pieceData (ready i) (full i)
    (good i) (pos i) (Code.center_spec (ex i)) (Code.chooseSum_spec e (A i) (o i) (D i))⟩
  refine bitData_iff.mpr (Binary.map seed ((num.pair input).pair ((x.pair y).pair data))
    fun _ h ↦ ?_)
  have paths := h.snd.snd.fst.fst
  refine paths.len.vec fun _ l j ↦ ?_
  exact Code.maskCode (T := fun i : Steps (fun i ↦ (J i).s) ↦ (J i.1).A i.2)
    (h.fst.fst.pull l) (h.fst.snd.pull l) (h.snd.fst.fst.pull l) (h.snd.fst.snd.pull l)
    ((paths.pull l).get (i := fun i ↦ i.2) j)

end GroupOptimization.DeltaModularIP.Shared.Flow.Tables

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Tables.Instance

open Finset Matrix GainGraphs GroupSFM GroupSFM.Machine FlowPrivate Terminals ResiduePatterns
open scoped Classical
open TrimodularIP.Margin GroupConstrainedIP Certificates

namespace Board

variable {G : Type} [AddCommGroup G] {g n r D P M B N : ℕ} {J : Instance G}

variable {Ω : Type} {F : Env Ω} {e : Fin g ≃ G} {K : Ω → Instance G}
    {y z : ∀ i, (K i).Word} {A : ∀ i, Atlas (K i).n G} {t b : Ω → ℚ}
    {X Y : ∀ i, Finset (State (Fin (K i).n))}

open Atlas.Code

theorem subsetCode {n : Ω → ℕ} {X Y : ∀ i, Finset (State (Fin (n i)))}
    (x : SP F (fun i ↦ (Atlas.number (n i)).bits (X i)))
    (y : SP F (fun i ↦ (Atlas.number (n i)).bits (Y i))) :
    SP F (fun i ↦ .bit (decide (X i ⊆ Y i))) := by
  refine (x.len.all (R := fun i k ↦ (Atlas.number (n i)).e k ∈ X i →
      (Atlas.number (n i)).e k ∈ Y i) ?_).iff fun i ↦ ?_
  · intro _ l j
    exact (readBit (j := fun i ↦ i.2) (x.pull l) j).imp
      (readBit (j := fun i ↦ i.2) (y.pull l) j)
  exact ⟨fun h v hv ↦ by
    obtain ⟨k,rfl⟩ := (Atlas.number (n i)).e.surjective v
    exact h k hv,fun h _ hv ↦ h hv⟩

omit [AddCommGroup G] in
theorem edgeCode (data : SP F (fun i ↦ (A i).input e))
    (x : SP F (fun i ↦ (Atlas.number (K i).n).bits (X i)))
    (y : SP F (fun i ↦ (Atlas.number (K i).n).bits (Y i)))
    (hx : ∀ i, X i ∈ Set.range (A i).state) (hy : ∀ i, Y i ∈ Set.range (A i).state) :
    SP F (fun i ↦ .bit (decide ((A i).Edge (X i) (Y i)))) := by
  have xy := difference x y
  have close := x.len.any (R := fun i k ↦ centers (A i) (X i \ Y i) k) ?_
  · refine (((subsetCode y x).conj (subsetCode x y).neg).conj close).iff fun i ↦ ?_
    rw [Atlas.Edge,and_iff_right (hx i),and_iff_right (hy i)]
    exact and_congr Iff.rfl ⟨fun ⟨k,h⟩ ↦ ⟨_,h⟩,hasCenter⟩
  intro _ l j
  have row := (data.snd.snd.fst.pull l).get (i := fun i ↦ i.2) j
  exact (subsetCode (Y := fun i : Steps (fun i ↦ (Atlas.number (K i).n).n) ↦ (A i.1).close ((Atlas.number (K i.1).n).e i.2))
    (xy.pull l) row).iff fun _ ↦ Iff.rfl

theorem rareCode (H : AddSubgroup G) (data : SP F (fun i ↦ (K i).input e))
    (time : SP F (fun i ↦ .rat (t i))) :
    SP F (fun i ↦ .mask ((K i).rare H (t i))) := by
  refine data.fst.snd.len.mask fun _ l j ↦ ?_
  have row := (data.fst.snd.pull l).get (i := fun i ↦ i.2) j
  have old := row.get (i := fun i ↦ (K i.1).x i.2) ((data.snd.fst.pull l).get (i := fun i ↦ i.2) j)
  let T := Steps fun i ↦ (K i).s
  refine (row.len.any (R := fun (i : T) k ↦ (K i.1).move i.2 k = 0 ∧
    (K i.1).shift i.2 k ∉ H ∧
    (((K i.1).q.scale * (((K i.1).T i.2).c k - ((K i.1).T i.2).c ((K i.1).x i.2)) : ℤ) : ℚ) ≤ t i.1)
    ?_).iff fun _ ↦ by simp [rare]
  intro _ u k
  have now := (row.pull u).get (i := fun i ↦ i.2) k
  have gain := groupMap₂ e (· - ·) now.snd.fst (old.snd.fst.pull u)
  have loss := (data.snd.snd.fst.fst.fst.pull (u.trans l)).mulQ
    (now.snd.snd.subQ (old.snd.snd.pull u))
  have eq := now.fst.heightsEq (old.fst.pull u)
  exact (eq.conj ((Limit.memberCode H gain).neg.conj (loss.leQ (time.pull (u.trans l))))).iff
    fun i ↦ by simp [move,shift,sub_eq_zero]

end Board

end GroupOptimization.DeltaModularIP.Shared.Flow.Tables.Instance

end

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Tables.Instance

open Finset Matrix GainGraphs GroupSFM GroupSFM.Machine FlowPrivate Terminals ResiduePatterns
open scoped Classical
open TrimodularIP.Margin GroupConstrainedIP Certificates

namespace Board

variable {G : Type} [AddCommGroup G] {g n r D P M B N : ℕ} {J : Instance G}

variable {Ω : Type} {F : Env Ω} {e : Fin g ≃ G} {K : Ω → Instance G}
    {y z : ∀ i, (K i).Word} {A : ∀ i, Atlas (K i).n G} {t b : Ω → ℚ}
    {X Y : ∀ i, Finset (State (Fin (K i).n))}

omit [AddCommGroup G] in
theorem effectCode (data : SP F (fun i ↦ (K i).input e))
    (key : SP F (fun i ↦ (K i).keys (y i))) :
    SP F (fun i ↦ .integerVector ((K i).effect (y i))) := by
  have old := Partition.totalCode (w := fun i ↦ (K i).x) data data.snd.fst
  have new := Partition.totalCode (w := y) data key
  refine old.len.vector fun _ l j ↦ ?_
  exact (((new.pull l).entry j).subQ ((old.pull l).entry j)).congr
    fun _ ↦ by simp [effect_eq]

theorem netCode (hs : ∀ i, F.oracle i = silent) (data : SP F (fun i ↦ (K i).input e))
    (key : SP F (fun i ↦ (K i).keys (y i))) :
    ISP F (fun i ↦ .groupIndex e ((K i).net (y i))) := by
  have label : SP F (fun i ↦ .labels e (fun j ↦ (K i).shift j (y i j))) := by
    refine key.len.vec fun _ l j ↦ ?_
    have row := (data.fst.snd.pull l).get (i := fun i ↦ i.2) j
    have a := (key.pull l).get (i := fun i ↦ i.2) j
    have b := (data.snd.fst.pull l).get (i := fun i ↦ i.2) j
    exact groupMap₂ e (· - ·) (row.get (i := fun i ↦ y i.1 i.2) a).snd.fst
      (row.get (i := fun i ↦ (K i.1).x i.2) b).snd.fst
  have one : SP F (fun i ↦ .integerVector (fun _ : Fin (K i).s ↦ (1 : ℤ))) :=
    key.len.vector fun E _ _ ↦ (Run.oneQ E).congr fun _ ↦ by simp
  exact (Limit.evalCode hs label one).congr fun _ ↦ by simp [net]

end Board

end GroupOptimization.DeltaModularIP.Shared.Flow.Tables.Instance

end

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Tables.Instance

open Finset Matrix GainGraphs GroupSFM GroupSFM.Machine FlowPrivate Terminals ResiduePatterns
open scoped Classical
open TrimodularIP.Margin GroupConstrainedIP Certificates

namespace Board

variable {G : Type} [AddCommGroup G] {g n r D P M B N : ℕ} {J : Instance G}

def input (e : Fin g ≃ G) (w : J.Trial) : Value :=
  .pair (.pair ((Atlas.number J.n).bits w.X) ((Atlas.number J.n).bits w.Y))
    (.pair (J.keys w.p) (.pair (.groupIndex e w.a) (.groupIndex e w.b)))

variable {Ω : Type} {F : Env Ω} {e : Fin g ≃ G} {K : Ω → Instance G}
    {y z : ∀ i, (K i).Word} {A : ∀ i, Atlas (K i).n G} {t b : Ω → ℚ}
    {X Y : ∀ i, Finset (State (Fin (K i).n))}
    {W : ∀ i, (K i).Trial} {τ : Ω → ℚ} {d : ∀ i, (K i).Word}

omit [AddCommGroup G] in
theorem pastCode (data : SP F (fun i ↦ (K i).input e))
    (x : SP F (fun i ↦ (Atlas.number (K i).n).bits (X i))) :
    SP F (fun i ↦ .mask (past (X i))) := by
  refine data.snd.snd.fst.fst.snd.len.mask fun _ l j ↦ ?_
  have a := Atlas.Code.test (x.pull l) (v := fun i ↦ i.2) j false
  have b := Atlas.Code.test (x.pull l) (v := fun i ↦ i.2) j true
  exact (a.conj b).neg.iff fun _ ↦ by simp [past,pending,Bool.forall_bool]

omit [AddCommGroup G] in
theorem paidCode {j : ∀ i, Fin (K i).s} (data : SP F (fun i ↦ (K i).input e))
    (x : SP F (fun i ↦ (Atlas.number (K i).n).bits (X i)))
    (key : SP F (fun i ↦ .idx (j i).val)) :
    SP F (fun i ↦ .bit (decide ((K i).paid (X i) (j i)))) := by
  have a := Partition.slotCode (P := fun i ↦ (K i).A (j i))
    (data.fst.fst.get (i := j) key) (pastCode data x)
  exact ((Run.const F 2).le a.card).iff fun _ ↦ Iff.rfl

omit [AddCommGroup G] in
theorem payCode (data : SP F (fun i ↦ (K i).input e))
    (arg : SP F (fun i ↦ input e (W i))) :
    SP F (fun i ↦ .vec (K i).s fun j ↦ .bit (decide ((K i).payNow (W i).X (W i).Y j))) := by
  refine data.snd.fst.len.vec fun _ l j ↦ ?_
  have x := paidCode (K := fun i : Steps (fun i ↦ (K i).s) ↦ K i.1)
    (j := fun i ↦ i.2) (data.pull l) (arg.fst.fst.pull l) j
  have y := paidCode (K := fun i : Steps (fun i ↦ (K i).s) ↦ K i.1)
    (j := fun i ↦ i.2) (data.pull l) (arg.fst.snd.pull l) j
  exact (x.neg.conj y).iff fun _ ↦ Iff.rfl

omit [AddCommGroup G] in
theorem tokenCode (data : SP F (fun i ↦ (K i).input e))
    (arg : SP F (fun i ↦ input e (W i))) :
    SP F (fun i ↦ (K i).keys ((K i).token (W i).X (W i).Y (W i).p)) := by
  have pay := payCode data arg
  refine data.snd.fst.len.vec fun _ l j ↦ ?_
  have test := (pay.pull l).get (i := fun i ↦ i.2) j
  have p := (arg.snd.fst.pull l).get (i := fun i ↦ i.2) j
  have x := (data.snd.fst.pull l).get (i := fun i ↦ i.2) j
  exact (test.ite p x).congr fun i ↦ by unfold token; split <;> rfl

theorem liveCode (H : AddSubgroup G) (data : SP F (fun i ↦ (K i).input e))
    (arg : SP F (fun i ↦ input e (W i))) (time : SP F (fun i ↦ .rat (τ i)))
    (keys : SP F (fun i ↦ (K i).keys (d i))) :
    SP F (fun i ↦ .mask ((W i).live (d i) H (τ i))) := by
  have pay := payCode data arg
  have rc := rareCode H data time
  refine keys.len.mask fun _ l j ↦ ?_
  have ok := (pay.pull l).get (i := fun i ↦ i.2) j
  have bad := (rc.pull l).mem (i := fun i ↦ i.2) j
  have p := (arg.snd.fst.pull l).get (i := fun i ↦ i.2) j
  have x := (data.snd.fst.pull l).get (i := fun i ↦ i.2) j
  have y := (keys.pull l).get (i := fun i ↦ i.2) j
  exact (bad.neg.conj ((y.eqFin x).conj ((p.eqFin x).conj ok))).iff
    fun _ ↦ by simp [Trial.live]

omit [AddCommGroup G] in
theorem demandCode (data : SP F (fun i ↦ (K i).input e))
    (arg : SP F (fun i ↦ input e (W i))) (keys : SP F (fun i ↦ (K i).keys (d i))) :
    SP F (fun i ↦ .integerVector ((W i).demand (d i))) := by
  have x := pastCode data arg.fst.fst
  have y := pastCode data arg.fst.snd
  have a := effectCode data keys
  have b := effectCode data arg.snd.fst
  refine x.len.vector fun E l j ↦ ?_
  have test := ((x.pull l).mem (i := fun i ↦ i.2) j).neg.conj ((y.pull l).mem (i := fun i ↦ i.2) j)
  have expr := (((a.pull l).entry j).addQ ((b.pull l).entry j)).negQ
  exact (test.iteQ expr (Run.zeroQ E)).congr fun i ↦ by
    simp [Trial.demand,past,newAt,effect]

theorem targetCode (hs : ∀ i, F.oracle i = silent)
    (data : SP F (fun i ↦ (K i).input e)) (arg : SP F (fun i ↦ input e (W i))) :
    ISP F (fun i ↦ .groupIndex e (W i).target) := by
  have z := groupMap₂ e (· - ·) arg.snd.snd.snd arg.snd.snd.fst
  refine (netCode hs data (tokenCode data arg)).share hs fun _ l m ↦ ?_
  exact (groupMap₂ e (· - ·) (z.pull l) m).integer (l.silent hs)

end Board

end GroupOptimization.DeltaModularIP.Shared.Flow.Tables.Instance

end

/-! # Polynomially many guesses for the positive excess -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Tables.Long

open Finset GroupSFM GroupSFM.Machine FlowPrivate Terminals ResiduePatterns
open scoped Classical
open TrimodularIP.Margin GroupConstrainedIP Certificates

variable {G : Type} [AddCommGroup G] {g r : ℕ} {J : Instance G}
    {Ω : Type} {E : Env Ω} {src : Ω → Value} {e : Fin g ≃ G} {K : Ω → Instance G}

open Terrain.Sorted.Farm Graphic.Grid Flow.Tables.Instance

theorem multiple {s : ℕ} {z w : ℤ} (pos : 0 < z) (top : z ≤ s * w) (small : w ≤ 2*z) :
    ∃ k : Fin s, z ≤ (k.val + 1 : ℤ) * w ∧ (k.val + 1 : ℤ) * w ≤ 4 * z := by
  have ex : ∃ i : ℕ, z ≤ i * w := ⟨s,top⟩
  have h := Nat.find_spec ex
  have b := Nat.find_min' ex top
  generalize eq : Nat.find ex = j at h b
  cases j with
  | zero => simp at h; omega
  | succ l =>
    have prev : ¬ z ≤ l * w := Nat.find_min ex (show l < Nat.find ex by omega)
    refine ⟨⟨l,by omega⟩,by simpa using h,?_⟩
    change (l+1 : ℤ) * w ≤ _
    rw [add_mul,one_mul]
    omega

def count (J : Instance G) := (blocks (Atlas.widths J)).n * J.s

def time (J : Instance G) (j : Fin (count J)) : ℤ :=
  let a := (blocks (Atlas.widths J)).e (row j)
  max 1 (((col j).val + 1 : ℤ) * J.weight a.1 a.2)

omit [AddCommGroup G] in
theorem time_pos (J : Instance G) (j : Fin (count J)) : 0 < time J j :=
  lt_of_lt_of_le (by decide : (0:ℤ) < 1) (le_max_left ..)

theorem guesses (ok : J.Ready r) {y : J.Word} (opt : J.optimal y)
    (large : 2 * J.q.R ≤ J.excess y) :
    ∃ j, J.excess y ≤ time J j ∧ time J j ≤ 4 * J.excess y := by
  let w := fun i ↦ J.weight i (y i)
  have nn (i) : 0 ≤ w i := weight_nonneg ok _ _
  have pos := ok.gap y opt.1
  have bal : J.effect y = 0 := by rw [effect_eq,opt.1.1,sub_self]
  have cost : ∑ i, w i = J.excess y + 2 * J.q.R := by
    simp only [w,Instance.weight,sum_add_distrib,← Finset.mul_sum,ok.quoted.budget]
    rw [← expense_eq bal]
    rfl
  have lb : J.excess y ≤ ∑ i, w i := by have := budget_nonneg ok; omega
  have nonempty : (univ : Finset (Fin J.s)).Nonempty := by
    by_contra bad
    rw [not_nonempty_iff_eq_empty.mp bad,sum_empty] at lb
    omega
  obtain ⟨i,hi,big⟩ := exists_max_image univ w nonempty
  have le := single_le_sum (s := univ) (f := w) (fun j _ ↦ nn j) hi
  have top : J.excess y ≤ J.s * w i :=
    lb.trans (by simpa using sum_le_sum big)
  obtain ⟨k,h,b⟩ := multiple pos top (show w i ≤ 2 * J.excess y by omega)
  let v : Index (Atlas.widths J) := ⟨i,y i⟩
  refine ⟨Graphic.Grid.pack ((blocks (Atlas.widths J)).e.symm v) k,?_⟩
  unfold time
  rw [row_pack,col_pack,Equiv.apply_symm_apply]
  exact ⟨h.trans (le_max_right ..),max_le (by omega) b⟩

open private locate from GroupOptimization.DeltaModularIP.Shared.Terrain.FarmRound

omit [AddCommGroup G] in
theorem timeCode (data : SP E (fun i ↦ (K i).input e)) :
    SP E (fun i ↦ .integerVector (time (K i))) := by
  have w := Atlas.widthsCode data
  have len := totalCode w
  refine (len.mul w.len).vector fun D l j ↦ ?_
  have p := (len.pull l).gridRow (w.len.pull l) j
  have q := (w.len.pull l).unpackVertex (len.pull l) j
  obtain ⟨a,b⟩ := locate (t := fun i ↦ row i.2) (w.pull l) p
  have z := Limit.weightCode (K := fun i : Steps (fun i ↦ count (K i)) ↦ K i.1)
    (data.pull l) a b
  exact ((Run.oneQ D).maxQ ((q.castQ.addQ (Run.oneQ D)).mulQ z)).congr
    fun _ ↦ by simp [time]; rfl

end GroupOptimization.DeltaModularIP.Shared.Flow.Tables.Long

end
