import GeneralDeltaChallenges.MosaicCone
import GeneralDeltaIP.GridRead.Results

/-! # A nine-edge minor of the cone over a two-by-two grid -/

namespace GroupOptimization.GeneralDeltaIP.Mosaic

open Grid Binary Prune Relations Function Replication

theorem cone_minor {m n : ℕ} (le : m ≤ n) : HasMinor (cone n) (cone m) := by
  let a := Fin.castLE le
  let b := Fin.castLE (Nat.succ_le_succ le)
  have ia : Injective a := fun _ _ eq ↦ Fin.ext (congrArg (Fin.val (n := n)) eq)
  have ib : Injective b := fun _ _ eq ↦ Fin.ext (congrArg (Fin.val (n := n+1)) eq)
  let v : Vertex m → Vertex n := Prod.map b b
  let e : Edge m → Edge n := Sum.map (Prod.map a b) (Prod.map b a)
  let f := Sum.map e v
  have iv : Injective v := ib.prodMap ib
  have inj : Injective f := ((ia.prodMap ib).sumMap (ib.prodMap ia)).sumMap iv
  have read_edge (p : Bits (Vertex n)) :
      read (ZMod 2) f (rays n p) = rays m (p ∘ v) := by
    funext i
    rcases i with (_|_)|_ <;> rfl
  have eq : copies (cone n) f = cone m := by
    ext x
    constructor
    · rintro ⟨_,⟨p,rfl⟩,rfl⟩
      exact ⟨_,(read_edge p).symm⟩
    rintro ⟨p,rfl⟩
    have ext : extend v p 0 ∘ v = p := funext (iv.extend_apply p 0)
    exact ⟨_,⟨extend v p 0,rfl⟩,by rw [read_edge,ext]⟩
  rw [← eq]
  exact (Minor.refl (U := cone n)).has.read_inj inj

namespace Contraction

/-- Contract both horizontal edges in each of the two outer rows. -/
def pins : Set (Cone 2) := {e | ∃ i j, i ≠ 1 ∧ e = .inl (.inr (i,j))}

def label (e : Nine) : Cone 2 :=
  Fin.cases (.inr (1,e.2)) (fun i ↦ .inl (.inl (i,e.2))) e.1

theorem inj : Injective label := by
  rintro ⟨i,j⟩ ⟨k,l⟩
  cases i using Fin.cases <;> cases k using Fin.cases <;> simp [label]

theorem off (e : Nine) : label e ∉ pins := by
  obtain ⟨i,j⟩ := e
  rintro ⟨u,v,_,eq⟩
  cases i using Fin.cases <;> simp [label] at eq

def prices (p : Bits (Vertex 2)) : Bits (Fin 2 ⊕ Fin 3) :=
  Sum.elim ![p (0,0),p (2,0)] (fun j ↦ p (1,j))

theorem read_prices (p : Bits (Vertex 2)) (pin : ∀ e ∈ pins, rays 2 p e = 0) :
    rays 2 p ∘ label = across (prices p) := by
  have flat (i : Fin 3) (hi : i ≠ 1) (j : Fin 3) : p (i,j) = p (i,0) := by
    have step (k : Fin 2) : p (i,k.castSucc) = p (i,k.succ) :=
      sub_eq_zero.mp (pin _ ⟨i,k,hi,rfl⟩)
    fin_cases j
    · rfl
    · exact (step 0).symm
    exact ((step 0).trans (step 1)).symm
  funext ⟨i,j⟩
  fin_cases i
  · exact (sub_zero (p (1,j))).symm
  · change p (0,j) - p (1,j) = p (1,j) - p (0,0)
    rw [flat 0 (by decide)]
    exact (by decide : ∀ a b : ZMod 2, a - b = b - a) _ _
  change p (1,j) - p (2,j) = p (1,j) - p (2,0)
  rw [flat 2 (by decide)]

theorem contract : HasMinor (cone 2) nine := by
  refine (readMinor _ _).mpr ⟨pins,label,inj,off,?_⟩
  ext x
  rw [mem_pinRead]
  constructor
  · rintro ⟨_,⟨p,rfl⟩,pin,rfl⟩
    exact ⟨_,(read_prices p pin).symm⟩
  rintro ⟨y,rfl⟩
  let p : Bits (Vertex 2) := fun v ↦ ![y (.inl 0),y (.inr v.2),y (.inl 1)] v.1
  have pin : ∀ e ∈ pins, rays 2 p e = 0 := by
    rintro _ ⟨i,j,ne,rfl⟩
    change p (i,j.castSucc) - p (i,j.succ) = 0
    fin_cases i <;> simp [p] at ne ⊢
  have eq : prices p = y := by
    funext i
    rcases i with i|j
    · fin_cases i <;> rfl
    rfl
  exact ⟨_,⟨p,rfl⟩,pin,(read_prices p pin).trans (congrArg across eq)⟩

end Contraction

theorem nineMinor : NineMinor := fun _ le ↦ (cone_minor le).trans Contraction.contract

end GroupOptimization.GeneralDeltaIP.Mosaic
