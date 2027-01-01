import GeneralDeltaIP.AstraStars.Recode

/-! # The two tests on the kernel agree with the opposite canonical chart -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Stars.Expose

open GroupSFM.Machine Binary PortChart Paper.S4 Paper.S4.Center
open Paper.S4.Pruning (Tree)
open scoped Classical

variable {e n m k : ℕ}

open Matrix BinaryCode

namespace Recode

variable {D U : Tables e}

def signal (D : Tables e) : (Fin e → Bin) →ₗ[Bin] Triple where
  toFun z := D.word (D.pair 1 0 ⬝ᵥ z) (D.pair 0 1 ⬝ᵥ z)
  map_add' x y := by
    ext i
    fin_cases i <;> simp [Tables.word,dotProduct_add] <;> split <;> abel
  map_smul' c x := by
    ext i
    fin_cases i <;> simp [Tables.word,dotProduct_smul,mul_add]

def kernel (D : Tables e) (z : Fin e → Bin) (s : Triple) :=
  ∀ x a, D.wing.reads x a → x ⬝ᵥ z + a ⬝ᵥ s = 0

theorem pair_mem (d : D.Certified) (s t : Bin) : D.pair s t ∈ space D.P :=
  (D.project_iff d _).mpr ⟨s,t,by rw [sub_self]; exact Submodule.zero_mem _⟩

theorem dual_row (d : D.Certified) (z : Fin e → Bin) (s : Triple) :
    kernel D z s ↔ z ∈ dual (space D.Q) ∧ signal D z = zeta D.d s := by
  have zero : ∀ a b : Bin, a + b = 0 ↔ a = b := by decide
  constructor
  · intro h
    refine ⟨mem_dual.mpr fun x hx ↦ ?_,?_⟩
    · have r := h x 0 ((D.reads_iff d _ _).mpr ⟨(taggedRank _ _ d).1 hx,D.zero hx⟩)
      rwa [zero_dotProduct,add_zero] at r
    have read (a b : Bin) : D.pair a b ⬝ᵥ z = D.word a b ⬝ᵥ s :=
      (zero _ _).mp (h _ _ ((D.reads_iff d _ _).mpr ⟨pair_mem d a b,D.read_pair d a b⟩))
    change D.word (D.pair 1 0 ⬝ᵥ z) (D.pair 0 1 ⬝ᵥ z) = _
    rw [read,read]
    exact tests _ (D.width d) _
  rintro ⟨hz,eq⟩ x a hx
  obtain ⟨hp,rfl⟩ := (D.reads_iff d _ _).mp hx
  obtain ⟨l,r,hr⟩ := (D.project_iff d x).mp hp
  have pair := mem_dual.mp hz _ hr
  rw [sub_dotProduct,sub_eq_zero] at pair
  rw [zero,pair,D.read_eq d hr,port_pair _ (D.width d) _ _ (D.permitted _ _),← eq]
  rw [← D.normalize l r]
  have coord {a b : Bin} : D.pair a b ⬝ᵥ z =
      a * (D.pair 1 0 ⬝ᵥ z) + b * (D.pair 0 1 ⬝ᵥ z) := by
    simp [Tables.pair,add_dotProduct,smul_dotProduct]
  rw [coord]
  simp [Tables.word,signal]
  split_ifs <;> simp

theorem signal_zero (d : D.Certified) (z : Fin e → Bin) (hz : z ∈ dual (space D.Q)) :
    signal D z = 0 ↔ z ∈ dual (space D.P) := by
  constructor
  · intro eq
    have h := (dual_row d z 0).mpr ⟨hz,by rw [eq]; ext i; fin_cases i <;>
      simp [zeta] <;> split_ifs <;> rfl⟩
    apply mem_dual.mpr
    intro x hx
    simpa using h x _ ((D.reads_iff d _ _).mpr ⟨hx,rfl⟩)
  intro h
  change D.word (D.pair 1 0 ⬝ᵥ z) (D.pair 0 1 ⬝ᵥ z) = 0
  rw [mem_dual.mp h _ (pair_mem d _ _),mem_dual.mp h _ (pair_mem d _ _)]
  ext i
  fin_cases i <;> simp [Tables.word]

theorem permutation (d : D.Certified) (u : U.Certified)
    (eq : U.d = D.d) (p : space U.P = dual (space D.Q)) (q : space U.Q = dual (space D.P)) :
    ∃ π : Equiv.Perm (Fin 3), (D.d ≤ 1 → π = Equiv.refl _) ∧
      ∀ z ∈ space U.P, signal D z ∘ π = U.reading z := by
  let x := U.pair 1 0
  let y := U.pair 0 1
  have hx : x ∈ space U.P := pair_mem u 1 0
  have hy : y ∈ space U.P := pair_mem u 0 1
  have test (z) (hz : z ∈ space U.P) : signal D z = 0 ↔ U.reading z = 0 := by
    rw [signal_zero d z (p ▸ hz),← q,U.kernel_iff u,and_iff_right hz]
  have ax : U.reading x = word D.d 1 0 := by rw [U.read_pair u]; exact eq ▸ rfl
  have ay : U.reading y = word D.d 0 1 := by rw [U.read_pair u]; exact eq ▸ rfl
  have ne := test _ ((space U.P).sub_mem hx hy)
  rw [map_sub,map_sub,sub_eq_zero,sub_eq_zero,ax,ay] at ne
  obtain ⟨π,hπ,b,c⟩ := align (D.width d) (signal D x) (signal D y)
    (D.permitted _ _) (D.permitted _ _) ((test x hx).trans (by rw [ax]))
    ((test y hy).trans (by rw [ay])) ne
  rw [← ax] at b
  rw [← ay] at c
  refine ⟨π,hπ,fun z hz ↦ ?_⟩
  obtain ⟨s,t,ht⟩ := (U.project_iff u _).mp hz
  have cut : U.pair s t = s • x + t • y := by simp [x,y,Tables.pair]
  have r := U.zero ht
  have w := (test _ ((space U.P).sub_mem hz (pair_mem u s t))).mpr r
  rw [map_sub,sub_eq_zero,cut,map_add,map_smul,map_smul] at r w
  rw [r,w,← b,← c]
  rfl


theorem reverse {X : Finset (Fin n)} {W : DisplayTree.Space n}
    {D U : Tables X.card}
    (d : D.Presents (X := X) W) (u : U.Presents (X := X) (dual W)) :
    recodes D.wing U.wing := by
  have size : U.d = D.d := by rw [u.rank,d.rank,cutOrder_dual]
  have p : space U.P = dual (space D.Q) := by
    rw [u.project_eq,d.section_eq]
    change _ = dual (Replication.copies (sectionSpace W (↑X)) (X.orderIsoOfFin rfl).toEquiv)
    rw [PartialDevice.dual_copies_equiv,dual_sectionSpace]
    rfl
  have q : space U.Q = dual (space D.P) := by
    rw [u.section_eq,d.project_eq]
    change _ = dual (Replication.copies (Binary.project W (↑X)) (X.orderIsoOfFin rfl).toEquiv)
    rw [PartialDevice.dual_copies_equiv,dual_project]
    rfl
  obtain ⟨π,hπ,values⟩ := permutation d.cert u.cert size p q
  refine ⟨π,hπ,fun z t ↦ ?_⟩
  rw [U.reads_iff u.cert]
  constructor
  · rintro ⟨hz,rfl⟩
    let a := D.pair 1 0 ⬝ᵥ z
    let b := D.pair 0 1 ⬝ᵥ z
    have eq : signal D z = zeta D.d ![a,b,0] := by
      change word D.d a b = _
      have le := D.width d.cert
      ext i
      interval_cases D.d <;> fin_cases i <;> simp [word,zeta]
    exact ⟨![a,b,0],(dual_row d.cert z _).mpr ⟨p ▸ hz,eq⟩,
      (congrArg (fun y ↦ y ∘ π) eq.symm).trans (values z hz)⟩
  rintro ⟨s,ker,rfl⟩
  obtain ⟨hz,eq⟩ := (dual_row d.cert z s).mp ker
  rw [← p] at hz
  exact ⟨hz,(values z hz).symm.trans (congrArg (fun y ↦ y ∘ π) eq)⟩

theorem all {A : Tree n m k} {u} {F G : Family A u} {W : DisplayTree.Space n}
    (d : sound A u F W) (c : sound A u G (dual W)) :
    reversed A u (bundled A u G) W :=
  fun j inc ↦ ⟨_,(d j inc).valid,reverse (d j inc) (c j inc)⟩

end Recode

end GroupOptimization.GeneralDeltaIP.Astra.Stars.Expose
