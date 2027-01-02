import GroupOptimization.DeltaModularIP.Shared.Terminals.FactorCases
import GroupOptimization.DeltaModularIP.Shared.Terminals.PriceProducts
import GroupOptimization.DeltaModularIP.Shared.Terrain.FarmRound

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Terrain.Sorted

open Matrix Gain Terminals PortMap GroupSFM GroupSFM.Machine
open scoped Classical

variable {n t f q : ℕ} {S : Shore.Family n} {p : Fin n → ℕ}
    {D : Boards (Shore.Domain S) p} {F : PortMap.Panel n (n*3) f}
    {A : Matrix (Fin (n*3)) (Fin t) ℤ} {P : Fin n → Placement t}

open Finset PortMinor
open private back_eq from GroupOptimization.DeltaModularIP.Shared.PortMap.PortPanelCode

theorem panelBijective (part : Shore.Partition S) :
    Function.Bijective (fun j : Σ i, Shore.Domain S i ↦ Shore.label S j.1 j.2) := by
  have h := Shore.columns S part
  constructor
  · exact fun _ _ eq ↦ Sum.inl.inj (h.1 (a₁ := Sum.inl _) (a₂ := Sum.inl _) eq)
  intro j
  obtain ⟨a|a,eq⟩ := h.2 j
  · exact ⟨a,eq⟩
  exact a.elim

namespace SiteProof

variable {e : Fin n ≃ Shore.Cells S}

private theorem chosen (he : ⇑e.symm = Shore.physical S) (i : Fin n) (j : Shore.Domain S i) :
    e (Shore.label S i j) = .inl ⟨i,j⟩ := by
  have eq := e.apply_symm_apply (.inl ⟨i,j⟩)
  rw [he] at eq
  exact eq

private theorem privateEntry (he : ⇑e.symm = Shore.physical S)
    {ρ : Fin f ≃ Rows p} (hρ : F.M = (privateMat (base D) Empty).submatrix ρ e)
    (v : Fin f → ℝ) (i : Fin n) (j : Shore.Domain S i) :
    ((realMatrix F.M)ᵀ *ᵥ v) (Shore.label S i j) =
      ((realMatrix (D i).T)ᵀ *ᵥ (fun k ↦ v (ρ.symm ⟨i,k⟩))) j := by
  simp only [mulVec,dotProduct,transpose_apply,realMatrix,map_apply,hρ,submatrix_apply,chosen he]
  rw [← Equiv.sum_comp ρ.symm,Fintype.sum_sigma,sum_eq_single i]
  · simp [privateMat,base]
  · intro l _ ne
    simp [privateMat,ne]
  simp

theorem privateImage (he : ⇑e.symm = Shore.physical S)
    (hm : panelMatches D (Shore.ports n) e F) (w : Fin n → ℤ) :
    (∃ v, (realMatrix F.M)ᵀ *ᵥ v = realGain w) ↔
      ∀ i, ∃ u, (realMatrix (D i).T)ᵀ *ᵥ u = realGain (w ∘ Shore.label S i) := by
  obtain ⟨ρ,hρ⟩ := hm.1
  constructor
  · rintro ⟨v,eq⟩ i
    exact ⟨fun k ↦ v (ρ.symm ⟨i,k⟩), funext fun j ↦
      (privateEntry he hρ v i j).symm.trans (congrFun eq _)⟩
  intro h
  choose u hu using h
  let v (j) := u (ρ j).1 (ρ j).2
  refine ⟨v,?_⟩
  funext j
  obtain ⟨⟨i,k⟩ | b,hb⟩ := e.symm.surjective j
  · rw [he] at hb
    change Shore.label S i k = j at hb
    subst j
    rw [privateEntry he hρ]
    have eq : (fun l ↦ v (ρ.symm ⟨i,l⟩)) = u i := by
      funext l
      exact congrArg (fun r : Rows p ↦ u r.1 r.2) (ρ.apply_symm_apply ⟨i,l⟩)
    rw [eq]
    exact congrFun (hu i) k
  exact b.elim

theorem pin_dot (P : Placement t) (h : Fin t → ℤ) (j : Fin 3) :
    Terminals.pin (P j) ⬝ᵥ h = place P h j := by
  unfold place
  cases P j with
  | none => simp [Terminals.pin]
  | some a =>
    rcases a with ⟨i,b⟩
    cases b <;> simp [Terminals.pin,Gain.Reading.unit,dotProduct,Stable.Box.act]

private theorem backEntry (he : ⇑e.symm = Shore.physical S)
    (hm : panelMatches D (Shore.ports n) e F) (h : Fin t → ℤ) (i) (j : Shore.Domain S i) :
    ((F.back A)ᵀ *ᵥ h) (Shore.label S i j) =
      (rows A i 0 ⬝ᵥ h) * (D i).a j + (rows A i 1 ⬝ᵥ h) * (D i).b j := by
  rw [back_eq hm A 0]
  simp only [mulVec,dotProduct,transpose_apply,submatrix_apply,chosen he,PortLinks.expand,
    Matrix.of_apply,Sum.elim_inl,parts,rows,id_eq,add_mul,sum_add_distrib,sum_mul]
  congr 1 <;> exact sum_congr rfl fun l _ ↦ by ring

theorem difference (he : ⇑e.symm = Shore.physical S)
    (hm : panelMatches D (Shore.ports n) e F) (placed : ∀ i, Placed (rows A i) (P i))
    (x z : Fin n → ℤ) (h : Fin t → ℤ) (i : Fin n) :
    (x - z - (F.back A)ᵀ *ᵥ h) ∘ Shore.label S i =
      x ∘ Shore.label S i - shift (D i).a (D i).b (z ∘ Shore.label S i) 1 (place (P i) h) := by
  funext j
  simp only [Function.comp_apply,Pi.sub_apply,backEntry he hm,← (placed i).first,
    ← (placed i).second,sub_dotProduct,pin_dot,shift,Nat.cast_one,one_smul,Pi.add_apply,
    Pi.smul_apply,smul_eq_mul]
  ring

end SiteProof

theorem accepts_iff {e : Fin n ≃ Shore.Cells S} (part : Shore.Partition S)
    (he : ⇑e.symm = Shore.physical S) (hm : panelMatches D (Shore.ports n) e F)
    (placed : ∀ i, Placed (rows A i) (P i)) (I : Gain.Box n) (z c x : Fin n → ℤ) (h : Fin t → ℤ) :
    (panelFarm S D P z I c).accepts h (fun i ↦ x ∘ Shore.label S i) ↔
      I.Contains x ∧ ∃ v, (realMatrix F.M)ᵀ *ᵥ v = realGain (x - z - (F.back A)ᵀ *ᵥ h) := by
  rw [SiteProof.privateImage he hm]
  simp only [SiteProof.difference he hm placed]
  constructor
  · intro ok
    refine ⟨fun j ↦ ?_,fun i ↦ (ok i).2⟩
    obtain ⟨⟨i,k⟩,rfl⟩ := (panelBijective part).2 j
    exact (ok i).1 k
  exact fun ⟨box,himage⟩ i ↦ ⟨fun j ↦ box (Shore.label S i j),himage i⟩

end GroupOptimization.DeltaModularIP.Shared.Terrain.Sorted

end

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Terrain.Sorted

open Matrix Gain Terminals PortMap GroupSFM GroupSFM.Machine
open scoped Classical

variable {n t f q : ℕ} {S : Shore.Family n} {p : Fin n → ℕ}
    {D : Boards (Shore.Domain S) p} {F : PortMap.Panel n (n*3) f}
    {A : Matrix (Fin (n*3)) (Fin t) ℤ} {P : Fin n → Placement t}

namespace Farm

def recover (U : Farm t n) (π : ∀ i, Fin (U.N i) → Fin n) (x : U.Word) (j : Fin n) : ℤ :=
  ∑ i, ∑ k, if π i k = j then x i k else 0

theorem parts_recover {U : Farm t n} {π : ∀ i, Fin (U.N i) → Fin n}
    (bij : Function.Bijective (fun j : Σ i, Fin (U.N i) ↦ π j.1 j.2)) (x : U.Word) :
    U.parts π (U.recover π x) = x := by
  funext i j
  change (∑ l, ∑ k, if π l k = π i j then x l k else 0) = _
  rw [← Fintype.sum_sigma' (fun l k ↦ if π l k = π i j then x l k else 0)]
  rw [Finset.sum_eq_single (⟨i,j⟩ : Σ a, Fin (U.N a))]
  · simp
  · intro a _ ne
    exact ite_eq_right (mt (@bij.1 a ⟨i,j⟩) ne)
  simp

end Farm

namespace SiteProof

private theorem sum_parts {G : Type} [AddCommMonoid G]
    (part : Shore.Partition S) (x : Fin n → G) :
    ∑ i, ∑ j, x (Shore.label S i j) = ∑ j, x j := by
  let e := Equiv.ofBijective _ (panelBijective part)
  rw [← Equiv.sum_comp e x,Fintype.sum_sigma]
  rfl

private theorem box_bound {I : Gain.Box n} {x : Fin n → ℤ} (hx : I.Contains x) :
    ∀ i, |x i| ≤ ((1 : ℕ) : ℤ) := by
  intro i
  have h := I.bounds i
  have g := hx i
  rw [abs_le]
  omega

theorem assigned {J : Base} {S : Shore.Family J.n} {p : Fin J.n → ℕ}
    {D : Boards (Shore.Domain S) p} {F : PortMap.Panel J.n (J.n*3) f}
    {A : Matrix (Fin (J.n*3)) (Fin t) ℤ} {P : Fin J.n → Placement t}
    {e : Fin J.n ≃ Shore.Cells S} {R : Matrix (Fin (t+f)) (Fin J.n) ℤ}
    (part : Shore.Partition S) (hv : ∀ i, (D i).Valid) (he : ⇑e.symm = Shore.physical S)
    (hm : panelMatches D (Shore.ports J.n) e F)
    (pack : Stable.Clause.Packing (Reading.physical A) q)
    (placed : ∀ i, Placed (rows A i) (P i))
    (ok : PanelInverse F A R) (space : Cap.rowSpace J.T = Cap.rowSpace (panelChart F A R).proj)
    (z : Fin J.n → ℤ) (offset : ∀ x, J.T *ᵥ x = J.f → (panelChart F A R).proj *ᵥ x = z)
    (I : Gain.Box J.n) (c : Fin J.n → ℤ) :
    Assigned q J I c (panelFarm S D P ((panelChart F A R).proj *ᵥ z) I c) (Shore.label S) := by
  let b := (panelChart F A R).proj *ᵥ z
  let U := panelFarm S D P b I c
  have eq (x) (hx : J.T *ᵥ x = J.f) : (panelChart F A R).proj *ᵥ x = b := by
    unfold b
    rw [← offset x hx, fixed ok]
  have bij : Function.Bijective (fun j : Σ i, Fin (U.N i) ↦ Shore.label S j.1 j.2) :=
    panelBijective part
  refine ⟨bij,fun i ↦ ⟨0,0,0,(hv i).model 0 0 (fun _ ↦ rfl) (fun _ ↦ rfl)⟩,
    ⟨A,pack,placed⟩,?_,?_,?_,?_,?_⟩
  · intro h y acc i
    let x := U.recover (Shore.label S) y
    have hy : U.parts (Shore.label S) x = y := Farm.parts_recover (U := U) bij y
    have use : U.accepts h (U.parts (Shore.label S) x) := by rw [hy]; exact acc
    obtain ⟨box,mem⟩ := (accepts_iff part he hm placed I b c x h).mp use
    rw [← (canonical ok (normalize ok z) mem).2]
    simpa [panelBound] using ok.bound (box_bound box) i
  · intro x box hx
    exact ⟨_,(accepts_iff part he hm placed I b c x _).mpr ⟨box,decompose x b (eq x hx)⟩⟩
  · rintro ⟨y,hy⟩ h x use
    obtain ⟨box,mem⟩ := (accepts_iff part he hm placed I b c x h).mp use
    have same := (canonical ok (normalize ok z) mem).1.trans (eq y hy).symm
    exact ⟨box,(equations space same).trans hy⟩
  · intro x
    have sum := sum_parts part (fun j ↦ (-c) j * x j)
    change _ = -(c ⬝ᵥ x)
    exact sum.trans (neg_dotProduct _ _)
  intro G _ γ x
  exact sum_parts part (fun j ↦ x j • γ j)

end SiteProof
end GroupOptimization.DeltaModularIP.Shared.Terrain.Sorted

end

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Terrain.Sorted

open Matrix Gain Terminals PortMap GroupSFM GroupSFM.Machine
open scoped Classical

variable {n t f q : ℕ} {S : Shore.Family n} {p : Fin n → ℕ}
    {D : Boards (Shore.Domain S) p} {F : PortMap.Panel n (n*3) f}
    {A : Matrix (Fin (n*3)) (Fin t) ℤ} {P : Fin n → Placement t}

open TrimodularIP.Margin GroupConstrainedIP Certificates

variable {Ω : Type} {E : Env Ω} {src : Ω → Value}
    {m a : Ω → ℕ} {U : ∀ i, Farm (a i) (m i)}
    {π : ∀ i j, Fin ((U i).N j) → Fin (m i)}
    {x : ∀ i, (U i).Word} {L : ∀ i, Labelling.{0} (m i)}

theorem Farm.recoverCode (keys : SP E (fun i ↦ (U i).indices (π i)))
    (data : SP E (fun i ↦ (U i).encode (x i))) :
    SP E (fun i ↦ .integerVector ((U i).recover (π i) (x i))) := by
  refine keys.len.vector fun _ l j ↦ ?_
  simp only [Farm.recover, Int.cast_sum]
  refine (keys.len.pull l).sumQ fun _ h i ↦ ?_
  have row := (keys.pull (h.trans l)).get (i := fun i ↦ i.2) i
  have word := (data.pull (h.trans l)).get (i := fun i ↦ i.2) i
  refine row.len.sumQ fun G e k ↦ ?_
  have index := (row.pull e).get (i := fun i ↦ i.2) k
  have same := index.eqFin (j.pull (e.trans h))
  refine (same.ite ((word.pull e).entry k) (Run.zeroQ G)).congr fun i ↦ ?_
  simp [apply_ite Value.rat]

theorem Farm.recoverBits (seed : BitData src (fun _ ↦ Seed.seed true))
    (keys : BitData src (fun i ↦ (U i).indices (π i)))
    (data : BitData src (fun i ↦ (U i).encode (x i))) :
    BitData src (fun i ↦ .integerVector ((U i).recover (π i) (x i))) :=
  bitData_iff.mpr (Binary.map (bitData_iff.mp seed)
    ((bitData_iff.mp keys).pair (bitData_iff.mp data)) fun _ h ↦
      Farm.recoverCode (U := U) (π := π) (x := x) h.fst h.snd)

theorem Farm.labelsCode (keys : SP E (fun i ↦ (U i).indices (π i)))
    (lab : SP E (fun i ↦ (L i).input)) :
    SP E (fun i ↦ .vec (m i) fun j ↦ .labels (L i).e ((U i).parts (π i) (L i).γ j)) := by
  refine keys.len.vec fun _ l j ↦ ?_
  have row := (keys.pull l).get (i := fun i ↦ i.2) j
  refine row.len.vec fun _ h k ↦ ?_
  have index := (row.pull h).get (i := fun i ↦ i.2) k
  exact (lab.snd.fst.pull (h.trans l)).get (i := fun i ↦ π i.1.1 i.1.2 i.2) index

end GroupOptimization.DeltaModularIP.Shared.Terrain.Sorted

end

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Terrain.Sorted

open Matrix Gain Terminals PortMap GroupSFM GroupSFM.Machine
open scoped Classical

variable {n t f q : ℕ} {S : Shore.Family n} {p : Fin n → ℕ}
    {D : Boards (Shore.Domain S) p} {F : PortMap.Panel n (n*3) f}
    {A : Matrix (Fin (n*3)) (Fin t) ℤ} {P : Fin n → Placement t}

namespace SiteProof

open TrimodularIP.Margin TrimodularIP.Program GroupConstrainedIP Certificates

variable {Ω : Type} {E : Env Ω} {src : Ω → Value}
    {m a : Ω → ℕ} {S : ∀ i, Shore.Family (m i)}
    {p : ∀ i, Fin (m i) → ℕ} {D : ∀ i, Boards (Shore.Domain (S i)) (p i)}
    {W : ∀ i, Fin (m i) → Placement (a i)}
    {z c : ∀ i, Fin (m i) → ℤ} {I : ∀ i, Gain.Box (m i)}

private theorem restrictCode {b : Ω → ℕ} {idx : ∀ i, Fin (b i) → Fin (m i)}
    (keys : SP E (fun i ↦ .vec (b i) fun j ↦ .idx (idx i j).val))
    (data : SP E (fun i ↦ .integerVector (z i))) :
    SP E (fun i ↦ .integerVector (z i ∘ idx i)) := by
  refine keys.len.vector fun _ l j ↦ ?_
  have v := (keys.pull l).get (i := fun i ↦ i.2) j
  exact (data.pull l).entry (j := fun i : Steps b ↦ idx i.1 i.2) v

theorem idxCode (keys : SP E (fun i ↦ Shore.masks (S i))) :
    SP E (fun i ↦ .vec (m i) fun j ↦ .vec (S i j).card fun k ↦ .idx (Shore.label (S i) j k).val) := by
  refine keys.len.vec fun _ l j ↦ ?_
  exact ((keys.pull l).get (i := fun i ↦ i.2) j).orderedIndices
    (r := fun i ↦ (S i.1 i.2).card) fun _ ↦ rfl

theorem farmCode (keys : SP E (fun i ↦ Shore.masks (S i)))
    (data : SP E (fun i ↦ Shore.blocks (S i) (D i)))
    (size : SP E (fun i ↦ .idx (a i)))
    (paths : SP E (fun i ↦ .vec (m i) fun j ↦ .integerMatrix (pathMatrix (W i j))))
    (offset : SP E (fun i ↦ .integerVector (z i)))
    (box : SP E (fun i ↦ (I i).input)) (cost : SP E (fun i ↦ .integerVector (c i))) :
    SP E (fun i ↦ (panelFarm (S i) (D i) (W i) (z i) (I i) (c i)).input) := by
  have neg : SP E (fun i ↦ .integerVector (-c i)) := by
    refine cost.len.vector fun _ l j ↦ ?_
    exact ((cost.pull l).entry j).negQ.congr fun _ ↦ by simp
  refine size.both ((keys.len.vec ?_).both paths)
  intro F l j
  have B := (data.pull l).get (i := fun i ↦ i.2) j
  have loc := ((idxCode keys).pull l).get (i := fun i ↦ i.2) j
  have pick (u : ∀ i, Fin (m i) → ℤ) (h : SP E (fun i ↦ .integerVector (u i))) :
      SP F (fun i ↦ .integerVector (u i.1 ∘ Shore.label (S i.1) i.2)) :=
    restrictCode (idx := fun i : Steps m ↦ Shore.label (S i.1) i.2)
      (z := fun i ↦ u i.1) loc (h.pull l)
  exact B.fst.fst.both (B.fst.snd.fst.both (B.fst.snd.snd.both ((pick z offset).both
    (((pick (fun i ↦ (I i).lower) box.fst).both (pick (fun i ↦ (I i).upper) box.snd)).both
      (pick (fun i ↦ -c i) neg)))))

theorem projected {B : ∀ i, Reading.Chart (m i)}
    (input : SP E (fun i ↦ (B i).input))
    (offset : SP E (fun i ↦ .integerVector (z i))) :
    SP E (fun i ↦ .integerVector ((B i).proj *ᵥ z i)) := by
  have proj : SP E (fun i ↦ .integerMatrix (B i).proj) :=
    PanelProof.residualCode (PanelProof.prodCode (B := fun i ↦ (B i).A)
      (D := fun i ↦ (B i).R) input.fst input.snd offset.len)
  exact proj.matrixVecZ offset

theorem pathsBits {A : ∀ i, Matrix (Fin (m i * 3)) (Fin (a i)) ℤ}
    (seed : Binary src (fun _ ↦ Seed.seed true))
    (size : Binary src (fun i ↦ .idx (m i)))
    (data : Binary src (fun i ↦ .integerMatrix (A i)ᵀ))
    (ok : ∀ i j, Legal (rows (A i) j)) :
    ∃ W : ∀ i, Fin (m i) → Placement (a i),
      Binary src (fun i ↦ .vec (m i) fun j ↦ .integerMatrix (pathMatrix (W i j))) ∧
      ∀ i j, Placed (rows (A i) j) (W i j) := by
  have run : Computes (binaryEnv src) (fun i y ↦
      ∃ p : Fin (m i) → Placement (a i),
        y = .vec (m i) (fun j ↦ .integerMatrix (pathMatrix (p j))) ∧
          ∀ j, Placed (rows (A i) j) (p j)) := by
    refine Reading.Core.chooseAct seed (size.pair data) fun _ h ↦ ?_
    obtain ⟨p,code,placed⟩ := pathList (A := A) h.fst h.snd ok
    exact ⟨_,code,fun i ↦ ⟨p i,rfl,placed i⟩⟩
  obtain ⟨_,out,h⟩ := run
  choose W enc okW using h
  exact ⟨W,actCongr out enc,okW⟩

end SiteProof
end GroupOptimization.DeltaModularIP.Shared.Terrain.Sorted

end

/-! # Compilation of a potential pricing instance into local binary sites -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Terrain.Sorted

open Matrix Gain Terminals PortMap GroupSFM GroupSFM.Machine
open TrimodularIP.Margin GroupConstrainedIP Certificates

theorem prepareSites :
    open scoped Classical in
    ∀ {Ω : Type} {src y : Ω → Value} {q : ℕ} {J : Ω → Base}
      {I : ∀ i, Gain.Box (J i).n} {c : ∀ i, Fin (J i).n → ℤ},
      BitData src (fun i ↦ (J i).input (I i) (c i)) → BitData src y →
      (∀ i, LinearIndependent ℚ (overQ (J i).T).row) →
      (∀ i, Shore.supplied q (J i).n (Binary.dual (Cap.rowSpace (J i).T)) (y i)) →
      ∃ (t : Ω → ℕ) (U : ∀ i, Farm (t i) (J i).n)
        (π : ∀ i j, Fin ((U i).N j) → Fin (J i).n),
        BitData src (fun i ↦ (U i).input) ∧ BitData src (fun i ↦ (U i).indices (π i)) ∧
        BitData src (fun i ↦ .vec (J i).n fun j ↦ .labels (J i).L.e ((U i).parts (π i) (J i).L.γ j)) ∧
        ∀ i, Assigned q (J i) (I i) (c i) (U i) (π i) := by
  intro Ω src y q J I c input data full supplied
  unfold Shore.supplied at supplied
  choose S p D e f t F A valid using supplied
  have arg := bitData_iff.mp input
  have seed : Binary src (fun _ ↦ Seed.seed true) := arg.fst
  have datum : BitData src (fun i ↦ Shore.data (S i) (D i) (F i) (A i)) := by
    apply bitData_iff.mpr
    refine (bitData_iff.mp data).congr fun i ↦ ?_
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,enc⟩ := valid i
    exact enc
  have ready (i) : OrientedPanel (F i) (A i) := by
    obtain ⟨_,good,_,hm,sim,g,_,allowed,st,_⟩ := valid i
    exact ⟨⟨S i,p i,D i,e i,good,hm,allowed⟩,sim,g,st⟩
  obtain ⟨R,chart,inv⟩ := panelChartBits (bitData_iff.mpr seed) datum ready
  let B i := panelChart (F i) (A i) (R i)
  have space (i) : Cap.rowSpace (J i).T = Cap.rowSpace (B i).proj := by
    obtain ⟨_,_,_,_,_,_,_,_,_,eq,_⟩ := valid i
    unfold B
    rw [(inv i).space,← eq,Binary.dual_dual]
  have chartIn := bitData_iff.mp chart
  obtain ⟨z,codeZ,offset⟩ := Reading.offsetCode (J := J) (B := B) (I := I) (c := c)
    full space arg chartIn
  let b i := (B i).proj *ᵥ z i
  have codeB : Binary src (fun i ↦ .integerVector (b i)) :=
    Binary.map seed (chartIn.pair codeZ) fun _ h ↦ SiteProof.projected (B := B) (z := z) h.fst h.snd
  have legal (i j) : Legal (rows (A i) j) := by
    obtain ⟨part,good,he,hm,sim,_,_,allowed,_⟩ := valid i
    exact ((layoutOf (S i) (D i) (e i) (F i) (A i) part good he hm sim allowed).2.2.1 j).1
  have allData := bitData_iff.mp datum
  have size : Binary src (fun i ↦ .idx (J i).n) :=
    Binary.map seed allData fun _ h ↦ h.fst.len
  have AC : Binary src (fun i ↦ .integerMatrix (A i)ᵀ) := allData.snd.snd.snd.fst
  obtain ⟨P,paths,placed⟩ := SiteProof.pathsBits seed size AC legal
  let U i := panelFarm (S i) (D i) (P i) (b i) (I i) (c i)
  let π i := Shore.label (S i)
  have keys : Binary src (fun i ↦ (U i).indices (π i)) :=
    Binary.map seed allData fun _ h ↦ SiteProof.idxCode (S := S) h.fst
  have lab : Binary src (fun i ↦ (J i).L.input) := arg.snd.snd.snd.fst
  refine ⟨t,U,π,bitData_iff.mpr ?_,bitData_iff.mpr keys,bitData_iff.mpr ?_,?_⟩
  · refine Binary.map seed (allData.pair (paths.pair (codeB.pair arg.snd.snd.snd.snd))) fun _ h ↦ ?_
    exact SiteProof.farmCode (S := S) (D := D) (W := P) (z := b) (I := I) (c := c)
      h.fst.fst h.fst.snd.fst h.fst.snd.snd.snd.fst.len h.snd.fst h.snd.snd.fst
      h.snd.snd.snd.fst h.snd.snd.snd.snd
  · exact Binary.map seed (keys.pair lab) fun _ h ↦
      Farm.labelsCode (U := U) (π := π) (L := fun i ↦ (J i).L) h.fst h.snd
  intro i
  obtain ⟨part,good,he,hm,_,_,pack,_⟩ := valid i
  exact SiteProof.assigned (J := J i) part good he hm pack (placed i) (inv i) (space i)
    (z i) (offset i) (I i) (c i)

end GroupOptimization.DeltaModularIP.Shared.Terrain.Sorted

end

/-! # Recover the physical proposal from a farm bid and test the original equations -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Terrain.Sorted

open Matrix Gain GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

open Terminals Certificates TrimodularIP.Margin

namespace SiteProof

variable {J : Base} {I : Gain.Box J.n} {c : Fin J.n → ℤ} {q t : ℕ}
  {U : Farm t J.n} {π : ∀ i, Fin (U.N i) → Fin J.n} {r : U.Bid}

private theorem validate (assign : Assigned q J I c U π)
    (answer : U.Quality (U.parts π J.L.γ) J.L.r r) :
    let x := U.recover π r.word
    J.optimal I c (if r.yes ∧ J.T *ᵥ x = J.f then withResult (.integerVector x)
      else noResult) := by
  intro x
  have word : U.parts π x = r.word := Farm.parts_recover (U := U) assign.bijective r.word
  have win (y) (hy : J.feasible I y) : U.beats r (U.parts π y) := by
    obtain ⟨h,accept⟩ := assign.forward y hy.1 hy.2.1
    exact answer.2 h _ accept ((assign.gain J.L.γ y).trans hy.2.2)
  have exactness (consistent : ∃ z, J.T *ᵥ z = J.f) (yes : r.yes) : J.feasible I x := by
    obtain ⟨⟨h,accept⟩,mark⟩ := answer.1 yes
    rw [← word] at accept mark
    have hx := assign.reverse consistent h x accept
    exact ⟨hx.1,hx.2,(assign.gain J.L.γ x).symm.trans mark⟩
  split
  · rename_i ok
    refine .inr ⟨x,rfl,exactness ⟨x,ok.2⟩ ok.1,fun y hy ↦ ?_⟩
    have best := (win y hy).2
    rw [← word,assign.price,assign.price] at best
    exact neg_le_neg_iff.mp best
  · rename_i bad
    refine .inl ⟨rfl,?_⟩
    rintro ⟨y,hy⟩
    have yes := (win y hy).1
    exact bad ⟨yes,(exactness ⟨y,hy.2.1⟩ yes).2.1⟩

private theorem validateCode {Ω : Type} {src : Ω → Value} {J : Ω → Base}
    {I : ∀ i, Gain.Box (J i).n} {c x : ∀ i, Fin (J i).n → ℤ} {yes : Ω → Prop}
    (data : Binary src (fun i ↦ (J i).input (I i) (c i)))
    (flag : Binary src (fun i ↦ .bit (decide (yes i))))
    (word : Binary src (fun i ↦ .integerVector (x i))) :
    Binary src (fun i ↦ if yes i ∧ (J i).T *ᵥ x i = (J i).f then
      withResult (.integerVector (x i)) else noResult) := by
  have test := Duo.checkCode (J := J) (I := I) (c := c) (x := x) data word
  refine Binary.map data.fst (flag.pair (test.pair word)) fun E h ↦ ?_
  exact (h.fst.conj h.snd.fst).ite ((Run.yes E).both h.snd.snd) ((Run.no E).both (Run.no E))

end SiteProof

theorem potentialReduction :
    FarmPricing → Terminals.PotentialPricing := by
  intro solve q C _ g
  apply Base.compile
  intro Ω J ready I c
  let src := fun i ↦ (J i).input (I i) (c i)
  have arg : Binary src src := Binary.arg _ _
  have seed : Binary src (fun _ ↦ Seed.seed true) := arg.fst
  choose F y info using fun i ↦ (ready i).display
  have datum : Binary src y := (arg.snd.snd.fst.congr (fun i ↦ (info i).2.2.2)).snd
  have supplied (i) : Shore.supplied q (J i).n (Binary.dual (Cap.rowSpace (J i).T)) (y i) := by
    have eq : Binary.dual (Cap.rowSpace (J i).T) = (F i).space := (info i).2.1
    rw [eq]
    exact (info i).2.2.1
  obtain ⟨t,U,π,farms,keys,labels,assign⟩ := prepareSites
    (J := J) (I := I) (c := c) (bitData_iff.mpr arg) (bitData_iff.mpr datum)
    (fun i ↦ (ready i).full) supplied
  have lim : Binary src (fun i ↦ .idx (panelBound (J i).n)) := by
    refine Binary.map seed (bitData_iff.mp keys) fun E d ↦ ?_
    have n := d.len
    exact n.mul ((n.mul (Run.const E 3)).mul (n.mul (n.mul (Run.const E 2))))
  obtain ⟨r,enc,quality⟩ := solve (F := U) (L := fun i ↦ (J i).L)
    (γ := fun i ↦ (U i).parts (π i) (J i).L.γ) (q := q) (g := g)
    (bitData_iff.mpr seed) farms (bitData_iff.mpr arg.snd.snd.snd.fst) labels
    (fun i ↦ (assign i).valid) (fun i ↦ (assign i).packed) (fun i ↦ (ready i).order)
    (bitData_iff.mpr lim) (fun i ↦ (assign i).limits)
  have bid := bitData_iff.mp enc
  have word := Farm.recoverBits (U := U) (π := π) (x := fun i ↦ (r i).word)
    (bitData_iff.mpr seed) keys (bitData_iff.mpr bid.snd)
  exact (SiteProof.validateCode (J := J) (I := I) (c := c)
    (x := fun i ↦ (U i).recover (π i) (r i).word) (yes := fun i ↦ (r i).yes)
    arg bid.fst (bitData_iff.mp word)).result
    fun i ↦ SiteProof.validate (assign i) (quality i)

end GroupOptimization.DeltaModularIP.Shared.Terrain.Sorted

end
