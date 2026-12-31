import GeneralDeltaIP.FlowTables.Local

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow

open Finset Matrix GroupSFM GroupSFM.Machine GroupConstrainedIP
open FlowPrivate Terminals ResiduePatterns
open scoped Classical

namespace Wire


open Gain PortMap Terrain.Sorted

variable {J : Base} {t f q : ℕ} {S : Shore.Family J.n} {p : Fin J.n → ℕ}
    {D : Boards (Shore.Domain S) p} {F : PortMap.Panel J.n (J.n*3) f}
    {A : Matrix (Fin (J.n*3)) (Fin t) ℤ} {P : Fin J.n → Terminals.Path t}
    {e : Fin J.n ≃ Shore.Cells S} {I : Gain.Box J.n} {c : Fin J.n → ℤ}
    {b : ∀ i, Fin (p i) → ℤ} {d : Fin t → ℤ}
    {T : Fin J.n → Menu J.L.G} {x : ∀ i, Fin (T i).size → Shore.Domain S i → ℤ}

def reads {n : ℕ} (F : PortMap.Panel n (n*3) f) (A : Matrix (Fin (n*3)) (Fin t) ℤ) :
    Duo n := ⟨fun _ ↦ false,fun b ↦ if b then ⟨t,F.back A,.bit false⟩ else ⟨f,F.M,.bit false⟩⟩

def PadRows {n : ℕ} (S : Shore.Family n) {p : Fin n → ℕ}
    (D : Boards (Shore.Domain S) p) (F : PortMap.Panel n (n*3) f) :=
  ∀ i j, ∃ l, F.M l = pad (Shore.label S i) ((D i).T j)

def gather {n : ℕ} {S : Shore.Family n} {p : Fin n → ℕ} {D : Boards (Shore.Domain S) p}
    {F : PortMap.Panel n (n*3) f} (h : PadRows S D F) (u : Fin f → ℤ) (i) (j : Fin (p i)) :=
  u (Machine.pick (h i j))

theorem targets (part : Shore.Partition S)
    (he : ⇑e.symm = Shore.physical S) (hm : panelMatches D (Shore.ports J.n) e F)
    (space : Cap.rowSpace J.T = F.space A)
    (u : Fin f → ℤ) (h : PadRows S D F) (hu : ∀ x, J.T *ᵥ x = J.f → F.M *ᵥ x = u)
    (hd : ∀ x, J.T *ᵥ x = J.f → F.back A *ᵥ x = d) : Targets J D F A (gather h u) d := by
  have loc (x) (eq : J.T *ᵥ x = J.f) (i) :
      (D i).T *ᵥ (x ∘ Shore.label S i) = gather h u i := by
    funext j
    rw [gather,← hu x eq]
    change _ = F.M _ ⬝ᵥ x
    rw [Machine.pick_spec (h i j),pad_dot]
    rfl
  refine ⟨loc,hd,?_⟩
  rintro ⟨y,hy⟩ x priv pub
  have zero : F.M *ᵥ (x-y) = 0 := by
    obtain ⟨ρ,mat⟩ := private_matrix part he hm
    funext l
    obtain ⟨⟨i,j⟩,rfl⟩ := ρ.symm.surjective l
    rw [mulVec_sub]
    change F.M _ ⬝ᵥ x - F.M _ ⬝ᵥ y = 0
    rw [mat,pad_dot,pad_dot]
    exact sub_eq_zero.mpr (congrFun ((priv i).trans (loc y hy i).symm) j)
  have both : F.back A *ᵥ (x-y) = 0 := by rw [mulVec_sub,pub,hd y hy,sub_self]
  exact (sub_eq_zero.mp (by rw [← mulVec_sub]; exact int_combined_kernel_mono space.le zero both)).trans hy

open TrimodularIP.Margin Certificates

variable {Ω : Type} {E : Env Ω} {n m : Ω → ℕ}

theorem padCode {π : ∀ i, Fin (m i) → Fin (n i)} {x : ∀ i, Fin (m i) → ℤ}
    (size : SP E (fun i ↦ .idx (n i)))
    (keys : SP E (fun i ↦ .vec (m i) fun j ↦ .idx (π i j).val))
    (data : SP E (fun i ↦ .integerVector (x i))) :
    SP E (fun i ↦ .integerVector (pad (π i) (x i))) := by
  refine size.vector fun _ h j ↦ ?_
  simp only [pad,Int.cast_sum]
  refine (keys.len.pull h).sumQ fun F l k ↦ ?_
  have a := (keys.pull (l.trans h)).get (i := fun i ↦ i.2) k
  have yes := a.eqFin (j.pull l)
  exact (yes.ite ((data.pull (l.trans h)).entry k) (Run.zeroQ F)).congr
    fun i ↦ by simp [apply_ite Value.rat]

theorem gatherCode {f : Ω → ℕ} {S : ∀ i, Shore.Family (n i)} {p : ∀ i, Fin (n i) → ℕ}
    {D : ∀ i, Boards (Shore.Domain (S i)) (p i)} {F : ∀ i, PortMap.Panel (n i) (n i * 3) (f i)}
    {u : ∀ i, Fin (f i) → ℤ} (h : ∀ i, PadRows (S i) (D i) (F i))
    (mat : SP E (fun i ↦ .integerMatrix (F i).M))
    (masks : SP E (fun i ↦ Shore.masks (S i)))
    (boards : SP E (fun i ↦ Shore.blocks (S i) (D i)))
    (rhs : SP E (fun i ↦ .integerVector (u i))) :
    SP E (fun i ↦ .vec (n i) fun j ↦ .integerVector (gather (h i) (u i) j)) := by
  refine masks.len.vec fun _ l a ↦ ?_
  have info := ((boards.pull l).get (i := fun i ↦ i.2) a).fst.fst
  have keys := ((SiteProof.idxCode masks).pull l).get (i := fun i ↦ i.2) a
  refine info.len.vector fun _ v b ↦ ?_
  let R := Steps (fun i : Steps n ↦ p i.1 i.2)
  have target := padCode (π := fun i : R ↦ Shore.label (S i.1.1) i.1.2)
    (x := fun i ↦ (D i.1.1 i.1.2).T i.2) (masks.len.pull (v.trans l)) (keys.pull v)
    ((info.pull v).get (i := fun i ↦ i.2) b)
  have key := (mat.len.pull (v.trans l)).selectIndex
    (R := fun i k ↦ (F i.1.1).M k = pad (Shore.label (S i.1.1) i.1.2) ((D i.1.1 i.1.2).T i.2))
    (fun i ↦ h i.1.1 i.1.2 i.2) (by
      intro _ r k
      have row := (mat.pull (r.trans (v.trans l))).get (i := fun i ↦ i.2) k
      refine (row.len.all (R := fun i j ↦ (F i.1.1.1).M i.2 j =
        pad (Shore.label (S i.1.1.1) i.1.1.2) ((D i.1.1.1 i.1.1.2).T i.1.2) j) ?_).congr
          fun _ ↦ congrArg Value.bit (decide_eq_decide.mpr funext_iff.symm)
      exact fun _ w j ↦ (((row.pull w).entry j).eqQ ((target.pull (w.trans r)).entry j)).iff
        fun _ ↦ by norm_cast)
  exact (rhs.pull (v.trans l)).entry key

end Wire
end GroupOptimization.GeneralDeltaIP.Flow
