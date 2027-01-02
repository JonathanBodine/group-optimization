import GroupOptimization.DeltaModularIP.Shared.Packing.GraphicTables

/-! # From a family of local displays to the global packing and splitting statements -/

namespace GroupOptimization.DeltaModularIP.Shared.Packing

open Gain Matrix Finset
open scoped Classical

theorem positiveReduction :
    RegionDisplays → PositivePacking := by
  intro showRegions k
  obtain ⟨b,bound⟩ := displayPacking k
  refine ⟨k * (3 * (2 * (k+1)) + b) + 1,by omega,?_⟩
  intro N h T F tu full lim ι _ f w circ nn cap
  obtain ⟨n,e,E,π,R,c,root,parts⟩ := showRegions T F tu full lim
  have lift (i) : ∃ y, realMatrix E *ᵥ y = 0 ∧ y ∘ π = realGain (f i) := by
    apply c.up
    rw [real_image,(circ i).1.2.2.1]
    ext
    simp [realGain]
  choose g ker proj using lift
  let S := fun i ↦ active π (g i)
  have eq (i) : S i = used (f i) := active_eq (proj i)
  have ne (i) : (S i).Nonempty := by
    obtain ⟨j,hj⟩ := Function.ne_iff.mp (circ i).1.2.2.2
    rw [eq]
    exact ⟨j,mem_filter.mpr ⟨mem_univ j,hj⟩⟩
  have hlim : Limit (fun A ↦ ∃ i, S i = A) k := by
    apply limit_of_lifts lim
    rintro _ ⟨i,rfl⟩
    rw [eq]
    exact ⟨f i,(circ i).1,fun j hj ↦ by_contra fun hn ↦ hj (mem_filter.mpr ⟨mem_univ j,hn⟩)⟩
  obtain ⟨C,sub,size,hit⟩ := regionCover R S root ne hlim
  have load j := (tracePacking _ _ _ _ c tu full lim f g w circ ker proj nn cap j).le
  let P := fun B i ↦ Crosses (S i) B ∨ Central R B (S i)
  let cost := 3 * (2 * ((k : ℝ) + 1)) + b
  have each (B) (hb : B ∈ C) : (∑ i ∈ univ.filter (P B), w i) ≤ cost := by
    obtain ⟨⟨J,small,sep⟩,display⟩ := parts B (sub hb)
    exact region_bound (R := R) c circ ker proj nn load small sep (bound _ display)
  refine (mass_of_cover nn C P hit (B := cost) ?_).trans ?_
  · intro B hB
    convert each B hB using 3
  have le : (C.card : ℝ) * cost ≤ k * cost :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr size) (by unfold cost; positivity)
  refine le.trans ?_
  unfold cost
  push_cast
  linarith

end GroupOptimization.DeltaModularIP.Shared.Packing

/-! # Reducing the construction of the displays to one node of a signed tree -/

namespace GroupOptimization.DeltaModularIP.Shared.Packing

open Finset Matrix GroupConstrainedIP Gain

theorem bagReduction :
    open Assembly in
    BagDisplays → RegionDisplays := by
  intro bags N h K T F tu full lim
  rcases Nat.eq_zero_or_pos N with rfl|hn
  · exact no_columns T F tu full
  obtain ⟨b,k,S,tree⟩ := signedModels T hn tu
  obtain ⟨n,e,E,ρ,J,extn⟩ := signedExtension T S tree
  obtain ⟨home,own⟩ := exists_home tree.valid
  refine ⟨n,e,E,ρ ∘ Sum.inl,regions S home,extn.coupled,regions_root S home,?_⟩
  intro B hb
  obtain ⟨u,rfl,visible⟩ := visible_center S home hb
  refine ⟨separated_below tree extn own u,?_⟩
  have display := bags S T E ρ J home F tu full lim tree extn own u
  apply LocalDisplay.mono display
  rintro y ⟨ker,central,x,hx,proj⟩
  refine ⟨ker,visible _ ?_ central,x,hx,proj⟩
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx.1.2.2.2
  rw [active_eq proj]
  exact ⟨i,mem_filter.mpr ⟨mem_univ i,hi⟩⟩

end GroupOptimization.DeltaModularIP.Shared.Packing

/-! # From packing in signed layouts to centred packing in TU systems -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Packing

open Finset Matrix Gain GroupConstrainedIP
open scoped Classical
open SignedCopies

variable {N n h e b l : ℕ} {T : Matrix (Fin h) (Fin N) ℤ}
  {E : Matrix (Fin e) (Fin n) ℤ} {ρ : Coordinates N l ≃ Fin n}
  {S : SignedTree N b l} {J : Finset (Coordinates N l)}

namespace Reorientation

theorem layout (tree : SignedModel T S) (extn : TreeExtension T S E ρ J)
    (s : Fin N → ℤ) (hs : ∀ i, |s i| = 1) (c : Fin N → ℤ) (p : ℕ) :
    ∃ (D : Arena N n e) (_ : Layout D b l) (a : Fin n → ℤ),
      (∀ i, |a i| = 1) ∧ a ∘ (ρ ∘ Sum.inl) = s ∧
      D.E = orient E a ∧ D.π = ρ ∘ Sum.inl ∧ D.c = c ∧ D.p = p ∧
      Coupled (orient T s) D.E D.π := by
  obtain ⟨home, own⟩ := exists_home tree.valid
  let a : Fin n → ℤ := (Sum.elim s (fun _ ↦ 1)) ∘ ρ.symm
  have orig : a ∘ (ρ ∘ Sum.inl) = s := by funext i; simp [a]
  have fixed (j i) : a (ρ (.inr (j,i))) = 1 := by simp [a]
  have unit (j) : |a j| = 1 := by
    obtain ⟨x,rfl⟩ := ρ.surjective j
    rcases x with i|⟨j,i⟩ <;> simp [a, hs]
  have h := twist extn.coupled unit
  rw [orig] at h
  let D : Arena N n e := ⟨_, h.tu, h.full, ρ ∘ Sum.inl, c, p⟩
  refine ⟨D, ⟨S, tree.valid, home, own, ρ, rfl, J, extn.auxiliary,
    a, unit, fixed, ?_⟩, a, unit, orig, rfl, rfl, rfl, rfl, h⟩
  intro u
  change orient E a *ᵥ u = 0 ↔ _
  rw [orient_mul, extn.int]
  refine and_congr_right fun _ ↦ forall_congr' fun i ↦ forall_congr' fun hi ↦ ?_
  rcases i with x|⟨j,i⟩
  · exact (extn.auxiliary _ hi).elim
  · simp [fixed]

end Reorientation

open Reorientation

theorem layoutReduction :
    LayoutPacking → CenteredPacking := by
  intro pack r d M p _ hM big prime
  let : NeZero M := ⟨hM.ne'⟩
  have card : Fintype.card (Fin r → ZMod M) = M^r := by simp [ZMod.card]
  have cop : p.Coprime (Fintype.card (Fin r → ZMod M)) := by
    rw [card]
    exact (prime.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hM big)).pow_right _
  obtain ⟨a, bound⟩ := pack (2*d.factorial) (1+M^r) (2*M^r) (M^r) p (by positivity) prime
  refine ⟨a, ?_⟩
  intro N h T hn tu _
  obtain ⟨b,l,S,tree⟩ := signedModels T hn tu
  obtain ⟨n,e,E,ρ,J,extn⟩ := signedExtension T S tree
  refine ⟨n,e,E,ρ ∘ Sum.inl,extn.coupled,?_⟩
  intro z bz _ near U W c null
  obtain ⟨D,L,s,hs,proj,mat,orig,cost,modulus,couple⟩ :=
    layout tree extn (around z) (around_unit bz) c p
  have center : D.Center (2*d.factorial) (1+M^r) := by
    unfold Arena.Center
    rw [mat, orig]
    exact interior bz hs proj near
  have val : NullValue (orient T (around z)) W D.c M := by rw [cost]; exact null
  have out : Packed (Marked (orient T (around z)) D.c D.p) a := packing (D := D) couple
    (bound card.le cop D L (residue M W) modulus (rule couple val) center (Reorientation.active couple hM val))
  rw [cost, modulus] at out
  intro I _ f w good nn load
  exact out f w good nn load

end GroupOptimization.DeltaModularIP.Shared.Packing

end

/-!
# Charging a gate to its two private sides and its nonzero traces

The trace of an atom is ternary and balanced. This gives a single
finite list of nonzero traces independent of the arena and the gate.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Packing.Localize

open Finset Matrix Gain

variable {N n e : ℕ} {D : Arena N n e} {R B : Finset (Fin n)}

variable {b c : ℕ}

theorem weaken {P : (Fin N → ℤ) → Prop} (hp : Packed P b) (le : b ≤ c) :
    Packed P c := by
  intro I _ f w good nn cap
  exact (hp f w good nn cap).trans (Nat.cast_le.mpr le)

private theorem many_classes {T : Type} (S : Finset T) (P : T → (Fin N → ℤ) → Prop)
    (bound : ∀ i ∈ S, Packed (P i) b) :
    Packed (fun x ↦ (∃ i ∈ S, P i x) ∧ ∀ a, 0 ≤ x a) (S.card * b) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro I _ f w good _ _
    have : IsEmpty I := ⟨fun i ↦ by simpa using (good i).1⟩
    simp
  | @insert i S hi ih =>
    rw [card_insert_of_notMem hi, Nat.succ_mul, add_comm]
    let Q := fun x ↦ (∃ l ∈ S, P l x) ∧ ∀ a, 0 ≤ x a
    have rest : Packed Q (S.card * b) :=
      ih (fun j hj ↦ bound j (mem_insert_of_mem hj))
    have first : Packed (P i) b := bound i (mem_insert_self _ _)
    intro I _ f w good
    apply packed_union_nonneg (P := P i) (Q := Q) first rest f w
    intro j
    refine ⟨?_, (good j).2⟩
    obtain ⟨l, hl, ok⟩ := (good j).1
    rcases mem_insert.mp hl with rfl | hl
    · exact Or.inl ok
    · exact Or.inr ⟨⟨l, hl, ok⟩, (good j).2⟩

private theorem finite_roots : {t : Transfer | Root t}.Finite := by
  have box := Set.Finite.pi (fun _ : Fin 3 ↦ Set.finite_Icc (-1 : ℤ) 1)
  exact box.subset (fun t ht i _ ↦ abs_le.mp (ht.1 i))

def roots : Finset Transfer := finite_roots.toFinset

theorem mem_roots {t : Transfer} : t ∈ roots ↔ Root t := Set.Finite.mem_toFinset _

theorem packed_split (g : D.Gate) (left : Packed (D.Item (R ∩ g.L)) b)
    (right : Packed (D.Item (R ∩ g.R)) b)
    (cross : ∀ t, Root t → Packed (D.Through R g.σ t) c) :
    Packed (D.Item R) (b + b + roots.card * c) := by
  let P := fun x ↦ (D.Item (R ∩ g.L) x ∨ D.Item (R ∩ g.R) x) ∧ ∀ a, 0 ≤ x a
  let Q := fun x ↦ (∃ t ∈ roots, D.Through R g.σ t x) ∧ ∀ a, 0 ≤ x a
  have priv : Packed P (b + b) := packed_union_nonneg left right
  have lanes : Packed Q (roots.card * c) :=
    many_classes roots (D.Through R g.σ) (fun t ht ↦ cross t (mem_roots.mp ht))
  intro I _ f w good
  apply packed_union_nonneg (P := P) (Q := Q) priv lanes f w
  intro i
  obtain ⟨u, work, atom, marked, eq⟩ := good i
  have nn : ∀ a, 0 ≤ f i a := by rw [← eq]; exact work.pos
  refine ⟨?_, nn⟩
  by_cases zero : u ∘ g.σ = 0
  · refine Or.inl ⟨?_, nn⟩
    rcases atom_side g atom zero with hl | hr
    · exact Or.inl ⟨u, ⟨work.ker, on_both work.on hl, work.pos⟩, atom, marked, eq⟩
    · exact Or.inr ⟨u, ⟨work.ker, on_both work.on hr, work.pos⟩, atom, marked, eq⟩
  · have root : Root (u ∘ g.σ) := ⟨fun _ ↦ atom.unit _, g.balance u work.ker, zero⟩
    exact Or.inr ⟨⟨_, mem_roots.mpr root, u, work, atom, marked, eq, rfl⟩, nn⟩

end GroupOptimization.DeltaModularIP.Shared.Packing.Localize

end

/-!
# Decreasing the packing limit on a private region

A nonquiet region supports a conformal atom of nonzero value. Its
coordinates on original labels are binary. Reserve it to extend any
packing on a disjoint region by one member.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Packing.Localize

open Finset Matrix Gain

variable {N n e : ℕ} {D : Arena N n e} {R B : Finset (Fin n)}

theorem extend_work {A : Finset (Fin n)} {u : Fin n → ℤ} (sub : A ⊆ R)
    (h : D.Work A u) : D.Work R u :=
  ⟨h.ker, fun a ha ↦ h.on a (fun h ↦ ha (sub h)), h.pos⟩

private theorem active_atom (busy : ¬ D.Quiet R) :
    ∃ u, D.Work R u ∧ Atom D.E u ∧ D.val u ≠ 0 := by
  unfold Arena.Quiet at busy
  push Not at busy
  obtain ⟨x, work, nz⟩ := busy
  obtain ⟨m, f, atoms, total, _, box⟩ := atomization _ D.tu x work.ker
  have add : ∑ j, D.val (f j) = D.val x := by
    have eq : (∑ j, f j ∘ D.π) = x ∘ D.π := by
      funext i
      rw [Finset.sum_apply]
      exact total _
    unfold Arena.val
    rw [← dotProduct_sum, eq]
  obtain ⟨j, _, value⟩ := exists_ne_zero_of_sum_ne_zero (add.trans_ne nz)
  refine ⟨f j, ⟨(atoms j).ker, ?_, ?_⟩, atoms j, value⟩
  · intro a ha
    have h := box j a
    rw [work.on a ha] at h
    omega
  · intro i
    exact le_trans (le_min le_rfl (work.pos i)) (box j _).1

theorem quiet_of_zero (cap : D.Cap R 0) : D.Quiet R := by
  by_contra busy
  obtain ⟨u, work, atom, value⟩ := active_atom busy
  have le := cap 1 (fun _ ↦ u) (fun _ ↦ ⟨work, value⟩) (fun i ↦ by
    simpa using (abs_le.mp (atom.unit (D.π i))).2)
  omega

theorem private_capacity {k : ℕ} (cap : D.Cap R (k + 1)) {A C : Finset (Fin n)}
    (apart : Disjoint A C) (busy : ¬ D.Quiet (R ∩ C)) : D.Cap (R ∩ A) k := by
  obtain ⟨u, work, atom, value⟩ := active_atom busy
  intro m f hf load
  apply Nat.le_of_succ_le_succ
  apply cap (m + 1) (Fin.cons u f)
  · intro j
    cases j using Fin.cases with
    | zero => exact ⟨extend_work inter_subset_left work, value⟩
    | succ j => exact ⟨extend_work inter_subset_left (hf j).1, (hf j).2⟩
  · intro i
    simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
    by_cases ha : D.π i ∈ A
    · have out : D.π i ∉ R ∩ C := fun h ↦ disjoint_left.mp apart ha (mem_inter.mp h).2
      rw [work.on _ out, zero_add]
      exact load i
    · have out : D.π i ∉ R ∩ A := fun h ↦ ha (mem_inter.mp h).2
      rw [sum_eq_zero (fun j _ ↦ (hf j).1.on _ out), add_zero]
      exact (abs_le.mp (atom.unit _)).2

end GroupOptimization.DeltaModularIP.Shared.Packing.Localize

/-!
# Localization by the integral packing limit

When neither private side is quiet, each side has packing limit one
smaller. Pay for at most three new boundary coordinates in the induction.
Combine the two private estimates with the crossing estimate for each
possible nonzero trace.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Packing

open Finset Gain Localize

theorem localization_of_crossing (crossing : (
    open Matrix in
    ∀ {N n e d C k b : ℕ} (D : Arena N n e) (R B : Finset (Fin n)),
      0 < d → D.Center d C → D.Seal R B → D.Cap R k →
      ∀ (g : D.Gate) (t : Transfer), Root t →
        Packed (D.Item (R ∩ g.L)) b → Packed (D.Item (R ∩ g.R)) b →
        Packed (D.Through R g.σ t) (d * ((B.card + 2) * (C + 1) + k + 4*b)))) :
    open Matrix in
    ∀ d C k s b : ℕ, 0 < d → ∃ a : ℕ,
      ∀ {N n e : ℕ} (D : Arena N n e) (cuts : Set D.Gate), D.Center d C →
      (∀ R B, D.Seal R B → B.card ≤ s + 3*k → D.Cap R k → D.Single cuts R →
        Packed (D.Item R) b) →
      ∀ R B, D.Seal R B → B.card ≤ s → D.Cap R k → Packed (D.Item R) a := by
  intro d C k s b hd
  induction k generalizing s with
  | zero =>
    refine ⟨b, ?_⟩
    intro N n e D cuts _ single R B sealed size cap
    apply single R B sealed (by omega) cap
    exact fun _ _ ↦ Or.inl fun u work ↦
      quiet_of_zero cap u (extend_work inter_subset_left work)
  | succ k ih =>
    obtain ⟨a, bound⟩ := ih (s + 3)
    let c := d * ((s + 2) * (C + 1) + (k + 1) + 4 * a)
    refine ⟨max b (a + a + roots.card * c), ?_⟩
    intro N n e D cuts center single R B sealed size cap
    by_cases done : D.Single cuts R
    · exact weaken (P := D.Item R) (single R B sealed (by omega) cap done) (le_max_left _ _)
    unfold Arena.Single at done
    push Not at done
    obtain ⟨g, _, leftBusy, rightBusy⟩ := done
    have small : (boundary B g).card ≤ s + 3 :=
      (boundary_card B g).trans (Nat.add_le_add_right size 3)
    have descend (A : Finset (Fin n)) (side : A = g.L ∨ A = g.R)
        (lower : D.Cap (R ∩ A) k) : Packed (D.Item (R ∩ A)) a := by
      refine bound D cuts center ?_ _ _ (seal_side sealed g A side) small lower
      intro U Z sealU sizeU capU quiet
      refine single U Z sealU (by omega) ?_ quiet
      exact fun m f hf load ↦ (capU m f hf load).trans (Nat.le_succ _)
    have left : Packed (D.Item (R ∩ g.L)) a :=
      descend _ (Or.inl rfl) (private_capacity cap g.apart rightBusy)
    have right : Packed (D.Item (R ∩ g.R)) a :=
      descend _ (Or.inr rfl) (private_capacity cap g.apart.symm leftBusy)
    refine weaken (P := D.Item R) (packed_split (c := c) g left right ?_) (le_max_right _ _)
    intro t root
    apply weaken (P := D.Through R g.σ t)
      (crossing D R B hd center sealed cap g t root left right)
    unfold c
    gcongr

end GroupOptimization.DeltaModularIP.Shared.Packing

/-! # Low loads and the weight lost at reserved indices -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Packing.QuotientTable

open Finset Matrix Gain GroupConstrainedIP
open scoped Classical
open Localize

variable {I G : Type} [AddCommGroup G] [Fintype G] [Fintype I] {a m J : ℕ}
variable {P : Devices I a G} (F : Reduction P m J)
  {d : StarRefinement.Display a} {H : Type} [Fintype H] {L : ℕ}

def Keep (z : Fin a → ℤ) : Prop := ∀ i ∈ F.R, P.read z i ∈ (F.motion i).space

theorem low_total (z : H → Fin a → ℤ) (τ : H → I → Tag G) (w : H → ℝ)
    (ok : ∀ h, P.Accept d (z h) (τ h)) (small : ∀ h i, Tiny (P.read (z h) i))
    (nn : ∀ h, 0 ≤ w h)
    (low : ∀ i t, Root t → ¬ (P.arm i).High m t →
      (∑ h, if P.read (z h) i = t then w h else 0) ≤ (L : ℝ)) (i) :
    (∑ h, if P.read (z h) i ∈ (F.motion i).space then 0 else w h) ≤
      ((roots.card * L : ℕ) : ℝ) := by
  let f h t := if P.read (z h) i = t ∧ t ∉ (F.motion i).space then w h else 0
  calc
    _ ≤ ∑ h, ∑ t ∈ roots, f h t := by
      apply sum_le_sum
      intro h _
      have nonneg (t) (_ : t ∈ roots) : 0 ≤ f h t := by
        unfold f
        split <;> simp [nn]
      split
      next _ => exact sum_nonneg nonneg
      next off =>
        obtain ⟨u,hu,tr,_⟩ := (ok h).2 i
        have root : Root (P.read (z h) i) := by
          refine ⟨small h i, ?_, fun e ↦ off (e.symm ▸ (F.motion i).space.zero_mem)⟩
          rw [← tr]
          exact (P.arm i).balance u hu.ker
        simpa [f, off] using
          (single_le_sum nonneg (mem_roots.mpr root))
    _ ≤ ∑ _t ∈ roots, (L : ℝ) := by
      rw [sum_comm]
      apply sum_le_sum
      intro t ht
      by_cases mem : t ∈ (F.motion i).space
      · simp [f, mem]
      · have root := mem_roots.mp ht
        simpa [f, mem] using low i t root (mt ((F.motion i).capture t root) mem)
    _ = _ := by simp

theorem missed (z : H → Fin a → ℤ) (w : H → ℝ) (nn : ∀ h, 0 ≤ w h)
    (low : ∀ i, (∑ h, if P.read (z h) i ∈ (F.motion i).space then 0 else w h) ≤ (L : ℝ)) :
    (∑ h ∈ univ.filter (fun h ↦ ¬ Keep F (z h)), w h) ≤ ((F.R.card * L : ℕ) : ℝ) := by
  let f i h := if P.read (z h) i ∈ (F.motion i).space then (0 : ℝ) else w h
  rw [sum_filter]
  calc
    _ ≤ ∑ h, ∑ i ∈ F.R, f i h := by
      apply sum_le_sum
      intro h _
      have nonneg (i) (_ : i ∈ F.R) : 0 ≤ f i h := by unfold f; split <;> simp [nn]
      split
      next fail =>
        unfold Keep at fail
        push Not at fail
        obtain ⟨i,hi,off⟩ := fail
        simpa [f,off] using single_le_sum nonneg hi
      next _ => exact sum_nonneg nonneg
    _ ≤ ∑ _i ∈ F.R, (L : ℝ) := by rw [sum_comm]; exact sum_le_sum fun i _ ↦ low i
    _ = _ := by simp

end GroupOptimization.DeltaModularIP.Shared.Packing.QuotientTable

end

/-! # Passing an estimate on the quotient back to the binary devices -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Packing.QuotientTable

open Finset Matrix Gain GroupConstrainedIP
open scoped Classical
open Localize

variable {I G : Type} [AddCommGroup G] [Fintype G] [Fintype I] {a m J : ℕ}
variable {P : Devices I a G} (F : Reduction P m J)
  {d : StarRefinement.Display a} {q p L b : ℕ}

theorem estimate (card : Fintype.card G ≤ q)
    (h : (reduced F).Estimate d p (roots.card * L) b) :
    P.Estimate d p m L (b + q * 2^q * (roots.card * L)) := by
  intro H _ z τ w ok small marked nn low
  have cap := low_total F z τ w ok small nn low
  let T := univ.filter fun x ↦ Keep F (z x)
  choose u allow val using fun (x : T) i ↦
    retain (F.motion i) F.H (i ∈ F.R) (P.quiet i) (F.ordinary i)
      ((ok x.val).2 i) (small x.val i) ((mem_filter.mp x.property).2 i)
  have kept : (∑ x ∈ T, w x) ≤ (b : ℝ) := by
    rw [← sum_attach T w]
    refine h (fun x : T ↦ z x.val) u (fun x ↦ w x.val)
      (fun x ↦ (ok x.val).1) allow ?_ (fun x ↦ nn x.val) ?_
    · intro x
      simpa only [val] using marked x.val
    intro i
    let c x := if P.read (z x) i ∈ (F.motion i).space then (0 : ℝ) else w x
    change ∑ x ∈ T.attach, c x.val ≤ _
    rw [sum_attach]
    exact (sum_le_sum_of_subset_of_nonneg (subset_univ T) (by
      intro x _ _
      unfold c
      split <;> simp [nn])).trans (cap i)
  have size := F.size.trans (Nat.mul_le_mul card (Nat.pow_le_pow_right (by decide : 0 < 2) card))
  rw [← sum_filter_add_sum_filter_not univ (fun x ↦ Keep F (z x)) w, Nat.cast_add]
  exact add_le_add kept ((missed F z w nn cap).trans (Nat.cast_le.mpr (Nat.mul_le_mul_right _ size)))

end GroupOptimization.DeltaModularIP.Shared.Packing.QuotientTable

end

/-! # Cographic readings in the corner model

Use the geometric identity for cographic ports to interpret the
readings of a tension as cyclic differences. A nonzero tag supplies
a nonempty slot, hence a base vertex for padding the empty slots.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Packing.CornerReduction

open Finset Assembly StarRefinement OrderPort

variable {G I : Type} [AddCommGroup G] {a v q : ℕ}
    {P : Tables I a G} {D : Graph v a}

theorem vertex [Fintype I] (D : Graph v a) {z : Fin a → ℤ} {τ : I → Tag G}
    (ok : ∀ i, (P.entry i).allow (P.read z i) (τ i)) (nz : ∑ i, (τ i).2 ≠ 0) :
    Nonempty (Fin v) := by
  obtain ⟨i, _, hi⟩ := exists_ne_zero_of_sum_ne_zero nz
  cases eq : P.slot i with
  | empty =>
    have h := ok i
    rw [Slots.read, eq] at h
    exact (hi (congrArg Prod.snd ((P.entry i).trivial _ h))).elim
  | single e => exact ⟨D.tail e⟩
  | triple f => exact ⟨D.tail (f 0)⟩

/-- The ports used for the geometric identity only need to allow zero. -/
theorem reading (hs : P.Shape (.cographic v D)) (base : Fin v) (p : Fin v → ℤ) (i : I) :
    P.read (tension D p) i = Corner.delta (p ∘ corners D base (P.slot i)) := by
  let Q : Ports I a 1 := ⟨P.slot, fun _ _ ↦ 0, fun _ t ↦ t = 0⟩
  have impossible (x) (hx : Q.Feasible (.cographic v D) x) : False := by
    obtain ⟨j, ne⟩ := hx.2.2
    exact ne (hx.2.1 j)
  have valid : Q.Valid (.cographic v D) 0 (fun _ ↦ False) := by
    refine ⟨hs, P.distinct, P.apart, P.cover, fun _ ↦ rfl, ?_, ?_,
      fun _ h ↦ h.elim, fun x hx ↦ (impossible x hx).elim, ?_⟩
    · intro _ s t h g
      exact (congrArg₂ (· + ·) (show s = 0 from h) (show t = 0 from g)).trans (add_zero _)
    · intro j t h
      rw [show t = 0 from h]
      exact P.fits j _ _ (P.entry j).zero
    intro m x hx _
    by_contra! h
    exact impossible _ (hx ⟨0, h⟩)
  exact funext (read_tension valid base p i)

theorem rule [Fintype I] (hs : P.Shape (.cographic v D)) (base : Fin v)
    (hr : P.Rule (.cographic v D) q) :
    Corner.Rule P.entry (fun i ↦ corners D base (P.slot i)) q := by
  intro p b request zero
  refine hr (tension D p) b ⟨p, fun _ ↦ rfl⟩ (fun i ↦ ?_) zero
  rw [reading hs base]
  exact request i

end GroupOptimization.DeltaModularIP.Shared.Packing.CornerReduction

/-! # From corner packing to cographic table packing

Select one threshold cut for each marked tension. Each high reading
remains high, so every low load is bounded by its original load.
The table rule applies to all integral corner potentials with the
same correction budget as in the corner theorem.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Packing

open Finset Assembly OrderPort CornerReduction

theorem cornerReduction :
    open scoped Classical in
    CornerPacking → CographicTables := by
  intro pack q p _
  refine ⟨q, fun L ↦ ?_⟩
  obtain ⟨b, estimate⟩ := pack q L
  refine ⟨b, ?_⟩
  intro G _ _ card _ I _ a v P D shape hr H _ z τ w ker ok mark nn load
  have nz (h) : ∑ i, (τ h i).2 ≠ 0 := fun e ↦ mark h (by rw [e]; exact dvd_zero _)
  cases isEmpty_or_nonempty H with
  | inl empty => simp
  | inr inhabited =>
    obtain ⟨h⟩ := inhabited
    obtain ⟨base⟩ := vertex D (ok h) (nz h)
    let c := fun i ↦ corners D base (P.slot i)
    have potential (j) : ∃ x : Fin v → ℤ, ∀ i, P.read (z j) i = Corner.delta (x ∘ c i) := by
      obtain ⟨x, hx⟩ := ker j
      have eq : z j = tension D x := funext hx
      rw [eq]
      exact ⟨x, reading shape base x⟩
    choose x read using potential
    have allow (j i) : (P.entry i).allow (Corner.delta (x j ∘ c i)) (τ j i) := by
      rw [← read]
      exact ok j i
    choose S t good nonzero high using
      fun j ↦ threshold P.entry c (x j) (τ j) (allow j) (nz j)
    refine estimate card P.entry c (rule shape base hr) S t w good nonzero nn ?_
    intro i
    refine (sum_le_sum fun j _ ↦ ?_).trans (load i)
    rw [read]
    by_cases hi : Corner.delta (x j ∘ c i) ∈ (P.entry i).high
    · simp [hi, high j i hi]
    simp only [hi, ↓reduceIte]
    split <;> simp [nn j]

end GroupOptimization.DeltaModularIP.Shared.Packing

/-!
# Cut packing and the cographic table estimate

All bounds here are uniform over the underlying finite sets. The
proof does not require choosing a subsequence of counterexamples.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Packing

open Finset Matrix Gain GroupConstrainedIP
open scoped Classical

theorem criticalCover : CriticalCover := coverReduction criticalSpacing

theorem shortGaps : ShortGaps := gapReduction criticalCover safeThresholds

theorem cutPacking : CutPacking := stripReduction intervalPins gapRestriction shortGaps

theorem cornerPacking : CornerPacking := cutReduction cutPacking

theorem cographicTables : CographicTables := cornerReduction cornerPacking

end GroupOptimization.DeltaModularIP.Shared.Packing

end
