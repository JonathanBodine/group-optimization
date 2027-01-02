import GroupOptimization.DeltaModularIP.PlaneTopologyAndFlatWalls.BrickArray
import GroupOptimization.DeltaModularIP.PlaneTopologyAndFlatWalls.BrickIncidences
import GroupOptimization.DeltaModularIP.Shared.Brick.Width

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Module
open scoped Classical
open Function
open PlaneWall

theorem apexCentralSpaces_aux_odd {V E : Type} [Fintype E] [Fintype V]
    (G : PlaneWall.Graph V E) (a : V → ZMod 2) (y : E → ZMod 2) :
    gradient G a ⬝ᵥ y = a ⬝ᵥ odd G y := by
  unfold odd dotProduct
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  rw [Finset.sum_comm]
  simp [mul_ite, PlaneWall.gradient, read, sub_eq_add_neg, CharTwo.neg_eq,add_mul,add_comm]

section

open Shared.Brick (shade dx dy finish)
open Shared.Subdivision (tension paths source target Steps Nodes diff)

variable {h : ℕ}

def mixedBricks_aux_lo (l : ↥(links h)) : ↥(sites h) := ⟨l.val.1,l.property.1⟩

def mixedBricks_aux_hi (l : ↥(links h)) : ↥(sites h) := ⟨l.val.2,l.property.2.1⟩

def mixedBricks_aux_tile (j : Brick h) := (Subtype.val : ↥(links h) → _) ⁻¹' brickLinks j

def mixedBricks_aux_point (j : Brick h) (i : Fin 6) : Point :=
  (2*j.2.val + 2 - j.1.val%2 + dx i,j.1.val + 1 + dy i)

theorem mixedBricks_aux_corner (j : Brick h) (i : Fin 6) :
    mixedBricks_aux_point j i ∈ brickSites j := by
  have := (by decide : ∀ i, dx i ≤ 2 ∧ dy i ≤ 1) i
  simp only [mixedBricks_aux_point,brickSites,Set.mem_prod,Set.mem_Icc]
  omega

private theorem mixedBricks_aux_edge (j : Brick h) (i : Fin 6) :
    (mixedBricks_aux_point j (Shared.Brick.start i),mixedBricks_aux_point j (finish i)) ∈ links h := by
  refine ⟨brickArray_aux_sites j (mixedBricks_aux_corner j _),
    brickArray_aux_sites j (mixedBricks_aux_corner j _),?_⟩
  have stride := (by decide : ∀ i,
    (dx (Shared.Brick.start i) + 1 = dx (finish i) ∧ dy (Shared.Brick.start i) = dy (finish i)) ∨
    (dx (Shared.Brick.start i) = dx (finish i) ∧ dy (Shared.Brick.start i) + 1 = dy (finish i) ∧
      dx (Shared.Brick.start i) % 2 = 0 ∧ dy (Shared.Brick.start i) = 0)) i
  simp only [mixedBricks_aux_point,Prod.mk.injEq,Nat.odd_iff]
  omega

def mixedBricks_aux_side (j : Brick h) (i : Fin 6) : ↥(links h) :=
  ⟨_,mixedBricks_aux_edge j i⟩

private theorem mixedBricks_aux_range (j : Brick h) :
    Set.range (mixedBricks_aux_side j) = mixedBricks_aux_tile j := by
  ext l
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨mixedBricks_aux_edge j i,mixedBricks_aux_corner j _,mixedBricks_aux_corner j _⟩
  rcases l with ⟨⟨⟨p,q⟩,⟨r,s⟩⟩,hl⟩
  intro hm
  have hp := hm.2.1
  have hr := hm.2.2
  have step := hl.2.2
  simp only [brickSites,Set.mem_prod,Set.mem_Icc,Prod.mk.injEq,Nat.odd_iff] at hp hr step
  have options : ∃ i : Fin 6,
      p = 2*j.2.val + 2 - j.1.val%2 + dx (Shared.Brick.start i) ∧
      q = j.1.val + 1 + dy (Shared.Brick.start i) ∧
      r = 2*j.2.val + 2 - j.1.val%2 + dx (finish i) ∧
      s = j.1.val + 1 + dy (finish i) := by
    let x := 2*j.2.val + 2 - j.1.val%2
    rcases step with hstep | hstep
    · by_cases hq : q = j.1.val + 1
      · by_cases hp' : p = x
        · refine ⟨0,?_⟩
          norm_num [dx,dy,Shared.Brick.start,finish,Fin.val_add]
          unfold x at hp'
          omega
        · refine ⟨1,?_⟩
          norm_num [dx,dy,Shared.Brick.start,finish,Fin.val_add]
          unfold x at hp'
          omega
      · by_cases hp' : p = x
        · refine ⟨4,?_⟩
          norm_num [dx,dy,Shared.Brick.start,finish,Fin.val_add]
          unfold x at hp'
          omega
        · refine ⟨3,?_⟩
          norm_num [dx,dy,Shared.Brick.start,finish,Fin.val_add]
          unfold x at hp'
          omega
    · by_cases hp' : p = x
      · refine ⟨5,?_⟩
        norm_num [dx,dy,Shared.Brick.start,finish,Fin.val_add]
        unfold x at hp'
        omega
      · refine ⟨2,?_⟩
        norm_num [dx,dy,Shared.Brick.start,finish,Fin.val_add]
        unfold x at hp'
        omega
  obtain ⟨i,hp,hq,hr,hs⟩ := options
  exact ⟨i,Subtype.ext (Prod.ext (Prod.ext hp.symm hq.symm) (Prod.ext hr.symm hs.symm))⟩

theorem mixedBricks_aux_hex (h : ℕ) :
    Shared.Brick.Hexagons (@mixedBricks_aux_lo h) mixedBricks_aux_hi
      mixedBricks_aux_side
      (fun j i ↦ ⟨mixedBricks_aux_point j i,brickArray_aux_sites j (mixedBricks_aux_corner j i)⟩)
      shade := by
  have corner (j : Brick h) : Injective (mixedBricks_aux_point j) := by
    intro i k eq
    simp only [mixedBricks_aux_point,Prod.mk.injEq,Nat.add_right_inj] at eq
    exact (by decide : ∀ i k, dx i = dx k → dy i = dy k → i = k) i k eq.1 eq.2
  refine ⟨?_,fun j _ _ eq ↦ corner j (congrArg Subtype.val eq),?_,?_⟩
  · intro j i k eq
    have he := congrArg Subtype.val eq
    exact (by decide : ∀ i k, Shared.Brick.start i = Shared.Brick.start k → finish i = finish k → i = k)
      i k (corner j (congrArg Prod.fst he)) (corner j (congrArg Prod.snd he))
  · intro j i
    by_cases hi : i.val ≤ 2
    · left
      constructor <;> apply Subtype.ext <;>
        simp [mixedBricks_aux_lo,mixedBricks_aux_hi,mixedBricks_aux_side,Shared.Brick.start,finish,hi]
    right
    constructor <;> apply Subtype.ext <;>
      simp [mixedBricks_aux_lo,mixedBricks_aux_hi,mixedBricks_aux_side,Shared.Brick.start,finish,hi]
  · intro j l same i k eq
    have X := congrArg (fun u : ↥(sites h) ↦ u.val.1) eq
    have Y := congrArg (fun u : ↥(sites h) ↦ u.val.2) eq
    have roweq : j.1.val % 2 = l.1.val % 2 := congrArg (fun t ↦ t.1.val) same
    have coleq : j.2.val % 2 = l.2.val % 2 := congrArg (fun t ↦ t.2.val) same
    have bounds : ∀ i, dx i ≤ 2 ∧ dy i ≤ 1 := by decide
    have := bounds i
    have := bounds k
    dsimp only [mixedBricks_aux_point] at X Y
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

theorem mixedBricks_aux_cycles (h : ℕ) :
    Shared.Brick.Cycles
      (tension (ZMod 2) (@mixedBricks_aux_lo h) mixedBricks_aux_hi) mixedBricks_aux_tile shade := by
  have hc := Shared.Brick.hex _ _ _ _ _ (mixedBricks_aux_hex h)
  simp only [mixedBricks_aux_range] at hc
  exact hc

theorem mixedBricks_aux_size (j : Brick h) : (mixedBricks_aux_tile j).ncard = 6 := by
  rw [← mixedBricks_aux_range,Set.ncard_range_of_injective ((mixedBricks_aux_hex h).edges j),
    Nat.card_fin]

theorem mixedBricks_aux_array (h : ℕ) (hh : 2 ≤ h) :
    Shared.Brick.ArrayOn (@mixedBricks_aux_tile h) := by
  have cross (a b : Brick h) (h : (brickLinks a ∩ brickLinks b).Nonempty) :
      (mixedBricks_aux_tile a ∩ mixedBricks_aux_tile b).Nonempty := by
    obtain ⟨l,hl,hl'⟩ := h
    exact ⟨⟨l,hl.1⟩,hl,hl'⟩
  constructor
  · intro a
    rw [← mixedBricks_aux_range]
    exact Set.range_nonempty _
  · intro i j l eq
    obtain ⟨e,he,_⟩ := (brickArray h hh (i,j) (i,l)).1 rfl eq
    exact cross _ _ ⟨e,he⟩
  · intro i k j eq
    obtain ⟨e,he,_⟩ := (brickArray h hh (i,j) (k,j)).2 eq rfl
    exact cross _ _ ⟨e,he⟩

variable {W E : Type} {G : PlaneWall.Graph W E} (H : Wall G) (full : H.omitted = ∅)

def mixedBricks_aux_d (l : ↥(links H.h)) := H.length l.val - 1

def mixedBricks_aux_f (i : Steps (mixedBricks_aux_d H)) := H.edge i.1.val i.2.val

private def mixedBricks_aux_v : Nodes ↥(sites H.h) (mixedBricks_aux_d H) → W :=
  Sum.elim (fun u ↦ H.vertex u.val) (fun i ↦ H.atStep i.1.val (i.2.val+1))

include full

theorem mixedBricks_aux_valid (l : ↥(links H.h)) :
    l.val ∈ links H.h \ H.omitted := ⟨l.property,by simp [full]⟩

theorem mixedBricks_aux_length (l : ↥(links H.h)) :
    mixedBricks_aux_d H l + 1 = H.length l.val :=
  Nat.sub_add_cancel (H.positive _ (mixedBricks_aux_valid H full l))

theorem mixedBricks_aux_injective : Injective (mixedBricks_aux_f H) := by
  rintro ⟨i,k⟩ ⟨j,l⟩ eq
  have he : (i.val,k.val) = (j.val,l.val) :=
    H.privateEdges (x₁ := (i.val,k.val)) (x₂ := (j.val,l.val))
      ⟨mixedBricks_aux_valid H full i,k.isLt.trans_eq (mixedBricks_aux_length H full i)⟩
      ⟨mixedBricks_aux_valid H full j,l.isLt.trans_eq (mixedBricks_aux_length H full j)⟩ eq
  obtain rfl : i = j := Subtype.ext (congrArg Prod.fst he)
  obtain rfl : k = l := Fin.ext (congrArg Prod.snd he)
  rfl

private theorem mixedBricks_aux_distinct : Injective (mixedBricks_aux_v H) := by
  have inside (i : ↥(links H.h)) (k : Fin (mixedBricks_aux_d H i)) :
      k.val+1 < H.length i.val := (Nat.succ_lt_succ k.isLt).trans_eq (mixedBricks_aux_length H full i)
  have fresh (i : ↥(links H.h)) (k : Fin (mixedBricks_aux_d H i)) :=
    H.fresh _ (mixedBricks_aux_valid H full i) _ (Nat.succ_pos _) (inside i k)
  rintro (u | ⟨i,k⟩) (v | ⟨j,l⟩) eq
  · exact congrArg Sum.inl (Subtype.ext (H.distinct u.property v.property eq))
  · exact (fresh j l ⟨u.val,u.property,eq⟩).elim
  · exact (fresh i k ⟨v.val,v.property,eq.symm⟩).elim
  · have he : (i.val,k.val+1) = (j.val,l.val+1) :=
      H.privateVertices (x₁ := (i.val,k.val+1)) (x₂ := (j.val,l.val+1))
        ⟨mixedBricks_aux_valid H full i,Nat.succ_pos _,inside i k⟩
        ⟨mixedBricks_aux_valid H full j,Nat.succ_pos _,inside j l⟩ eq
    obtain rfl : i = j := Subtype.ext (congrArg Prod.fst he)
    obtain rfl : k = l := Fin.ext (Nat.succ.inj (congrArg Prod.snd he))
    rfl

private theorem mixedBricks_aux_pull (a : W → ZMod 2) (i : Steps (mixedBricks_aux_d H)) :
    gradient G a (mixedBricks_aux_f H i) =
      diff (ZMod 2) (source mixedBricks_aux_lo (mixedBricks_aux_d H))
        (target mixedBricks_aux_hi (mixedBricks_aux_d H)) (a ∘ mixedBricks_aux_v H) i := by
  rcases i with ⟨l,k⟩
  let d := mixedBricks_aux_d H
  have hl := mixedBricks_aux_valid H full l
  have hs : mixedBricks_aux_v H (source mixedBricks_aux_lo d ⟨l,k⟩) =
      H.atStep l.val k.val := by
    induction k using Fin.cases with
    | zero => exact (H.start _ hl).symm
    | succ j => rfl
  have ht : mixedBricks_aux_v H (target mixedBricks_aux_hi d ⟨l,k⟩) =
      H.atStep l.val (k.val+1) := by
    induction k using Fin.lastCases with
    | last =>
      simp only [target, Fin.lastCases_last, Fin.val_last, d,mixedBricks_aux_length H full,
        H.finish _ hl]
      rfl
    | cast j => simp [target,mixedBricks_aux_v]
  change a (G (H.edge l.val k.val) true) - a (G (H.edge l.val k.val) false) =
    a (mixedBricks_aux_v H (target mixedBricks_aux_hi d ⟨l,k⟩)) -
    a (mixedBricks_aux_v H (source mixedBricks_aux_lo d ⟨l,k⟩))
  rw [hs,ht]
  obtain ⟨b,hb,hb'⟩ := H.incident _ hl _ (k.isLt.trans_eq (mixedBricks_aux_length H full l))
  cases b <;> simp_all only [Bool.not_false,Bool.not_true,sub_eq_add_neg,CharTwo.neg_eq,add_comm]

theorem mixedBricks_aux_paths :
    Shared.Replication.copies (cut G) (mixedBricks_aux_f H) =
      paths (ZMod 2) mixedBricks_aux_lo mixedBricks_aux_hi (mixedBricks_aux_d H) := by
  ext x
  constructor
  · rintro ⟨_,⟨a,rfl⟩,rfl⟩
    exact ⟨a ∘ mixedBricks_aux_v H, funext fun i ↦ (mixedBricks_aux_pull H full a i).symm⟩
  rintro ⟨a,rfl⟩
  let b := Function.extend (mixedBricks_aux_v H) a 0
  refine ⟨_,⟨b,rfl⟩,?_⟩
  have eq : b ∘ mixedBricks_aux_v H = a :=
    funext fun i ↦ (mixedBricks_aux_distinct H full).extend_apply a 0 i
  funext i
  exact (mixedBricks_aux_pull H full b i).trans (by rw [eq])

open Shared.Brick (strands expanded)

private theorem mixedBricks_aux_strands : strands (mixedBricks_aux_f H) = fun l ↦ H.path l.val := by
  funext l
  ext e
  constructor
  · rintro ⟨⟨m,k⟩,hm,rfl⟩
    change m = l at hm
    subst m
    exact ⟨mixedBricks_aux_valid H full _,k.val,k.isLt.trans_eq (mixedBricks_aux_length H full l),rfl⟩
  rintro ⟨_,i,hi,rfl⟩
  exact ⟨⟨l,⟨i,hi.trans_eq (mixedBricks_aux_length H full l).symm⟩⟩,rfl,rfl⟩

private theorem mixedBricks_aux_expand :
    expanded (mixedBricks_aux_f H) mixedBricks_aux_tile = H.brick := by
  funext j
  ext e
  constructor
  · rintro ⟨⟨l,k⟩,hl,rfl⟩
    refine Set.mem_iUnion₂.mpr ⟨l.val,hl,?_⟩
    exact ⟨mixedBricks_aux_valid H full _,k.val,k.isLt.trans_eq (mixedBricks_aux_length H full l),rfl⟩
  intro he
  obtain ⟨l,hl,_,i,hi,rfl⟩ := Set.mem_iUnion₂.mp he
  let m : ↥(links H.h) := ⟨l,hl.1⟩
  exact ⟨⟨m,⟨i,hi.trans_eq (mixedBricks_aux_length H full m).symm⟩⟩,hl,rfl⟩

theorem mixedBricks_aux_subdivision [Fintype W] [Fintype E] :
    Shared.Brick.ArrayOn H.brick ∧
    Shared.Brick.Paths (fun l : ↥(links H.h) ↦ H.path l.val) H.brick 6 := by
  have covered (l : ↥(links H.h)) : ∃ j, l ∈ mixedBricks_aux_tile j := by
    have step : H.edge l.val 0 ∈ H.edges := Set.mem_iUnion₂.mpr
      ⟨_,l.property,mixedBricks_aux_valid H full l,0,H.positive _ (mixedBricks_aux_valid H full l),rfl⟩
    obtain ⟨j,hj⟩ := (brickIncidences H full).1 _ step
    obtain ⟨m,hm,hv,i,hi,eq⟩ := Set.mem_iUnion₂.mp hj
    have same : m = l.val := congrArg Prod.fst (H.privateEdges (x₁ := (m,i)) (x₂ := (l.val,0))
      ⟨hv,hi⟩ ⟨mixedBricks_aux_valid H full l,H.positive _ (mixedBricks_aux_valid H full l)⟩ eq)
    exact ⟨j,show l.val ∈ brickLinks j from same ▸ hm⟩
  have eq := Shared.Brick.expand _ _ 6 mixedBricks_aux_tile _ _
    (mixedBricks_aux_injective H full) (mixedBricks_aux_array H.h H.order)
    (fun j ↦ (mixedBricks_aux_size j).le) covered
  rw [mixedBricks_aux_strands H full,mixedBricks_aux_expand H full] at eq
  exact eq

theorem mixedBricks_aux_cut [Fintype E] :
    Shared.Brick.Cycles (cut G) H.brick shade := by
  rw [← mixedBricks_aux_expand H full]
  apply Shared.Brick.lift (cut G) (fun j ↦ Sigma.fst ⁻¹' mixedBricks_aux_tile j)
    shade _ (mixedBricks_aux_injective H full)
  rw [mixedBricks_aux_paths H full]
  exact Shared.Brick.series _ _ _ _ Sigma.fst (fun i ↦ ⟨⟨i,0⟩,rfl⟩)
    (Shared.Subdivision.pathDual _ _ _) (mixedBricks_aux_cycles H.h)

omit full in
theorem mixedBricks_aux_elementary (h : ℕ) : cut (elementaryWall h) =
    tension (ZMod 2) (@mixedBricks_aux_lo h) mixedBricks_aux_hi := by
  rfl

end
end GroupOptimization.DeltaModularIP
end
