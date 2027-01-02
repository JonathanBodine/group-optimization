import GroupOptimization.DeltaModularIP.Shared.Patchwork.Section
import GroupOptimization.DeltaModularIP.Shared.PathExchange.ExchangeTransfer
import GroupOptimization.DeltaModularIP.Shared.Perimeter.Local

/-! # Cost of completing the steps and of the first edit -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.RationalWall

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations PotentialTable TableRegion Subdivision Tracks Wall Perimeter PortCut

variable {F I H : Type} {r y n k a b : ℕ} {P Q : Site r} {D : Link r → ℕ}
    {T : Relations.Rel F (Mark D)} {q : F → H} {B : Set (Site r)} {o : Site r}
    {x : I → ℕ}

open Replication PortCut Patchwork

variable {L : Submodule ℚ (F ⊕ Steps D → ℚ)} {d p : ℕ}

theorem fullSteps :
    ∀ {F : Type} [Fintype F] (r d p : ℕ) (D : Link r → ℕ)
      (L : Submodule ℚ (F ⊕ Steps D → ℚ)), Input d p D L →
        ∃ U : Relations.Rel F (Steps D), modTwo L ≤ U ∧ distance (modTwo L) U ≤ Nat.log 2 d ∧
          U.map (marks F (Steps D)) = paths (ZMod 2) (lo r) (hi r) D ∧
          ¬ HasMinor U (Clique.gradient ((2 * Nat.log 2 d + 1)*p)) := by
  intro F _ r d p D L hyp
  let f := Sum.inr (α := F) (β := Steps D)
  have inj : Injective f := Sum.inr_injective
  obtain ⟨incl,cost⟩ := projectionLoss L f inj
  obtain ⟨U,sub,proj,change⟩ := complete (modTwo L) f _ inj incl
  have bound := change.le.trans (cost.trans (Nat.log_mono_right hyp.1))
  refine ⟨U,sub,bound,?_,fun clique ↦ hyp.2.2 (nearClique U (modTwo L) p _ ?_ clique)⟩
  · change copies U f = _
    rw [proj,show copies L f = _ from hyp.2.1,paths,tensionReduction]
    rfl
  rwa [distance_comm]

theorem initial :
    ∀ d p, ∃ k b r₀ : ℕ, 1 ≤ k ∧ 1 ≤ b ∧ 10 ≤ r₀ ∧
      ∀ r, r₀ ≤ r → ∀ (D : Link r → ℕ) {F : Type} [Fintype F]
        (L : Submodule ℚ (F ⊕ Steps D → ℚ)), Input d p D L → Perimeter.Near D (modTwo L) k b := by
  intro d p
  obtain ⟨k,b,r₀,pos,pos',_,build⟩ := firstLocal ((2 * Nat.log 2 d + 1)*p)
  refine ⟨k,Nat.log 2 d + b,max r₀ 10,pos,by omega,by omega,?_⟩
  intro r tall D F _ L hyp
  obtain ⟨U,_,bound,proj,exclude⟩ := fullSteps r d p D L hyp
  obtain ⟨H,inst,T,q,B,faith,ev,few,edit,parts⟩ :=
    build r (by omega) D U proj exclude
  exact ⟨H,inst,T,q,B,faith,ev,few,(distance_triangle _ _ _).trans (Nat.add_le_add bound edit),parts⟩

theorem flags :
    ∀ {E : Type} [Fintype E] (L : Submodule ℚ (E → ℚ)) (X : Space E) (d b : ℕ),
      rho L ≤ d → distance (modTwo L) X ≤ b → Flag.nonregularity X ≤ 2*d + 2*b := by
  intro E _ L X d b cap cost
  obtain ⟨le,le'⟩ := cappedFlags d L (rho_le_iff.mp cap)
  have change := Flag.lipschitz X (modTwo L)
  have bound := codimSum_le_twice_distance X (modTwo L)
  rw [distance_comm] at bound
  omega

end GroupOptimization.DeltaModularIP.Shared.RationalWall

end

/-! # From the single-path bound to the three simultaneous conclusions -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.RationalWall

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations PotentialTable TableRegion Subdivision Tracks Wall Perimeter PortCut

variable {F I H : Type} {r y n k a b : ℕ} {P Q : Site r} {D : Link r → ℕ}
    {T : Relations.Rel F (Mark D)} {q : F → H} {B : Set (Site r)} {o : Site r}
    {x : I → ℕ}

open Replication PortCut Patchwork

variable {L : Submodule ℚ (F ⊕ Steps D → ℚ)} {d p : ℕ}

theorem localize :
    ∀ {F : Type} [Fintype F] (r k d b h : ℕ) (D : Link r → ℕ)
      (L : Submodule ℚ (F ⊕ Steps D → ℚ)),
      10 ≤ r → sizeBound k d b h ≤ r → rho L ≤ d → Perimeter.Near D (modTwo L) k b →
      (∀ T, Faithful T → EvenMarks T → distance (modTwo L) (wallSpace D T) ≤ b → PathTest D T h) →
        Located D (modTwo L) (k+1) (b+(joint k h+1)) (sizeBound k d b h) := by
  intro F _ r k d b h D L tall big cap near test
  let m := 2 * (2*d + 2*(b+(joint k h+1))) + 1
  let Z := 2 * Patchwork.units k m
  let c := PortCut.scale k (joint k h)
  have hc : 0 < c := by unfold c PortCut.scale; positivity
  have hz : 0 < Z := by unfold Z Patchwork.units; positivity
  change c * Z ≤ r at big
  obtain ⟨H,inst,T,q,B,faith,ev,few,cost,loc⟩ := near
  obtain ⟨T',t,o,x,y,n,long,price,small,good⟩ :=
    PortCut.second r k b h D _ T q B tall
      ((Nat.le_mul_of_pos_right c hz).trans big) faith few cost loc (test T faith ev cost)
  have room' : Z ≤ n := Nat.le_of_mul_le_mul_left (big.trans long) hc
  have estimate := flags L _ d _ cap price
  have limit : 2 * Flag.nonregularity (wallSpace D T') < m := by unfold m; omega
  obtain ⟨x',y',n',size,good',both⟩ :=
    third r k x y n m D T' t (insert o B) o tall room' limit good
  refine ⟨_,inferInstance,T',t,_,o,k,x',y',n',Nat.le_succ k,small,price,?_,good',both⟩
  exact long.trans ((Nat.mul_le_mul_left c size).trans_eq (Nat.mul_assoc c Z n').symm)

theorem uniform :
    ∀ (ok : ∀ r, (Link r → ℕ) → Prop) (d p : ℕ),
      (∀ b, ∃ h, ∀ r, 10 ≤ r → ∀ D, ok r D → ∀ {F : Type} [Fintype F]
        (L : Submodule ℚ (F ⊕ Steps D → ℚ)) (T : Relations.Rel F (Mark D)),
        Input d p D L → Faithful T → EvenMarks T →
        distance (modTwo L) (wallSpace D T) ≤ b → PathTest D T h) → Family ok d p := by
  intro ok d p path
  obtain ⟨k,b,r₀,hk,hb,tall,base⟩ := initial d p
  obtain ⟨h,small⟩ := path b
  let c := sizeBound k d b h
  have pos : 1 ≤ c := by
    change 0 < c
    unfold c sizeBound PortCut.scale Patchwork.units
    positivity
  refine ⟨k+1,b+(joint k h+1),c,max c r₀,by omega,by omega,pos,by omega,?_⟩
  intro r big D accept F _ L hyp
  exact localize r k d b h D L (by omega) ((le_max_left _ _).trans big) hyp.1
    (base r (by omega) D L hyp) (fun T ↦ small r (by omega) D accept L T hyp)

theorem fromShort :
    Short → Localization := by
  intro step d p hd hp
  refine uniform _ d p (fun b ↦ ?_)
  obtain ⟨h,test⟩ := step d p b hd hp
  exact ⟨h,fun r tall D _ ↦ test r tall D⟩

end GroupOptimization.DeltaModularIP.Shared.RationalWall

end

/-! # A common display with all three localization conclusions -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.RationalWall

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations PotentialTable TableRegion Subdivision Tracks Wall Perimeter PortCut

variable {F I H : Type} {r y n k a b : ℕ} {P Q : Site r} {D : Link r → ℕ}
    {T : Relations.Rel F (Mark D)} {q : F → H} {B : Set (Site r)} {o : Site r}
    {x : I → ℕ}

open Replication PortCut Patchwork

variable {L : Submodule ℚ (F ⊕ Steps D → ℚ)} {d p : ℕ}

theorem short : Short := by
  intro d p b _ _
  obtain ⟨k,control⟩ := PathExchange.windowTest d p b
  refine ⟨k,?_⟩
  intro r tall D F _ L T hyp faith ev dist x y n _ _ win l left right
  have sub : square r (x+n) (y+n) (2*n) ⊆ square r x y (4*n) := by
    intro P hp
    simp only [square,Set.mem_ofPred_eq] at hp ⊢
    omega
  exact control r D L T tall hyp faith ev dist _ l (sub.trans win)
    (fun h ↦ left (sub h)) (fun h ↦ right (sub h))

theorem localization : Localization := fromShort short

end GroupOptimization.DeltaModularIP.Shared.RationalWall

end

/-! # Arbitrarily oriented steps in the localization theorem -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.RationalWall

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication Subdivision

variable {F V E I : Type} {a z : I → V} {d b p r : ℕ} {U X : Space E}

open Wall

theorem oriented :
    ∀ d p, 2 ≤ d → 5 ≤ p → ∃ a b c r₀ : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ 1 ≤ c ∧ 10 ≤ r₀ ∧
      ∀ r, r₀ ≤ r → ∀ (D : Link r → ℕ) {F : Type} [Fintype F]
        (L : Submodule ℚ (F ⊕ Steps D → ℚ)) (s : Steps D → Bool),
        rho L ≤ d → copies L Sum.inr = signed D s →
        ¬ HasMinor (modTwo L) (Clique.gradient p) → Located D (modTwo L) a b c := by
  intro d p hd hp
  obtain ⟨a,b,c,r₀,ha,hb,hc,ht,loc⟩ := localization d p hd hp
  refine ⟨a,b,c,r₀,ha,hb,hc,ht,?_⟩
  intro r tall D F _ L s hL exactSteps excl
  let σ : F ⊕ Steps D → Bool := Sum.elim (fun _ ↦ false) s
  obtain ⟨cap,red⟩ := reorient σ L
  have sq : (turn s).comp (turn s) = LinearMap.id := by
    ext x e
    cases h : s e <;> simp [turn,h]
  have commute : (read ℚ (@Sum.inr F (Steps D))).comp (turn σ) =
      (turn s).comp (read ℚ Sum.inr) := rfl
  rw [← red]
  refine loc r tall D trivial _ ⟨?_,?_,by rwa [red]⟩
  · rwa [rho,cap]
  change (L.map (turn σ)).map (read ℚ Sum.inr) = _
  rw [← Submodule.map_comp,commute,Submodule.map_comp]
  change (copies L Sum.inr).map (turn s) = _
  rw [exactSteps,signed,← Submodule.map_comp,sq,Submodule.map_id]

end GroupOptimization.DeltaModularIP.Shared.RationalWall

end

/-! # Localizing the full original label set -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.RationalWall

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication Subdivision

variable {F V E I : Type} {a z : I → V} {d b p r : ℕ} {U X : Space E}

open Wall PotentialTable

theorem labelled :
    ∀ d p, 2 ≤ d → 5 ≤ p → ∃ a b c r₀ : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ 1 ≤ c ∧ 10 ≤ r₀ ∧
      ∀ r, r₀ ≤ r → ∀ {E : Type} [Fintype E] (L : Submodule ℚ (E → ℚ)),
        rho L ≤ d → On L r → ¬ HasMinor (modTwo L) (Clique.gradient p) → Given L r a b c := by
  intro d p hd hp
  obtain ⟨a,b,c,r₀,ha,hb,hc,ht,loc⟩ := oriented d p hd hp
  refine ⟨a,b,c,r₀,ha,hb,hc,ht,?_⟩
  intro r tall E _ L hL wall excl
  obtain ⟨D,s,f,inj,proj⟩ := wall
  obtain ⟨F,inst,e,back⟩ := completion f inj
  have hit : copies (copies L e) Sum.inr = signed D s := by
    rw [copies_comp,show e ∘ Sum.inr = f from funext back,proj]
  have minor : HasMinor (modTwo L) (copies (modTwo L) e) :=
    (Minor.refl : Minor (modTwo L) (modTwo L)).has.relabel e
  refine ⟨D,s,F,inst,e,hit,?_⟩
  rw [← modTwo_copies e.surjective]
  exact loc r tall D _ s (by rwa [rho_copies e.surjective]) hit (by
    rw [modTwo_copies e.surjective]
    exact fun meet ↦ excl (minor.trans meet))

end GroupOptimization.DeltaModularIP.Shared.RationalWall

end
