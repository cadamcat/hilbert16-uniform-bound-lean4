import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.Monomials.AnchorBackgroundJets
import Hilbert16.Blueprint.Elimination.Monomials.BoundedBackgroundJets
import Hilbert16.Blueprint.Elimination.Monomials.CurrentScaleChart
import Hilbert16.Blueprint.Elimination.Monomials.CurrentWidth
import Hilbert16.Blueprint.Elimination.Monomials.Value
import Hilbert16.Blueprint.Elimination.Normalization.SamePacketFlag
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.TailAtlasWitness
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.AnchorJetsLinear
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.Blueprint.Systems
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # Ordinary coordinates and changes of independent ordinary inputs -/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter Elimination
open scoped Topology

/-- A finite coordinate selector is a continuous linear map. -/
def coordinateSelector {𝕜 : Type} [NormedField 𝕜] {a d : ℕ} (index : Fin d → Fin a) :
    (Fin a → 𝕜) →L[𝕜] (Fin d → 𝕜) :=
  ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj (index j)

@[simp] theorem coordinateSelector_apply {𝕜 : Type} [NormedField 𝕜] {a d : ℕ}
    (index : Fin d → Fin a) (x : Fin a → 𝕜) (j : Fin d) :
    coordinateSelector index x j = x (index j) := rfl

/-- Pullback retains the representative and its actual lift; domains are
the full inverse images of the original open domains. -/
def LiftedFunction.linearPullback {Tag : Type} {d e : ℕ}
    (L : ComplexSpace e →L[ℂ] ComplexSpace d) (f : LiftedFunction Tag d) :
    LiftedFunction Tag e where
  Representative := f.Representative
  tag := f.tag
  domain := fun r => L ⁻¹' f.domain r
  domain_open := fun r => (f.domain_open r).preimage L.continuous
  value := fun r x => f.value r (L x)
  smooth := fun r => (f.smooth r).comp (L.restrictScalars ℝ).contDiff.contDiffOn
    (fun _ hx => hx)
  overlap := fun _ _ h _ hx => f.overlap _ _ h hx

@[simp] theorem LiftedFunction.linearPullback_id {Tag : Type} {d : ℕ}
    (f : LiftedFunction Tag d) :
    LiftedFunction.linearPullback (ContinuousLinearMap.id ℂ (ComplexSpace d)) f = f := by
  cases f
  rfl

/-- Actual surjective coordinate pullbacks retain nonempty representative
domains, with the same lift and value at a chosen preimage. -/
theorem LiftedFunction.linearPullback_nonvacuity {Tag : Type} {d e : ℕ}
    (L : ComplexSpace e →L[ℂ] ComplexSpace d) (surjective : Function.Surjective L)
    (f : LiftedFunction Tag d) (r : f.Representative) (x : ComplexSpace d)
    (hx : x ∈ f.domain r) :
    ∃ y ∈ (f.linearPullback L).domain r,
      (f.linearPullback L).tag r = f.tag r ∧ (f.linearPullback L).value r y = f.value r x := by
  obtain ⟨y, hy⟩ := surjective x
  exact ⟨y, by simpa only [LiftedFunction.linearPullback, mem_preimage, hy] using hx,
    rfl, by change f.value r (L y) = _; rw [hy]⟩

/-- Added ordinary variables occur before the retained free coordinates. -/
def passiveInputIndex (n q k : ℕ) : Fin (n + k) → Fin ((n + q) + k) :=
  Fin.addCases (fun j => Fin.castAdd k (Fin.castAdd q j))
    (fun j => Fin.natAdd (n + q) j)

def passiveOrdinaryProjection {𝕜 : Type} [NormedField 𝕜] (n q : ℕ) :
    (Fin (n + q) → 𝕜) →L[𝕜] (Fin n → 𝕜) :=
  coordinateSelector (Fin.castAdd q)

def passiveInputProjection {𝕜 : Type} [NormedField 𝕜] (n q k : ℕ) :
    (Fin ((n + q) + k) → 𝕜) →L[𝕜] (Fin (n + k) → 𝕜) :=
  coordinateSelector (passiveInputIndex n q k)

/-- Insert any independent passive values without changing an old input. -/
def passiveInputInsert {𝕜 : Type} (n q k : ℕ) (x : Fin (n + k) → 𝕜)
    (v : Fin q → 𝕜) : Fin ((n + q) + k) → 𝕜 :=
  Fin.append (Fin.append (fun j => x (Fin.castAdd k j)) v)
    (fun j => x (Fin.natAdd n j))

@[simp] theorem passiveInputProjection_insert {𝕜 : Type} [NormedField 𝕜]
    (n q k : ℕ) (x : Fin (n + k) → 𝕜) (v : Fin q → 𝕜) :
    passiveInputProjection n q k (passiveInputInsert n q k x v) = x := by
  funext j
  refine Fin.addCases (fun _ => ?_) (fun _ => ?_) j <;>
    simp [passiveInputProjection, passiveInputIndex, passiveInputInsert]

theorem passiveInputProjection_surjective {𝕜 : Type} [NormedField 𝕜] (n q k : ℕ) :
    Function.Surjective (passiveInputProjection (𝕜 := 𝕜) n q k) :=
  fun x => ⟨passiveInputInsert n q k x 0, passiveInputProjection_insert n q k x 0⟩

@[simp] theorem passiveOrdinaryProjection_point {n q : ℕ} (b : Space n) (r : Space q) :
    passiveOrdinaryProjection n q (Fin.append b r) = b := by
  funext j
  simp [passiveOrdinaryProjection]

def ordinaryPermutationPoint {n : ℕ} (σ : Equiv.Perm (Fin n)) (b : Space n) : Space n :=
  fun j => b (σ.symm j)

def ordinaryPermutationInputIndex {n : ℕ} (k : ℕ) (σ : Equiv.Perm (Fin n)) :
    Fin (n + k) → Fin (n + k) :=
  Fin.addCases (fun j => Fin.castAdd k (σ j)) (fun j => Fin.natAdd n j)

def ordinaryPermutationInput {𝕜 : Type} [NormedField 𝕜] {n : ℕ} (k : ℕ)
    (σ : Equiv.Perm (Fin n)) : (Fin (n + k) → 𝕜) →L[𝕜] (Fin (n + k) → 𝕜) :=
  coordinateSelector (ordinaryPermutationInputIndex k σ)

@[simp] theorem ordinaryPermutationPoint_base {n : ℕ} (σ : Equiv.Perm (Fin n))
    (b : Space n) : coordinateSelector σ (ordinaryPermutationPoint σ b) = b := by
  funext j
  simp [ordinaryPermutationPoint]

@[simp] theorem ordinaryPermutationInput_inverse {𝕜 : Type} [NormedField 𝕜] {n : ℕ}
    (k : ℕ) (σ : Equiv.Perm (Fin n)) (x : Fin (n + k) → 𝕜) :
    ordinaryPermutationInput k σ (ordinaryPermutationInput k σ.symm x) = x := by
  funext j
  refine Fin.addCases (fun _ => ?_) (fun _ => ?_) j <;>
    simp [ordinaryPermutationInput, ordinaryPermutationInputIndex]

theorem ordinaryPermutationInput_surjective {𝕜 : Type} [NormedField 𝕜] {n : ℕ}
    (k : ℕ) (σ : Equiv.Perm (Fin n)) :
    Function.Surjective (ordinaryPermutationInput (𝕜 := 𝕜) k σ) :=
  fun x => ⟨ordinaryPermutationInput k σ.symm x, ordinaryPermutationInput_inverse k σ x⟩

/-- Literal independent-coordinate transport of the entire old raw atlas,
background raw atlases, logarithms and terminal analytic coefficients.
The real domain and selected regime are retained under the same map.
Source: 04-calculus.tex:34–42,95–109,141–158,210–241,1089–1144. -/
def OrdinaryPacketTransport {Tag : Type} {m n n' k : ℕ} {F : FlagSignature m k}
    {b : Space n} {b' : Space n'} (P : RealPacketField Tag F n b)
    (Q : RealPacketField Tag F n' b')
    (ordinary : Space n' →L[ℝ] Space n) (base : ordinary b' = b)
    (input : Space (n' + k) →L[ℝ] Space (n + k))
    (complexInput : ComplexSpace (n' + k) →L[ℂ] ComplexSpace (n + k)) : Prop :=
  Q.core.freeDomain = P.core.freeDomain ∧
  (∀ x, x ∈ Q.core.realDomain ↔ input x ∈ P.core.realDomain) ∧
  (∀ x ∈ Q.core.realDomain, Q.value x = P.value (input x)) ∧
  Q.core.central = P.core.central.linearPullback complexInput ∧
  (∀ sign α, Q.core.raw sign α = (P.core.raw sign α).linearPullback complexInput) ∧
  (∀ sign j l, Q.core.background sign j l =
    (P.core.background sign j l).linearPullback complexInput) ∧
  (∀ sign j l, Q.core.logarithm sign j l =
    (P.core.logarithm sign j l).linearPullback complexInput) ∧
  (∀ l sign α, (Q.core.backgroundAtlas l).raw sign α =
    ((P.core.backgroundAtlas l).raw sign α).linearPullback complexInput) ∧
  (∀ sign ν, (Q.core.tree.array sign).coeff ν =
    ComplexOrdinaryGerm.pullback ordinary (ordinary.analyticAt _) base
      ((P.core.tree.array sign).coeff ν)) ∧
  (∀ l sign ν, ((Q.core.backgroundAtlas l).tree.array sign).coeff ν =
    ComplexOrdinaryGerm.pullback ordinary (ordinary.analyticAt _) base
      (((P.core.backgroundAtlas l).tree.array sign).coeff ν)) ∧
  (∀ x ∈ Q.core.realDomain, Q.core.realLift x = P.core.realLift (input x)) ∧
  (∀ x ∈ Q.core.realDomain, Q.scale x = P.scale (input x)) ∧
  (∀ a, input (Q.data.regime.point a) = P.data.regime.point a) ∧
  Q.core.PrimitiveLift = P.core.PrimitiveLift ∧
  (∀ t, HEq (Q.core.primitiveLift t) (P.core.primitiveLift t)) ∧
  (∀ sign j α, Q.core.tree.children sign j α = P.core.tree.children sign j α) ∧
  ((∀ l sign j α, (Q.core.backgroundAtlas l).tree.children sign j α =
    (P.core.backgroundAtlas l).tree.children sign j α) ∧
   (∀ t, t ∈ Q.core.ordinaryDomain ↔ ordinary t ∈ P.core.ordinaryDomain) ∧
   (∀ l, (Q.core.backgroundAtlas l).central =
     (P.core.backgroundAtlas l).central.linearPullback complexInput) ∧
   (∀ l sign ν,
     (∀ z, z ∈ ((Q.core.backgroundAtlas l).coefficient sign ν).domain ↔
       (fun j => complexInput (Fin.append z 0) (Fin.castAdd k j)) ∈
         ((P.core.backgroundAtlas l).coefficient sign ν).domain) ∧
     ∀ z, ((Q.core.backgroundAtlas l).coefficient sign ν).value z =
       ((P.core.backgroundAtlas l).coefficient sign ν).value
         (fun j => complexInput (Fin.append z 0) (Fin.castAdd k j)))) ∧
  (∃ cutoff : Q.core.Cutoff ≃ P.core.Cutoff, ∀ c,
    Q.core.cutoff c = (P.core.cutoff (cutoff c)).linearPullback complexInput) ∧
  ∀ h : Q.path_supply.History, ∃ g : P.path_supply.History,
    ((Q.path_supply.state h).family.test ()).path = ((P.path_supply.state g).family.test ()).path ∧
    (∀ z, complexInput (((Q.path_supply.state h).family.test ()).input z) =
      ((P.path_supply.state g).family.test ()).input z) ∧
    (∀ sign j, ((Q.path_supply.state h).evaluation ()).lift sign j =
      ((P.path_supply.state g).evaluation ()).lift sign j)

private theorem ordinary_germ_identity {n : ℕ} {b : Space n}
    (f : ComplexOrdinaryGerm b) :
    ComplexOrdinaryGerm.pullback (ContinuousLinearMap.id ℝ (Space n))
      ((ContinuousLinearMap.id ℝ (Space n)).analyticAt b) rfl f = f := by
  apply Subtype.ext
  rcases f.property with ⟨g, hg, _⟩
  change f.val.compTendsto (fun x : Space n => x) tendsto_id = f.val
  rw [← hg]
  rfl

/-- Identity transport witnesses the full predicate on any actual packet,
including its genuine old regime and all background/leaf data. -/
theorem ordinary_packet_transport_identity {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} (P : RealPacketField Tag F n b) :
    OrdinaryPacketTransport P P (ContinuousLinearMap.id ℝ (Space n)) rfl
      (ContinuousLinearMap.id ℝ (Space (n + k)))
      (ContinuousLinearMap.id ℂ (ComplexSpace (n + k))) := by
  have hproj : ∀ z : ComplexSpace n,
      (fun j => (ContinuousLinearMap.id ℂ (ComplexSpace (n + k))) (Fin.append z 0) (Fin.castAdd k j)) = z := by
    intro z
    funext j
    simp [Fin.append_left]
  refine ⟨rfl, fun _ => Iff.rfl, fun _ _ => rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl, rfl, fun _ => HEq.rfl,
    fun _ _ _ => rfl,
    ⟨fun _ _ _ _ => rfl, fun _ => Iff.rfl, fun _ => by simp,
      fun _ _ _ => ⟨fun z => by rw [hproj z], fun z => by rw [hproj z]⟩⟩, ?_, ?_⟩
  · simp
  · intros; simp
  · intros; simp
  · intros; simp
  · intros; simp
  · intros; exact (ordinary_germ_identity _).symm
  · intros; exact (ordinary_germ_identity _).symm
  · exact ⟨Equiv.refl _, fun _ => by simp⟩
  · exact fun h => ⟨h, rfl, fun _ => rfl, fun _ _ => rfl⟩

private theorem ordinaryCoefficient_ext {n : ℕ} {b : Space n} {c : ComplexOrdinaryGerm b}
    {C₁ C₂ : OrdinaryCoefficient n b c}
    (hdom : ∀ z, z ∈ C₁.domain ↔ z ∈ C₂.domain)
    (hval : ∀ z, C₁.value z = C₂.value z) : C₁ = C₂ := by
  cases C₁; cases C₂
  congr
  · exact Set.ext hdom
  · exact funext hval

private theorem coefficientArray_ext {m : ℕ} {R : Type} [Zero R]
    {A₁ A₂ : Retest.CoefficientArray m R}
    (h : ∀ ν, A₁.coeff ν = A₂.coeff ν) : A₁ = A₂ := by
  cases A₁; cases A₂
  congr
  exact funext h

private theorem packetTree_ext {m n : ℕ} {b : Space n}
    {T₁ T₂ : PacketTree m n b}
    (hchildren : ∀ sign j α, T₁.children sign j α = T₂.children sign j α)
    (harray : ∀ sign ν, (T₁.array sign).coeff ν = (T₂.array sign).coeff ν) :
    T₁ = T₂ := by
  cases T₁; cases T₂
  congr
  · funext sign j α
    exact hchildren sign j α
  · funext sign
    exact coefficientArray_ext (harray sign)

private theorem packetAtlas_ext {Tag : Type} {m k n : ℕ} {F : FlagSignature m k}
    {b : Space n} {A₁ A₂ : PacketAtlas Tag F n b}
    (htree : A₁.tree = A₂.tree)
    (hraw : ∀ sign α, A₁.raw sign α = A₂.raw sign α)
    (hcentral : A₁.central = A₂.central)
    (hdom : ∀ sign ν z, z ∈ (A₁.coefficient sign ν).domain ↔ z ∈ (A₂.coefficient sign ν).domain)
    (hval : ∀ sign ν z, (A₁.coefficient sign ν).value z = (A₂.coefficient sign ν).value z) :
    A₁ = A₂ := by
  cases A₁ with
  | mk tree₁ raw₁ raw_ind₁ central₁ central_hol₁ root_cov₁ root_id₁ coeff₁ term_id₁ abs_raw₁ =>
    cases A₂ with
    | mk tree₂ raw₂ raw_ind₂ central₂ central_hol₂ root_cov₂ root_id₂ coeff₂ term_id₂ abs_raw₂ =>
      dsimp at htree hraw hcentral hdom hval
      subst htree
      have hraw' : raw₁ = raw₂ := funext fun sign => funext fun α => hraw sign α
      subst hraw'
      subst hcentral
      have hcoeff' : coeff₁ = coeff₂ := funext fun sign => funext fun ν =>
        ordinaryCoefficient_ext (hdom sign ν) (hval sign ν)
      subst hcoeff'
      rfl

/-- Two `OrdinaryPacketTransport` witnesses along the same linear pullback maps
from packets `P₁, P₂` satisfying `SamePacketFlag P₁ P₂` preserve `SamePacketFlag`
on the transported packets `Q₁, Q₂`.
Source: `04-calculus.tex:95–109,210–241,1089–1144`; `05-elimination.tex:35–39,841–851`. -/
theorem OrdinaryPacketTransport.samePacketFlag
    {Tag : Type} {m n n' k : ℕ} {F : FlagSignature m k}
    {b : Space n} {b' : Space n'}
    {P₁ P₂ : RealPacketField Tag F n b}
    {Q₁ Q₂ : RealPacketField Tag F n' b'}
    {ordinary : Space n' →L[ℝ] Space n} {base : ordinary b' = b}
    {input : Space (n' + k) →L[ℝ] Space (n + k)}
    {complexInput : ComplexSpace (n' + k) →L[ℂ] ComplexSpace (n + k)}
    (hflag : SamePacketFlag P₁ P₂)
    (H₁ : OrdinaryPacketTransport P₁ Q₁ ordinary base input complexInput)
    (H₂ : OrdinaryPacketTransport P₂ Q₂ ordinary base input complexInput) :
    SamePacketFlag Q₁ Q₂ := by
  rcases H₁ with ⟨hfree₁, hdom₁, _, _, _, hbg₁, hlog₁, hbgraw₁, _, hbgarr₁,
    hlift₁, hscale₁, _, _, _, _, ⟨hbgch₁, hord₁, hbgcent₁, hbgcoeff₁⟩, _, _⟩
  rcases H₂ with ⟨hfree₂, hdom₂, _, _, _, hbg₂, hlog₂, hbgraw₂, _, hbgarr₂,
    hlift₂, hscale₂, _, _, _, _, ⟨hbgch₂, hord₂, hbgcent₂, hbgcoeff₂⟩, _, _⟩
  refine {
    ordinary_subset := fun t ht =>
      (hord₁ t).mpr (hflag.ordinary_subset ((hord₂ t).mp ht))
    free_eq := hfree₂.trans (hflag.free_eq.trans hfree₁.symm)
    domain_subset := fun x hx =>
      (hdom₁ x).mpr (hflag.domain_subset ((hdom₂ x).mp hx))
    background_atlas := ?_
    background := ?_
    logarithm := ?_
    lift := fun x hx => by
      have hx₁ : x ∈ Q₁.core.realDomain :=
        (hdom₁ x).mpr (hflag.domain_subset ((hdom₂ x).mp hx))
      rw [hlift₂ x hx, hlift₁ x hx₁, hflag.lift (input x) ((hdom₂ x).mp hx)]
    scale := fun x hx => by
      have hx₁ : x ∈ Q₁.core.realDomain :=
        (hdom₁ x).mpr (hflag.domain_subset ((hdom₂ x).mp hx))
      rw [hscale₂ x hx, hscale₁ x hx₁, hflag.scale (input x) ((hdom₂ x).mp hx)]
  }
  · funext l
    have hPbg : P₂.core.backgroundAtlas l = P₁.core.backgroundAtlas l :=
      congrFun hflag.background_atlas l
    refine packetAtlas_ext ?_ (fun sign α => ?_) ?_ (fun sign ν z => ?_) (fun sign ν z => ?_)
    · refine packetTree_ext (fun sign j α => ?_) (fun sign ν => ?_)
      · rw [hbgch₂ l sign j α, hbgch₁ l sign j α, hPbg]
      · rw [hbgarr₂ l sign ν, hbgarr₁ l sign ν, hPbg]
    · rw [hbgraw₂ l sign α, hbgraw₁ l sign α, hPbg]
    · rw [hbgcent₂ l, hbgcent₁ l, hPbg]
    · rw [(hbgcoeff₂ l sign ν).1 z, (hbgcoeff₁ l sign ν).1 z, hPbg]
    · rw [(hbgcoeff₂ l sign ν).2 z, (hbgcoeff₁ l sign ν).2 z, hPbg]
  · funext sign j l
    rw [hbg₂ sign j l, hbg₁ sign j l, hflag.background]
  · funext sign j l
    rw [hlog₂ sign j l, hlog₁ sign j l, hflag.logarithm]

/-- The actual ordinary coordinate has the same flag, cofinal real domain,
literal independent raw functions, and only its canonical ordinary leaf.
Source: 04-calculus.tex:210–241,245–285,623–652. -/
def OrdinaryCoordinatePacket {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} (P : RealPacketField Tag F n b) (j : Fin n)
    (Q : RealPacketField Tag F n b) : Prop := by
  classical
  exact SamePacketFlag P Q ∧ Q.Positive ∧
    (∀ x ∈ Q.core.realDomain, Q.value x = x (Fin.castAdd k j)) ∧
    (∀ r x, x ∈ Q.core.central.domain r → Q.core.central.value r x = x (Fin.castAdd k j)) ∧
    (∀ sign α r x, x ∈ (Q.core.raw sign α).domain r →
      (Q.core.raw sign α).value r x = if α.2 = 0 then x (Fin.castAdd k j) else 0) ∧
    (∀ sign, (Q.core.tree.array sign).coeff 0 =
      realCoefficientGerm (fun t : Space n => t j)
        ((ContinuousLinearMap.proj j : Space n →L[ℝ] ℝ).analyticAt b)) ∧
    (∀ sign ν, ν ≠ 0 → (Q.core.tree.array sign).coeff ν = 0) ∧
    (∀ R : PacketRequest m n k b, ∃ R' : PacketRequest m n k b,
      R.Refines R' ∧ ∀ T : PacketTargets P.core R', ∀ᶠ a in atTop,
        T.point a ∈ Q.core.realDomain) ∧
    Q.core.PrimitiveLift = P.core.PrimitiveLift ∧
      ∀ t, HEq (Q.core.primitiveLift t) (P.core.primitiveLift t)

#print axioms LiftedFunction.linearPullback_nonvacuity
#print axioms passiveInputProjection_insert
#print axioms ordinaryPermutationInput_inverse
#print axioms ordinary_packet_transport_identity
#print axioms OrdinaryPacketTransport.samePacketFlag

/-- Pull back `BoundedBackgroundJets` on open domains along any continuous linear map `L`. -/
def Elimination.BoundedBackgroundJets.comp_linear {n n' p : ℕ}
    {f : ℕ → Space n → Space p} {domain : ℕ → Set (Space n)}
    (hopen : ∀ q, IsOpen (domain q))
    (B : BoundedBackgroundJets f domain) (L : Space n' →L[ℝ] Space n) :
    BoundedBackgroundJets (fun q x => f q (L x)) (fun q => L ⁻¹' domain q) where
  smooth q := (B.smooth q).comp L.contDiff.contDiffOn (fun _ hx => hx)
  bounds j := by
    obtain ⟨C, hC, hbound⟩ := B.bounds j
    refine ⟨C * max 1 (‖L‖ ^ j) + 1, by positivity, fun q x hx => ?_⟩
    have hV : IsOpen (domain q) := hopen q
    have hW : IsOpen (L ⁻¹' domain q) := hV.preimage L.continuous
    change ‖iteratedFDeriv ℝ j (f q ∘ L) x‖ ≤ _
    rw [← iteratedFDerivWithin_of_isOpen j hW hx,
      L.iteratedFDerivWithin_comp_right (B.smooth q) hV.uniqueDiffOn hW.uniqueDiffOn hx (by simp),
      iteratedFDerivWithin_of_isOpen j hV hx]
    have h1 : ‖(iteratedFDeriv ℝ j (f q) (L x)).compContinuousLinearMap (fun _ : Fin j => L)‖ ≤
        ‖iteratedFDeriv ℝ j (f q) (L x)‖ * ‖L‖ ^ j := by
      simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
        (ContinuousMultilinearMap.norm_compContinuousLinearMap_le
          (iteratedFDeriv ℝ j (f q) (L x)) (fun _ : Fin j => L))
    have h2 := hbound q (L x) hx
    have h3 : ‖iteratedFDeriv ℝ j (f q) (L x)‖ * ‖L‖ ^ j ≤ C * max 1 (‖L‖ ^ j) :=
      mul_le_mul h2 (le_max_right 1 (‖L‖ ^ j)) (pow_nonneg (norm_nonneg L) j) hC.le
    linarith

/-- Reindex the ordinary coordinates of a `CurrentScaleChart` along `σ : Fin n ≃ Fin n'`
while keeping the `k` free coordinates fixed. -/
def Elimination.CurrentScaleChart.reindexOrdinary {m k n n' : ℕ}
    {F : FlagSignature m k} (C : CurrentScaleChart F n) (σ : Fin n ≃ Fin n') :
    CurrentScaleChart F n' :=
  let idx : Fin (n + k) → Fin (n' + k) :=
    Fin.addCases (fun j => Fin.castAdd k (σ j)) (fun j => Fin.natAdd n' j)
  let idx_inv : Fin (n' + k) → Fin (n + k) :=
    Fin.addCases (fun j => Fin.castAdd k (σ.symm j)) (fun j => Fin.natAdd n j)
  let L : Space (n' + k) →L[ℝ] Space (n + k) := coordinateSelector idx
  let L_inv : Space (n + k) →L[ℝ] Space (n' + k) := coordinateSelector idx_inv
  have hLinv : ∀ y : Space (n + k), L (L_inv y) = y := by
    intro y
    funext j
    refine Fin.addCases (fun i => ?_) (fun l => ?_) j <;>
      simp [L, L_inv, idx, idx_inv]
  { flag := C.flag
    saturated := C.saturated
    point := fun q => L_inv (C.point q)
    domain := fun q => L ⁻¹' C.domain q
    domain_open := fun q => (C.domain_open q).preimage L.continuous
    room := C.room
    room_positive := C.room_positive
    anchoredFree := C.anchoredFree
    freeRoom := C.freeRoom
    freeRoom_positive := C.freeRoom_positive
    room_inside := fun q x hx hfree => by
      refine C.room_inside q (L x) ?_ fun i hi => ?_
      · rw [dist_eq_norm] at hx ⊢
        have hsub : L x - C.point q = L (x - L_inv (C.point q)) := by
          rw [map_sub, hLinv]
        rw [hsub]
        have hnorm : ‖L (x - L_inv (C.point q))‖ ≤ ‖x - L_inv (C.point q)‖ :=
          (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i =>
            norm_le_pi_norm (x - L_inv (C.point q)) (idx i)
        exact hnorm.trans_lt hx
      · have h := hfree i hi
        have hp : C.point q (Fin.natAdd n i) = L_inv (C.point q) (Fin.natAdd n' i) := by
          simp [L_inv, idx_inv]
        have hx' : L x (Fin.natAdd n i) = x (Fin.natAdd n' i) := by
          simp [L, idx]
        rw [hx', hp]
        exact h
    background := fun q x => C.background q (L x)
    background_jets := C.background_jets.comp_linear C.domain_open L
      (fun q => L_inv (C.point q)) (fun q => hLinv (C.point q))
    background_anchor := fun q => by
      rw [hLinv]
      exact C.background_anchor q
    scale := fun q x => C.scale q (L x)
    scale_smooth := fun q => (C.scale_smooth q).comp L.contDiff.contDiffOn (fun _ hx => hx)
    positive := fun q x hx i => C.positive q (L x) hx i
    anchor_scale := fun q => by
      rw [hLinv]
      exact C.anchor_scale q
    free_scale := fun q x hx i => by
      simpa [L, idx] using C.free_scale q (L x) hx i
    dependent_scale := fun q x hx i hi => C.dependent_scale q (L x) hx i hi }

/-- Reindex a `CurrentWidth` along `σ : Fin n ≃ Fin n'`. -/
def Elimination.CurrentWidth.reindexOrdinary {m k n n' : ℕ}
    {F : FlagSignature m k} {C : CurrentScaleChart F n}
    (W : CurrentWidth C) (σ : Fin n ≃ Fin n') :
    CurrentWidth (C.reindexOrdinary σ) where
  exponent := W.exponent
  first := W.first
  first_positive := W.first_positive
  before_first := W.before_first
  logRemainder q x :=
    W.logRemainder q
      (coordinateSelector
        (Fin.addCases (fun j => Fin.castAdd k (σ j)) (fun j => Fin.natAdd n' j)) x)
  remainder_jets :=
    W.remainder_jets.comp_linear C.domain_open
      (coordinateSelector
        (Fin.addCases (fun j => Fin.castAdd k (σ j)) (fun j => Fin.natAdd n' j)))

/-- Existential wrapper around `CurrentScaleChart.reindexOrdinary` and
`CurrentWidth.reindexOrdinary` exposing the exact coordinate-reindexing
identities for `point`, `domain`, `scale`, and `value`.
Source: `05-elimination.tex:115–173,841–851`. -/
theorem Elimination.CurrentWidth.exists_reindexOrdinary {m k n n' : ℕ}
    {F : FlagSignature m k} (C : CurrentScaleChart F n) (W : CurrentWidth C)
    (σ : Fin n ≃ Fin n') :
    ∃ (C' : CurrentScaleChart F n') (W' : CurrentWidth C'),
      (∀ q, C'.point q =
        coordinateSelector
          (Fin.addCases (fun j => Fin.castAdd k (σ.symm j)) (fun j => Fin.natAdd n j))
          (C.point q)) ∧
      (∀ q, C'.domain q =
        (coordinateSelector
          (Fin.addCases (fun j => Fin.castAdd k (σ j)) (fun j => Fin.natAdd n' j))) ⁻¹'
          C.domain q) ∧
      (∀ q x, C'.scale q x =
        C.scale q
          (coordinateSelector
            (Fin.addCases (fun j => Fin.castAdd k (σ j)) (fun j => Fin.natAdd n' j)) x)) ∧
      (∀ q x, W'.value q x =
        W.value q
          (coordinateSelector
            (Fin.addCases (fun j => Fin.castAdd k (σ j)) (fun j => Fin.natAdd n' j)) x)) :=
  ⟨C.reindexOrdinary σ, W.reindexOrdinary σ,
    fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

#print axioms Elimination.BoundedBackgroundJets.comp_linear
#print axioms Elimination.CurrentScaleChart.reindexOrdinary
#print axioms Elimination.CurrentWidth.reindexOrdinary
#print axioms Elimination.CurrentWidth.exists_reindexOrdinary

end Hilbert16.Blueprint
