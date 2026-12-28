import Hilbert16.Blueprint.CommonSourceLossEvents
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.ComplexPathLifts
import Hilbert16.Blueprint.FlagCalculus.FiniteTrialAccess
import Hilbert16.Blueprint.FlagCalculus.ImplicitCoefficientTailsData
import Hilbert16.Blueprint.FlagCalculus.ImplicitTailLibrary
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationPoint
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationDatum
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationRequest
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationScheme
import Hilbert16.Blueprint.FlagCalculus.InterpolationFamily.ControlledOrdinaryInterpolants
import Hilbert16.Blueprint.FlagCalculus.LaterTailAtlas
import Hilbert16.Blueprint.FlagCalculus.OldTrialConstruction
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealRegularImplicitProblem
import Hilbert16.Blueprint.FlagCalculus.RealImplicitJets.RealImplicitPathFamily
import Hilbert16.Blueprint.FlagCalculus.RealImplicitJets.SlowRealBranchJets
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagCalculus.RealTrialInputs
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagCalculus.TrialReference
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
/-!
# Joint old-context and finite tail access at trial inputs

The source chart evaluates its context and every requested old tail on
the same independent interpolated inputs as the square equations. These
are old evaluations, before an implicit graph is substituted.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n}
  {root : Space q} {P : OrdinaryImplicitProblem Tag F n q b root}

/-- Common old-source controls, selected before the trial targets. -/
structure JointTrialControl where
  constant : ℝ
  constant_positive : 0 < constant
  precision : ℝ
  precision_positive : 0 < precision
  sourceCount : ℕ

/-- A ready old source family on actual trial inputs. Its finite plan
precedes the family, and all derivatives are independent derivatives of
the original old functions. Real anchoring concerns the old function on
the interpolated real path; it does not assert that the trial is a root.
Source: 04-calculus.tex:663–694,795–869,1080–1105. -/
structure OldIndependentTrialSample
    (C : PacketCore Tag F (n + q) (Fin.append b root))
    {O : PacketRequest m (n + q) k (Fin.append b root)} (plan : PlannedPacketRequest C O)
    {R : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}
    {points : ι → ℂ} {target : ι → ComplexSpace q}
    (G : OldTrialGerms P A points target) (unknown : ι → ℂ → ComplexSpace q) where
  family : ControlledPacketTests F (Fin.append b root) plan.working ι
  evaluation : ∀ j, PacketEvaluation C (family.test j)
  covers : family.Covers plan.comparisons
  bounds : DifferentiatedPacketBounds family evaluation
  truncation : ∀ t ht, (bounds.transition t ht).truncation = plan.truncation t ht
  /-- Retain the background cut for the matching zero prefix.
  Source: 04-calculus.tex:46–77,141–158,280–304. -/
  background_truncation : ∀ l sign band t ht matchAt,
    (bounds.background_transition l sign band t ht matchAt).truncation =
      plan.backgroundTruncation l sign band t ht matchAt
  freeLog : ∀ j, (family.test j).path.freeLog = (A.test j).path.freeLog
  uncappedAnchor : ∀ j, (family.test j).path.uncappedAnchor = (A.test j).path.uncappedAnchor
  pathAnchor : ∀ j, (family.test j).path.anchor = (A.test j).path.anchor
  input : ∀ j z, (family.test j).input z =
    ordinaryGraphInput ((A.test j).input z) (unknown j z)
  target : ∀ j, unknown j (points j) = target j
  fringe : ∀ j, points j ∈ ((family.test j).geometry.room (G.sign j) (G.band j)).fringe
  anchor : ∀ j, (family.test j).workingAnchor ≤ (points j).re
  ready : ∀ j, family.threshold.Ready (family.test j).path (points j).re
  bounds_ready : ∀ j, bounds.threshold.Ready (family.test j).path (points j).re
  sample_lift : ∀ j, (evaluation j).lift (G.sign j) (G.band j) = G.lift j
  realStart : ι → ℝ
  before_sample : ∀ j, realStart j < (points j).re
  real_raw_domain : ∀ j u, realStart j < u → (u : ℂ) ∈
    (evaluation j).domain true ⟨C.firstBand.castSucc, 0⟩
  real_domain : ∀ j u, realStart j < u →
    packetRealSourcePath (family.test j) u ∈ C.realDomain
  real_lift : ∀ j u, realStart j < u → (evaluation j).lift true C.firstBand =
    C.realLift (packetRealSourcePath (family.test j) u)
  actual_real : ∀ j u, realStart j < u →
    ((evaluation j).raw true ⟨C.firstBand.castSucc, 0⟩).jet [] (u : ℂ) =
      C.realFunction (packetRealSourcePath (family.test j) u)

/-- Joint access includes arbitrary finite library entries and original
cutoffs, rather than only the equation tuple's zero prefixes. Every tail
keeps its own old plan, actual evaluation and selected truncations.
The sample lifts are shared by prefix depth, including terminal labels.
Source: 04-calculus.tex:1006–1105. -/
structure JointOldTrialResponse (S : RealSquarePacketSystem P)
    {tails : AmbientCoefficientTails S} {basis : OldImplicitTailBasis S}
    (L : OldImplicitTailLibrary S tails basis) (entries : List L.Index)
    (cutoffs : List S.context.Cutoff)
    {R : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}
    {points : ι → ℂ} {target : ι → ComplexSpace q} {G : OldTrialGerms P A points target}
    {O : PacketRequest m (n + q) k (Fin.append b root)} {unknown : ι → ℂ → ComplexSpace q}
    (V : OldTrialEvaluations G O unknown) where
  context : OldIndependentTrialSample S.context (S.contextData.plan O) G unknown
  tail : ∀ i : {i // i ∈ entries},
    OldIndependentTrialSample S.context ((L.data i.val).plan O) G unknown
  tailEvaluation : ∀ i j, LaterTailEvaluation (L.atlas i.val) ((tail i).evaluation j)
  tailBounds : ∀ i, UniformLaterTailBounds (L.atlas i.val) (tail i).family
    (tail i).evaluation (tailEvaluation i)
  tail_truncation : ∀ i t ht htail,
    ((tailBounds i).transition t ht htail).truncation = (L.data i.val).truncation O t ht htail
  tail_ready : ∀ i j,
    (tailBounds i).threshold.Ready ((tail i).family.test j).path (points j).re
  depthLift : ι → Fin (m + 1) → Tag
  own_lift : ∀ j, depthLift j (G.band j).castSucc = G.lift j
  context_lift : ∀ j α, (G.sign j, α) ∈ (S.contextData.plan O).working.labels →
    ((context.evaluation j).raw (G.sign j) α).lift = depthLift j α.1
  equation_lift : ∀ i j α, (G.sign j, α) ∈ ((P.data i).plan O).working.labels →
    ((V.evaluation i j).raw (G.sign j) α).lift = depthLift j α.1
  tail_lift : ∀ i j α, (G.sign j, α) ∈ ((L.data i.val).plan O).working.labels →
    IsLaterTailLabel (L.start i.val) α →
      (((tailEvaluation i j).raw (G.sign j) α).lift) = depthLift j α.1
  cutoff_domain : ∀ c ∈ cutoffs, ∀ j, points j ∈ (context.evaluation j).cutoffDomain c

/-- Static controls for the old estimates, source count and precision reserve.
The numerical source-loss event belongs to the whole fixed trial recipe. -/
def OldIndependentTrialSample.Controlled
    {C : PacketCore Tag F (n + q) (Fin.append b root)}
    {O : PacketRequest m (n + q) k (Fin.append b root)} {plan : PlannedPacketRequest C O}
    {R : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}
    {points : ι → ℂ} {target : ι → ComplexSpace q} {G : OldTrialGerms P A points target}
    {unknown : ι → ℂ → ComplexSpace q} (W : OldIndependentTrialSample C plan G unknown)
    (K : JointTrialControl) : Prop :=
  W.family.commonBound ≤ K.constant ∧ W.bounds.constant ≤ K.constant ∧
    K.precision ≤ W.bounds.joinPrecision ∧ K.precision ≤ W.bounds.fringePrecision ∧
    K.precision ≤ W.bounds.sourcePrecision ∧ W.bounds.sourceCount ≤ K.sourceCount ∧
    W.bounds.joinWeight ≤ K.constant

/-- The tail part of a simultaneous old safe column, including the
entering exceptional-collar estimate at that same column. -/
def LaterTailSafeAt {d : ℕ} {c : Space d} {start : Fin (m + 1)}
    {V : LaterTailAtlas Tag F d c start} {C : PacketCore Tag F d c}
    {O : PacketRequest m d k c} {ι : Type} {A : ControlledPacketTests F c O ι}
    {E : ∀ i, PacketEvaluation C (A.test i)} {T : ∀ i, LaterTailEvaluation V (E i)}
    (bounds : UniformLaterTailBounds V A E T) (i : ι) (u : ℝ) : Prop :=
  (∀ sign (j : Fin m) α, IsLaterTailLabel start ⟨j.castSucc, α⟩ →
    (sign, ⟨j.castSucc, α⟩) ∈ O.labels → ∀ word ∈ O.derivatives,
    ∀ z ∈ ((A.test i).geometry.room sign j).belowSide, z.re = u →
    bounds.threshold.Ready (A.test i).path z.re →
      logPlusNorm (((T i).raw sign ⟨j.castSucc, α⟩).jet word z) ≤
        bounds.constant * (((A.test i).geometry.determination sign j).scale j z).re) ∧
  ∀ sign (j : Fin m) (hj : 0 < j.val) α,
    IsLaterTailLabel start ⟨j.castSucc, α⟩ → (sign, ⟨j.castSucc, α⟩) ∈ O.labels →
    (A.test i).path.scale j u /
      Real.rpow ((A.test i).path.referenceLog j u) ((A.test i).geometry.sidePower + 3) <
        (A.test i).path.enteringExceptional j → ∀ word ∈ O.derivatives, ∀ z,
    z ∈ ((A.test i).geometry.room sign ⟨j.val - 1, by omega⟩).collar →
    z ∈ ((A.test i).geometry.room sign j).domain →
    bounds.threshold.Ready (A.test i).path z.re →
    |(A.test i).path.referenceLog ⟨j.val - 1, by omega⟩ z.re -
      (A.test i).path.referenceLog ⟨j.val - 1, by omega⟩ u| ≤
        O.collarWindowConstant * Real.log (2 + (A.test i).path.enteringExceptional j) →
      logPlusNorm (((T i).raw sign ⟨j.castSucc, α⟩).jet word z) ≤
        bounds.constant * (((A.test i).geometry.determination sign j).scale j z).re

/-- Finite old factors share a safe column. Separate existence statements
for each factor would not imply this intersection property.
Source: 04-calculus.tex:110–127,1080–1087. -/
structure JointOldTrialControl {S : RealSquarePacketSystem P}
    {tails : AmbientCoefficientTails S} {basis : OldImplicitTailBasis S}
    {L : OldImplicitTailLibrary S tails basis} {entries : List L.Index}
    {cutoffs : List S.context.Cutoff} {R : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b R ι} {points : ι → ℂ} {target : ι → ComplexSpace q}
    {G : OldTrialGerms P A points target}
    {O : PacketRequest m (n + q) k (Fin.append b root)} {unknown : ι → ℂ → ComplexSpace q}
    {V : OldTrialEvaluations G O unknown} (W : JointOldTrialResponse S L entries cutoffs V)
    (K : JointTrialControl) (order : ℕ) where
  context : W.context.Controlled K
  tail : ∀ i, (W.tail i).Controlled K
  tail_constant : ∀ i, (W.tailBounds i).constant ≤ K.constant
  tail_count : ∀ i, (W.tailBounds i).sourceCount ≤ K.sourceCount
  tail_precision : ∀ i, K.precision ≤ (W.tailBounds i).sourcePrecision
  context_background_jets : ∀ j l a, a ≤ order →
    realJet a (fun u => ((W.context.family.test j).path.referenceBackground u l : ℂ)) (points j).re =
      realJet a (fun u => ((A.test j).path.referenceBackground u l : ℂ)) (points j).re
  tail_background_jets : ∀ i j l a, a ≤ order →
    realJet a (fun u => (((W.tail i).family.test j).path.referenceBackground u l : ℂ)) (points j).re =
      realJet a (fun u => ((A.test j).path.referenceBackground u l : ℂ)) (points j).re
  simultaneous_safe : ∀ j a, (W.context.family.test j).path.start < a →
    (∀ i, ((W.tail i).family.test j).path.start < a) →
    (∀ u ∈ Icc a (a + O.safeIntervalLength),
      W.context.bounds.threshold.Ready (W.context.family.test j).path u) →
    (∀ i u, u ∈ Icc a (a + O.safeIntervalLength) →
      (W.tailBounds i).threshold.Ready ((W.tail i).family.test j).path u) →
    ∃ u ∈ Icc a (a + O.safeIntervalLength),
      SafeColumn (W.context.evaluation j) W.context.bounds.threshold K.constant u ∧
      ∀ i, SafeColumn ((W.tail i).evaluation j) (W.tailBounds i).threshold K.constant u ∧
        LaterTailSafeAt (W.tailBounds i) j u

/-- Actual old selected histories through the trial inputs, with the
same finite jets and the same original raw germs. Later requests are
made using the old availability trees of these histories. This concerns
selected interpolants; it does not prolong arbitrary finite-order tests.
Source: 04-calculus.tex:34–42,223–241,663–794,1080–1105. -/
structure JointOldTrialHistories {S : RealSquarePacketSystem P}
    {tails : AmbientCoefficientTails S} {basis : OldImplicitTailBasis S}
    {L : OldImplicitTailLibrary S tails basis} {entries : List L.Index}
    {cutoffs : List S.context.Cutoff} {R : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b R ι} {points : ι → ℂ} {target : ι → ComplexSpace q}
    {G : OldTrialGerms P A points target}
    {O : PacketRequest m (n + q) k (Fin.append b root)} {unknown : ι → ℂ → ComplexSpace q}
    {V : OldTrialEvaluations G O unknown} (W : JointOldTrialResponse S L entries cutoffs V)
    (order : ℕ) (K : JointTrialControl) where
  context : ι → S.contextData.availability.History
  tail : ∀ i : {i // i ∈ entries}, ι → (L.data i.val).availability.History
  context_request : ∀ j, (S.contextData.plan O).working.Refines
    (S.contextData.availability.state (context j)).request
  tail_request : ∀ i j, ((L.data i.val).plan O).working.Refines
    ((L.data i.val).availability.state (tail i j)).request
  context_order : S.contextData.coherenceOrder ≤ order
  context_jets : ∀ j, TestsJetEquivalent order (W.context.family.test j)
    ((S.contextData.availability.state (context j)).family.test ()) (points j)
  context_input : ∀ j,
    ((S.contextData.availability.state (context j)).family.test ()).input (points j) =
      (W.context.family.test j).input (points j)
  tail_path : ∀ i j, SamePacketPath
    ((S.contextData.availability.state (context j)).family.test ())
    (((L.data i.val).availability.state (tail i j)).family.test ())
  context_fringe : ∀ j, points j ∈
    (((S.contextData.availability.state (context j)).family.test ()).geometry.room
      (G.sign j) (G.band j)).fringe
  tail_fringe : ∀ i j, points j ∈
    ((((L.data i.val).availability.state (tail i j)).family.test ()).geometry.room
      (G.sign j) (G.band j)).fringe
  context_anchor : ∀ j,
    ((S.contextData.availability.state (context j)).family.test ()).workingAnchor ≤ (points j).re
  tail_anchor : ∀ i j,
    (((L.data i.val).availability.state (tail i j)).family.test ()).workingAnchor ≤ (points j).re
  context_ready : ∀ j, (S.contextData.availability.state (context j)).family.threshold.Ready
    ((S.contextData.availability.state (context j)).family.test ()).path (points j).re
  tail_ready : ∀ i j, ((L.data i.val).availability.state (tail i j)).family.threshold.Ready
    (((L.data i.val).availability.state (tail i j)).family.test ()).path (points j).re
  context_constant : ∀ j,
    (S.contextData.availability.state (context j)).bounds.constant ≤ K.constant
  tailBounds : ∀ i j, UniformLaterTailBounds (L.atlas i.val)
    ((L.data i.val).availability.state (tail i j)).family
    ((L.data i.val).availability.state (tail i j)).evaluation ((L.data i.val).history_tail (tail i j))
  tail_constant : ∀ i j, (tailBounds i j).constant ≤ K.constant
  context_cutoff_domain : ∀ c ∈ cutoffs, ∀ j,
    points j ∈ ((S.contextData.availability.state (context j)).evaluation ()).cutoffDomain c
  tail_cutoff_domain : ∀ c ∈ cutoffs, ∀ i j,
    points j ∈ (((L.data i.val).availability.state (tail i j)).evaluation ()).cutoffDomain c
  context_germs : ∀ j (a : PacketAtom S.context),
    points j ∈ a.domain (W.context.evaluation j) →
    points j ∈ a.domain ((S.contextData.availability.state (context j)).evaluation ()) →
    ∀ (r : RepresentativeAt a.function ((a.evaluation (W.context.evaluation j)).lift)
      ((W.context.family.test j).input (points j)))
      (s : RepresentativeAt a.function
        ((a.evaluation ((S.contextData.availability.state (context j)).evaluation ())).lift)
        (((S.contextData.availability.state (context j)).family.test ()).input (points j))),
      S.context.primitiveLift ((a.evaluation (W.context.evaluation j)).lift) =
        S.context.primitiveLift
          ((a.evaluation ((S.contextData.availability.state (context j)).evaluation ())).lift) ∧
      a.function.value r.representative =ᶠ[𝓝 ((W.context.family.test j).input (points j))]
        a.function.value s.representative
  tail_germs : ∀ i j α, (G.sign j, α) ∈ ((L.data i.val).plan O).working.labels →
    IsLaterTailLabel (L.start i.val) α →
    points j ∈ (W.tailEvaluation i j).domain (G.sign j) α →
    points j ∈ ((L.data i.val).history_tail (tail i j) ()).domain (G.sign j) α →
    ∀ (r : RepresentativeAt ((L.atlas i.val).raw (G.sign j) α)
        (((W.tailEvaluation i j).raw (G.sign j) α).lift)
        (((W.tail i).family.test j).input (points j)))
      (s : RepresentativeAt ((L.atlas i.val).raw (G.sign j) α)
        ((((L.data i.val).history_tail (tail i j) ()).raw (G.sign j) α).lift)
        ((((L.data i.val).availability.state (tail i j)).family.test ()).input (points j))),
      ((L.atlas i.val).raw (G.sign j) α).value r.representative
        =ᶠ[𝓝 (((W.tail i).family.test j).input (points j))]
          ((L.atlas i.val).raw (G.sign j) α).value s.representative

/-- All trial inputs admitted by the fixed preparation threshold and start.
The numerical loss level does not change this index type.
Source: 04-calculus.tex:795–819,847–869. -/
structure AdmittedOldTrialInput
    {R₀ : RealRegularImplicitProblem (n + k) q} {B : RealOrdinaryBranch R₀}
    {R : PacketRequest m n k b} {ι : Type} (A : ControlledPacketTests F b R ι)
    {d : ℕ} {M : ℝ} {T : RealImplicitPathFamily R₀ d M ι}
    {Q : OrdinaryInterpolationRequest q R₀.root} (scheme : OrdinaryInterpolationScheme Q)
    (J : SlowRealBranchJets B T) (H₀ : RateThreshold m) (start : ι → ℝ) where
  datum : RealBranchTrialData B T scheme
  interpolants : ControlledOrdinaryInterpolants (realBranchInterpolationInput J datum)
  sign : ι → Bool
  band : ι → Fin m
  fringe : ∀ j, interpolationPoint (datum.datum j) ∈
    ((A.test j).geometry.room (sign j) (band j)).fringe
  anchor : ∀ j, (A.test j).workingAnchor ≤ (datum.datum j).anchor
  family_ready : ∀ j, A.threshold.Ready (A.test j).path (datum.datum j).anchor
  prepared_ready : ∀ j, H₀.Ready (A.test j).path (datum.datum j).anchor
  after_start : ∀ j, start j < (datum.datum j).anchor

/-- Context and requested tails retain their original source plans. -/
def JointOldTrialResponse.componentPlan {S : RealSquarePacketSystem P}
    {tails : AmbientCoefficientTails S} {basis : OldImplicitTailBasis S}
    (L : OldImplicitTailLibrary S tails basis)
    (O : PacketRequest m (n + q) k (Fin.append b root)) (entries : List L.Index)
    (a : Option {i // i ∈ entries}) : PlannedPacketRequest S.context O :=
  match a with
  | none => S.contextData.plan O
  | some i => (L.data i.val).plan O

/-- The component is an existing source sample of the chosen response. -/
def JointOldTrialResponse.component {S : RealSquarePacketSystem P}
    {tails : AmbientCoefficientTails S} {basis : OldImplicitTailBasis S}
    {L : OldImplicitTailLibrary S tails basis} {entries : List L.Index}
    {cutoffs : List S.context.Cutoff} {R : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b R ι} {points : ι → ℂ} {target : ι → ComplexSpace q}
    {G : OldTrialGerms P A points target}
    {O : PacketRequest m (n + q) k (Fin.append b root)} {unknown : ι → ℂ → ComplexSpace q}
    {V : OldTrialEvaluations G O unknown} (W : JointOldTrialResponse S L entries cutoffs V)
    (a : Option {i // i ∈ entries}) :
    OldIndependentTrialSample S.context (JointOldTrialResponse.componentPlan L O entries a)
      G unknown :=
  match a with
  | none => W.context
  | some i => W.tail i

/-- The complete old response at one admitted trial, with its original
real anchoring, finite response, controls and selected histories.
Source: 04-calculus.tex:663–694,795–869,1006–1105. -/
structure JointOldTrialRealization (S : RealSquarePacketSystem P)
    {R₀ : RealRegularImplicitProblem (n + k) q} {B : RealOrdinaryBranch R₀}
    {tails : AmbientCoefficientTails S} {basis : OldImplicitTailBasis S}
    (L : OldImplicitTailLibrary S tails basis)
    (O : PacketRequest m (n + q) k (Fin.append b root))
    (entries : List L.Index) (cutoffs : List S.context.Cutoff)
    {R : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}
    {d : ℕ} {M : ℝ} {T : RealImplicitPathFamily R₀ d M ι}
    {Q : OrdinaryInterpolationRequest q R₀.root} {scheme : OrdinaryInterpolationScheme Q}
    {J : SlowRealBranchJets B T} {H₀ : RateThreshold m} {start : ι → ℝ}
    (I : AdmittedOldTrialInput A scheme J H₀ start) (K : JointTrialControl) where
  germs : OldTrialGerms P A (fun j => interpolationPoint (I.datum.datum j))
    (fun j => (I.datum.datum j).target)
  sign : germs.sign = I.sign
  band : germs.band = I.band
  evaluation : OldTrialEvaluations germs O (fun j => (I.interpolants.family.test j).value)
  realAnchoring : Nonempty (OldTrialRealAnchoring evaluation (fun j => (I.datum.datum j).anchor))
  finiteResponse : Nonempty (FiniteOldTrialResponse S evaluation)
  joint : JointOldTrialResponse S L entries cutoffs evaluation
  context_start : ∀ j, joint.context.realStart j ≤ start j
  tail_start : ∀ i j, (joint.tail i).realStart j ≤ start j
  control : Nonempty (JointOldTrialControl joint K Q.lowerOrder)
  histories : Nonempty (JointOldTrialHistories joint Q.lowerOrder K)

/-- One chosen response for every admitted trial, before any numerical loss
level. The common event ranges over every context and every requested tail.
Source: 04-calculus.tex:795–819,1006–1030,1080–1087. -/
structure JointOldTrialRecipe (S : RealSquarePacketSystem P)
    {R₀ : RealRegularImplicitProblem (n + k) q} {B : RealOrdinaryBranch R₀}
    {tails : AmbientCoefficientTails S} {basis : OldImplicitTailBasis S}
    (L : OldImplicitTailLibrary S tails basis)
    (O : PacketRequest m (n + q) k (Fin.append b root))
    (entries : List L.Index) (cutoffs : List S.context.Cutoff)
    {R : PacketRequest m n k b} {ι : Type} (A : ControlledPacketTests F b R ι)
    {d : ℕ} {M : ℝ} {T : RealImplicitPathFamily R₀ d M ι}
    {Q : OrdinaryInterpolationRequest q R₀.root} (scheme : OrdinaryInterpolationScheme Q)
    (J : SlowRealBranchJets B T) (H₀ : RateThreshold m) (start : ι → ℝ)
    (K : JointTrialControl) where
  response : ∀ I : AdmittedOldTrialInput A scheme J H₀ start,
    JointOldTrialRealization S L O entries cutoffs I K
  source_losses : CommonSourceLossEvent A
    (fun a : AdmittedOldTrialInput A scheme J H₀ start × Option {i // i ∈ entries} =>
      ((response a.1).joint.component a.2).family)
    (fun a => ((response a.1).joint.component a.2).evaluation)
    (fun a => ((response a.1).joint.component a.2).bounds)

/-- Construct old context, equation and finite additional tail evaluations
jointly. Preparation and source-family existence precede targets. Common
admissibility thresholds and starts precede every trial datum and interpolant.
The whole response recipe is then chosen before numerical loss levels; its
common loss event retains these same responses and sources.
No new graph evaluation, new packet bound or new availability is assumed.
The recipes are asked on controlled families of the prepared request: each test
in the rooms the old chart asks (`OldChartTrialConstruction.rooms`, which contain the
request's angular rooms, `OldChartTrialConstruction.angular`), with common
Taylor-error bounds at the working Taylor order (04-calculus.tex:46–70,663–673).
Source: 04-calculus.tex:46–70,663–694,795–869,1006–1105. -/
structure JointOldChartTrialConstruction (S : RealSquarePacketSystem P)
    (R₀ : RealRegularImplicitProblem (n + k) q) (B : RealOrdinaryBranch R₀)
    {tails : AmbientCoefficientTails S} {basis : OldImplicitTailBasis S}
    (L : OldImplicitTailLibrary S tails basis) where
  old : OldFiniteChartTrialConstruction S R₀ B
  previousOrder : ℕ
  equation_order : old.old.access.previousOrder ≤ previousOrder
  context_order : S.contextData.coherenceOrder ≤ previousOrder
  prepare : (R : PacketRequest m n k b) →
    PacketRequest m (n + q) k (Fin.append b root) →
    OrdinaryInterpolationRequest q R₀.root → List L.Index → List S.context.Cutoff →
      PacketRequest m n k b
  refines : ∀ (R : PacketRequest m n k b) O Q entries cutoffs,
    R.Refines (old.old.access.prepare
      (old.prepare (prepare R O Q entries cutoffs) O Q) O Q).working
  prepared_order : ∀ R O Q entries cutoffs, previousOrder ≤ (old.old.access.prepare
    (old.prepare (prepare R O Q entries cutoffs) O Q) O Q).working.jetOrder
  retained_joins : ∀ R O Q entries cutoffs j,
    j ∈ (old.old.access.prepare
      (old.prepare (prepare R O Q entries cutoffs) O Q) O Q).working.retainedJoins →
      j ∈ R.retainedJoins ∨ j ∈ O.retainedJoins
  buffer_requests : ∀ R O Q entries cutoffs p, p ∈ R.angularBufferPowers →
    p ∈ (old.old.access.prepare
      (old.prepare (prepare R O Q entries cutoffs) O Q) O Q).working.angularBufferPowers
  safe_interval : ∀ R O Q entries cutoffs, (old.old.access.prepare
    (old.prepare (prepare R O Q entries cutoffs) O Q) O Q).working.safeIntervalLength ≤
      R.safeIntervalLength
  collar_window : ∀ R O Q entries cutoffs, R.collarWindowConstant ≤ (old.old.access.prepare
    (old.prepare (prepare R O Q entries cutoffs) O Q) O Q).working.collarWindowConstant
  source_family : ∀ (R : PacketRequest m n k b) O Q entries cutoffs,
    ∃ A : ControlledPacketTests F b (old.old.access.prepare
        (old.prepare (prepare R O Q entries cutoffs) O Q) O Q).working Unit,
      A.Covers (old.old.access.prepare
        (old.prepare (prepare R O Q entries cutoffs) O Q) O Q).comparisons ∧
        Nonempty (RealImplicitReferenceFamily S R₀ B A)
  construct : ∀ (R : PacketRequest m n k b)
    (O : PacketRequest m (n + q) k (Fin.append b root))
    (Q : OrdinaryInterpolationRequest q R₀.root) (scheme : OrdinaryInterpolationScheme Q)
    (entries : List L.Index) (cutoffs : List S.context.Cutoff)
    (ι : Type) (A : ControlledPacketTests F b (old.old.access.prepare
      (old.prepare (prepare R O Q entries cutoffs) O Q) O Q).working ι),
    A.Covers (old.old.access.prepare
      (old.prepare (prepare R O Q entries cutoffs) O Q) O Q).comparisons →
    RealImplicitReferenceFamily S R₀ B A →
    (∀ j, old.old.rooms (old.prepare (prepare R O Q entries cutoffs) O Q) O Q (A.test j)) →
    OrdinaryTaylorControl A (old.old.access.prepare
      (old.prepare (prepare R O Q entries cutoffs) O Q) O Q).working.taylorOrder →
    previousOrder ≤ Q.lowerOrder →
    ∀ (d : ℕ) (M : ℝ) (T : RealImplicitPathFamily R₀ d M ι),
    (∀ j u, T.start j < u → T.path j u = packetRealSourcePath (A.test j) u) →
    ∀ J : SlowRealBranchJets B T,
      ∃ (K : JointTrialControl) (H₀ : RateThreshold m) (start : ι → ℝ),
        (∀ j, T.start j ≤ start j) ∧
        (∀ e ∈ H₀.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) ∧
        Nonempty (JointOldTrialRecipe S L O entries cutoffs A scheme J H₀ start K)

namespace OldIndependentTrialSample

variable {C : PacketCore Tag F (n + q) (Fin.append b root)}
  {O : PacketRequest m (n + q) k (Fin.append b root)} {plan : PlannedPacketRequest C O}
  {R : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}
  {points : ι → ℂ} {target : ι → ComplexSpace q} {G : OldTrialGerms P A points target}
  {unknown : ι → ℂ → ComplexSpace q} (W : OldIndependentTrialSample C plan G unknown)

/-- The ready source sample has exactly the prescribed independent input. -/
theorem sample_input (j : ι) : (W.family.test j).input (points j) =
    ordinaryGraphInput ((A.test j).input (points j)) (target j) := by
  rw [W.input, W.target]

/-- A requested raw label keeps its actual owning-fringe sample, even
when the label itself is terminal. -/
theorem requested_domain (j : ι) (u : PacketDomainUse m) (hu : u ∈ plan.working.domainUses)
    (hs : u.sign = G.sign j) (ho : u.owner = G.band j)
    (hvalid : u.owner.val = u.label.1.val ∨ u.owner.val + 1 = u.label.1.val ∨ u.label.1.val = m)
    (hr : u.region = .fringe) (hb : u.backgroundNode = none) :
    points j ∈ (W.evaluation j).domain (G.sign j) u.label := by
  have hf : points j ∈ (W.family.test j).ownerRegion u.sign u.owner u.region := by
    rw [hs, ho, hr]
    exact W.fringe j
  exact (W.bounds.coverage j (points j)
    ⟨(sub_le_self _ plan.working.backstep_nonnegative).trans (W.anchor j), W.bounds_ready j⟩).1 _ _
    (Or.inr ⟨u, hu, hb, hs, rfl, hvalid.imp id (Or.imp (fun h => ⟨h, hr⟩) id), hf⟩)

/-- All independently differentiated old jets use an original actual
representative at the trial input, without a graph substitution. -/
theorem representative (j : ι) (α : PacketLabel m)
    (hz : points j ∈ (W.evaluation j).domain (G.sign j) α) :
    ∃ rep : RepresentativeAt (C.raw (G.sign j) α)
        (((W.evaluation j).raw (G.sign j) α).lift)
        (ordinaryGraphInput ((A.test j).input (points j)) (target j)),
      ∀ word, ((W.evaluation j).raw (G.sign j) α).jet word (points j) =
        complexIndependentJet word ((C.raw (G.sign j) α).value rep.representative)
          (ordinaryGraphInput ((A.test j).input (points j)) (target j)) := by
  obtain ⟨rep, heq⟩ := ((W.evaluation j).raw (G.sign j) α).sample_representative hz
  refine ⟨⟨rep.representative, ?_, rep.same_lift⟩, ?_⟩
  · rw [← W.sample_input j]
    exact rep.contains
  · intro word
    exact (heq word).trans (congrArg
      (complexIndependentJet word ((C.raw (G.sign j) α).value rep.representative)) (W.sample_input j))

/-- Real anchoring gives a neighborhood identity for differentiation. -/
theorem real_germ (j : ι) :
    (fun u : ℝ => ((W.evaluation j).raw true ⟨C.firstBand.castSucc, 0⟩).jet [] (u : ℂ))
      =ᶠ[𝓝 (points j).re] (fun u => C.realFunction (packetRealSourcePath (W.family.test j) u)) := by
  filter_upwards [Ioi_mem_nhds (W.before_sample j)] with u hu
  exact W.actual_real j u hu

end OldIndependentTrialSample

/-- A valid named finite tail is evaluated on its retained requested fringe.
Its exact all-order jet formula uses the shared old depth determination. -/
theorem JointOldTrialResponse.tail_representative {S : RealSquarePacketSystem P}
    {tails : AmbientCoefficientTails S} {basis : OldImplicitTailBasis S}
    {L : OldImplicitTailLibrary S tails basis} {entries : List L.Index}
    {cutoffs : List S.context.Cutoff} {R : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b R ι} {points : ι → ℂ} {target : ι → ComplexSpace q}
    {G : OldTrialGerms P A points target}
    {O : PacketRequest m (n + q) k (Fin.append b root)} {unknown : ι → ℂ → ComplexSpace q}
    {V : OldTrialEvaluations G O unknown} (W : JointOldTrialResponse S L entries cutoffs V)
    (i : {i // i ∈ entries}) (j : ι) (u : PacketDomainUse m)
    (hu : u ∈ ((L.data i.val).plan O).working.domainUses)
    (hs : u.sign = G.sign j) (ho : u.owner = G.band j)
    (hr : u.region = .fringe) (hb : u.backgroundNode = none)
    (ht : IsLaterTailLabel (L.start i.val) u.label)
    (hvalid : u.owner.val = u.label.1.val ∨
      (u.owner.val + 1 = u.label.1.val ∧ u.region = .fringe) ∨
      u.label.1.val = m)
    (hl : (G.sign j, u.label) ∈ ((L.data i.val).plan O).working.labels) :
    ∃ rep : RepresentativeAt ((L.atlas i.val).raw (G.sign j) u.label)
        (W.depthLift j u.label.1)
        (ordinaryGraphInput ((A.test j).input (points j)) (target j)),
      ∀ word, ((W.tailEvaluation i j).raw (G.sign j) u.label).jet word (points j) =
        complexIndependentJet word (((L.atlas i.val).raw (G.sign j) u.label).value rep.representative)
          (ordinaryGraphInput ((A.test j).input (points j)) (target j)) := by
  have hf : points j ∈ ((W.tail i).family.test j).ownerRegion u.sign u.owner u.region := by
    rw [hs, ho, hr]
    exact (W.tail i).fringe j
  have hz : points j ∈ (W.tailEvaluation i j).domain (G.sign j) u.label :=
    (W.tailBounds i).coverage j _ _ _ ht
      ⟨(sub_le_self _ ((L.data i.val).plan O).working.backstep_nonnegative).trans
        ((W.tail i).anchor j), W.tail_ready i j⟩ (Or.inr ⟨u, hu, hb, hs, rfl, hvalid, hf⟩)
  obtain ⟨rep, heq⟩ := ((W.tailEvaluation i j).raw (G.sign j) u.label).sample_representative
    hz
  refine ⟨⟨rep.representative, ?_, rep.same_lift.trans (W.tail_lift i j u.label hl ht)⟩, ?_⟩
  · rw [← (W.tail i).sample_input j]
    exact rep.contains
  · intro word
    exact (heq word).trans (congrArg (complexIndependentJet word
      (((L.atlas i.val).raw (G.sign j) u.label).value rep.representative)) ((W.tail i).sample_input j))

#print axioms OldIndependentTrialSample.sample_input
#print axioms OldIndependentTrialSample.requested_domain
#print axioms OldIndependentTrialSample.representative
#print axioms OldIndependentTrialSample.real_germ
#print axioms JointOldTrialResponse.tail_representative

end Hilbert16.Blueprint
