import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.ImplicitCoefficientTailsData
import Hilbert16.Blueprint.FlagCalculus.ImplicitGraphPacketAtlases.ImplicitGraphPacketAtlases
import Hilbert16.Blueprint.FlagCalculus.ImplicitTailAtlases.ImplicitTailAtlases
import Hilbert16.Blueprint.FlagCalculus.ImplicitTailLibrary
import Hilbert16.Blueprint.FlagCalculus.LaterTailAtlas
import Hilbert16.Blueprint.FlagCalculus.LiftedGraphFunctions
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PlannedCuts
import Hilbert16.Blueprint.FlagCalculus.Positive.EarliestFreeDerivative
import Hilbert16.Blueprint.FlagCalculus.Positive.NextZeroPrefixJet
import Hilbert16.Blueprint.FlagCalculus.Positive.OrdinaryCoefficientExtension
import Hilbert16.Blueprint.FlagCalculus.Positive.OrdinaryDerivativeWord
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagCalculus.PreparedAdmission
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealRegularImplicitProblem
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.AngularDatumLaw
import Hilbert16.CleanRoom.Calculus.AngularOrderBound
import Hilbert16.CleanRoom.Calculus.AngularRooms
import Hilbert16.CleanRoom.Calculus.AskedAllBands
import Hilbert16.CleanRoom.Calculus.CalculusControls
import Hilbert16.CleanRoom.Calculus.ComparisonGraph
import Hilbert16.CleanRoom.Calculus.ComparisonNonvacuity
import Hilbert16.CleanRoom.Calculus.GapDemands
import Hilbert16.CleanRoom.Calculus.GoodFringePoint
import Hilbert16.CleanRoom.Calculus.GraphPacketSamples
import Hilbert16.CleanRoom.Calculus.GraphTailSlot
import Hilbert16.CleanRoom.Calculus.HistoryDatumSwap
import Hilbert16.CleanRoom.Calculus.PreparedBeforeData
import Hilbert16.CleanRoom.Calculus.PulledBackRawsContract
import Hilbert16.CleanRoom.Calculus.RetestDeterminations
import Hilbert16.CleanRoom.Calculus.RetestFiniteRecipe
import Hilbert16.CleanRoom.Calculus.SelectedOldOperands
import Hilbert16.CleanRoom.Calculus.TargetAngularAsked
import Hilbert16.CleanRoom.Calculus.TargetAngularEstimates
import Hilbert16.CleanRoom.Calculus.TargetEstimatesFrom
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.Calculus.UniformForwardData
import Hilbert16.CleanRoom.Calculus.WorkingRequests
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.RetestHistories
import Hilbert16.CleanRoom.RetestRooms
import Hilbert16.CleanRoom.RetestSelection
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.Store
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Preparation.CarriedWeakening
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions
import Hilbert16.RequestRooms.AngularRooms
import Hilbert16.RequestRooms.AngularRoomsControls
import Hilbert16.Retest.FormalArray
/-!
# Samples of the four calculus statements

The comparison and pullback witnesses start with the chart or operand list of the corresponding
contract. Each extracts the working request and its orders, box, and cuts. Their families are
Blueprint controlled tests with angular rooms, the common flag and Taylor controls, and the
actual real chart backgrounds in their references (`04-calculus.tex:46–57,795–812`). The two
working-order comparison takes two such families and the same free and ordinary inputs on a
retained good contour. The angular witness uses the selected datum and its flagged controlled
family. The retest witness uses the matched primitive and the installed refined datum, whose
unused transitions are identities at its selected histories.

The family and its reference data are inputs to these implications. The explicit flag paths
supply free paths and their cap comparison, including the stage path case. They leave the
ordinary tests and angular geometry as separate inputs. Readiness on a final segment of a
member is derived from the family's divergent comparisons and individual ordinary return.
Source: `04-calculus.tex:46–77,795–1105,1107–1144`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.InversePackets.DatumEstimates Hilbert16.FlagContours
open scoped Topology

section Geometry

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Forward targets read only the real part. -/
theorem ForwardTarget.of_re {R : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b R ι} {far : RateThreshold m} {i : ι} {u : ℝ} {z : ℂ}
    (hz : z.re = u) (h : ForwardTarget A far i (u : ℂ)) : ForwardTarget A far i z := by
  obtain ⟨h1, h2, h3⟩ := h
  rw [Complex.ofReal_re, ← hz] at h1 h2 h3
  exact ⟨h1, h2, h3⟩

/-- Chart targets read only the real part. -/
theorem ChartTarget.of_re {R : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b R ι} {far : RateThreshold m} {oldFree : Set (Space k)}
    {i : ι} {u : ℝ} {z : ℂ}
    (hz : z.re = u) (h : ChartTarget oldFree A far i (u : ℂ)) : ChartTarget oldFree A far i z := by
  obtain ⟨h1, h2, h3⟩ := h
  rw [Complex.ofReal_re, ← hz] at h2 h3
  exact ⟨ForwardTarget.of_re hz h1, h2, h3⟩

end Geometry

section Graph

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {system : RealSquarePacketSystem P}
  {room : PacketRealImplicitRoom system} {branch : RealOrdinaryBranch room.problem}

/-- The actual real backgrounds of the old chart are the reference backgrounds of
each member on the branch's source room. Source: `04-calculus.tex:795–811`. -/
abbrev ActualReferenceBackgrounds (branch : RealOrdinaryBranch room.problem)
    {W : PacketRequest m n k b} {ι : Type} (A : ControlledPacketTests F b W ι) : Prop :=
  ChartReferences branch A

/-- On old free paths, every sufficiently far real column of a member is a chart target. -/
theorem ChartTarget.eventually_of_paths {W : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b W ι} {far : RateThreshold m} (h : CommonFar A far)
    (paths : OldFreePaths (system := system) A) (i : ι) :
    ∀ᶠ t : ℝ in atTop, ChartTarget system.context.freeDomain A far i (t : ℂ) := by
  filter_upwards [ChartTarget.eventually_real h i system.context.freeDomain,
    eventually_ge_atTop ((A.test i).workingAnchor - W.backstep)] with t ready late
  exact ready (paths i t late)

/-- The selected graph and working request yield actual contracted roots on the ready part
of every served member's good contours, including the final analytic root at the terminal edge. The ceiling of the
angles of the demand comes after the accuracy, the order and a bound of the lengths of its words.
Source: `04-calculus.tex:46–77,675–694,825–1004`. -/
theorem ComparisonGraphWith.witness {graph : LiftedImplicitGraph system room branch}
    {previous broadOrder identify : ℕ} (h : ComparisonGraphWith graph previous broadOrder identify) :
    ∃ marking : ComparisonMarking F b graph.Lift, ∀ accuracy r T : ℕ, ∃ ceiling : Fin m → ℝ, (∀ j, 0 < ceiling j) ∧
    ∀ demand : PacketRequest m n k b,
    (∀ U ∈ demand.ordinaryDomainRequirements, IsOpen U ∧ (fun j => (b j : ℂ)) ∈ U) →
    (∀ word ∈ demand.derivatives, word.length ≤ T) → (∀ j, demand.maximumJoinEpsilon j ≤ ceiling j) →
    ∃ (W : PacketRequest m n k b) (N : ℕ),
      ComparisonRequestPrepared graph identify demand W accuracy N r ∧
      ∀ (ι : Type) (A : ControlledPacketTests F b W ι), A.InAngularRooms →
        Blueprint.FamilyCapControl A.test → OrdinaryTaylorControl A W.taylorOrder →
        ActualReferenceBackgrounds branch A → OldFreePaths (system := system) A →
        (∀ i, TunedFreeRules (A.test i).path) → SlowForward A →
        (∀ i, ExplicitPath (A.test i).path ((A.test i).workingAnchor - W.backstep)) → FloorAfterStarts A →
        ∃ (far : RateThreshold m) (broadRadius C c : ℝ) (small : ℝ → VanishingModulus)
          (B : GraphEvaluationFamily room.problem.sourceDomain system.context.freeDomain A far),
          CommonFar A far ∧ ComparisonFamilyServed graph broadOrder N r B.actual far
            (fun i => marking.band (A.test i)) (fun i => marking.terminal (A.test i))
            broadRadius C c small ∧
          ∀ i sign (j : Fin m), ∀ᶠ u : ℝ in atTop,
            let z := atHeight sign u (((B.actual.test i).geometry.room sign j).good u)
            ChartTarget system.context.freeDomain B.actual far i z ∧
              packetRealSourcePath (B.actual.test i) u ∈ graph.realDomain ∧
              (∃ rep : VectorRepresentativeAt (graph.atDepth sign j.castSucc)
                  (marking.band (A.test i) sign j) ((B.actual.test i).input z),
                TubeRootAt branch (B.actual.test i) sign j z (graph.erase (marking.band (A.test i) sign j))
                  N broadOrder broadRadius C ((graph.atDepth sign j.castSucc).value rep.representative)) ∧
              (j.val + 1 = m → Nonempty (VectorRepresentativeAt (graph.atDepth sign (Fin.last m))
                (marking.terminal (A.test i) sign) ((B.actual.test i).input z))) ∧
              ∀ hj : j.val + 1 < m,
                Nonempty (VectorRepresentativeAt (graph.atDepth sign (⟨j.val + 1, hj⟩ : Fin m).castSucc)
                  (marking.band (A.test i) sign ⟨j.val + 1, hj⟩) ((B.actual.test i).input z)) := by
  obtain ⟨marking, marked⟩ := h
  refine ⟨marking, fun accuracy r T => ?_⟩
  obtain ⟨ceiling, positive, serves⟩ := marked.2.2.2.2.1 accuracy r T
  refine ⟨ceiling, positive, fun demand domains lengths below => ?_⟩
  obtain ⟨W, N, prepared, serve⟩ := serves demand
    (fun U hU => (domains U hU).1.mem_nhds (domains U hU).2) lengths below
  refine ⟨W, N, prepared, fun ι A angular cap taylor references paths tuned slow explicit floor => ?_⟩
  obtain ⟨far, radius, C, c, small, B, common, _, _, _, served⟩ :=
    serve ι A ⟨angular, cap, ⟨taylor⟩, references, paths, tuned, slow, explicit, floor⟩
  refine ⟨far, radius, C, c, small, B, common, served, fun i sign j => ?_⟩
  filter_upwards [ChartTarget.eventually_of_paths common paths i,
    eventually_gt_atTop ((B.actual.test i).workingAnchor - W.backstep)] with u ready late
  have target := B.target ready
  obtain ⟨re, fringe, usable, height⟩ := goodPoint (B.actual.test i) sign j late
  have sample := ChartTarget.of_re re target
  exact ⟨sample, (served.1 i sign u target).1, served.2.1 i sign j _ usable height sample,
    fun last => served.2.2.2.2.2.1 i sign j _ last fringe sample,
    (served.2.2.2.2.2.2 i sign j _ fringe sample).1⟩

/-- Use two independent request preparations at strictly increasing working orders. For
served members with the same free path and ordinary test inputs, each common good contour
of the served families reaches ready targets at both orders. Their primitive images and
local sheets agree there. The second ceiling of the angles comes after the first working order, since it is the
accuracy of the second preparation.
Source: `04-calculus.tex:223–231,821–855,927–939`. -/
theorem ComparisonGraphWith.witness_orders {graph : LiftedImplicitGraph system room branch}
    {previous broadOrder identify : ℕ} (h : ComparisonGraphWith graph previous broadOrder identify) :
    ∃ marking : ComparisonMarking F b graph.Lift, ∀ accuracy r T : ℕ, ∃ ceiling : Fin m → ℝ, (∀ j, 0 < ceiling j) ∧
    ∀ demand : PacketRequest m n k b,
    (∀ U ∈ demand.ordinaryDomainRequirements, IsOpen U ∧ (fun j => (b j : ℂ)) ∈ U) →
    (∀ word ∈ demand.derivatives, word.length ≤ T) → (∀ j, demand.maximumJoinEpsilon j ≤ ceiling j) →
    ∃ (W : PacketRequest m n k b) (N : ℕ), ComparisonRequestPrepared graph identify demand W accuracy N r ∧
    ∀ r' T' : ℕ, ∃ ceiling' : Fin m → ℝ, (∀ j, 0 < ceiling' j) ∧
    ∀ demand' : PacketRequest m n k b,
    (∀ U ∈ demand'.ordinaryDomainRequirements, IsOpen U ∧ (fun j => (b j : ℂ)) ∈ U) →
    (∀ word ∈ demand'.derivatives, word.length ≤ T') → (∀ j, demand'.maximumJoinEpsilon j ≤ ceiling' j) →
    ∃ (W' : PacketRequest m n k b) (N' : ℕ),
      N < N' ∧ ComparisonRequestPrepared graph identify demand' W' (N + 1) N' r' ∧
      ∀ (ι ι' : Type) (A : ControlledPacketTests F b W ι) (A' : ControlledPacketTests F b W' ι'),
        AdmittedFamily branch A → AdmittedFamily branch A' →
        ∃ (far far' : RateThreshold m) (B : GraphEvaluationFamily room.problem.sourceDomain system.context.freeDomain A far)
          (B' : GraphEvaluationFamily room.problem.sourceDomain system.context.freeDomain A' far'),
          CommonFar A far ∧ CommonFar A' far' ∧
          ∀ i i' sign j, (B.actual.test i).path.freeLog = (B'.actual.test i').path.freeLog →
            (A.test i).ordinary.value = (A'.test i').ordinary.value →
            (A.test i).ordinary.real_reference = (A'.test i').ordinary.real_reference →
            (∀ᶠ u in atTop, ((B.actual.test i).geometry.room sign j).good u =
              ((B'.actual.test i').geometry.room sign j).good u) →
            ∀ᶠ u in atTop,
              let z := atHeight sign u (((B.actual.test i).geometry.room sign j).good u)
              graph.primitiveLift (marking.band (A.test i) sign j) =
                graph.primitiveLift (marking.band (A'.test i') sign j) ∧
              ∀ (rep : VectorRepresentativeAt (graph.atDepth sign j.castSucc)
                  (marking.band (A.test i) sign j) ((B.actual.test i).input z))
                (rep' : VectorRepresentativeAt (graph.atDepth sign j.castSucc)
                  (marking.band (A'.test i') sign j) ((B'.actual.test i').input z)),
                (graph.atDepth sign j.castSucc).value rep.representative =ᶠ[𝓝 ((B.actual.test i).input z)]
                  (graph.atDepth sign j.castSucc).value rep'.representative := by
  obtain ⟨marking, marked⟩ := h
  refine ⟨marking, fun accuracy r T => ?_⟩
  obtain ⟨ceiling, positive, serves⟩ := marked.2.2.2.2.1 accuracy r T
  refine ⟨ceiling, positive, fun demand domains lengths below => ?_⟩
  obtain ⟨W, N, prepared, serve⟩ := serves demand
    (fun U hU => (domains U hU).1.mem_nhds (domains U hU).2) lengths below
  refine ⟨W, N, prepared, fun r' T' => ?_⟩
  obtain ⟨ceiling', positive', serves'⟩ := marked.2.2.2.2.1 (N + 1) r' T'
  refine ⟨ceiling', positive', fun demand' domains' lengths' below' => ?_⟩
  obtain ⟨W', N', prepared', serve'⟩ := serves' demand'
    (fun U hU => (domains' U hU).1.mem_nhds (domains' U hU).2) lengths' below'
  refine ⟨W', N', prepared'.2.1, prepared', ?_⟩
  intro ι ι' A A' admitted admitted'
  obtain ⟨far, radius, C, c, small, B, common, _, _, _, served⟩ := serve ι A admitted
  obtain ⟨far', radius', C', c', small', B', common', _, _, _, served'⟩ := serve' ι' A' admitted'
  have overlap := marked.2.2.2.2.2 W W' N r N' r' prepared.2.2.1 prepared.2.2.2
    prepared'.2.2.1 prepared'.2.2.2 ι A ι' A' admitted admitted' far far'
    radius C c radius' C' c' small small' B B' served served'
  refine ⟨far, far', B, B', common, common', fun i i' sign j free ordinary reference sameJoin => ?_⟩
  filter_upwards [ChartTarget.eventually_of_paths common admitted.2.2.2.2.1 i,
    ChartTarget.eventually_of_paths common' admitted'.2.2.2.2.1 i', sameJoin,
    eventually_gt_atTop ((B.actual.test i).workingAnchor - W.backstep),
    eventually_gt_atTop ((B'.actual.test i').workingAnchor - W'.backstep)]
    with u ready ready' join late late'
  have target := B.target ready
  have target' := B'.target ready'
  obtain ⟨re, _, usable, _⟩ := goodPoint (B.actual.test i) sign j late
  obtain ⟨_, _, usable', _⟩ := goodPoint (B'.actual.test i') sign j late'
  rw [← join] at usable'
  refine overlap i i' sign j _ usable usable' (ChartTarget.of_re re target)
    (ChartTarget.of_re re target') ⟨free, ?_, fun _ _ _ => ?_⟩
  · rw [B.ordinary_eq i, B'.ordinary_eq i', ordinary]
  · rw [B.ordinary_eq i, B'.ordinary_eq i', reference]

end Graph

section Datum

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The datum's own selected response reaches the good contour of each narrowed band
at numerically ready forward columns. Its source losses use numerical thresholds too.
Source: `04-calculus.tex:46–77,110–122`. -/
theorem FullForwardData.witness {C : PacketCore Tag F n b} {D : PacketData C}
    (h : FullForwardData D) (R : PacketRequest m n k b) {ι : Type}
    (A : ControlledPacketTests F b (D.plan R).working ι) (admission : D.Admits R A)
    (seed : ∀ i, PacketFlagEvaluation C (A.test i)) (cap : Blueprint.FamilyCapControl A.test)
    (taylor : OrdinaryTaylorControl A (D.plan R).working.taylorOrder) :
    let O := D.planned_response R ι A (h.covers R A) (D.familyRooms_angular R ι A admission seed) seed
    ∃ far : RateThreshold m, CommonFar A far ∧ ResponseSourceLosses O ∧
      ∀ i sign (j : Fin m), ∀ᶠ u : ℝ in atTop,
        let z := atHeight sign u (((O.family.test i).geometry.room sign j).good u)
        ForwardTarget A far i z ∧ z ∈ usablePacketBand (O.family.test i) sign j ∧
          O.bounds.threshold.Ready (O.family.test i).path u := by
  dsimp only
  let O := D.planned_response R ι A (h.covers R A) (D.familyRooms_angular R ι A admission seed) seed
  obtain ⟨far, common, response, losses⟩ :=
    h.2 R ι A (h.covers R A) (D.familyRooms_angular R ι A admission seed) seed cap ⟨taylor⟩
  refine ⟨far, common, losses, fun i sign j => ?_⟩
  filter_upwards [ForwardTarget.eventually_real common i,
    eventually_gt_atTop ((A.test i).workingAnchor - (D.plan R).working.backstep)] with u target late
  have ready := response i (u : ℂ) target
  obtain ⟨re, _, inside, _⟩ := goodPointAfter (O.family.test i) sign j (ready.1 late sign j)
  exact ⟨ForwardTarget.of_re re target, inside, by simpa using ready.2⟩

end Datum


section Raws

variable {Tag₀ : Type} {m₀ n₀ k₀ : ℕ} {F₀ : FlagSignature m₀ k₀} {b₀ : Space n₀}
  {P : RealPacketField Tag₀ F₀ n₀ b₀} {A₀ : PacketRegimeWitness P.core}
  {origin : RootCertificate P A₀}
  {Tag : Type} {m n k q d size : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {Y : Fin (d + 1) → RealPacketField Tag F (n + q) (Fin.append b u)}
  {B : PacketRegimeWitness (Y 0).core} {H : StageHistory origin Y B}
  {indices : Fin q → Fin (d + 1)} {reg : Stage.Regular Y indices}

/-- Extract the actual joint transition at the chosen evaluation rooms' good contours. Its
numerical inequality, both graph sheets, the retained old child germs, and the inner
logarithm belong to the same sample. Source: `04-calculus.tex:46–77,971–1105`. -/
theorem PulledBackListWith.witness
    {room : PacketRealImplicitRoom (Stage.system Y indices H.ready reg)}
    {branch : RealOrdinaryBranch room.problem}
    {graph : LiftedImplicitGraph (Stage.system Y indices H.ready reg) room branch}
    {broadOrder identify : ℕ} {marking : ComparisonMarking F b graph.Lift}
    {old : SelectedOldOperands H size}
    {tails : AmbientCoefficientTails (Stage.system Y indices H.ready reg)}
    {basis : OldImplicitTailBasis (Stage.system Y indices H.ready reg)}
    {entry : Fin size → basis.Index} {starts : ∀ e, basis.start (entry e) = 0}
    {library : OldImplicitTailLibrary (Stage.system Y indices H.ready reg) tails basis}
    {atlas : ImplicitTailAtlases library graph} {packet : ImplicitGraphPacketAtlases atlas}
    {Z : Fin size → PacketCore graph.Lift F n b}
    (h : PulledBackListWith graph broadOrder identify marking old entry starts library packet Z)
    (demand : PacketRequest m n k b) (accuracy r : ℕ)
    (domains : ∀ U ∈ demand.ordinaryDomainRequirements, IsOpen U ∧ (fun j => (b j : ℂ)) ∈ U) :
    ∃ (W : PacketRequest m n k b) (N : ℕ) (cut : ∀ e, RequestTruncations (Z e) W),
      ComparisonRequestPrepared graph identify demand W accuracy N r ∧
      (∀ e, RoomFits (Z e) W (cut e) ∧ OperandBoxFits graph W (old.field e).core) ∧
      ∀ (ι : Type) (A : ControlledPacketTests F b W ι), A.InAngularRooms →
        Blueprint.FamilyCapControl A.test → OrdinaryTaylorControl A W.taylorOrder →
        ActualReferenceBackgrounds branch A → OldFreePaths (system := Stage.system Y indices H.ready reg) A →
        (∀ i, TunedFreeRules (A.test i).path) → SlowForward A →
        (∀ i, ExplicitPath (A.test i).path ((A.test i).workingAnchor - W.backstep)) → FloorAfterStarts A →
        let marks i := marking.band (A.test i)
        let terminal i := marking.terminal (A.test i)
        ∃ (far : RateThreshold m) (C : ℝ), CommonFar A far ∧
          ∃ samples : GraphPacketSamples graph packet A far marks terminal,
            let actual := samples.family.actual
            ∀ e,
              let first : {j : library.Index // library.start j = 0} :=
                ⟨library.basisIndex (entry e), (library.basis_start _).trans (starts e)⟩
              CompositionServed graph actual far marks terminal library first (Z e) ∧
              ∀ i (t : TransitionRequest m) (ht : t ∈ W.transitions), ∀ᶠ u : ℝ in atTop,
                TransitionAt graph actual marks terminal library first (Z e) t (cut e t ht) C i
                  (atHeight t.sign u (((actual.test i).geometry.room t.sign t.band).good u)) := by
  obtain ⟨W, N, cut, prepared, fits, families⟩ := h.2.2.2.2 demand accuracy r
    (fun U hU => (domains U hU).1.mem_nhds (domains U hU).2)
  refine ⟨W, N, cut, prepared, fits, fun ι A angular cap taylor refs paths tuned slow explicit floor => ?_⟩
  obtain ⟨far, radius, C, c, small, samples, common, _, _, _, _, lists⟩ :=
    families ι A ⟨angular, cap, ⟨taylor⟩, refs, paths, tuned, slow, explicit, floor⟩
  refine ⟨far, C, common, samples, fun e => ?_⟩
  obtain ⟨_, composed, transition⟩ := lists e
  refine ⟨composed, fun i t ht => ?_⟩
  filter_upwards [ChartTarget.eventually_of_paths common paths i,
    eventually_gt_atTop ((samples.family.actual.test i).workingAnchor - W.backstep)] with u ready late
  have target := samples.family.target ready
  obtain ⟨re, fringe, _, _⟩ := goodPoint (samples.family.actual.test i) t.sign t.band late
  exact transition t ht i _ fringe (ChartTarget.of_re re target)

end Raws

section Retest

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField Tag F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}

/-- The retained recipe still has its chronological replay. Its datum is
installed on the refined field, and the selected histories at the refined
anchors have identity transitions at the unused nodes.
Source: `04-calculus.tex:95–122,1107–1144`, `05-elimination.tex:35–58,254–269`. -/
theorem RetestFiniteRecipeDetermined.witness {E J : Endpoint source}
    {primitive : Retention E.first J} {sub : ℕ → ℕ}
    (h : RetestFiniteRecipeDetermined E J primitive sub)
    (matched : Retention.Matched (E := E) primitive sub)
    (retested : primitive.CorrectedInputsRetested (E := E))
    {erase : Fin (E.first.m + 1) → J.Tag → E.first.Tag}
    (receipt : primitive.PaidPrimitiveDeterminationsAt erase) :
    (∃ paths : PacketPathSupply J.field.core receipt.2.choose,
      replaceInstalledDatum J.field receipt.2.choose paths = J.field) ∧
    (∃ selected : ∀ R, Refinement.RetestAnchorFamily receipt.2.choose J.anchors R,
      ∀ R q, Refinement.Unused primitive.node
        ((receipt.2.choose.availability.state ((selected R).history q)).evaluation ())) ∧
    Reached source fun D => D.first = J ∧
      ∃ (retained : Retention E D) (anchors : ℕ → ℕ),
        retained.sameInsertion primitive ∧ retained.chronological anchors := by
  obtain ⟨selected,unused,_⟩ := receipt.selected
  exact ⟨receipt.installed,⟨selected,fun R q => unused _ (.anchor R q)⟩,(h matched retested).2⟩

end Retest

section Angular

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The selected angular response pays the actual zero-prefix raw and seam estimate at its prepared good contour, for
the request without retained joins, on families within given controls whose threshold reads rates and gaps, with the
bound and the decay of the leads fixed by the controls before the family. It also provides its cleaned transition
evaluation. Source: `04-calculus.tex:46–77,494–605`. -/
theorem AngularDatumLawWith.witness {C : PacketCore Tag F n b} {D : PacketData C}
    {continuation : RoomComplexPathSupply C D} {mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag}
    (h : AngularDatumLawWith C D continuation mark)
    (request : PacketRequest m n k b)
    (domains : ∀ U ∈ request.ordinaryDomainRequirements, IsOpen U ∧ (fun j => (b j : ℂ)) ∈ U) :
    ∃ (demand prepared : PacketRequest m n k b) (cut : CleanupTruncations C request.withoutJoins),
      continuation.ready demand prepared ∧
      ∀ controls : FamilyControls m, ∃ leads : AngularLeads n k,
      let W := (D.plan prepared).working
      let reference := W.familyAdmission (D.familyReserve prepared) (D.familyReserve_nonnegative prepared)
      let fit := W.refines_familyAdmission (D.familyReserve_nonnegative prepared)
      ∀ (ι : Type) (B : ControlledPacketTests F b reference ι),
        let tests := B.weaken fit rfl
        ∀ flag : ∀ a, PacketFlagEvaluation C (tests.test a),
        B.WithinControls controls → D.carrier.Carries B →
        (∀ a, (flag a).lift = mark (tests.test a).path.freeLog) →
        Blueprint.FamilyCapControl tests.test →
        OrdinaryTaylorControl B reference.taylorOrder →
        (∀ e ∈ tests.threshold.comparisons, RateGapExpression e.1) →
        ∃ (response : FlagPacketResponse tests flag) (far : RateThreshold m),
          CommonFar tests far ∧ TargetCleanedTransitionsAll cut leads response ∧
          ∀ i sign (j : Fin m), ∀ᶠ u : ℝ in atTop,
            let z := atHeight sign u (((response.family.test i).geometry.room sign j).good u)
            let raw := (response.evaluation i).raw sign ⟨j.castSucc, 0⟩
            z ∈ (response.evaluation i).domain sign ⟨j.castSucc, 0⟩ ∧
            (∀ word ∈ request.derivatives, OrdinaryDerivativeWord word → ‖raw.jet word z‖ ≤ leads.bound) ∧
            ∀ word ∈ request.derivatives,
              ‖raw.jet word z - nextZeroPrefixJet (response.evaluation i)
                (C.coefficient true 0).value sign j word z‖ ≤ leads.bound * Real.exp
                (-leads.decay * (((response.family.test i).geometry.determination sign j).scale j z).re) := by
  obtain ⟨_, _, _, full, target⟩ := h
  let R := request.withoutJoins
  obtain ⟨_, _, _, answer⟩ := target R (fun U hU => (domains U hU).1.mem_nhds (domains U hU).2) R.orderBound
  obtain ⟨demand, prepared, cut, _, asked⟩ := answer R
    ⟨rfl, rfl, rfl, fun _ h => h, rfl, rfl, le_rfl, le_rfl, rfl, rfl, rfl, rfl, rfl⟩ R.ordersBelow_orderBound
    (fun j hj => absurd hj (Finset.notMem_empty j)) (gapTransitionsAtJoins_of_empty rfl)
  obtain ⟨_, ready, _, _, _, _, _, _, families⟩ := asked
  refine ⟨demand, prepared, cut, ready, fun controls => ?_⟩
  obtain ⟨leads, served⟩ := families controls
  refine ⟨leads, ?_⟩
  intro W reference fit ι B tests flag within carried marks cap taylor rates
  have angular := within.inAngularRooms
  have admission : D.Admits prepared tests :=
    ⟨ControlledPacketTests.InAngularRooms.of_refines fit (fun _ => rfl) angular,
      CarriedFamily.weaken carried fit (fun _ => rfl),
      PreparedBefore.ofLiteral (D.familyReserve_nonnegative prepared) B ⟨angular, carried⟩ fit⟩
  obtain ⟨response, _, _, _, _, _, _, _, bounds, cleaned⟩ :=
    served ι B flag (full.covers prepared tests) within carried marks cap
      (continuation.rooms.selected_angular prepared ι tests admission flag) taylor rates
  obtain ⟨far, common, working, rawDomain, _, jets, _, _, gaps⟩ := bounds
  let back := (D.plan prepared).working.backstep - leads.lead
  have from_target (i : ι) (z : ℂ) (h : ForwardTarget tests far i z) (late : (tests.test i).workingAnchor - back ≤ z.re) :
      ForwardTargetFrom tests back far i z :=
    ⟨late, h.2.1, h.2.2⟩
  refine ⟨response, far, common, cleaned, fun i sign j => ?_⟩
  filter_upwards [ForwardTarget.eventually_real common i,
    eventually_gt_atTop ((tests.test i).workingAnchor - back)] with u target late
  obtain ⟨re, fringe, usable, _⟩ := goodPointAfter (response.family.test i) sign j
    ((working i (u : ℂ) (from_target i _ target late.le)).1 late sign j)
  have sample := from_target i _ (ForwardTarget.of_re re target) (by rw [re]; exact late.le)
  exact ⟨rawDomain i sign j _ usable sample,
    fun word hw ordinary => jets word hw ordinary i sign j _ usable sample,
    fun word hw => gaps word hw i sign j _ fringe sample⟩

end Angular

#print axioms goodPoint
#print axioms ForwardTarget.of_re
#print axioms ChartTarget.of_re
#print axioms ChartTarget.eventually_of_paths
#print axioms ComparisonGraphWith.witness
#print axioms ComparisonGraphWith.witness_orders
#print axioms FullForwardData.witness
#print axioms PulledBackListWith.witness
#print axioms RetestFiniteRecipeDetermined.witness
#print axioms AngularDatumLawWith.witness

end Hilbert16.CleanRoom
