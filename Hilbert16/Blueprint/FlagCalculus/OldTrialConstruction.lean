import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationPoint
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationDatum
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationRequest
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationScheme
import Hilbert16.Blueprint.FlagCalculus.InterpolationFamily.ControlledOrdinaryInterpolants
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealRegularImplicitProblem
import Hilbert16.Blueprint.FlagCalculus.RealImplicitJets.RealImplicitPathFamily
import Hilbert16.Blueprint.FlagCalculus.RealImplicitJets.SlowRealBranchJets
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealOrdinaryGraphInput
import Hilbert16.Blueprint.FlagCalculus.RealSubrooms
import Hilbert16.Blueprint.FlagCalculus.RealTrialInputs
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.RequestRooms.AngularRooms
/-!
# Actual old chart access at every trial target

Conditional evaluation of an already prescribed germ does not construct a
germ at a new trial input. The old chart supplies those local determinations
and identifies their real restrictions with its original central functions.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n}
  {root : Space q} {P : OrdinaryImplicitProblem Tag F n q b root}

/-- The actual trial evaluations are those of the original real packet
functions on a neighborhood of the interpolation anchor. This identifies
real equation jets before the unknown input is restricted to a new root.
The trial determination retains the original real packet primitive class;
equality on one real path alone is not used to infer that class.
Source: 04-calculus.tex:663–687,847–869. -/
structure OldTrialRealAnchoring {R : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b R ι} {points : ι → ℂ} {target : ι → ComplexSpace q}
    {G : OldTrialGerms P A points target}
    {O : PacketRequest m (n + q) k (Fin.append b root)}
    {unknown : ι → ℂ → ComplexSpace q}
    (V : OldTrialEvaluations G O unknown) (anchors : ι → ℝ) where
  start : ι → ℝ
  before_anchor : ∀ j, start j < anchors j
  raw_domain : ∀ i j u, start j < u → (u : ℂ) ∈
    (V.evaluation i j).domain true ⟨(P.equation i).firstBand.castSucc, 0⟩
  real_domain : ∀ i j u, start j < u →
    packetRealSourcePath ((V.family i).test j) u ∈ (P.equation i).realDomain
  actual_real : ∀ i j u, start j < u →
    ((V.evaluation i j).raw true ⟨(P.equation i).firstBand.castSucc, 0⟩).jet [] (u : ℂ) =
      (P.equation i).realFunction (packetRealSourcePath ((V.family i).test j) u)
  primitive_class : ∀ i j,
    (P.equation i).primitiveLift (G.lift j) =
      (P.equation i).primitiveLift ((P.equation i).realLift
        (packetRealSourcePath ((V.family i).test j) (anchors j)))

/-- The controlled family's reference backgrounds are the old chart's actual
real backgrounds on the real branch: after individual starts, every real
source path of a test stays in the source room, its branch graph point lies in
every old equation's real domain, and the family's reference background is that
equation's real background there. Stated with the old equations alone.
Source: 04-calculus.tex:795–797. -/
structure OldChartReferenceFamily (P : OrdinaryImplicitProblem Tag F n q b root)
    (R₀ : RealRegularImplicitProblem (n + k) q) (B : RealOrdinaryBranch R₀)
    {R : PacketRequest m n k b} {ι : Type} (A : ControlledPacketTests F b R ι) where
  start : ι → ℝ
  source_room : ∀ j u, start j < u → packetRealSourcePath (A.test j) u ∈ R₀.sourceDomain
  equation_room : ∀ i j u, start j < u →
    realOrdinaryGraphInput (packetRealSourcePath (A.test j) u)
      (B.value (packetRealSourcePath (A.test j) u)) ∈ (P.equation i).realDomain
  background : ∀ i j u, start j < u → (A.test j).path.referenceBackground u =
    (P.equation i).realBackgroundFunction
      (realOrdinaryGraphInput (packetRealSourcePath (A.test j) u)
        (B.value (packetRealSourcePath (A.test j) u)))

/-- Constructive access on the old chart, including existence of the actual
raw trial germs and their original real determinations. The finite old order
and source preparation precede the controlled family. The additional far
threshold precedes every trial datum, target, sign and band. The controlled
family's reference backgrounds are the old chart's actual real backgrounds on
the branch (`OldChartReferenceFamily`, 04-calculus.tex:795–797), and the trial
samples are admitted in the band proper, at or below its own side
(`BandRoom.belowSide`), whose side buffer has a fixed polynomial power, so a
high Taylor order of the reference backgrounds keeps them in the composite
rooms (04-calculus.tex:805–812).

This is the actual old primitive or previously constructed chart input.
Neither a bound conditional on an evaluation nor the bare existence of
selected real histories supplies this condition by itself.

The trials are asked on controlled families of the prepared request: each
test in the rooms the old chart asks (`rooms`, test by test, as
`PacketData.familyRooms` and `TestwiseRooms`: chart-backed data ask each test in
the chart rooms; the default asks every test; every member of a controlled family in the
request's angular rooms that `construct` accepts is one, `angular`), with common Taylor-error bounds
at the working Taylor order (04-calculus.tex:46–70: a controlled family has fixed
angular rooms and common Taylor-error constants; 663–673: the old chart assertions
are uniform for every fixed finite request on controlled families). These are the
families on which a room-conditional complex continuation of the old data lifts.
Source: 04-calculus.tex:46–70,663–694,795–869,1080–1105. -/
structure OldChartTrialConstruction (P : OrdinaryImplicitProblem Tag F n q b root)
    (R₀ : RealRegularImplicitProblem (n + k) q) (B : RealOrdinaryBranch R₀) where
  access : OldChartTrialAccess P R₀ B
  source_family : ∀ (R : PacketRequest m n k b)
    (O : PacketRequest m (n + q) k (Fin.append b root))
    (Q : OrdinaryInterpolationRequest q R₀.root),
      ∃ A : ControlledPacketTests F b (access.prepare R O Q).working Unit,
        A.Covers (access.prepare R O Q).comparisons
  /-- The rooms the old chart asks of a trial test at a prepared request; the
  default asks every test. Source: 04-calculus.tex:46–52. -/
  rooms : ∀ (R : PacketRequest m n k b)
    (O : PacketRequest m (n + q) k (Fin.append b root))
    (Q : OrdinaryInterpolationRequest q R₀.root),
      PacketTest F n b (access.prepare R O Q).working → Prop := fun _ _ _ _ => True
  construct : ∀ (R : PacketRequest m n k b)
    (O : PacketRequest m (n + q) k (Fin.append b root))
    (Q : OrdinaryInterpolationRequest q R₀.root) (scheme : OrdinaryInterpolationScheme Q)
    (ι : Type) (A : ControlledPacketTests F b (access.prepare R O Q).working ι),
    A.Covers (access.prepare R O Q).comparisons →
    (∀ j, rooms R O Q (A.test j)) →
    OrdinaryTaylorControl A (access.prepare R O Q).working.taylorOrder →
    OldChartReferenceFamily P R₀ B A →
    access.previousOrder ≤ Q.lowerOrder →
    ∀ (d : ℕ) (M : ℝ) (T : RealImplicitPathFamily R₀ d M ι),
    (∀ j u, T.start j < u → T.path j u = packetRealSourcePath (A.test j) u) →
    ∀ J : SlowRealBranchJets B T,
      ∃ (H : RateThreshold m) (start : ι → ℝ),
        (∀ j, T.start j ≤ start j) ∧
        (∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) ∧
        ∀ (D : RealBranchTrialData B T scheme)
          (U : ControlledOrdinaryInterpolants (realBranchInterpolationInput J D))
          (sign : ι → Bool) (band : ι → Fin m),
          (∀ j, interpolationPoint (D.datum j) ∈
            ((A.test j).geometry.room (sign j) (band j)).belowSide) →
          (∀ j, (A.test j).workingAnchor ≤ (D.datum j).anchor) →
          (∀ j, A.threshold.Ready (A.test j).path (D.datum j).anchor) →
          (∀ j, H.Ready (A.test j).path (D.datum j).anchor) →
          (∀ j, start j < (D.datum j).anchor) →
          ∃ G : OldTrialGerms P A (fun j => interpolationPoint (D.datum j))
              (fun j => (D.datum j).target),
            G.sign = sign ∧ G.band = band ∧
            ∃ V : OldTrialEvaluations G O (fun j => (U.family.test j).value),
              Nonempty (OldTrialRealAnchoring V (fun j => (D.datum j).anchor))
  /-- On every family that `construct` accepts, the chart's rooms contain the angular rooms of
  the prepared request, including at an increased common side parameter or smaller common join
  angles. The family is a controlled family of the prepared request in its angular rooms, with
  its threshold covering the request's comparisons, the common complex Taylor-error constants of
  its ordinary coordinates at the request's Taylor order, and the old chart's real backgrounds as
  reference backgrounds. The old-chart estimates and trial inputs concern such families, so the
  admission is asked of their members only.
  Source: `02-flags.tex:597`, `03-separation.tex:36–43,191–204,1358`,
  `04-calculus.tex:34–57,66–68,128–133,663–673,780–786,795–819,839–854`. -/
  angular : ∀ (R : PacketRequest m n k b)
    (O : PacketRequest m (n + q) k (Fin.append b root))
    (Q : OrdinaryInterpolationRequest q R₀.root)
    (ι : Type) (A : ControlledPacketTests F b (access.prepare R O Q).working ι),
      A.InAngularRooms →
      A.Covers (access.prepare R O Q).comparisons →
      OrdinaryTaylorControl A (access.prepare R O Q).working.taylorOrder →
      OldChartReferenceFamily P R₀ B A →
      ∀ j, rooms R O Q (A.test j)

/-- The old real identification holds on a genuine neighborhood of each
anchor, so all subsequent finite real derivatives can use an equality of
functions rather than differentiated numerical errors. -/
theorem OldTrialRealAnchoring.real_germ {R : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b R ι} {points : ι → ℂ} {target : ι → ComplexSpace q}
    {G : OldTrialGerms P A points target}
    {O : PacketRequest m (n + q) k (Fin.append b root)}
    {unknown : ι → ℂ → ComplexSpace q} {V : OldTrialEvaluations G O unknown}
    {anchors : ι → ℝ} (H : OldTrialRealAnchoring V anchors) (i : Fin q) (j : ι) :
    (fun u : ℝ => ((V.evaluation i j).raw true
      ⟨(P.equation i).firstBand.castSucc, 0⟩).jet [] (u : ℂ)) =ᶠ[𝓝 (anchors j)]
      (fun u => (P.equation i).realFunction (packetRealSourcePath ((V.family i).test j) u)) := by
  filter_upwards [Ioi_mem_nhds (H.before_anchor j)] with u hu
  exact H.actual_real i j u hu

#print axioms OldTrialRealAnchoring.real_germ

end Hilbert16.Blueprint
