import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.ComplexRootJets.ComplexVectorJet
import Hilbert16.Blueprint.FlagCalculus.ComplexTubes.ComplexTrialResidualBound
import Hilbert16.Blueprint.FlagCalculus.ComplexTubes.ComplexTubeEquation
import Hilbert16.Blueprint.FlagCalculus.ComplexTubes.ComplexTubeRoot
import Hilbert16.Blueprint.FlagCalculus.ComplexTubes.ComplexTubeTrial
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealRegularImplicitProblem
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealOrdinaryGraphInput
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.BranchReads
import Hilbert16.CleanRoom.Calculus.ComparisonGraph
import Hilbert16.CleanRoom.Calculus.CoreSquare
import Hilbert16.CleanRoom.Calculus.FirstBandRoots
import Hilbert16.CleanRoom.Calculus.PathMarkedGraph
import Hilbert16.CleanRoom.Calculus.RealBackstep
import Hilbert16.CleanRoom.Calculus.RecordedGraph
import Hilbert16.CleanRoom.Calculus.RecordedSheets
import Hilbert16.CleanRoom.Calculus.SheetReads
import Hilbert16.CleanRoom.Calculus.SheetRules
import Hilbert16.CleanRoom.Calculus.SheetSeams
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TestSheets
import Hilbert16.ExponentialMonomial.SeriesTail
/-! # The recorded sheets of a tuned family

At a far target of a tuned family there is a recorded sheet at the mark of its path. Every recorded sheet with this
mark at the input of the target has the same germ, so all of them have the bounds, the decay and the seams of the
contracted root.
Source: `03-separation.tex:91–147`; `04-calculus.tex:46–77,95–109,223–241,663–709,825–1004`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.ImplicitRoots
open Hilbert16.OneRateLayers.PathSupply Hilbert16.ExponentialMonomial
open scoped Topology ContDiff

variable {Tag T₀ : Type} {m n n₀ k q : ℕ} {F : FlagSignature m k} {b : Space n} {b₀ : Space n₀} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {C₀ : PacketCore T₀ F n₀ b₀}
variable {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag}

/-- Two recorded sheets with one mark at one input have one germ there. Source: `04-calculus.tex:913–939`. -/
theorem RecordedSheet.germ {S : RealSquarePacketSystem P} {X : CentreScheme F n q} (unique : RecordsUnique P X)
    {K : SheetRule Tag m n k q} {sign : Bool} {band : Fin m} {mark : PathLift Tag k} {y : ComplexSpace (n + k)}
    {sheet sheet' : TestedSheet P sign band y} (h : RecordedSheet S X K sign band mark sheet)
    (h' : RecordedSheet S X K sign band mark sheet') : sheet.graph =ᶠ[𝓝 y] sheet'.graph :=
  RecordedIndex.agree unique (⟨(mark, ⟨y, sheet⟩), h⟩ : RecordedIndex S X K sign band)
    ⟨(mark, ⟨y, sheet'⟩), h'⟩ rfl y ⟨sheet.contains, sheet'.contains⟩

theorem TubeRootAt.weaken {S : RealSquarePacketSystem P} {R : PacketRealImplicitRoom S}
    {branch : RealOrdinaryBranch R.problem} {W : PacketRequest m n k b} {test : PacketTest F n b W} {sign : Bool}
    {band : Fin m} {z : ℂ} {mark : Tag} {N broad : ℕ} {broadRadius C C' : ℝ}
    {value : ComplexSpace (n + k) → ComplexSpace q}
    (h : TubeRootAt branch test sign band z mark N broad broadRadius C value) (le : C ≤ C') :
    TubeRootAt branch test sign band z mark N broad broadRadius C' value := by
  obtain ⟨E, jacobian, trial, residual, root, chart, source, ball_, linear, real, reference, anchor, height, radius,
    small, germ⟩ := h
  exact ⟨E, jacobian, trial, residual, root, chart, source, ball_, linear, real, reference, anchor, height,
    radius.trans le, small.trans le, germ⟩

/-- A far target of a band above the real ray, whose column lies on the real branch and in the source of the
branch of the square. Source: `04-calculus.tex:46–77,675–687,795–849`. -/
structure SheetPoint {S : RealSquarePacketSystem P} (R : PacketRealImplicitRoom S) {S₀ : CoreSquare P}
    (D : PacketCore Tag F (n + q) (Fin.append b u)) (room : CoreRoom S₀) (B : RealOrdinaryBranch room.problem)
    (V : Set (Space n)) {Q : PacketRequest m n k b} {ι : Type} (A : ControlledPacketTests F b Q ι)
    (far : RateThreshold m) (i : ι) (sign : Bool) (j : Fin m) (z : ℂ) : Prop where
  usable : z ∈ usablePacketBand (A.test i) sign j
  upward : 0 < signedHeight sign z
  ready : far.Ready (A.test i).path z.re
  column : BranchColumn D room B V (A.test i) z.re
  inside : packetRealSourcePath (A.test i) z.re ∈ R.problem.sourceDomain

theorem SheetPoint.weaken {S : RealSquarePacketSystem P} {R : PacketRealImplicitRoom S} {S₀ : CoreSquare P}
    {D : PacketCore Tag F (n + q) (Fin.append b u)} {room : CoreRoom S₀} {B : RealOrdinaryBranch room.problem}
    {V V' : Set (Space n)} {Q : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b Q ι}
    {far far' : RateThreshold m} {i : ι} {sign : Bool} {j : Fin m} {z : ℂ}
    (h : SheetPoint R D room B V A far i sign j z) (sub : V ⊆ V') (less : ∀ e ∈ far'.comparisons, e ∈ far.comparisons) :
    SheetPoint R D room B V' A far' i sign j z :=
  ⟨h.usable, h.upward, fun e he => h.ready e (less e he), ⟨sub h.column.near, h.column.source, h.column.frame⟩, h.inside⟩

/-- The recorded sheets of a family at its far targets: at each target the contracted root of the broad tube is
recorded at the mark of the path, and all recorded sheets with this mark have common derivative bounds, decay in the
free directions, and seams against the next band and against the limiting root.
Source: `04-calculus.tex:663–709,825–1004`. -/
structure FamilySheets {S : RealSquarePacketSystem P} {R : PacketRealImplicitRoom S} (B' : RealOrdinaryBranch R.problem)
    {S₀ : CoreSquare P} (D : PacketCore Tag F (n + q) (Fin.append b u)) (room : CoreRoom S₀)
    (B : RealOrdinaryBranch room.problem) (Y : CentreScheme F n q) (old : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag)
    (tag : Tag) (V : Set (Space n)) {Q : PacketRequest m n k b} {ι : Type} (A : ControlledPacketTests F b Q ι)
    (weight₀ power₀ : ℝ) (N broad M : ℕ) (ρ broadRadius C p : ℝ) : Prop where
  root : ∃ far : RateThreshold m, CommonFar A far ∧ ∀ i sign j z, SheetPoint R D room B V A far i sign j z →
    (∀ sign, old (A.test i).path.freeLog sign S.context.firstBand =
      S.context.realLift (realOrdinaryGraphInput (packetRealSourcePath (A.test i) z.re)
        (B'.value (packetRealSourcePath (A.test i) z.re)))) ∧
    (∀ a ≤ N, ∀ l, ‖realJet a (fun s => (B'.value (packetRealSourcePath (A.test i) s) l : ℂ)) z.re‖ ≤ C) ∧
    ∃ sheet : TestedSheet P sign j ((A.test i).input z),
      RecordedSheet S Y (pathRule S old tag weight₀ power₀) sign j
        (pathMark old S.context.firstBand (A.test i).path.freeLog sign j) sheet ∧
      TubeRootAt B' (A.test i) sign j z (old (A.test i).path.freeLog sign j) N broad broadRadius C sheet.graph
  bounds : ∀ weight ε : ℝ, 0 < ε → ∃ far : RateThreshold m, CommonFar A far ∧ ∀ i sign j z,
    SheetPoint R D room B V A far i sign j z → ∀ sheet : TestedSheet P sign j ((A.test i).input z),
      RecordedSheet S Y (pathRule S old tag weight₀ power₀) sign j
        (pathMark old S.context.firstBand (A.test i).path.freeLog sign j) sheet →
      SheetBounds sheet M C weight ε (fun l => (A.test i).path.referenceLog (F.freeNode l) z.re) ∧
      (((A.test i).geometry.room sign j).good z.re - ((A.test i).geometry.room sign j).collarWidth z.re <
          signedHeight sign z →
        ∀ f : RepresentativeAt (S.context.logarithm sign j j) (old (A.test i).path.freeLog sign j)
            (ordinaryGraphInput ((A.test i).input z) (sheet.graph ((A.test i).input z))),
          (∀ h : j.val + 1 < m, ∀ sheet' : TestedSheet P sign ⟨j.val + 1, h⟩ ((A.test i).input z),
            RecordedSheet S Y (pathRule S old tag weight₀ power₀) sign ⟨j.val + 1, h⟩
              (pathMark old S.context.firstBand (A.test i).path.freeLog sign ⟨j.val + 1, h⟩) sheet' →
            ∀ word : List (ComplexDerivativeSlot (n + k)), word.length ≤ M →
              ‖complexVectorJet word sheet.graph ((A.test i).input z) -
                complexVectorJet word sheet'.graph ((A.test i).input z)‖ ≤
                  min (C * Real.exp (-p * (Complex.exp f.value).re))
                    (ε * Real.exp (-weight * (A.test i).path.referenceLog j z.re))) ∧
          (j.val + 1 = m → ∀ v : ComplexSpace (n + k) → ComplexSpace q,
            ContDiffAt ℝ (⊤ : ℕ∞) v ((A.test i).input z) →
            (∀ᶠ w in 𝓝 ((A.test i).input z), limitField P (ordinaryGraphInput w (v w)) = 0) →
            (ordinaryProjectionCLM (n + q) k) (ordinaryGraphInput ((A.test i).input z) (v ((A.test i).input z))) ∈
              ball (Blueprint.complexify (Fin.append b u)) ρ →
            ∀ word : List (ComplexDerivativeSlot (n + k)), word.length ≤ M →
              ‖complexVectorJet word sheet.graph ((A.test i).input z) -
                complexVectorJet word v ((A.test i).input z)‖ ≤ C * Real.exp (-p * (Complex.exp f.value).re)) ∧
          (Fin q → 0 ≤ (Complex.exp f.value).re))

/-- The branches of a square and of its extension over a far region have one germ along a test.
Source: `04-calculus.tex:675–687`. -/
theorem branch_along {S : RealSquarePacketSystem P} {R : PacketRealImplicitRoom S} {B' : RealOrdinaryBranch R.problem}
    {branch : Space (n + k) → Space q} (same : ∀ y ∈ R.problem.sourceDomain, B'.value y = branch y)
    {Q : PacketRequest m n k b} (T : PacketTest F n b Q) {t : ℝ} (cut : T.workingAnchor - Q.backstep < t)
    (inside : packetRealSourcePath T t ∈ R.problem.sourceDomain) :
    ∀ᶠ s in 𝓝 t, B'.value (packetRealSourcePath T s) = branch (packetRealSourcePath T s) := by
  have continuous := (realTestPath_analyticAt_backstep T ⟨0, T.path.smallestNode.pos⟩ rfl cut).continuousAt
  filter_upwards [continuous.eventually (R.problem.source_open.mem_nhds inside)] with s hs
  exact same _ hs

#print axioms RecordedSheet.germ
#print axioms branch_along

end Hilbert16.CleanRoom
