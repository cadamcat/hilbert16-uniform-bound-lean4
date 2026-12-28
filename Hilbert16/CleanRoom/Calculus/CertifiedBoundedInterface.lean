import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.ComplexPathLifts
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.Terminal
import Hilbert16.Blueprint.FlagCalculus.TerminalComparison
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.CertifiedThrough
import Hilbert16.CleanRoom.Calculus.CertifiedWindowPoints
import Hilbert16.CleanRoom.Calculus.PathCalibrationWindow
import Hilbert16.CleanRoom.Calculus.TargetEstimatesFrom
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.WindowAngularControls
import Hilbert16.Separation.SuccessorFamilies
/-! # Certified point samples and local terminal windows

The requested room, angles, orders and lead are fixed before the input
family. The input controls are common forward bounds and fixed windows
about its path anchors. The chosen certified histories keep the free
logarithms and their numerical calibration. The anchor used for the jet
windows can move left by at most the input backstep. The output lead is
measured from the physical cut. Terminal comparison uses short intervals
about the actual terminal columns.

Changing the later request leaves the fixed lead and ceilings as
parameters. Only requests meeting those ceilings and the stated lead
are read. Bounds for the chosen history and its strip may depend on the
given family and on the chosen samples. A column close to the later cut
uses only the specified lead and the bounded strip. Smallness about the
input tuning anchor is used on its own windows. The comparison
thresholds for selecting columns read rates and gaps, and may vary
independently of the lead. The box and angle conditions allow equality
and the point clauses leave the selected lifts unchanged.
-/

set_option autoImplicit false

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b}

/-- One fixed ordinary strip and derivative bound past each test's cut. -/
def BoundedTestStrips {ι : Type} (test : ι → PacketTest F n b R) : Prop :=
  ∃ width M : ℝ, 0 < width ∧ 0 ≤ M ∧ ∀ i (z : ℂ), (test i).workingAnchor - R.backstep ≤ z.re →
    |z.im| < width → z ∈ (test i).ordinary.domain ∧ ‖deriv (test i).ordinary.value z‖ ≤ M

/-- Two packages of the same free path have a common numerical tuning and
calibration column. Their window anchors can differ by one input backstep
to allow the selected physical cut.
Source: `02-flags.tex:288–336`; `04-calculus.tex:46–57,795–797`. -/
structure CertifiedPathWindow {W : PacketRequest m n k b}
    (input : PacketTest F n b W) (output : PacketTest F n b R) : Prop where
  free_log : output.path.freeLog = input.path.freeLog
  anchor_le : output.path.anchor ≤ input.path.anchor
  anchor_shift : input.path.anchor - output.path.anchor ≤ W.backstep
  calibration : ∃ column tuning,
    PathCalibrationAt input.path (input.workingAnchor - W.backstep) column tuning ∧
      PathCalibrationAt output.path (output.workingAnchor - R.backstep) column tuning

/-- The selected samples at the prescribed points, with the bounded
ordinary strip used for local terminal comparisons.
Source: `02-flags.tex:288–291`; `03-separation.tex:91–112,1144–1209,1335–1392`;
`04-calculus.tex:46–77,695–797`. -/
def CertifiedBoundedPointsAt (D : PacketData C) (R₀ : PacketRequest m n k b) (side width : ℝ)
    {W : PacketRequest m n k b} {ι : Type} (A : ControlledPacketTests F b W ι)
    (lift : ι → Bool → Fin m → Tag) : Prop :=
  ∃ (K : Blueprint.ComplexPathLiftControl) (H : RateThreshold m),
  ∀ (Lc : ℝ) (sign : Bool) (j : Fin m) (i : ℕ → ι) (z : ℕ → ℂ),
    (∀ q, z q ∈ ((A.test (i q)).geometry.room sign j).domain) → (∀ q, 0 ≤ signedHeight sign (z q)) →
    (∀ q, signedHeight sign (z q) ≤ ((A.test (i q)).geometry.room sign j).side (z q).re) →
    (∀ᶠ q in atTop, (A.test (i q)).workingAnchor - W.backstep + (width + 2 * max Lc 0) ≤ (z q).re) →
    (∀ H' : RateThreshold m, (∀ e ∈ H'.comparisons, RateGapExpression e.1) →
      ∀ᶠ q in atTop, H'.Ready (A.test (i q)).path (z q).re) →
    ∃ (ψ : ℕ → ℕ) (S : Hilbert16.Separation.ControlledHistoryFamily D R₀), StrictMono ψ ∧
      D.uniform_forward_anchors.certified R₀ S ∧ S.GrowthAt R₀ D.uniform_forward_anchors.growthBound ∧
      BoundedTestStrips S.family.test ∧ WithinControls S.family K H side ∧
      (∀ q, CertifiedPathWindow (A.test (i (ψ q))) (S.family.test q)) ∧
      (∀ q, (S.family.test q).workingAnchor - R₀.backstep + Lc ≤ (z (ψ q)).re) ∧
      ∀ q, CertifiedPointClauses (A.test (i (ψ q))) (lift (i (ψ q))) (S.family.test q) (S.evaluation q) sign j
        (z (ψ q))

/-- A selected supply of certified samples whose inputs carry the window
controls and whose outputs carry bounded ordinary strips. -/
def CertifiedBoundedThrough (D : PacketData C) (mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag) : Prop :=
  ∀ L₀ : PacketRequest m n k b, L₀.retainedJoins = ∅ →
  ∃ (R₀ : PacketRequest m n k b) (N : Set (ComplexSpace n)) (jets : ℕ) (side : ℝ) (θ : Fin m → ℝ) (width : ℝ),
    IsOpen N ∧ complexify b ∈ N ∧ (∀ j, 0 < θ j) ∧ L₀.Refines R₀ ∧ R₀.retainedJoins = ∅ ∧
    ∀ W : PacketRequest m n k b, jets ≤ W.jetOrder → jets ≤ W.taylorOrder → side ≤ W.minimumSideWeight →
      (∀ j, W.maximumJoinEpsilon j ≤ θ j) → W.ordinary.larger ⊆ N →
      ∀ (ι : Type) (A : ControlledPacketTests F b W ι) (lift : ι → Bool → Fin m → Tag) (controls : FamilyControls m),
        A.WithinWindowControls controls → D.carrier.Carries A → (∀ i, lift i = mark (A.test i).path.freeLog) →
        CertifiedBoundedPointsAt D R₀ side width A lift

end Hilbert16.CleanRoom

namespace Hilbert16.Separation

open Filter Set Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {V : PacketPathSupply C D}
  {p : Fin m} {ell : Space m} {a : ℝ} {last : p.val + 1 = m}

/-- The ordinary values converge to the anchor limit in an interval
whose radius may depend on the requested accuracy.
Source: `03-separation.tex:1168–1209`. -/
structure TerminalLocalOrdinaryWindow (A : ControlledTerminalFamily V p ell a last) (t : Space n) : Prop where
  target_room : (fun l => (t l : ℂ)) ∈ A.ordinaryCompact
  local_window : ∀ ε : ℝ, 0 < ε → ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧
    ∀ᶠ q in atTop, ∀ z ∈ closure (A.domain q), |z.re - A.anchor q| ≤ r →
      ‖(A.isolated q).next.test.ordinary.value z - (fun l => (t l : ℂ))‖ < ε

end Hilbert16.Separation
