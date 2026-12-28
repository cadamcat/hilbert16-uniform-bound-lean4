import Hilbert16.Blueprint.ComplexGermAdapter
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.FreeRuleAvailability
import Hilbert16.Blueprint.FlagCalculus.Paths
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.BoundedSlopeSuppression.BoundedWeights
import Hilbert16.PackageProofs.BoundedSlopeSuppression.QuarterWeights
import Hilbert16.PackageProofs.CoupledGrowth.Top
import Hilbert16.PackageProofs.HolomorphicProxies.Top
import Hilbert16.PackageProofs.LargeSlopeCentral.ExponentialGap
import Hilbert16.PackageProofs.SourceEnvelope.Top
import Hilbert16.PackageProofs.SourceRatios.BoundedMechanisms
import Hilbert16.PackageProofs.SourceRatios.CutoffGtEscape
import Hilbert16.PackageProofs.SourceRatios.EscapeExponential
import Hilbert16.PackageProofs.SourceRatios.LargeMechanisms
import Hilbert16.PackageProofs.SourceRatios.TargetComparisons
import Hilbert16.PackageProofs.WeightedMaximum.FinalBounds
import Hilbert16.PackageProofs.WeightedMaximum.FixedCutMaximum
import Hilbert16.PackageProofs.WideRectangleUpgrade.TransitionParameters
/-!
# Isolation of one finite child

Only finitely many earlier children occur at a fixed owning-coordinate
budget. Their raw outer functions keep their preceding-transition upgrades.
A new vertical collar absorbs their finite growing multipliers, and an
actual smooth seam couples to the chosen child while retaining old joins.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {V : PacketPathSupply C D}

/-- A coupled prefix on one of the selected continuable paths. The finite
state already contains its actual packet bounds and retained branch data.
Source: 03-separation.tex:270–294,1065–1116,1211–1287. -/
structure SelectedCoupledPrefix (V : PacketPathSupply C D) (p : Fin m) (ell : Space m) where
  history : V.History
  coupled : CoupledFamily (V.state history).family (V.state history).evaluation p ell
  control : CoupledQuantitativeControl coupled
  no_later_joins : ∀ j ∈ (V.state history).request.retainedJoins, j < p

namespace SelectedCoupledPrefix

variable {p : Fin m} {ell : Space m}

abbrev request (G : SelectedCoupledPrefix V p ell) := (V.state G.history).request
abbrev family (G : SelectedCoupledPrefix V p ell) := (V.state G.history).family
abbrev evaluation (G : SelectedCoupledPrefix V p ell) := (V.state G.history).evaluation
abbrev test (G : SelectedCoupledPrefix V p ell) := G.family.test ()

end SelectedCoupledPrefix

/-- Children preceding the chosen exponent, on either lateral side. -/
def earlierChildSet (C : PacketCore Tag F n b) (p : Fin m) (ell : Space m) (a : ℝ) : Set ℝ :=
  (C.tree.children true p (prefixCoefficients ell p) ∪
    C.tree.children false p (prefixCoefficients ell p)) ∩ Set.Iio a

/-- The finite transition passes a finite list, not a whole lexicographic
initial segment of complete leaves. Source: 03-separation.tex:1080–1087. -/
theorem earlierChildSet_finite (C : PacketCore Tag F n b) (p : Fin m) (ell : Space m) (a : ℝ) :
    (earlierChildSet C p ell a).Finite := by
  apply ((C.tree.children_left_finite true p (prefixCoefficients ell p) a).union
    (C.tree.children_left_finite false p (prefixCoefficients ell p) a)).subset
  intro x hx
  change (x ∈ C.tree.children true p (prefixCoefficients ell p) ∨
    x ∈ C.tree.children false p (prefixCoefficients ell p)) ∧ x < a at hx
  rcases hx with ⟨hx, hxa⟩
  rcases hx with hx | hx
  · exact Or.inl ⟨hx, hxa.le⟩
  · exact Or.inr ⟨hx, hxa.le⟩

/-- An earlier child has an entire zero subtree and an actual raw-function
upgrade beyond its own fixed selected collar. The collar is the one selected
when the child was isolated: the level-`p` good collar of a narrowing of the
geometry of the child's own state on the same path (for instance the geometry
on which the child's own upgrade was proved). Its determinations are those of
that state, whose backgrounds agree with the real reference backgrounds
through Taylor order two, so later good contours on the same path can be
placed relative to this collar. Only its rooms are used, as regions in the
plane.
Source: 03-separation.tex:105–106,901–907,1065–1092 (the earlier exponent is
small "beyond its previously selected join", 1082–1083; the next collar is chosen
beyond it, 1088–1090), 1215–1218 (later requests on the same path);
02-flags.tex:735–760 (finite jet agreement preserves good-contour collars). -/
structure EarlierChildUpgrade {p : Fin m} {ell : Space m}
    (G : SelectedCoupledPrefix V p ell) (a : ℝ) where
  zero : ZeroSubtree C.tree (PacketLabel.child p (prefixCoefficients ell p) a)
  contourHistory : V.History
  contour_path : SamePacketPath G.test ((V.state contourHistory).family.test ())
  contour_order : 2 ≤ (V.state contourHistory).request.taylorOrder
  contourLevel : Fin m
  contour_level : p ≤ contourLevel
  selected : AngularNarrowing ((V.state contourHistory).family.test ()).geometry contourLevel
  domain : Bool → Set ℂ
  raw : ∀ sign, LiftedEvaluation
    (C.raw sign (PacketLabel.child p (prefixCoefficients ell p) a)) (domain sign) G.test.input
  lift : ∀ sign, (raw sign).lift =
    ((G.evaluation ()).raw sign (PacketLabel.child p (prefixCoefficients ell p) a)).lift
  constant : ℝ
  constant_positive : 0 < constant
  precision : ℝ
  precision_positive : 0 < precision
  far : CoupledFarThreshold G.coupled
  selected_ready : ∀ u, G.test.geometry.commonStart < u → far.threshold.Ready G.test.path u →
    ∀ sign j, (selected.geometry.room sign j).start < u
  covers_fringe : ∀ sign z, z ∈ (selected.geometry.room sign p).fringe →
    (selected.geometry.room sign p).good z.re +
      (selected.geometry.room sign p).collarWidth z.re < signedHeight sign z →
    far.threshold.Ready G.test.path z.re → z ∈ domain sign
  bound : ∀ sign z, z ∈ (selected.geometry.room sign p).fringe →
    (selected.geometry.room sign p).good z.re +
      (selected.geometry.room sign p).collarWidth z.re < signedHeight sign z →
    far.threshold.Ready G.test.path z.re →
      ‖(raw sign).jet [] z‖ ≤
        constant * Real.exp (-precision * G.test.path.joinCost p z.re)

/-- Every earlier member of the finite paired child support has already been
passed. The selected child itself may be absent, in which case its actual raw
function is the zero insertion provided by the packet atlas. -/
abbrev EarlierChildrenUpgraded {p : Fin m} {ell : Space m}
    (G : SelectedCoupledPrefix V p ell) (a : ℝ) :=
  ∀ c ∈ earlierChildSet C p ell a, EarlierChildUpgrade G c

/-- The actual remainder after selecting the child at the current background. -/
def childIsolationFormula (C : PacketCore Tag F n b) (sign : Bool) (p : Fin m)
    (ell : Space m) (a : ℝ) : PacketFormula C :=
  .sub (.mul (.exp (.mul (.constant (a : ℂ)) (.exp (.atom (.logarithm sign p p)))))
      (.atom (.raw sign ⟨p.castSucc, prefixCoefficients ell p⟩)))
    (.atom (.raw sign (PacketLabel.child p (prefixCoefficients ell p) a)))

/-- A selected collar and the fixed isolation error on it, as a value: no
derivative strengthening is needed for separation.
The old inner joins (their parameters and good contours) remain fixed. Only a
later normalizing factor is added at them.
Source: 03-separation.tex:146–147,201–212,1065–1116. -/
structure ChildIsolation {p : Fin m} {ell : Space m}
    (G : SelectedCoupledPrefix V p ell) (a : ℝ) (earlier : EarlierChildrenUpgraded G a)
    (hp : p.val + 1 < m) where
  next : SelectedCoupledPrefix V ⟨p.val + 1, hp⟩ (Function.update ell p a)
  request_extension : LaterRequestExtension G.request next.request
  same_path : SamePacketPath G.test next.test
  anchor : G.test.workingAnchor ≤ next.test.workingAnchor
  lifts : (next.evaluation ()).lift = (G.evaluation ()).lift
  joins : ∀ sign j, j < p →
    next.test.geometry.epsilon j = G.test.geometry.epsilon j ∧
    ∀ u, (next.test.geometry.room sign j).start < u → (G.test.geometry.room sign j).start < u →
      (next.test.geometry.room sign j).good u = (G.test.geometry.room sign j).good u
  constant : ℝ
  constant_positive : 0 < constant
  precision : ℝ
  precision_positive : 0 < precision
  far : CoupledFarThreshold next.coupled
  old_ready : ∀ u, next.test.path.start ≤ u → far.threshold.Ready next.test.path u →
    G.control.far.threshold.Ready G.test.path u
  earlier_ready : ∀ c hc u, next.test.path.start ≤ u → far.threshold.Ready next.test.path u →
    (earlier c hc).far.threshold.Ready G.test.path u
  earlier_collar : ∀ c hc sign z,
    z ∈ (next.test.geometry.room sign p).collar → far.threshold.Ready next.test.path z.re →
      z ∈ ((earlier c hc).selected.geometry.room sign p).fringe ∧
        ((earlier c hc).selected.geometry.room sign p).good z.re +
          ((earlier c hc).selected.geometry.room sign p).collarWidth z.re < signedHeight sign z
  /-- The isolation formula is evaluated on the far points of the collar, where its prefix and
  child raw packets are evaluated. Source: 03-separation.tex:91–112,1065–1116. -/
  evaluation : ∀ sign, FormulaEvaluation (next.evaluation ())
    (childIsolationFormula C sign p ell a)
    {z ∈ (next.test.geometry.room sign p).collar | far.threshold.Ready next.test.path z.re}
  isolation : ∀ sign z,
    z ∈ (next.test.geometry.room sign p).collar → far.threshold.Ready next.test.path z.re →
      ‖(evaluation sign).jet [] z‖ ≤
        constant * Real.exp (-precision * next.test.path.joinCost p z.re)
  real_identity : ∀ sign (u : ℝ),
    (u : ℂ) ∈ coupledDomain G.test.geometry sign p →
    (u : ℂ) ∈ coupledDomain next.test.geometry sign ⟨p.val + 1, hp⟩ →
    far.threshold.Ready next.test.path u →
      (next.coupled.packet () sign).value u = (G.coupled.packet () sign).value u *
        Complex.exp ((a : ℂ) * (G.test.geometry.determination sign C.firstBand).scale p u)

end Hilbert16.Blueprint
