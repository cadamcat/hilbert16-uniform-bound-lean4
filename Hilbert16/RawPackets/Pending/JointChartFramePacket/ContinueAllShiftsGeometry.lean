import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.OrdinaryDerivativeTaylorData
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.PathSupply.ChartContextData
import Hilbert16.OneRateLayers.PathSupply.ChartLogs
import Hilbert16.OneRateLayers.PathSupply.Context
import Hilbert16.OneRateLayers.PathSupply.FamilyStarts
import Hilbert16.RawPackets.Pending.JointChartFramePacket.ContinueAllShiftsGeometryData
import Hilbert16.RawPackets.Pending.JointChartFramePacket.ContinueAllShiftsGeometryOfData
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Port.Dispersal
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Port.FamilyStarts
noncomputable section

namespace Hilbert16.RawPackets.FrameDispersal

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers
  Hilbert16.OneRateLayers.PathSupply Hilbert16.RawPackets.FramePathSupply
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : RealFlagCoordinates F n b} {E : FlagChartExtension C}

/- Proof sketch. Fix the later order and take the common path, background and ordinary
controls from the original family. Choose the geometric shift floor without coverage.
For the index (shift, q), use the continued member geometry and raised ordinary test;
all constants and vanishing moduli are common for this one finite request.
Assemble the controlled family before choosing coverage thresholds. Transport the
original all-order controls and the retained collars along the path/value equalities. -/
/-- Controlled geometry for all sufficiently large shifts at one fixed later request.
Source: 03-separation.tex:91–112,1211–1287; 04-calculus.tex:46–77. -/
theorem exists_continueAllShifts_geometry (X : FrameDispersal E)
    {V : PacketAvailability X.core X.plan} {R : PacketRequest m n k b}
    (S : SelectedHistoryFamily V 2 R)
    (hmem : ∀ q, SuppliedTest E (S.family.test q) (S.evaluation q).lift ∧
      ChartTestRooms E (S.family.test q))
    (R' : PacketRequest m n k b) (hext : LaterRequestExtension R R')
    (hval : ∀ q sign (j : Fin m) z, z ∈ ((S.family.test q).geometry.room sign j).domain →
      (S.family.test q).ordinary.value z ∈ R'.ordinary.larger)
    (hkeep : (X.plan R').working.ordinary = R'.ordinary)
    (hstarts : ChartFamilyStarts E S.family.test) :
    ∃ baseShift : ℝ, 0 ≤ baseShift ∧
      (X.plan R').working.backstep ≤ R.backstep + baseShift ∧
      ∃ Tf : ControlledPacketTests F b (X.plan R').working
          ({shift : ℝ // baseShift ≤ shift} × ℕ),
        Tf.threshold.comparisons = S.family.threshold.comparisons ++
          [(RateExpression.sinceAnchor, (0 : ℝ))] ∧
        (∀ x, (Tf.test x).path = (S.family.test x.2).path) ∧
        (∀ x, (Tf.test x).ordinary.value = (S.family.test x.2).ordinary.value) ∧
        (∀ x, (Tf.test x).workingAnchor = (S.family.test x.2).workingAnchor + x.1.val) ∧
        (∀ x, (Tf.test x).geometry.commonStart =
          (S.family.test x.2).workingAnchor + x.1.val - (X.plan R').working.backstep) ∧
        (∀ x, ChartTestRooms E (Tf.test x)) ∧
        (∀ x sign j z, z ∈ ((Tf.test x).geometry.room sign j).domain →
          ChartLogRegion (Tf.test x).path j z) ∧
        (∀ x, ∃ Cx : ChartPathContext E (Tf.test x).path (Tf.test x).ordinary.value,
          ∀ sign j, (Tf.test x).geometry.determination sign j =
            chartDetermination E (Tf.test x).path (Tf.test x).ordinary.value Cx.region
              Cx.region_open Cx.analytic) ∧
        (∀ x j, (Tf.test x).geometry.epsilon j ≤ 1 / 2) ∧
        (∀ x sign j, j ∈ R.retainedJoins →
          (Tf.test x).geometry.epsilon j = (S.family.test x.2).geometry.epsilon j ∧
          (∀ u, ((Tf.test x).geometry.room sign j).start < u →
            ((S.family.test x.2).geometry.room sign j).start < u →
            ((Tf.test x).geometry.room sign j).good u =
              ((S.family.test x.2).geometry.room sign j).good u) ∧
          (∀ z, z ∈ ((Tf.test x).geometry.room sign j).collar →
            ((S.family.test x.2).geometry.room sign j).start < z.re →
            z ∈ ((S.family.test x.2).geometry.room sign j).collar)) ∧
        (∀ x (j : Fin m) u, (Tf.test x).geometry.commonStart < u →
          (Tf.test x).path.referenceLog j u ≤ 2 * (Tf.test x).path.rate j u) ∧
        (∀ shift : {shift : ℝ // baseShift ≤ shift},
          Nonempty (UniformFamilyControls (Tf.reindex (fun q => (shift, q))))) ∧
        (∀ shift : {shift : ℝ // baseShift ≤ shift},
          UniformHorizontalPhase (Tf.reindex (fun q => (shift, q)))) ∧
        ChartFamilyStarts E Tf.test := by
  obtain ⟨D, ordinaryTaylor⟩ :=
    exists_continueAllShifts_geometryData_withTaylor X S hmem R' hext hval hkeep hstarts
  exact exists_continueAllShifts_geometryOfData X S hmem R' hext hval hkeep hstarts D ordinaryTaylor

end Hilbert16.RawPackets.FrameDispersal
