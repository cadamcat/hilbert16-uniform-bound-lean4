import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FrameOverlay
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.NumericalChartFrameControl
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.NumericalEnteringCostsOfCutoff
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.Pending.NumericalColumnStructure.OverlayRawBounds
import Hilbert16.MixedLayers.Weighted.Pending.NumericalColumnStructure.PoleSweeps
import Hilbert16.MixedLayers.Weighted.Pending.NumericalColumnStructure.ScaleDomination
import Hilbert16.MixedLayers.Weighted.Pending.NumericalColumnStructure.WholeRoomRawBounds
import Hilbert16.MixedLayers.Weighted.Pending.PlanChartControlled
import Hilbert16.MixedLayers.Weighted.Pending.PlannedRawBounds
import Hilbert16.MixedLayers.Weighted.Pending.WindowCollarSeparated
import Hilbert16.MixedLayers.Weighted.Pending.WindowColumnGrowth
import Hilbert16.MixedLayers.Weighted.Pending.WindowColumnSeparated
import Hilbert16.MixedLayers.Weighted.Plan
import Hilbert16.MixedLayers.Weighted.PoleDefs
import Hilbert16.MixedLayers.Weighted.RawJet
import Hilbert16.OneRateLayers.ChartDispersalDefs
import Hilbert16.OneRateLayers.ChartResponse
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.Pending.BackgroundJetsBounded
import Hilbert16.OneRateLayers.Pending.ChartBoundsOfRaw
import Hilbert16.OneRateLayers.Pending.NumericalScaleDominationRooms
/-! # Numerical column certificates of weighted charts -/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

/- Proof sketch. For the frame overlay, index the finite pole lattices of the requested
weighted labels. Their real sweeps and complex-shift estimates give one family of sweeps
before choosing the separation margin. For each positive margin at most one half, obtain
raw bounds from the lower raw-planning assembly and retain their truncations. Apply
exists_chartBounds_of_rawBounds_provenance on these same raw bounds; keep its source law,
threshold and normalization identities. A detuned ready column is safe by the real-to-complex
separation, entering-collar separation and raw jet growth estimates, also for the nonweighted
label cases. Keep the common-start guard.

For the SAME differentiated bounds, use the numerical cutoff entering event. Scalar control
must bound all requested raw, background and normalization factors at every containing room,
under the supplied common scale and entering allowances. Pole angular control, rather than
a fixed detuning margin asserted on arbitrary points, supplies the roomwise pole loss. Choose
the affine coefficients before the scalar allowance; choose source-event thresholds after
the loss level, retaining baseline and additional readiness. No source-loss event is converted
to a vanishing modulus. The retained-room scalar helper may be used only when its complete
roomwise raw and normalization premises have been supplied.
Source: `08-mixed.tex:579–644,1138–1225,1285–1297,1510–1534`;
`02-flags.tex:842–899`; `03-separation.tex:149–205`; `04-calculus.tex:291–312,407–429`. -/
/-- Numerical column certificates on families refined by a weighted chart plan, retaining
cutoff-only source provenance on the same differentiated bounds.
Source: `08-mixed.tex:579–644,1138–1225,1285–1297`; `03-separation.tex:149–205`. -/
theorem MixedWeightedChart.numericalColumnStructure
    (X : MixedWeightedChart word A) (array : PairedArray m n b)
    (harray : array = X.array) :
    ∀ (R O : PacketRequest m n k b) (hO : (X.plan array R).working.Refines O) (ι : Type)
      (T : ControlledPacketTests F b O ι),
      T.Covers (X.plan array R).comparisons →
      (∀ i, ChartTestRooms X.extension (T.test i)) →
      ∀ Ev : ∀ i, PacketEvaluation ((X.jet array).toCore X.nodes_pos)
        ((T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl).test i),
      (∀ i, ChartBackgroundEvaluation (X.jet array) X.nodes_pos (Ev i)) →
      NumericalChartFrameColumnCertificate
        (T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl) Ev
        (fun _ Ev' => ChartBackgroundEvaluation (X.jet array) X.nodes_pos Ev') := by
  intro R O hO ι T hT hrooms Ev hEv
  obtain ⟨Sw, hSdet⟩ := X.exists_overlay_poleSweeps array hO T Ev
  obtain ⟨seed, E', hE, window, hlift, hbgEv, hdom⟩ := X.exists_overlay_reevaluation array hO T hrooms Ev hEv
  obtain ⟨Kr, H_dom, hKr, hHdom, hraw⟩ :=
    X.overlay_nonterminal_rawBounds array hO T hrooms seed E' hE
  refine Or.inr ⟨WeightedSweepIndex X array R, inferInstance, Sw, fun δ hδ hδ2 => ?_⟩
  obtain ⟨Db, hDH, hcut, hsafe⟩ := X.exists_overlay_differentiatedBounds array harray hO T hT
    hrooms seed E' hE window Sw hSdet H_dom hHdom δ hδ hδ2
  exact ⟨E', hlift, hbgEv, Db,
    X.overlay_crossControl array harray hO T seed E' hE hdom Kr H_dom hKr hraw Db hDH hcut,
    hcut, hsafe⟩

end Hilbert16.MixedLayers
