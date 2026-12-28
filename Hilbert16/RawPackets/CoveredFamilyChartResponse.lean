import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FrameSeedWindow
import Hilbert16.Blueprint.FlagCalculus.PacketStartRestriction
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.ChartDispersalDefs
import Hilbert16.OneRateLayers.ChartResponse
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.RawPackets.Pending.RetainedCoveredFamilyChartResponse
set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {a m n k : ℕ} {K : ScalarKernel a} {F : FlagSignature m k} {b : Space n}
  {model : PrimitiveCertificate K} {C : RealFlagCoordinates F n b}
  {A : PrimitiveFlagMap model C} {word : List (Fin a)} {array : PairedArray m n b}
  {E : FlagChartExtension C}


/-- A common coverage threshold on the supplied family is fixed before the
response makes its room restriction. All member coverage and readiness at
that same threshold survive together with the planned bounds and chart
re-evaluation; coverage on other families is not required.
Source: `03-separation.tex:91–112`; `04-calculus.tex:46–60,90–158`. -/
theorem chartResponse_of_covered_family (J : FlagRawJet A word array E) (hm : 0 < m)
    {β : Type} (member : β → PacketCore (FlagLift F) F n b)
    (plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest (J.toCore hm) R) (g : PacketRequest m n k b → ℝ)
    (q : ℕ) (hq : ∀ R, q ≤ (plan R).working.jetOrder)
    (w : ℝ) (hw : ∀ R, w ≤ (plan R).working.minimumSideWeight)
    (hchart : ∀ R, (plan R).working.ordinary.larger ⊆ E.domain)
    (hbg : ∀ R, ∃ M : ℝ, ∀ l, ∀ w ∈ (plan R).working.derivatives, ∀ x : ComplexSpace (n + k),
      complexOrdinaryPart x ∈ (plan R).working.ordinary.larger →
        ‖complexIndependentJet w (fun y => E.background (complexOrdinaryPart y) l) x‖ ≤ M)
    (hraw : ∀ (R : PacketRequest m n k b) {ι : Type} (T : ControlledPacketTests F b (plan R).working ι),
      T.Covers (plan R).comparisons → (∀ i, ChartTestRooms E (T.test i)) →
      ∀ seed E' : ∀ i, PacketEvaluation (J.toCore hm) (T.test i),
        (∀ i, ChartReevaluation J hm (T.test i) (seed i) (E' i)) →
        PacketFamilyCoverage T seed →
        ∃ B : RawPacketBounds T E', ∀ t ht, (B.transition t ht).truncation = (plan R).truncation t ht)
    (hgrowth : FamilyLabelGrowthFrom J hm q w g)
    (hcut : ∀ c r, (J.cutoff c).domain r = {x | complexOrdinaryPart x ∈ E.domain})
    (hrep : ∀ c (t : FlagLift F), ∃ r, (J.cutoff c).tag r = t)
    (hval : ∀ c r s, (J.cutoff c).value r = (J.cutoff c).value s)
    (hrawtag : ∀ sign α (r : (J.raw sign α).Representative) (t : FlagLift F) x,
      x ∈ (J.raw sign α).domain r →
        ∃ s, (J.raw sign α).tag s = t ∧ x ∈ (J.raw sign α).domain s)
    (hbtpos : ∀ R l sign j t ht matchAt,
      0 < ((plan R).backgroundTruncation l sign j t ht matchAt).cutoff) :
    ∀ (R : PacketRequest m n k b) (ι : Type)
      (T : ControlledPacketTests F b (plan R).working ι),
      T.Covers (plan R).comparisons → (∀ i, ChartTestRooms E (T.test i)) →
      ∀ seed : ∀ i, PacketFlagEvaluation (J.toCore hm) (T.test i),
      ∀ H : RateThreshold m, (∀ e ∈ H.comparisons, ChartComparison e) →
        (∀ i, ChartCovered J (T.test i) H) →
        (∀ c i, ChartRawCovered (member c).toPacketAtlas (T.test i) H) →
      ∃ response : FlagPacketResponse T seed, response.CoversSeedWindow ∧
        (∀ t ht, (response.bounds.transition t ht).truncation = (plan R).truncation t ht) ∧
        (∀ l sign j t ht matchAt,
          (response.bounds.background_transition l sign j t ht matchAt).truncation =
            (plan R).backgroundTruncation l sign j t ht matchAt) ∧
        (∀ L : PacketRequest m n k b, L.GrowthExtension R →
          PacketLabelGrowth response.family response.evaluation L (g L)) ∧
        (∀ i, ChartTestRooms E (response.family.test i)) ∧
        (∃ seed₀ : ∀ i, PacketEvaluation (J.toCore hm) (response.family.test i),
          ∀ i, ChartReevaluation J hm (response.family.test i)
            (seed₀ i) (response.evaluation i)) ∧
        (∀ c i, ChartRawCovered (member c).toPacketAtlas (response.family.test i) H) ∧
          (∀ i sign j z, z ∈ ((response.family.test i).geometry.room sign j).domain →
            H.Ready (response.family.test i).path z.re) ∧
          response.KeepsJoins := by
  intro R ι T hT hrooms seed H hH hcover hmembercov
  obtain ⟨response, start, anchor, restriction, spec⟩ :=
    chartResponse_of_covered_family_with_startRestrictions J hm member plan g q hq w hw
      hchart hbg hraw hgrowth hcut hrep hval hrawtag hbtpos
      R ι T hT hrooms seed H hH hcover hmembercov
  exact ⟨response, spec⟩

end Hilbert16.RawPackets
