import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.DeferredFloor.FloorNegligible
import Hilbert16.Blueprint.Elimination.ExactZeroChartRecord
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.UniformForwardData
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.JointOccurrences
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.NormalizationSizes
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.RootSyntax
import Hilbert16.CleanRoom.Threshold
import Hilbert16.CleanRoom.Tools.CenterChartCases
import Hilbert16.CleanRoom.Tools.ChartRecursion
import Hilbert16.CleanRoom.Tools.ClosedAdmission
import Hilbert16.CleanRoom.Tools.CoarseLeadingSelection
import Hilbert16.CleanRoom.Tools.ExactZeroStoredCases
import Hilbert16.CleanRoom.Tools.PromotionFamilyModes
import Hilbert16.CleanRoom.Tools.RecursionCases
import Hilbert16.CleanRoom.Tools.RecursionCenter
import Hilbert16.CleanRoom.Tools.RecursionInputs
import Hilbert16.CleanRoom.Tools.RecursionOrder
import Hilbert16.CleanRoom.Tools.RetestAlongPureGraphArrays
import Hilbert16.CleanRoom.Tools.SelectedLeadingFamily
import Hilbert16.CleanRoom.Tools.SimpleThicknessFamily
import Hilbert16.CleanRoom.Tools.StoredCenterSection
import Hilbert16.CleanRoom.Tools.StoredThicknessFamily
import Hilbert16.CleanRoom.Tools.ThicknessFamilyCases
import Hilbert16.CleanRoom.Tools.ThicknessSelectedEstimate
import Hilbert16.CleanRoom.Tools.UniversalCoarse
import Hilbert16.CleanRoom.Tools.VisibleChart
import Hilbert16.Retest.FormalArray
/-! # The family cases with the visible chart as the visible assertion

The induction whose visible assertion is the visible chart takes the
promotion and the thickness case in the chart form. The thickness case reads
only the coarse assertion in smaller dimensions; its visible mode contradicts
the inherited floor. The promotion has no exact mode, and its coarse mode is
the immediate exit along the selected original hits, so only its visible mode
remains. Source: `05-elimination.tex:618–708,836–1036`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.InductionCases

open Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}

theorem coarseBelow_of_lowerCharts {origin : RootCertificate P A} {d : ℕ}
    (low : lowerCharts origin (fun Y j θ => CoarseFamily Y j θ) d) : CoarseBelow origin.prepared d :=
  fun a ha Y hY i δ h => (low a ha Y hY i).2.2 δ h

/-- The visible mode of the promotion case with the visible chart as the
visible assertion and the coarse family as the coarse assertion.
Source: `05-elimination.tex:818–869,984–1015`. -/
def PromoteVisibleChart (origin : RootCertificate P A) : Prop :=
  available origin → ∀ (X : Endpoint origin.prepared) i r δ, 1 < r →
    active X i (.visible δ) r → ∀ Z j l s w θ,
    centerCall X i r (.visible δ) Z j l s w θ → FloorNegligible θ (Z.samples j) →
    CoarseFamily Z j θ → transverse (.visible δ) s w θ →
    lowerCharts origin (fun Y j θ => CoarseFamily Y j θ) X.n → VisibleChart X i

/-- The promotion case in the chart form from its visible mode: the exact
mode cannot occur, and the coarse mode is the immediate exit along the
selected original hits. Source: `05-elimination.tex:687–708,836–869`. -/
theorem promote_charts_of_visible (origin : RootCertificate P A)
    (visible : PromoteVisibleChart origin) :
    PromoteCharts origin (fun Y j θ => CoarseFamily Y j θ) := by
  intro given X i r mode high act Z j l s w θ call neg fam trans low
  cases mode with
  | zeros => exact (promote_zeros_impossible (origin := origin) high act call neg trans).elim
  | visible δ => exact visible given X i r δ high act Z j l s w θ call neg fam trans low
  | coarse δ => exact promote_coarse_family given high act call neg trans

/-- The thickness case in the chart form. Its visible mode contradicts the
inherited floor; its coarse mode reads only the coarse assertion below.
Source: `05-elimination.tex:687–708,870–1036`. -/
theorem thickness_charts_of_visible_leading (origin : RootCertificate P A)
    (immediate : SelectedLeadingFamily origin.prepared)
    (geometry : ThicknessFamilyVisibleLeading origin) :
    ThicknessCharts origin (fun Y j θ => CoarseFamily Y j θ) := by
  intro given X i p mode high act Z j l s w θ call small output floor tiny low
  obtain ⟨δ, hm | hm, hθ⟩ := floor
  · subst mode
    have seen : Visible θ (X.samples i ∘ s) := by
      obtain ⟨N,hN,bound⟩ := Visible.reindex act.1 s call.1.2.1
      refine ⟨N,hN,?_⟩
      rw [hθ]
      exact bound
    exact (seen.not_negligible (thickness_selected_estimate origin given X i p (.visible δ)
      high act Z j l s w θ call small tiny)).elim
  · subst mode
    obtain ⟨nz,_,_,_,_,_⟩ := act.2.2.1
    rcases visible_or_negligible_selection θ (X.leadingSize i nz ∘ s) with
      visible | ⟨u,hu,positive,negligible⟩
    · exact geometry given X i p δ high act Z j l s w θ call small output
        ⟨δ,Or.inr rfl,hθ⟩ tiny (fun _ => visible) (coarseBelow_of_lowerCharts low)
    · have strict := call.1.2.1.comp hu
      have pos : 0 < (s ∘ u) 0 := (Nat.zero_le (s 0)).trans_lt (call.1.2.1 positive)
      apply immediate given.1 X i δ (s ∘ u) strict pos
      intro nz' N
      filter_upwards [negligible N] with a ha
      change ‖X.leadingSize i nz' (s (u a))‖ ≤ δ.value (s (u a)) ^ N
      change ‖X.leadingSize i nz (s (u a))‖ ≤ θ.value (u a) ^ N at ha
      rwa [hθ] at ha

/-- The immediate exit after a selection along which the leading monomial
is negligible, for the coarse family. Source: `05-elimination.tex:41–48,687–708`. -/
theorem selected_leading_with (origin : RootCertificate P A) :
    SelectedLeadingWith origin (fun Y j θ => CoarseFamily Y j θ) :=
  fun given X i δ t ht pos small => selected_leading_family origin.prepared given.1 X i δ t ht pos small

/-- The exact zero chart from the leaves of the two visible center cases, the
coarse mode of the bounded case, the order one visible chart and the visible
mode of the promotion, given the stored center section and the room of solved
charts. Source: `05-elimination.tex:618–1125`. -/
theorem exact_zero_of_family_charts {origin : RootCertificate P A}
    (positive : P.Positive) (record : JointGrowth.Recorded P.core (fun _ : Fin 1 => P.core))
    (zero : ∀ q, P.value (A.point q) = 0)
    (calculus : Packages.FormulaPacketClosure origin.prepared)
    (arrays : PureSelectedGraphArrays origin.prepared)
    (stored : StoredCenterSection origin.prepared)
    (solved : SolvedRoomCofinal origin.prepared)
    (compose : VisibleChartComposition origin) (far : UnboundedVisible origin)
    (placement : BoundedChartPlacement origin) (single : SimpleVisibleChart origin)
    (coarse : BoundedCoarse origin (fun Y j θ => CoarseFamily Y j θ))
    (visible : PromoteVisibleChart origin) : Nonempty (ExactZeroChart P A) :=
  exact_zero_of_center_leaves positive record zero calculus
    (fun I J p => retestAlong_of_pureSelectedGraphArrays calculus arrays I J p)
    compose far placement single coarse (selected_leading_with origin)
    (simple_thickness_family origin arrays) (immediate_family origin)
    (promote_charts_of_visible origin visible)
    (thickness_charts_of_visible_leading origin (selected_leading_family origin.prepared)
      (thickness_family_of_stored origin arrays stored solved))

#print axioms coarseBelow_of_lowerCharts
#print axioms promote_charts_of_visible
#print axioms thickness_charts_of_visible_leading
#print axioms selected_leading_with
#print axioms exact_zero_of_family_charts

end Hilbert16.CleanRoom.InductionCases
