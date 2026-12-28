import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.FramePackage.Context
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.GrowthDemand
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
import Hilbert16.CleanRoom.Calculus.CutoffFactorControl
import Hilbert16.CleanRoom.Calculus.DispersalListLaw
import Hilbert16.CleanRoom.Calculus.FrameOwnEstimates
import Hilbert16.CleanRoom.Calculus.InitialChartAnswers
import Hilbert16.CleanRoom.Calculus.RateFamilyPreparation
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.ListedLawDefs.ColumnLaw
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.Tools.JointLawFirstVertical
import Hilbert16.CleanRoom.Tools.JointLawListRateFamily
import Hilbert16.MixedLayers.Charge.Pending.ColumnCertificate.RestrictRawRooms
import Hilbert16.OneRateLayers.ChartDispersalDefs
import Hilbert16.OneRateLayers.ChartResponse
import Hilbert16.OneRateLayers.ChartRoomsOfEvaluation
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.Pending.ChartReevaluationExists
import Hilbert16.OneRateLayers.Pending.SameFamilyPlannedFrom.CoverageCut
import Hilbert16.OneRateLayers.Pending.SameFamilyPlannedFrom.RawEvaluation
import Hilbert16.PacketCalculus.EvaluationWindow
import Hilbert16.RequestRooms.AngularRooms
/-! # The reply of a chart dispersal without bad columns on its plans

On every family of a plan of a chart dispersal in the angular rooms, the repetitions of the dispersal at the plan have
their joint reply: on the rate and gap inequalities of the family one evaluation of the raws at the retained
determinations, with the truncations of the plan, serves every copy (the copies have common lifts, and the cutoffs have
one jet wherever two evaluations read them); its bounds estimate the copies together, every ready column is safe, so
every real input is good; the reply on the rate and gap inequalities is a reply on the family.
Source: `03-separation.tex:78–205`; `04-calculus.tex:46–77,95–134,407–429`; `07-regular.tex:511–641`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Set Hilbert16.Blueprint Hilbert16.OneRateLayers Hilbert16.CleanRoom.RateFamilyPreparation

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K} {F : FlagSignature m k}
  {b : Space n} {C : RealFlagCoordinates F n b} {G : PrimitiveFlagMap model C} {word : List (Fin a)}
  {array : PairedArray m n b} {E : FlagChartExtension C} {X : ChartDispersal G word array E}

/-- On every controlled family of a plan of a chart dispersal, for every re-evaluation of a covering seed whose raw
domains lie in the rooms the labels retain, the bounds with the truncations of the plan and every ready column safe can
be chosen with only cutoff sources and with the cutoff control past their threshold. Source: `03-separation.tex:91–112,149–158,174–191`; `04-calculus.tex:90–158,407–415`. -/
def EveryColumnControlled (X : ChartDispersal G word array E) : Prop :=
  ∀ (R : PacketRequest m n k b) (ι : Type) (T : ControlledPacketTests F b (X.plan R).working ι),
    (∀ i, ChartTestRooms E (T.test i)) → ∀ seed E' : ∀ i, PacketEvaluation X.core (T.test i),
      (∀ i, ChartReevaluation X.toFlagRawJet X.nodes_pos (T.test i) (seed i) (E' i)) →
      PacketFamilyCoverage T seed →
      (∀ i sign α z, z ∈ (E' i).domain sign α →
        ∃ (sign' : Bool) (j : Fin m), j.val ≤ α.1.val ∧ z ∈ ((T.test i).geometry.room sign' j).domain) →
      ∃ D : DifferentiatedPacketBounds T E',
        (∀ t ht, (D.transition t ht).truncation = (X.plan R).truncation t ht) ∧
        (∀ l sign j t ht matchAt, (D.background_transition l sign j t ht matchAt).truncation =
          (X.plan R).backgroundTruncation l sign j t ht matchAt) ∧
        (∀ i u, (T.test i).path.start < u → D.threshold.Ready (T.test i).path u →
          SafeColumn (E' i) D.threshold D.constant u) ∧
        (∀ src : PacketSourceIndex D.toUniformPacketBounds, src.term.mechanism.joinIndex = none) ∧
        CutoffFactorControl T D D.threshold

open Filter in
/-- On a controlled family with chart rooms the raws are evaluated at the retained determinations, with bounds which
have only cutoff sources and the cutoff control, and with their growth.
Source: `03-separation.tex:91–147,149–158`; `04-calculus.tex:46–77,95–158,407–415`. -/
theorem EveryColumnSafe.evaluateControlled (safe : EveryColumnSafe X) (controlled : EveryColumnControlled X)
    (R : PacketRequest m n k b) {ι : Type} (T : ControlledPacketTests F b (X.plan R).working ι)
    (rooms : ∀ i, ChartTestRooms E (T.test i)) (flag : ∀ i, PacketFlagEvaluation X.core (T.test i)) :
    ∃ (E' : ∀ i, PacketEvaluation X.core (T.test i)) (D : DifferentiatedPacketBounds T E'),
      (∀ i, (E' i).lift = (flag i).lift) ∧
      (∀ t ht, (D.transition t ht).truncation = (X.plan R).truncation t ht) ∧
      (∀ l sign j t ht matchAt, (D.background_transition l sign j t ht matchAt).truncation =
        (X.plan R).backgroundTruncation l sign j t ht matchAt) ∧
      (∀ L, L.Refines (X.plan R).working → PacketLabelGrowth T E' L (X.growthBound L)) ∧
      (∀ i u, (T.test i).path.start < u → D.threshold.Ready (T.test i).path u →
        SafeColumn (E' i) D.threshold D.constant u) ∧
      (∀ src : PacketSourceIndex D.toUniformPacketBounds, src.term.mechanism.joinIndex = none) ∧
      CutoffFactorControl T D D.threshold := by
  obtain ⟨H, chart, covered⟩ := X.family_coverage R T rooms
  have expr : ∀ e ∈ H.comparisons, ∃ t ∈ T.threshold.comparisons, e.1 = t.1 := by
    intro e he
    rcases chart e he with ⟨j, hj⟩ | ⟨j, l, hjl, hgap⟩
    · obtain ⟨t, ht, eq⟩ := T.logarithm_comparisons j
      exact ⟨t, ht, hj.trans eq.symm⟩
    · obtain ⟨t, ht, eq⟩ := T.gap_comparisons j l hjl
      exact ⟨t, ht, hgap.trans eq.symm⟩
  have ready (i : ι) : ∀ᶠ u in atTop, H.Ready (T.test i).path u := by
    obtain ⟨s, _, hs, _⟩ := PlannedFrom.coverage_cut (T.test i) H chart
    exact (eventually_gt_atTop s).mono hs
  choose raw _ same _ using fun i => PlannedFrom.rawEvaluation_exists_with_terminalLift_eventually X.toFlagRawJet
    X.nodes_pos (T.test i) (flag i) (fun sign => (flag i).lift sign ⟨0, X.nodes_pos⟩) H (covered i) (ready i)
    (X.ordinary_chart R) safe.retag
  let whole := fun i => (flag i).extend (raw i)
  have covering : PacketFamilyCoverage T whole := by
    refine ⟨H, expr, fun i z inside => ?_⟩
    apply PacketEvaluation.coverAtOfWindow
    change (T.test i).InWindow (raw i).coverageThreshold z.re
    rw [same i]
    exact inside
  choose seed seedLift _ preserve seedDomain using fun i => (whole i).exists_raw_domains_in_retained_rooms_window
  have window : PacketFamilyCoverage T seed := by
    obtain ⟨H₀, listed, cover⟩ := covering
    exact ⟨H₀, listed, fun i z time => preserve i z (cover i z time)⟩
  choose E' again _ using fun i => exists_chartReevaluation_with_terminalLift X.toFlagRawJet X.nodes_pos (T.test i)
    (seed i) safe.cutoff_domain (fun c t => (X.cutoff_tags c t).imp fun _ h => h.1) X.cutoff_values
  obtain ⟨D, main, background, columns, cutoffs, control⟩ := controlled R ι T rooms seed E' again window (by
    intro i sign α z hz
    rw [(again i).domain] at hz
    exact seedDomain i sign α z hz)
  refine ⟨E', D, fun i => (again i).lift.trans (seedLift i), main, background, fun L fits => ?_, columns, cutoffs,
    control⟩
  refine X.growth (X.plan R).working ι T E' L (X.plan_growthJetOrder R) (X.plan_growthSideWeight R) rooms
    (fun i => ⟨fun sign j z hz => ⟨((T.test i).room_ordinary_range hz).1,
      X.ordinary_chart R ((T.test i).room_ordinary_range hz).2⟩, (again i).backgroundRaw_jet⟩)
    fits.growthDemand (.of_full fits.growthDemand (.of_bounds D.toUniformPacketBounds))

/-- On every family of a plan of a chart dispersal without bad columns, in the angular rooms, the repetitions of the
dispersal at the plan have their joint reply with the truncations of the plan, at the growth of the dispersal, above all
real inputs. Source: `03-separation.tex:78–205`; `04-calculus.tex:46–77,95–134,407–429`. -/
theorem EveryColumnSafe.listReply (safe : EveryColumnSafe X) (controlled : EveryColumnControlled X)
    (R : PacketRequest m n k b) {u : ℕ} {ι : Type}
    {Good : (Bool → Fin m → FlagLift F) → Option (Fin m) → Set (Space (n + k))}
    (A : ControlledPacketTests F b (X.plan R).working ι) (angular : A.InAngularRooms)
    (seed : ∀ e i, PacketFlagEvaluation X.core ((A.withItems (X.plan R).working).test i))
    (lifts : ∀ e e' i, (seed e i).lift = (seed e' i).lift) :
    ListReply (⟨(X.plan R).working, fun _ => (X.plan R).working⟩ : ListRequest m n k (u + 1) b) A
      (fun _ => FrameAtom.context X.core) (fun _ => WorkingCuts.ofPlan (X.plan R)) seed (fun _ => X.growthBound)
      Good := by
  obtain ⟨G₀, rates, regular⟩ :=
    rateGapOrdinaryGrowth_of_first_vertical A (firstVerticalComparison_of_derivativeTaylor A)
  let base := rateGapInput A G₀ rates regular
  have numerical : CommonFar base base.threshold := rateGapInput_rates A rates regular
  refine ListReply.of_rates (rates := rates) (growth := regular) ?_
  obtain ⟨p, _, at_parameters⟩ := angular
  have rooms : ∀ i, ChartTestRooms E (base.test i) := fun i =>
    X.toFlagRawJet.chartTestRooms_of_evaluation X.nodes_pos (at_parameters i) (seed 0 i)
  obtain ⟨E', D, lift, main, background, growth, columns, cutoffs, control⟩ :=
    safe.evaluateControlled controlled R base rooms (seed 0)
  have far : CommonFar base D.threshold := fun d held => by
    obtain ⟨t, heldT, same⟩ := D.threshold_expressions d held
    rw [same]
    exact numerical t heldT
  refine ⟨OwnEstimates.ofBounds (X := (X.plan R).working) D numerical cutoffs control, fun e i => (lift i).trans (lifts 0 e i),
    fun e i c w z hz hz' => cutoff_jet_eq X c ((E' i).cutoff c) ((seed e i).cutoff c) w z hz hz',
    fun _ => main, fun _ => background, fun _ Q small => growth Q small, D.threshold, far,
    fun i z target => target.2.2, fun _ i u after target _ =>
      columns i u ((base.test i).geometry.path_start.trans_lt after) target.2.2⟩

#print axioms EveryColumnSafe.evaluateControlled
#print axioms EveryColumnSafe.listReply

end Hilbert16.CleanRoom.JointGrowth
