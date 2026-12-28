import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FamilyThresholdEvents
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.FramePackage.Context
import Hilbert16.Blueprint.FlagCalculus.NumericalLossFactors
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
import Hilbert16.CleanRoom.Calculus.ListLaw
import Hilbert16.CleanRoom.Calculus.PlannedRequests
import Hilbert16.CleanRoom.Calculus.RateFamily
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.UniformForwardData
import Hilbert16.CleanRoom.Calculus.WideFrame
import Hilbert16.CleanRoom.JointLaw
import Hilbert16.CleanRoom.ListedLawDefs.ColumnLaw
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.OneRateLayers.ChartDispersalDefs
import Hilbert16.OneRateLayers.ChartResponse
import Hilbert16.OneRateLayers.ChartRoomsOfEvaluation
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.Pending.ChartReevaluationExists
import Hilbert16.OneRateLayers.Pending.SameFamilyPlannedFrom
import Hilbert16.OneRateLayers.Pending.SameFamilyPlannedFrom.CoverageCut
import Hilbert16.OneRateLayers.Pending.SameFamilyPlannedFrom.RawEvaluation
import Hilbert16.PacketCalculus.EvaluationWindow
import Hilbert16.RequestRooms.AngularRooms
/-! # A chart dispersal without bad columns has the law of a list

The bounds of a primitive are proved on every controlled family of its plans, for the evaluation of its raws
at any retained determinations. When every ready column of these bounds is safe, all real inputs are good.
The rate and gap comparisons of the family pay all thresholds. The repeated list of the primitive uses one
evaluation for all members.
Source: `03-separation.tex:91–205,1107–1115,1211–1254`; `04-calculus.tex:34–77,90–134,223–241`;
`07-regular.tex:511–641`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers


section Repeated

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n} {K : PacketCore Tag F n b}
  {W : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b W ι}

/-- One evaluation with its bounds estimates every repeated list. -/
def repeatedEstimates {E : ∀ i, PacketEvaluation K (A.test i)} (B : DifferentiatedPacketBounds A E)
    (g : PacketRequest m n k b → ℝ) (growth : ∀ L, L.Refines W → PacketLabelGrowth A E L (g L)) :
    FrameEstimates A s (fun _ => FrameAtom.context K) (fun _ i => E i) (fun _ _ _ _ => True) where
  evaluation _ i := E i
  same_lifts _ _ _ _ := rfl
  good_evaluation _ _ := trivial
  growthBound _ := g
  growth _ L h := growth L h
  bounds _ := B
  commonThreshold := B.threshold
  common_threshold_expressions := B.threshold_expressions
  common_comparisons_diverge := B.comparisons_diverge
  bounds_ready _ _ _ h := h
  crossJoinWeight _ _ := B.joinWeight
  crossJoinWeight_nonnegative _ _ := B.joinWeight_nonnegative
  cross_loss := by
    intro _ _ ε pos
    obtain ⟨c, H, expr, event⟩ := B.sourceLossEvent ε pos
    refine ⟨c, H, expr, fun c' H' hc hH => ?_⟩
    obtain ⟨nonneg, loss⟩ := event c' H' hc hH
    exact ⟨nonneg, fun base _ src => self_cross B (loss base) src⟩
  cross_join_room _ _ src j h := B.fixedSourceLossData.join_precision_room src j h
  common_join_room := ⟨B.joinWeight, B.joinWeight_nonnegative, fun _ _ => le_rfl,
    fun _ src j h => B.fixedSourceLossData.join_precision_room src j h⟩
  common_safe_columns i a start ready := by
    obtain ⟨u, hu, safe⟩ := B.safe_columns i a start ready
    exact ⟨u, hu, fun _ => safe⟩

/-- Bounds along the rate family with every ready column safe estimate each repeated list on the family
itself, above all real inputs. Source: `03-separation.tex:91–205`; `04-calculus.tex:46–77,95–127`. -/
theorem servedOn_repeated {E : ∀ i, PacketEvaluation K (A.test i)}
    (D : DifferentiatedPacketBounds (RateFamily.rateFamily A) E) (cuts : RequestCuts K W)
    (seed : Fin s → ∀ i, PacketFlagEvaluation K (A.test i)) (lifts : ∀ e i, (E i).lift = (seed e i).lift)
    (cutoffs : ∀ e i c word z, z ∈ (E i).cutoffDomain c → z ∈ (seed e i).cutoffDomain c →
      ((E i).cutoff c).jet word z = ((seed e i).cutoff c).jet word z)
    (truncations : ∀ t ht, (D.transition t ht).truncation = cuts.truncation t ht)
    (backgrounds : ∀ l sign j t ht matchAt, (D.background_transition l sign j t ht matchAt).truncation =
      cuts.backgroundTruncation l sign j t ht matchAt)
    (g : PacketRequest m n k b → ℝ)
    (growth : ∀ L, L.Refines W → PacketLabelGrowth (RateFamily.rateFamily A) E L (g L))
    (columns : ∀ i u, (A.test i).path.start < u → D.threshold.Ready (A.test i).path u →
      SafeColumn (E i) D.threshold D.constant u) :
    ServedOn A (fun _ => FrameAtom.context K) (fun _ => cuts) seed D.threshold (fun _ => g) fun _ => univ := by
  refine ⟨_, repeatedEstimates (RateFamily.bounds D) g fun L h => RateFamily.growth (growth L h), lifts, cutoffs,
    fun i z target => target.2.2, fun _ => truncations, fun _ => backgrounds, ?_,
    fun _ L h => RateFamily.growth (growth L h), D.constant, ?_⟩
  · intro ε positive
    obtain ⟨c, H, nonneg, rates, loss⟩ := RateFamily.losses D ε positive
    refine ⟨c, H, nonneg, rates, fun _ _ src => ?_⟩
    refine NumericalSourceLossBounds.mono src (self_cross (RateFamily.bounds D) loss src) fun e he => ?_
    rcases List.mem_append.mp he with h | h
    · exact List.mem_append_left _ (List.mem_append_left _ h)
    · exact List.mem_append_right _ h
  · intro _ i z target _
    have safe (sign : Bool) (j : Fin m) (below : z ∈ ((A.test i).geometry.room sign j).belowSide) :
        SafeColumn (E i) D.threshold D.constant z.re := by
      refine columns i z.re ?_ target.2.2
      exact (A.test i).geometry.path_start.trans_lt
        (((A.test i).geometry.common_start sign j).symm.trans_lt (BandRoom.belowSide_subset_domain _ below).1)
    exact ⟨fun sign j α word hw below demand _ =>
        (safe sign j below).growth sign j α word hw z below rfl ⟨target.1, target.2.2⟩ demand,
      fun sign j α l hl word hw below demand _ =>
        (safe sign j below).background_growth sign j α l hl word hw z below rfl ⟨target.1, target.2.2⟩ demand⟩

end Repeated

section Dispersal

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K} {F : FlagSignature m k}
  {b : Space n} {C : RealFlagCoordinates F n b} {G : PrimitiveFlagMap model C} {word : List (Fin a)}
  {array : PairedArray m n b} {E : FlagChartExtension C}

/-- The bounds of a primitive on every controlled family of its plans, with every ready column safe.
Source: `07-regular.tex:511–641`; `03-separation.tex:91–112,149–172`. -/
structure EveryColumnSafe (X : ChartDispersal G word array E) : Prop where
  cutoff_domain : ∀ c r, {x | complexOrdinaryPart x ∈ E.domain} ⊆ (X.cutoff c).domain r
  retag : ∀ sign α (r : (X.raw sign α).Representative) (t : FlagLift F) x, x ∈ (X.raw sign α).domain r →
    ∃ s, (X.raw sign α).tag s = t ∧ x ∈ (X.raw sign α).domain s
  bounds : ∀ (R : PacketRequest m n k b) (ι : Type) (T : ControlledPacketTests F b (X.plan R).working ι),
    (∀ i, ChartTestRooms E (T.test i)) → ∀ seed E' : ∀ i, PacketEvaluation X.core (T.test i),
      (∀ i, ChartReevaluation X.toFlagRawJet X.nodes_pos (T.test i) (seed i) (E' i)) →
      PacketFamilyCoverage T seed →
      ∃ D : DifferentiatedPacketBounds T E',
        (∀ t ht, (D.transition t ht).truncation = (X.plan R).truncation t ht) ∧
        (∀ l sign j t ht matchAt, (D.background_transition l sign j t ht matchAt).truncation =
          (X.plan R).backgroundTruncation l sign j t ht matchAt) ∧
        ∀ i u, (T.test i).path.start < u → D.threshold.Ready (T.test i).path u →
          SafeColumn (E' i) D.threshold D.constant u

variable {X : ChartDispersal G word array E}

/-- On a controlled family with chart rooms the raws are evaluated at the retained determinations, with their
bounds and their growth. No room is cut. Source: `03-separation.tex:91–147`; `04-calculus.tex:46–77,95–158`. -/
theorem EveryColumnSafe.evaluate (safe : EveryColumnSafe X) (R : PacketRequest m n k b) {ι : Type}
    (T : ControlledPacketTests F b (X.plan R).working ι) (rooms : ∀ i, ChartTestRooms E (T.test i))
    (flag : ∀ i, PacketFlagEvaluation X.core (T.test i)) :
    ∃ (E' : ∀ i, PacketEvaluation X.core (T.test i)) (D : DifferentiatedPacketBounds T E'),
      (∀ i, (E' i).lift = (flag i).lift) ∧
      (∀ t ht, (D.transition t ht).truncation = (X.plan R).truncation t ht) ∧
      (∀ l sign j t ht matchAt, (D.background_transition l sign j t ht matchAt).truncation =
        (X.plan R).backgroundTruncation l sign j t ht matchAt) ∧
      (∀ L, L.Refines (X.plan R).working → PacketLabelGrowth T E' L (X.growthBound L)) ∧
      ∀ i u, (T.test i).path.start < u → D.threshold.Ready (T.test i).path u →
        SafeColumn (E' i) D.threshold D.constant u := by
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
  let seed := fun i => (flag i).extend (raw i)
  have window : PacketFamilyCoverage T seed := by
    refine ⟨H, expr, fun i z inside => ?_⟩
    apply PacketEvaluation.coverAtOfWindow
    change (T.test i).InWindow (raw i).coverageThreshold z.re
    rw [same i]
    exact inside
  choose E' again _ using fun i => exists_chartReevaluation_with_terminalLift X.toFlagRawJet X.nodes_pos (T.test i)
    (seed i) safe.cutoff_domain (fun c t => (X.cutoff_tags c t).imp fun _ h => h.1) X.cutoff_values
  obtain ⟨D, main, background, columns⟩ := safe.bounds R ι T rooms seed E' again window
  refine ⟨E', D, fun i => (again i).lift, main, background, fun L fits => ?_, columns⟩
  refine X.growth (X.plan R).working ι T E' L (X.plan_growthJetOrder R) (X.plan_growthSideWeight R) rooms
    (fun i => ⟨fun sign j z hz => ⟨((T.test i).room_ordinary_range hz).1,
      X.ordinary_chart R ((T.test i).room_ordinary_range hz).2⟩, (again i).backgroundRaw_jet⟩)
    fits.growthDemand (.of_full fits.growthDemand (.of_bounds D.toUniformPacketBounds))

/-- The cutoffs of a dispersal have one jet at each point where two evaluations read them. -/
theorem cutoff_jet_eq (X : ChartDispersal G word array E) {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (c : X.core.Cutoff) {U V : Set ℂ} (f : LiftedEvaluation (X.core.cutoff c) U T.input)
    (g : LiftedEvaluation (X.core.cutoff c) V T.input) (w : List (ComplexDerivativeSlot (n + k))) (z : ℂ)
    (hU : z ∈ U) (hV : z ∈ V) : f.jet w z = g.jet w z := by
  obtain ⟨_, r, _, hr, _, readF⟩ := f.locally_represented z hU
  obtain ⟨_, r', _, hr', _, readG⟩ := g.locally_represented z hV
  rw [(readF z ⟨hr, hU⟩).2 w, (readG z ⟨hr', hV⟩).2 w]
  exact congrArg (fun v => complexIndependentJet w v (T.input z)) (X.cutoff_values c r r')

/-- On every carried family of a plan of the dispersal its repetitions are estimated together, above all real
inputs. Source: `03-separation.tex:91–205`; `04-calculus.tex:46–77,95–127`. -/
theorem EveryColumnSafe.estimates (safe : EveryColumnSafe X) (V : ServedChart X.core) (R : PacketRequest m n k b)
    {t : ℕ} (ι : Type) (A : ControlledPacketTests F b (X.plan R).working ι) (angular : A.InAngularRooms)
    (seed : Fin (t + 1) → ∀ i, PacketFlagEvaluation X.core (A.test i))
    (marks : ∀ e i, (seed e i).lift = V.mark (A.test i).path.freeLog) :
    ∃ far : RateThreshold m, CommonFar A far ∧
      ServedOn A (fun _ : Fin (t + 1) => FrameAtom.context X.core) (fun _ => RequestCuts.ofPlan (X.plan R)) seed far
        (fun _ => X.growthBound) fun _ => univ := by
  have lifts : ∀ e e' i, (seed e i).lift = (seed e' i).lift := fun e e' i => (marks e i).trans (marks e' i).symm
  obtain ⟨p, _, at_parameters⟩ := angular
  have rooms : ∀ i, ChartTestRooms E (A.test i) := fun i =>
    X.toFlagRawJet.chartTestRooms_of_evaluation X.nodes_pos (at_parameters i) (seed 0 i)
  obtain ⟨E', D, lift, main, background, growth, columns⟩ :=
    safe.evaluate R (RateFamily.rateFamily A) rooms (seed 0)
  refine ⟨D.threshold, RateFamily.rates D.threshold_expressions, ?_⟩
  exact servedOn_repeated D (RequestCuts.ofPlan (X.plan R)) seed
    (fun e i => (lift i).trans (lifts 0 e i))
    (fun e i c w z hz hz' => cutoff_jet_eq X c ((E' i).cutoff c) ((seed e i).cutoff c) w z hz hz')
    main background X.growthBound growth columns

/-- A dispersal with every ready column safe has the served law for all its repeated lists over every served
chart of its frame.
Source: `03-separation.tex:91–205,1107–1115,1146–1162,1211–1254`; `04-calculus.tex:34–77,90–134`. -/
theorem EveryColumnSafe.servedLaw (safe : EveryColumnSafe X) (V : ServedChart X.core) (s : ℕ) :
    ServedLaw V (fun _ : Fin s => FrameAtom.context X.core) :=
  plannedRequests_servedLaw V s X.growthBound X.plan X.growthBound_sameShape X.plan_joins X.plan_later X.plan_keeps
    X.plan_fits X.ordinary_room fun R _ ι A angular _ seed marks _ => safe.estimates V R ι A angular seed marks

/-- A dispersal with every ready column safe over a wide frame has the law of a list as soon as it has its
uniform datum. -/
theorem EveryColumnSafe.listLaw (safe : EveryColumnSafe X) (wide : WideFrame X.core) (coherent : Coherent X.core)
    (uniform : UniformDatumLaw X.core) : ListLaw X.core (fun _ : Fin 1 => FrameAtom.context X.core) := by
  obtain ⟨V⟩ := wideFrame_iff_servedChart.mp wide
  exact ⟨single uniform, fun _ => coherent, V, safe.servedLaw V 1⟩

end Dispersal

#print axioms EveryColumnSafe.estimates
#print axioms servedOn_repeated
#print axioms EveryColumnSafe.evaluate
#print axioms EveryColumnSafe.servedLaw
#print axioms EveryColumnSafe.listLaw

end Hilbert16.CleanRoom.JointGrowth
