import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.OrdinaryDerivativeTaylorForwardStrip
import Hilbert16.Blueprint.FlagCalculus.PacketStartRestriction
import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.ControlledPacketStartRestriction
import Hilbert16.Blueprint.Pending.PacketEvaluationStartRestriction
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.ChartDispersalDefs
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.PathSupply.ChartContextData
import Hilbert16.OneRateLayers.PathSupply.Context
import Hilbert16.OneRateLayers.PathSupply.FamilyStarts
import Hilbert16.OneRateLayers.PathSupply.FreeRuleStateData
import Hilbert16.OneRateLayers.PathSupply.Pending.StartRestrictedFamilyControls
import Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedFreeExactGrowth
import Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedTestStartRestriction
import Hilbert16.OneRateLayers.Pending.SameFamilyPlannedFrom.Restriction
/-! # Certified later angular starts on the selected chart availability -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.OneRateLayers.PathSupply

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {a m n k : ℕ} {K : ScalarKernel a} {F : FlagSignature m k} {b : Space n}
  {model : PrimitiveCertificate K} {C : RealFlagCoordinates F n b}
  {A : PrimitiveFlagMap model C} {word : List (Fin a)} {array : PairedArray m n b}
  {E : FlagChartExtension C}

/-- The all-order chart controls read only the unchanged path, ordinary test
and determinations. Source: 03-separation.tex:106–112,1211–1218,1277–1284. -/
private theorem control_startRestriction {R : PacketRequest m n k b}
    {T U : PacketTest F n b R} {s anchor : ℝ}
    (h : PacketTestStartRestriction T U s anchor)
    {N J : ℕ} {width constant : ℝ} {power : ℕ}
    {error : VanishingModulus} {exceptional : ℕ → VanishingModulus}
    {jet : VanishingModulus} {start : ℝ}
    (hc : ChartPathControlFrom E T N J width constant power error exceptional jet start) :
    ChartPathControlFrom E U N J width constant power error exceptional jet start := by
  have hp := h.path
  have ho := h.ordinary
  have hd := h.determination
  rcases T with ⟨P, O, w, hw, G, hG⟩
  rcases U with ⟨Q, O', w', hw', G', hG'⟩
  dsimp only at hp ho hd
  cases hp
  cases ho
  have hdet : G'.determination = G.determination := eq_of_heq hd
  simpa only [ChartPathControlFrom, hdet] using hc

/-- Each finite order keeps its original constants and its original common
offset when the working anchors increase.
Source: 03-separation.tex:91–112,1211–1218,1237,1277–1284. -/
theorem chartFamilyStarts_startRestriction {R : PacketRequest m n k b}
    {t u : ℕ → PacketTest F n b R} {s anchor : ℕ → ℝ}
    (h : ∀ i, PacketTestStartRestriction (t i) (u i) (s i) (anchor i))
    (ha : ∀ i, (t i).workingAnchor ≤ anchor i)
    (hc : ChartFamilyStarts E t) : ChartFamilyStarts E u := by
  refine ⟨?_, hc.2.restrictForward id (fun i => congrArg OrdinaryTest.value (h i).ordinary)
    (fun i => (ha i).trans_eq (h i).anchor.symm) (fun i z _ hz => ?_)⟩
  · intro N
    obtain ⟨J, M, width, constant, power, error, exceptional, jet, hJ, hM, hw, hctrl⟩ := hc.1 N
    refine ⟨J, M, width, constant, power, error, exceptional, jet, hJ, hM, hw, ?_⟩
    intro i start hs
    apply control_startRestriction (h i)
    apply hctrl i start
    rw [(h i).anchor] at hs
    linarith [ha i]
  · rwa [(h i).ordinary]

private theorem transport_chartEvaluation (X : ChartDispersal A word array E)
    {R R' : PacketRequest m n k b}
    {T : PacketTest F n b R} {U : PacketTest F n b R'}
    (hR : R = R') (hT : HEq T U) (Ev : PacketEvaluation X.core T)
    (hbg : ChartBackgroundEvaluation X.toFlagRawJet X.nodes_pos Ev)
    (hsup : SuppliedTest E T Ev.lift) (hrooms : ChartTestRooms E T) :
    ∃ Ev' : PacketEvaluation X.core U,
      ChartBackgroundEvaluation X.toFlagRawJet X.nodes_pos Ev' ∧
      SuppliedTest E U Ev'.lift ∧ ChartTestRooms E U ∧ Ev'.lift = Ev.lift := by
  subst hR
  cases eq_of_heq hT
  exact ⟨Ev, hbg, hsup, hrooms, rfl⟩

private theorem background_startRestriction (X : ChartDispersal A word array E)
    {R : PacketRequest m n k b} {T U : PacketTest F n b R} {s anchor : ℝ}
    (h : PacketTestStartRestriction T U s anchor)
    {Ev : PacketEvaluation X.core T} {Ev' : PacketEvaluation X.core U}
    (agree : PacketStartEvaluationAgreement Ev Ev')
    (hbg : ChartBackgroundEvaluation X.toFlagRawJet X.nodes_pos Ev) :
    ChartBackgroundEvaluation X.toFlagRawJet X.nodes_pos Ev' := by
  constructor
  · intro sign j z hz
    rw [h.domains sign j] at hz
    simpa only [chartPreimage, h.ordinary] using hbg.1 sign j hz.1
  · intro l sign label word z hz
    have hz' : z ∈ chartPreimage T E.domain := by
      simpa only [chartPreimage, h.ordinary] using hz
    calc
      (Ev'.backgroundRaw l sign label).jet word z =
          (Ev.backgroundRaw l sign label).jet word z :=
        congrFun (congrFun (agree.atom_jets (.backgroundRaw l sign label)) word) z
      _ = complexIndependentJet word ((flagBackgroundRaw E l label).value none) (T.input z) :=
        hbg.2 l sign label word z hz'
      _ = complexIndependentJet word ((flagBackgroundRaw E l label).value none) (U.input z) := by
        rw [h.input]

end Hilbert16.OneRateLayers.PathSupply

namespace Hilbert16.OneRateLayers.ChartDispersal

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers.PathSupply
open scoped Topology

variable {a m n k : ℕ} {K : ScalarKernel a} {F : FlagSignature m k} {b : Space n}
  {model : PrimitiveCertificate K} {C : RealFlagCoordinates F n b}
  {A : PrimitiveFlagMap model C} {word : List (Fin a)} {array : PairedArray m n b}
  {E : FlagChartExtension C}

/-- Register the prescribed angular cuts in the same saturated availability.
The original states supply chart evaluations; their jets are restricted before
new common chart bounds and actual member histories are chosen. Each finite
control order keeps its own common offset.
Source: 03-separation.tex:91–112,1211–1218,1237,1277–1284;
04-calculus.tex:46–77,93–158. -/
theorem suppliedFreeState_startRestrictions (X : ChartDispersal A word array E)
    (V : PacketAvailability X.core X.plan)
    (hV : ∀ h, PlannedFreeStateWithRooms X (V.state h))
    (hall : ∀ t, PlannedFreeStateWithRooms X t → ∃ h, V.state h = t)
    (R : PacketRequest m n k b) (S : SelectedHistoryFamily V 2 R)
    (s anchor : ℕ → ℝ) (hS : SuppliedFreeCertified X R S)
    (hs : ∀ i, (S.family.test i).geometry.commonStart ≤ s i)
    (ha : ∀ i, (S.family.test i).workingAnchor ≤ anchor i)
    (hback : ∀ i, s i = anchor i - R.backstep) :
    ∃ S' : SelectedHistoryFamily V 2 R,
      SuppliedFreeCertified X R S' ∧
      (∀ i, PacketTestStartRestriction (S.family.test i) (S'.family.test i) (s i) (anchor i)) ∧
      (∀ i, (S'.evaluation i).lift = (S.evaluation i).lift) ∧
      S'.family.threshold = S.family.threshold := by
  classical
  obtain ⟨R₀, hR₀⟩ := (hV (S.history 0)).1.2
  have hR : R = (X.plan R₀).working := (S.request 0).symm.trans hR₀
  subst R
  have hEv (i : ℕ) : ∃ Ev : PacketEvaluation X.core (S.family.test i),
      ChartBackgroundEvaluation X.toFlagRawJet X.nodes_pos Ev ∧
      SuppliedTest E (S.family.test i) Ev.lift ∧ ChartTestRooms E (S.family.test i) ∧
      Ev.lift = (S.evaluation i).lift := by
    have hstate := hV (S.history i)
    obtain ⟨Ev, hbg, hsup, hrooms, hlift⟩ :=
      PathSupply.transport_chartEvaluation X (S.request i) (S.tests i)
        ((V.state (S.history i)).evaluation ()) hstate.1.1.1.1 hstate.1.1.1.2 hstate.2
    exact ⟨Ev, hbg, hsup, hrooms, hlift.trans (S.lifts i)⟩
  choose Ev hbg hsup hrooms hlift using hEv
  obtain ⟨Q⟩ := controlledPacket_startRestriction_exists S.family s anchor hs ha hback
  have hcutEv (i : ℕ) := packetEvaluation_startRestriction_exists (Q.tests i) (Ev i)
  choose EvCut agree using hcutEv
  have hroomsCut : ∀ i, ChartTestRooms E (Q.family.test i) := fun i =>
    PlannedFrom.restriction_chartRooms (Q.tests i) (hs i) (hrooms i)
  have hbgCut : ∀ i, ChartBackgroundEvaluation X.toFlagRawJet X.nodes_pos (EvCut i) := fun i =>
    PathSupply.background_startRestriction X (Q.tests i) (agree i) (hbg i)
  have hcov : Q.family.Covers (X.plan R₀).comparisons := by
    intro e he
    rw [X.plan_comparisons R₀] at he
    cases he
  obtain ⟨Ev', ⟨B⟩, hnewLift, hnewBG⟩ :=
    X.chart_bounds R₀ ℕ Q.family hcov hroomsCut EvCut hbgCut
  have hmember (i : ℕ) : PlannedFreeStateWithRooms X (chartMemberState Q.family Ev' B i) := by
    refine ⟨⟨⟨⟨hnewBG i, ?_⟩, Q.family.free_rules i⟩, R₀, rfl⟩, hroomsCut i⟩
    change SuppliedTest E (Q.family.test i) (Ev' i).lift
    rw [hnewLift i, (agree i).lifts]
    exact SuppliedTest.of_startRestriction (Q.tests i) (hsup i)
  choose history hhistory using fun i => hall _ (hmember i)
  obtain ⟨controls⟩ := uniformFamilyControls_startRestriction S.family S.controls Q ha
    (fun i => (hback i).le)
  let S' : SelectedHistoryFamily V 2 (X.plan R₀).working :=
    { family := Q.family
      evaluation := Ev'
      bounds := B
      history := history
      request := fun i => by rw [hhistory i]; rfl
      tests := fun i => by rw [hhistory i]; exact HEq.rfl
      lifts := fun i => by rw [hhistory i]; rfl
      forward := by
        intro H hH hcmp backstep hb
        rw [Q.threshold] at hcmp
        obtain ⟨N, hN⟩ := S.forward H hH hcmp backstep hb
        refine ⟨N, fun i hi u hu => ?_⟩
        rw [(Q.tests i).path]
        apply hN i hi u
        rw [(Q.tests i).anchor] at hu
        exact (sub_le_sub_right (ha i) backstep).trans hu
      clock_split := by
        intro e he
        rw [Q.threshold] at he
        exact S.clock_split e he
      controls := controls
      anchors_far := tendsto_atTop_mono
        (fun i => by rw [(Q.tests i).anchor]; exact ha i) S.anchors_far
      rate := by
        intro i j u hu
        rw [(Q.tests i).path]
        rw [(Q.tests i).start] at hu
        exact S.rate i j u (lt_of_le_of_lt (hs i) hu) }
  have hexact : S'.Exact := fun i => ⟨_, hhistory i⟩
  refine ⟨S', ⟨suppliedFreeState_exactGrowth X V hV S' hexact,
    chartFamilyStarts_startRestriction Q.tests ha hS.2⟩, Q.tests, ?_, Q.threshold⟩
  intro i
  exact (hnewLift i).trans ((agree i).lifts.trans (hlift i))

end Hilbert16.OneRateLayers.ChartDispersal
