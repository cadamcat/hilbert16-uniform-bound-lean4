import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PacketStartRestriction
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.ControlledPacketStartRestriction
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.ChartDispersalDefs
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.PathSupply.ChartContextData
import Hilbert16.OneRateLayers.PathSupply.ChartEvaluation
import Hilbert16.OneRateLayers.PathSupply.ChartLogs
import Hilbert16.OneRateLayers.Pending.ChartCoveredStartRestriction
import Hilbert16.OneRateLayers.Pending.SameFamilyPlannedFrom.CoverageCut
import Hilbert16.OneRateLayers.Pending.SameFamilyPlannedFrom.Restriction
set_option autoImplicit false
noncomputable section

namespace Hilbert16.OneRateLayers.PathSupply

open Set Filter Hilbert16.Blueprint
open scoped Topology

/-- A start restriction keeps each band determination equal to the chart
determination of the same ordinary function on the same region. -/
private theorem determination_after_path
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : RealFlagCoordinates F n b} {E : FlagChartExtension C}
    {P Qp : FreePath F} {G : AngularGeometry P} {Hg : AngularGeometry Qp}
    (hp : Qp = P) (hd : HEq Hg.determination G.determination)
    {f g : ℂ → ComplexSpace n} (hfg : f = g) {Ureg : Set ℂ} (hU : IsOpen Ureg)
    (hf : AnalyticOnNhd ℂ f Ureg) (hg : AnalyticOnNhd ℂ g Ureg)
    (hdet : ∀ sign j, G.determination sign j =
      chartDetermination E P g Ureg hU hg)
    (sign : Bool) (j : Fin m) :
    Hg.determination sign j =
      chartDetermination E Qp f Ureg hU hf := by
  subst hp
  subst hfg
  have hEq : Hg.determination = G.determination := eq_of_heq hd
  rw [hEq, hdet sign j]

/-- Evaluate a fixed controlled chart family after restricting its angular starts.
Source: 04-calculus.tex:46–77,90–158; 03-separation.tex:106–147. -/
/- Fix the family before applying family_coverage. Choose each start with
PlannedFrom.coverage_cut and the anchor as max of the old anchor and the
new start plus the request backstep plus one. Use the controlled-family
start restriction, restriction_chartRooms and ChartCovered.of_startRestriction.
The old chart context, determinations and log-region proof pass to the
restricted tests by their path, ordinary and determination identities.
Apply exists_chartEvaluation to each restricted member. Keep the original
family threshold and all common controls through the restriction witness. -/
theorem chartFamilyEvaluation_after_startRestriction
    {a m n k : ℕ} {K : ScalarKernel a} {F : FlagSignature m k} {b : Space n}
    {model : PrimitiveCertificate K} {C : RealFlagCoordinates F n b}
    {A : PrimitiveFlagMap model C} {word : List (Fin a)} {array : PairedArray m n b}
    {E : FlagChartExtension C}
    (X : ChartDispersal A word array E) (R : PacketRequest m n k b) {ι : Type}
    (Tf : ControlledPacketTests F b (X.plan R).working ι)
    (rooms : ∀ i, ChartTestRooms E (Tf.test i))
    (context : ∀ i, ChartPathContext E (Tf.test i).path (Tf.test i).ordinary.value)
    (determination : ∀ i sign j, (Tf.test i).geometry.determination sign j =
      chartDetermination E (Tf.test i).path (Tf.test i).ordinary.value
        (context i).region (context i).region_open (context i).analytic)
    (logRegion : ∀ i sign j z, z ∈ ((Tf.test i).geometry.room sign j).domain →
      ChartLogRegion (Tf.test i).path j z) :
    ∃ (start anchor : ι → ℝ),
      (∀ i, (Tf.test i).geometry.commonStart ≤ start i) ∧
      (∀ i, (Tf.test i).workingAnchor ≤ anchor i) ∧
      ∃ Q : ControlledPacketStartRestriction Tf start anchor,
        (∀ i, ChartTestRooms E (Q.family.test i)) ∧
        ∃ Ev : ∀ i, PacketEvaluation X.core (Q.family.test i),
          (∀ i, (Ev i).lift = fun _ j => flagBandLift (Q.family.test i).path j) ∧
          ∀ i, ChartBackgroundEvaluation X.toFlagRawJet X.nodes_pos (Ev i) := by
  classical
  obtain ⟨H, hH, hcover⟩ := X.family_coverage R Tf rooms
  have cuts := fun i => PlannedFrom.coverage_cut (Tf.test i) H hH
  have hcut := fun i => Classical.choose_spec (cuts i)
  let start : ι → ℝ := fun i =>
    max (Classical.choose (cuts i)) ((Tf.test i).workingAnchor - (X.plan R).working.backstep)
  have hs : ∀ i, (Tf.test i).geometry.commonStart ≤ start i ∧
      ∀ u, start i < u → H.Ready (Tf.test i).path u := fun i =>
    ⟨(hcut i).1.trans (le_max_left _ _), fun u hu => (hcut i).2.1 u ((le_max_left _ _).trans_lt hu)⟩
  let anchor : ι → ℝ := fun i => start i + (X.plan R).working.backstep
  have ha : ∀ i, (Tf.test i).workingAnchor ≤ anchor i := by
    intro i
    have := le_max_right (Classical.choose (cuts i))
      ((Tf.test i).workingAnchor - (X.plan R).working.backstep)
    dsimp only [anchor, start]
    linarith
  obtain ⟨Q⟩ := controlledPacket_startRestriction_exists Tf start anchor
    (fun i => (hs i).1) ha (fun i => by dsimp only [anchor]; ring)
  have hnewrooms : ∀ i, ChartTestRooms E (Q.family.test i) := fun i =>
    PlannedFrom.restriction_chartRooms (Q.tests i) (hs i).1 (rooms i)
  have hcovered : ∀ i, ChartCovered X.toFlagRawJet (Q.family.test i) H := fun i =>
    ChartCovered.of_startRestriction (Q.tests i) (ha i) (hcover i)
  have hready : ∀ i sign j z,
      z ∈ ((Q.family.test i).geometry.room sign j).domain →
        H.Ready (Q.family.test i).path z.re := by
    intro i sign j z hz
    rw [(Q.tests i).domains sign j] at hz
    simpa only [(Q.tests i).path] using (hs i).2 z.re hz.2
  have hEv : ∀ i, ∃ Ev : PacketEvaluation X.core (Q.family.test i),
      Ev.lift = (fun _ j => flagBandLift (Q.family.test i).path j) ∧
        ChartBackgroundEvaluation X.toFlagRawJet X.nodes_pos Ev := by
    intro i
    have hf : AnalyticOnNhd ℂ (Q.family.test i).ordinary.value (context i).region := by
      rw [congrArg OrdinaryTest.value (Q.tests i).ordinary]
      exact (context i).analytic
    have hsmall : ∀ z ∈ (Q.family.test i).path.domain,
        (Q.family.test i).path.freeLog z (pathSmallestFree (Q.family.test i).path) =
          Complex.exp z := by
      intro z hz
      rw [(Q.tests i).path] at hz ⊢
      exact (context i).smallest_free z hz
    have hlogU : ∀ sign j z, z ∈ ((Q.family.test i).geometry.room sign j).domain →
        ChartLogRegion (Q.family.test i).path j z := by
      intro sign j z hz
      rw [(Q.tests i).domains sign j] at hz
      rw [(Q.tests i).path]
      exact logRegion i sign j z hz.1
    have hdetU : ∀ sign j, (Q.family.test i).geometry.determination sign j =
        chartDetermination E (Q.family.test i).path (Q.family.test i).ordinary.value
          (context i).region (context i).region_open hf :=
      fun sign j => determination_after_path (Q.tests i).path (Q.tests i).determination
        (congrArg OrdinaryTest.value (Q.tests i).ordinary) (context i).region_open hf
        (context i).analytic (determination i) sign j
    exact exists_chartEvaluation X (X.ordinary_chart R) (Q.family.test i)
      (context i).region_open hf hsmall hdetU hlogU H (hcovered i) (hready i)
  refine ⟨start, anchor, fun i => (hs i).1, ha, Q, hnewrooms,
    fun i => Classical.choose (hEv i),
    fun i => (Classical.choose_spec (hEv i)).1,
    fun i => (Classical.choose_spec (hEv i)).2⟩

end Hilbert16.OneRateLayers.PathSupply
