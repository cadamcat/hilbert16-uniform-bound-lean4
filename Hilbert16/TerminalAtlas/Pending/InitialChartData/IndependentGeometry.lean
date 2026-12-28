import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.FlagContours.Buffered
import Hilbert16.FlagPaths.RealPaths
import Hilbert16.FlagPaths.Tail
import Hilbert16.OneRateLayers.PathSupply.ChartLogs
import Hilbert16.OneRateLayers.PathSupply.Context
import Hilbert16.OneRateLayers.PathSupply.Pending.EvalCongr
import Hilbert16.OneRateLayers.PathSupply.Pending.ExpInterpolantConstraint
import Hilbert16.OneRateLayers.PathSupply.SeedFamilyData
import Hilbert16.OneRateLayers.PathSupply.SeedKinds
import Hilbert16.OneRateLayers.PathSupply.Seeds
import Hilbert16.TerminalAtlas.InitialChartCore
import Hilbert16.TerminalAtlas.Pending.InitialChartData.IndependentTests
import Hilbert16.TerminalAtlas.Pending.InitialChartData.SeedTest
/-! # Uniform geometry and forward readiness of the anchor families -/

noncomputable section

namespace Hilbert16.TerminalAtlas.InitialChartData

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers
open Hilbert16.OneRateLayers.PathSupply
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : RealFlagCoordinates F n b} {hm : 0 < m} {E : FlagChartExtension C}
  {V : Set (Space k)} {hV : IsOpen V} {hVsub : V ⊆ C.freeDomain}
  {R : PacketRequest m n k b}
  {T : PacketTargets (initialChartCore C hm E V hV hVsub) R}
  {J : ℕ} {W : ControlledPathVariations (seedPaths T) J}
  {U : UniformPathEstimates W (R.jetOrder + R.taylorOrder)}
  {UC : UniformContourConstruction U R.minimumSideWeight 2 (seedCeiling R)}
  (hchart : R.ordinary.larger ⊆ E.domain) (hJ : 1 ≤ J) {qbase : ℕ}
  (Tf : ControlledPacketTests F b R ℕ)
  (hspec : ∀ i, SeedTestSpec R T UC (i + qbase) (Tf.test i))
  (hkind : ∀ e ∈ Tf.threshold.comparisons, StandardKind e.1)

/-- The seed family has common angular constants and fixed join margins. -/
def seedIndependentGeometry : UniformAnchorGeometry
    (seedIndependentTests hchart hJ Tf hspec hkind) := by
  have hB2 : seedBackstep R / 2 = R.backstep + 3 := by unfold seedBackstep; ring
  have ht := fun i => (hspec i).1
  exact
    { start := 0
      path_bound := fun i => by
        obtain ⟨hpath, -, hwork, -⟩ := ht i
        change (Tf.test i).path.start ≤ max ((Tf.test i).workingAnchor - R.backstep) 0
        rw [hpath.1, hwork]
        exact le_trans (by linarith) (le_max_left _ _)
      polylogPower := UC.polylogPower
      polylog_bound := fun i => by
        obtain ⟨-, -, -, hgeom, -⟩ := ht i
        exact hgeom.2.2.2.1
      bufferPower := max UC.bufferPower 6
      buffer_bound := fun i => by
        obtain ⟨-, -, -, hgeom, -⟩ := ht i
        exact hgeom.2.2.2.2.1
      sideWeight := max R.minimumSideWeight (Hilbert16.FlagContours.dominanceWeight F)
      side_weight_bound := fun i => by
        obtain ⟨-, -, -, hgeom, -⟩ := ht i
        exact le_of_eq hgeom.2.2.2.2.2.1
      epsilon := seedCeiling R
      epsilon_positive := seedCeiling_pos R
      epsilon_fixed := fun i j => by
        obtain ⟨-, -, -, hgeom, -⟩ := ht i
        exact hgeom.2.2.2.2.2.2 j }

/-- Every threshold formed from the family's comparisons is uniformly ready
on the prescribed forward rays of sufficiently late members. -/
theorem seedIndependent_forwardThresholds :
    (seedIndependentTests hchart hJ Tf hspec hkind).family.UniformForwardThresholds := by
  have ht := fun i => (hspec i).1
  change Tf.UniformForwardThresholds
  intro H hH bk hbk
  have hHk : ∀ e ∈ H.comparisons, StandardKind e.1 := by
    intro e he
    obtain ⟨t', ht', heq⟩ := hH e he
    rw [heq]
    exact hkind t' ht'
  obtain ⟨q₃, hq₃⟩ := seed_tail_ready W T.flag_saturated hJ H hHk
  refine ⟨q₃, fun i hi u hu e he => ?_⟩
  obtain ⟨hpath, -, hwork, -⟩ := ht i
  change e.2 ≤ e.1.eval (Tf.test i).path u
  rw [rateExpression_eval_eq_of_referenceLog hpath.2.2.2.1 hpath.2.1]
  rw [hwork] at hu
  exact hq₃ (i + qbase) (by omega) u (by
    change (W.path (i + qbase)).anchor - seedBackstep R < u
    unfold seedBackstep
    have := R.backstep_nonnegative
    linarith) e he

/-- The same constant two controls the real rates at every requested order. -/
theorem seedIndependent_rate (hbase : UC.first ≤ qbase) :
    ∀ q (j : Fin m) (u : ℝ),
      ((seedIndependentTests hchart hJ Tf hspec hkind).family.test q).geometry.commonStart < u →
      ((seedIndependentTests hchart hJ Tf hspec hkind).family.test q).path.referenceLog j u ≤
        2 * ((seedIndependentTests hchart hJ Tf hspec hkind).family.test q).path.rate j u := by
  intro i j u hu
  obtain ⟨hpath, -, -, hgeom, -⟩ := (hspec i).1
  change (Tf.test i).geometry.commonStart < u at hu
  rw [hgeom.1] at hu
  have hfirst : UC.first ≤ i + qbase := by omega
  have H := U.estimate (i + qbase) (UC.first_after.trans hfirst)
  have h1 := (H.first_bounds j u (by
    have := R.backstep_nonnegative
    unfold seedBackstep
    linarith)).1
  change (Tf.test i).path.referenceLog j u ≤ 2 * deriv ((Tf.test i).path.referenceLog j) u
  rw [hpath.2.2.2.1]
  unfold FreePath.rate at h1
  linarith

/-- Ordinary affine constraints on targets hold on the whole seed interpolants. -/
theorem seedIndependent_ordinaryConstraint (p : ℕ) (M : Fin p → Fin n → ℝ)
    (hT : ∀ q, OrdinaryConstraint b M (fun j => (T.point q (Fin.castAdd k j) : ℂ))) :
    ∀ i z, OrdinaryConstraint b M
      (((seedIndependentTests hchart hJ Tf hspec hkind).family.test i).ordinary.value z) := by
  intro i z
  obtain ⟨-, ⟨hval, -⟩, -⟩ := (hspec i).1
  change OrdinaryConstraint b M ((Tf.test i).ordinary.value z)
  rw [hval]
  exact expInterpolant_constraint b _ M (hT _) _ _ z

end Hilbert16.TerminalAtlas.InitialChartData
