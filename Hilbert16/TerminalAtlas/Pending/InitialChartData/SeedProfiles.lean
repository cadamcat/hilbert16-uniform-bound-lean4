import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Interpolation.ComplexPathJet
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorData
import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.FlagContours.Buffered
import Hilbert16.OneRateLayers.PathSupply.ChartLogs
import Hilbert16.OneRateLayers.PathSupply.Context
import Hilbert16.OneRateLayers.PathSupply.Interpolant
import Hilbert16.OneRateLayers.PathSupply.Pending.ExpInterpolantDeriv
import Hilbert16.OneRateLayers.PathSupply.Pending.SeedOrdinaryTest
import Hilbert16.OneRateLayers.PathSupply.SeedFamilyData
import Hilbert16.OneRateLayers.PathSupply.SeedKinds
import Hilbert16.OneRateLayers.PathSupply.Seeds
import Hilbert16.TerminalAtlas.InitialChartCore
import Hilbert16.TerminalAtlas.Pending.InitialChartData.GaussianProfileBounds
import Hilbert16.TerminalAtlas.Pending.InitialChartData.GaussianProfileControl
import Hilbert16.TerminalAtlas.Pending.InitialChartData.IndependentGeometry
import Hilbert16.TerminalAtlas.Pending.InitialChartData.IndependentTests
import Hilbert16.TerminalAtlas.Pending.InitialChartData.SeedTest
/-! # Scalar profiles on the actual independent Gaussian seed tests -/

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

/-- The same scalar Gaussian supplies the complete ordinary value offset,
common Taylor data and bounded profile derivatives on the original seed rooms. -/
theorem seedIndependentProfile (hchart : R.ordinary.larger ⊆ E.domain) (hJ : 1 ≤ J)
    {qbase : ℕ} (Tf : ControlledPacketTests F b R ℕ)
    (hspec : ∀ i, SeedTestSpec R T UC (i + qbase) (Tf.test i))
    (hkind : ∀ e ∈ Tf.threshold.comparisons, StandardKind e.1)
    (hlate : ∀ i, 2 * seedRate R ≤ ((seedPaths T).path (i + qbase)).anchor) :
    Nonempty (OrdinaryAnchorProfileData (seedIndependentTests hchart hJ Tf hspec hkind)) := by
  classical
  let a := fun i => ((seedPaths T).path (i + qbase)).anchor
  let δ := fun i => seedRate R / (1 + |a i|)
  let c := R.backstep
  have hρ := (seedRate_spec R).1
  have hc : 0 ≤ c := R.backstep_nonnegative
  have hδpos : ∀ i, 0 < δ i := fun i => div_pos hρ (by positivity)
  have hδrate : ∀ i, δ i ≤ seedRate R := fun i =>
    div_le_self hρ.le (by have := abs_nonneg (a i); linarith)
  have hδsmall : ∀ i, δ i ≤ 1 / 2 := by
    intro i
    apply (div_le_iff₀ (by positivity : 0 < 1 + |a i|)).2
    have h := hlate i
    change 2 * seedRate R ≤ a i at h
    nlinarith [le_abs_self (a i)]
  have ht := fun i => (hspec i).1
  have hprofileTests : ∀ i, ∃ O : OrdinaryTest 1 (0 : Space 1) R.jetOrder,
      O.value = expInterpolant (fun _ : Fin 1 => 0) (fun _ => 1) (δ i) (a i) ∧
      O.start = a i - c - 1 ∧ O.halfWidth = 1 ∧
      O.domain = {z | a i - c - 1 < z.re ∧ |z.im| < 1} ∧
      O.real_reference = fun u _ => Real.exp (-(δ i * (u - a i)) ^ 2) := by
    intro i
    obtain ⟨O, hv, hs, hw, hd, hr⟩ := exists_expInterpolant_test_at
      (fun _ : Fin 1 => 0) (fun _ => 1) (hδpos i) (a i) R.jetOrder (a i - c - 1)
    refine ⟨O, hv, hs, hw, hd, ?_⟩
    funext u j
    fin_cases j
    simpa using congrFun (congrFun hr u) (0 : Fin 1)
  choose scalar hscalarSpec using hprofileTests
  have hscalarValue : ∀ i z, (scalar i).value z 0 = gaussianProfile (δ i) (a i) z := by
    intro i z
    rw [(hscalarSpec i).1]
    simp [gaussianProfile, expInterpolant]
  have hscalarReal : ∀ i, (scalar i).real_reference =
      fun u _ => Real.exp (-(δ i * (u - a i)) ^ 2) := fun i => (hscalarSpec i).2.2.2.2
  have hscalarDomain : ∀ i, (scalar i).domain =
      {z | a i - c - 1 < z.re ∧ |z.im| < 1} := fun i => (hscalarSpec i).2.2.2.1
  have hwork : ∀ i, (Tf.test i).workingAnchor = a i := by
    intro i
    obtain ⟨-, -, hw, -⟩ := ht i
    rw [hw, W.same_anchor]
  have hregion : ∀ i sign j z, z ∈ ((Tf.test i).geometry.room sign j).domain →
      a i - c < z.re ∧ |z.im| < 1 := by
    intro i sign j z hz
    obtain ⟨-, ⟨-, -, hOd, -⟩, -, hg, -⟩ := ht i
    have hre := hz.1
    rw [(Tf.test i).geometry.common_start, hg.1, W.same_anchor] at hre
    have hord := ((Tf.test i).room_ordinary_range hz).1
    rw [hOd] at hord
    exact ⟨hre, hord.2⟩
  refine ⟨{
    scalar := scalar
    domain := ?_
    start := ?_
    anchor := ?_
    range := ?_
    values := ?_
    control := by
      change OrdinaryTaylorControlData scalar
        (fun i sign j => ((Tf.test i).geometry.room sign j).domain)
        (fun i => (Tf.test i).workingAnchor - R.backstep) (fun i => (Tf.test i).workingAnchor)
        (max R.jetOrder R.taylorOrder)
      simp only [hwork]
      exact gaussianProfileControl (seedRate R) c hρ hc (max R.jetOrder R.taylorOrder)
        δ a (fun i => a i - R.backstep) hδpos (fun _ => le_rfl)
        scalar hscalarValue hscalarReal hscalarDomain
        (fun _ => le_rfl) _ hregion
    scalar_taylor := by
      intro M
      refine Hilbert16.TerminalAtlas.InitialChartData.gaussianDerivativeTaylor scalar
        (fun i sign j => ((Tf.test i).geometry.room sign j).domain)
        (fun _ => 1) δ a (seedRate R) 1 (fun i => (hδpos i).le) hδrate
        (fun _ _ => by simp) (fun i sign j z hz => (hregion i sign j z hz).2) (fun i => (hscalarSpec i).1) (fun i => ?_) M
      simpa using hscalarReal i
    scalar_complex_jets := by
      refine ⟨((R.jetOrder + 1).factorial : ℝ) *
        Real.exp (4 * (seedRate R) ^ 2), by positivity, ?_⟩
      intro r hr i sign j z hz _
      have hvalue : (fun w => (scalar i).value w 0) =
          gaussianProfile (δ i) (a i) := by
        funext w
        exact hscalarValue i w
      rw [hvalue, complexPathJet, ← iteratedDeriv_eq_iterate]
      exact (gaussianProfile_iteratedDeriv_bound (a i) (hδpos i).le (hδrate i)
        r z (hregion i sign j z hz).2.le).trans
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.factorial_le hr))
          (Real.exp_pos _).le)
    scalar_deriv := ?_ }⟩
  · intro i sign j z hz
    rw [hscalarDomain i]
    have h := hregion i sign j z hz
    exact ⟨by linarith [h.1], h.2⟩
  · intro i
    change (scalar i).start ≤ (Tf.test i).workingAnchor - R.backstep
    rw [(hscalarSpec i).2.1, hwork i]
    exact sub_le_self _ zero_le_one
  · intro i
    change (scalar i).value ((Tf.test i).workingAnchor : ℂ) 0 = 1
    rw [hwork i, hscalarValue]
    simp [gaussianProfile]
  · intro i sign j z hz
    rw [hscalarValue]
    exact gaussianProfile_norm_le_two (a i) (hδpos i).le (hδsmall i) z
      (hregion i sign j z hz).2.le
  · intro i z j
    obtain ⟨-, ⟨hv, -⟩, -⟩ := ht i
    change (Tf.test i).ordinary.value z j = _
    rw [hv, hscalarValue]
    simp [seedIndependentTests, seedOrdinary, expInterpolant, gaussianProfile, a, δ]
    ring
  · refine ⟨1 * Real.exp (seedRate R ^ 2) * (seedRate R + 2 * seedRate R ^ 2), ?_⟩
    intro i sign j z hz _
    rw [(hscalarSpec i).1]
    exact expInterpolant_deriv_le _ _ (δ i) (a i) (seedRate R) 1 (hδpos i).le (hδrate i)
      zero_le_one (fun _ => by simp) z (hregion i sign j z hz).2

end Hilbert16.TerminalAtlas.InitialChartData
