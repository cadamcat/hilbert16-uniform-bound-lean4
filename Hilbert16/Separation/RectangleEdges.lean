import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.FreeRuleAvailability
import Hilbert16.Blueprint.FlagCalculus.Paths
import Hilbert16.Blueprint.FlagCalculus.SourceRatios.Part1
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagCalculus.ZeroUpgrade.Part1
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.BoundedSlopeSuppression.BoundedWeights
import Hilbert16.PackageProofs.BoundedSlopeSuppression.QuarterWeights
import Hilbert16.PackageProofs.CoupledGrowth.Top
import Hilbert16.PackageProofs.HolomorphicProxies.Top
import Hilbert16.PackageProofs.LargeSlopeCentral.ExponentialGap
import Hilbert16.PackageProofs.SourceEnvelope.Top
import Hilbert16.PackageProofs.SourceRatios.BoundedMechanisms
import Hilbert16.PackageProofs.SourceRatios.CutoffGtEscape
import Hilbert16.PackageProofs.SourceRatios.EscapeExponential
import Hilbert16.PackageProofs.SourceRatios.LargeMechanisms
import Hilbert16.PackageProofs.SourceRatios.TargetComparisons
import Hilbert16.PackageProofs.WeightedMaximum.FinalBounds
import Hilbert16.PackageProofs.WeightedMaximum.FixedCutMaximum
import Hilbert16.PackageProofs.WideRectangleUpgrade.TransitionParameters
import Hilbert16.Separation.CollarDefects
import Hilbert16.Separation.PaidFringeTransfer
import Hilbert16.Separation.Pending.AdmissibleTubeGeometry
import Hilbert16.Separation.PrecedingTubeAdmissible
import Hilbert16.Separation.StripWeight
/-!
Rectangle parameters with a positive target margin and a strict exponent
gap on the full right edge. Central suppression pays that edge uniformly
under contraction of the amplitude. The left and horizontal coordinate
edges have zero weight. Source: §3, lines 1009–1053.
-/

open Set Hilbert16.Blueprint
open scoped Topology

namespace Hilbert16.Separation

/-- A wide strip has a small positive frequency, a positive target
margin and a right edge where the central decay exponent dominates. -/
theorem exists_rectangle_weight_parameters {C ν : ℝ} (hC : 0 < C) (hν : 0 < ν) :
    ∃ W κ θ B₁ : ℝ, C + 1 < W ∧ 0 < κ ∧ κ ≤ 3 / 4 ∧ κ < ν ∧
      κ * W = Real.pi / 2 ∧ θ = κ * (C + 1 / 2) ∧ 0 ≤ θ ∧ θ < Real.pi / 2 ∧
      2 ≤ B₁ ∧ 1 + κ * (B₁ - 1) < ν * B₁ := by
  let κ := min ((1 : ℝ) / 2) (min (ν / 2) (Real.pi / (4 * (C + 1))))
  have hκ : 0 < κ := lt_min (by norm_num) (lt_min (half_pos hν)
    (div_pos Real.pi_pos (by linarith only [hC])))
  have hκhalf : κ ≤ 1 / 2 := min_le_left _ _
  have hκν : κ ≤ ν / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hκC : κ ≤ Real.pi / (4 * (C + 1)) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hκν' : κ < ν := by linarith only [hκν, hν]
  let W := Real.pi / (2 * κ)
  have hκW : κ * W = Real.pi / 2 := by dsimp only [W]; field_simp
  have hsmall : κ * (C + 1) ≤ Real.pi / 4 := by
    have h := (le_div_iff₀ (by linarith only [hC] : 0 < 4 * (C + 1))).mp hκC
    nlinarith only [h]
  have hW : C + 1 < W := by
    apply (mul_lt_mul_iff_right₀ hκ).mp
    linarith only [hsmall, hκW, Real.pi_pos]
  let θ := κ * (C + 1 / 2)
  have hθ : θ < Real.pi / 2 := by
    dsimp only [θ]
    nlinarith only [hsmall, hκ, Real.pi_pos]
  let B₁ := max 2 ((2 - κ) / (ν - κ))
  have hright : 1 + κ * (B₁ - 1) < ν * B₁ := by
    have h := (div_le_iff₀ (sub_pos.mpr hκν')).mp
      (le_max_right 2 ((2 - κ) / (ν - κ)))
    change 2 - κ ≤ B₁ * (ν - κ) at h
    nlinarith only [h]
  exact ⟨W, κ, θ, B₁, hW, hκ, by linarith only [hκhalf], hκν', hκW, rfl,
    mul_nonneg hκ.le (by linarith only [hC]), hθ, le_max_left _ _, hright⟩

/-- A strict right-edge exponent gap gives one numerical anchor floor
for every smaller nonnegative amplitude and every anchor rate at least one. -/
theorem exists_full_right_edge_weight_bound {κ ν a B₁ : ℝ}
    (hκ : 0 ≤ κ) (hν : 0 < ν) (ha : 0 ≤ a) (hB₁ : 1 ≤ B₁)
    (hgap : 1 + κ * (B₁ - 1) < ν * B₁) (ε : ℝ) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ (X₀ rate₀ F a' : ℝ) (z : ℂ), T ≤ X₀ → 1 ≤ rate₀ →
      0 ≤ a' → a' ≤ a → z.re = B₁ * X₀ → |z.re - F| ≤ ε →
      (stripWeight κ (X₀ - 1) (a' * Real.exp X₀ / rate₀) z).re ≤ Real.exp (ν * F) := by
  let D := ν * B₁ - (1 + κ * (B₁ - 1))
  have hD : 0 < D := sub_pos.mpr hgap
  let A := a / 2 + 1
  have hA : 0 < A := by dsimp only [A]; linarith only [ha]
  let T := max 1 ((Real.log A + κ + ν * ε) / D)
  refine ⟨T, le_max_left _ _, ?_⟩
  intro X₀ rate₀ F a' z hT hrate ha' ha'a hz herror
  have hX₀ : 1 ≤ X₀ := (le_max_left _ _).trans hT
  have hratepos : 0 < rate₀ := zero_lt_one.trans_le hrate
  have hx : X₀ - 1 ≤ z.re := by
    rw [hz]
    have h := mul_le_mul_of_nonneg_right hB₁ (zero_le_one.trans hX₀)
    linarith only [h]
  have hamplitude : 0 ≤ a' * Real.exp X₀ / rate₀ :=
    div_nonneg (mul_nonneg ha' (Real.exp_pos _).le) hratepos.le
  have hcoeff : a' * Real.exp X₀ / rate₀ / 2 ≤ a / 2 * Real.exp X₀ := by
    have hdiv := div_le_self (mul_nonneg ha' (Real.exp_pos X₀).le) hrate
    have hmul := mul_le_mul_of_nonneg_right ha'a (Real.exp_pos X₀).le
    linarith only [hdiv, hmul]
  have hbudget : Real.log A + κ + ν * ε ≤ X₀ * D :=
    (div_le_iff₀ hD).mp ((le_max_right _ _).trans hT)
  have hF : B₁ * X₀ - ε ≤ F := by
    have h := (abs_le.mp herror).2
    rw [hz] at h
    linarith only [h]
  have hFν := mul_le_mul_of_nonneg_left hF hν.le
  have hexponent : Real.log A + ((1 + κ * (B₁ - 1)) * X₀ + κ) ≤ ν * F := by
    dsimp only [D] at hbudget
    nlinarith only [hbudget, hFν]
  calc
    _ ≤ (a' * Real.exp X₀ / rate₀ / 2) * Real.exp (κ * (z.re - (X₀ - 1))) :=
      stripWeight_re_le_exp hκ hamplitude hx
    _ ≤ (a / 2 * Real.exp X₀) * Real.exp (κ * (z.re - (X₀ - 1))) :=
      mul_le_mul_of_nonneg_right hcoeff (Real.exp_pos _).le
    _ = a / 2 * Real.exp ((1 + κ * (B₁ - 1)) * X₀ + κ) := by
      rw [hz, mul_assoc, ← Real.exp_add]
      congr 2
      ring
    _ ≤ A * Real.exp ((1 + κ * (B₁ - 1)) * X₀ + κ) :=
      mul_le_mul_of_nonneg_right (by dsimp only [A]; linarith) (Real.exp_pos _).le
    _ = Real.exp (Real.log A + ((1 + κ * (B₁ - 1)) * X₀ + κ)) := by
      rw [Real.exp_add (Real.log A), Real.exp_log hA]
    _ ≤ _ := Real.exp_le_exp.mpr hexponent

/-- Exponential decay pays any smaller real weight with unit weighted bound. -/
theorem norm_mul_exp_le_one_of_weight_le {f : ℂ} {weight cost : ℝ}
    (hf : ‖f‖ ≤ Real.exp (-cost)) (hw : weight ≤ cost) :
    ‖f‖ * Real.exp weight ≤ 1 := by
  calc
    _ ≤ Real.exp (-cost) * Real.exp weight :=
      mul_le_mul_of_nonneg_right hf (Real.exp_pos _).le
    _ = Real.exp (-cost + weight) := (Real.exp_add _ _).symm
    _ ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hw])

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- The actual dependent tube geometry and central suppression pay every
coordinate edge with one threshold, slope cutoff and anchor floor.
Real end columns remain separate. -/
theorem exists_proxy_coordinate_edge_weighted_bound
    (Q : CoupledQuantitativeControl G) (B : CoupledProxyFamily G)
    (central : LargeSlopeCentralSuppression G B) (base : CoupledFarThreshold G)
    {W κ a B₁ : ℝ} (hW : (1 : ℝ) / 2 < W) (hκ : 0 ≤ κ) (ha : 0 ≤ a)
    (hB₁ : 1 ≤ B₁) (hκW : κ * W = Real.pi / 2)
    (hgap : 1 + κ * (B₁ - 1) < central.precision * B₁) :
    ∃ (far : CoupledFarThreshold G) (M T : ℝ), 0 < M ∧ 64 * W ≤ M ∧ 1 ≤ T ∧
      (∀ i u, far.threshold.Ready (A.test i).path u → base.threshold.Ready (A.test i).path u) ∧
      ∀ (i : ι) (hp : 0 < p.val) (z : ℂ) (X₀ rate₀ a' : ℝ),
        PrecedingTubeAdmissible A p i hp →
        (A.test i).workingAnchor ≤ z.re →
        (B.narrowing i).geometry.commonStart < z.re → far.threshold.Ready (A.test i).path z.re →
        (A.test i).geometry.commonStart + Real.exp (-z.re) / 32 < z.re →
        M ≤ precedingSlope (A.test i).path p hp z.re →
        |z.im| ≤ 2 * W / (A.test i).path.rate (previousLevel p hp) z.re →
        T ≤ X₀ → 1 ≤ rate₀ → 0 ≤ a' → a' ≤ a →
        ((B.logarithm i (previousLevel p hp) z).re = X₀ - 1 ∨
          (B.logarithm i (previousLevel p hp) z).re = B₁ * X₀ ∨
          |(B.logarithm i (previousLevel p hp) z).im| = W) →
        ‖B.value i z‖ * Real.exp (stripWeight κ (X₀ - 1)
          (a' * Real.exp X₀ / rate₀) (B.logarithm i (previousLevel p hp) z)).re ≤ 1 := by
  obtain ⟨T, hT, hright⟩ := exists_full_right_edge_weight_bound hκ central.precision_positive
    ha hB₁ hgap ((1 : ℝ) / 2)
  let combined := combineCoupledFarThreshold base central.far
  obtain ⟨far, Mg, hMg, hMg64, hcombined, hgeometry⟩ :=
    exists_preceding_tube_geometry_of_admissible B Q combined (by linarith only [hW])
      (by norm_num : (0 : ℝ) < 1 / 2) hW
  let M := max Mg central.slopeThreshold
  refine ⟨far, M, T, hMg.trans_le (le_max_left _ _), hMg64.trans (le_max_left _ _), hT,
    fun i u h => (combineCoupledFarThreshold_ready (hcombined i u h)).1, ?_⟩
  intro i hp z X₀ rate₀ a' hdep hanchor hstart hready hmargin hslope hheight
    hX₀ hrate₀ ha' ha'a hedge
  have hcoordinates := hgeometry i hp z hdep hstart hready hmargin
    ((le_max_left _ _).trans hslope) hheight
  have hcentralReady := (combineCoupledFarThreshold_ready (hcombined i z.re hready)).2
  have hbound := central.bound i hp z hcoordinates.2.2.2.1 hanchor hcentralReady
    ((le_max_right _ _).trans hslope)
  apply norm_mul_exp_le_one_of_weight_le hbound
  rcases hedge with hleft | hfull | hhorizontal
  · rw [stripWeight_re_left κ (X₀ - 1) (a' * Real.exp X₀ / rate₀) hleft]
    exact (Real.exp_pos _).le
  · exact hright X₀ rate₀ _ a' _ hX₀ hrate₀ ha' ha'a hfull hcoordinates.2.1
  · have hphase : |κ * (B.logarithm i (previousLevel p hp) z).im| = Real.pi / 2 := by
      rw [abs_mul, abs_of_nonneg hκ, hhorizontal, hκW]
    rw [stripWeight_re_horizontal (X₀ - 1) (a' * Real.exp X₀ / rate₀) hphase]
    exact (Real.exp_pos _).le

end Hilbert16.Separation

#print axioms Hilbert16.Separation.exists_rectangle_weight_parameters
#print axioms Hilbert16.Separation.exists_full_right_edge_weight_bound
#print axioms Hilbert16.Separation.norm_mul_exp_le_one_of_weight_le
#print axioms Hilbert16.Separation.exists_proxy_coordinate_edge_weighted_bound
