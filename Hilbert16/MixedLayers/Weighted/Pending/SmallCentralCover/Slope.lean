import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.FastCentralPassage.Expansion
import Hilbert16.MixedLayers.FastPreChartData
import Hilbert16.MixedLayers.SmallCentralDefs
import Hilbert16.MixedLayers.SmallCentralPassage.Defs
import Hilbert16.MixedLayers.SmallPreChartData
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.FastPresentationValues
import Hilbert16.MixedLayers.Weighted.FastSlotDefs
import Hilbert16.MixedLayers.Weighted.Pending.FastSlotExponent
import Hilbert16.MixedLayers.Weighted.PoleMarginDefs
import Hilbert16.OneRateLayers.ChartRestriction
import Hilbert16.OneRateLayers.ChartRoomGeometry
import Hilbert16.OneRateLayers.ChartRoomThresholds
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.Pending.FlagScalesInput
import Hilbert16.OneRateLayers.Pending.GapComparisons
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

private lemma exp_ge_mul_pow_eventually (q : ℕ) (B : ℝ) :
    ∃ x₀ : ℝ, 1 ≤ x₀ ∧ ∀ x ≥ x₀, B * x ^ q ≤ Real.exp x := by
  have hpow := Real.tendsto_exp_div_pow_atTop q
  obtain ⟨x₁, hx₁⟩ := Filter.eventually_atTop.1 (hpow.eventually_ge_atTop B)
  refine ⟨max x₁ 1, le_max_right _ _, fun x hx => ?_⟩
  have hx₁x : x₁ ≤ x := (le_max_left _ _).trans hx
  have hx1 : 1 ≤ x := (le_max_right _ _).trans hx
  have hxpow_pos : 0 < x ^ q := pow_pos (by linarith) q
  exact (le_div_iff₀ hxpow_pos).1 (hx₁ x hx₁x)

private lemma exists_exp_over_poly (p : ℕ) (Rmin : ℝ) :
    ∃ X : ℝ, 1 ≤ X ∧ ∀ x ≥ X, Rmin ≤ Real.exp x / (1 + x) ^ p := by
  obtain ⟨x₀, hx₀, hlarge⟩ :=
    exp_ge_mul_pow_eventually p ((max Rmin 0) * (2 : ℝ) ^ p)
  refine ⟨max x₀ 1, le_max_right _ _, ?_⟩
  intro x hx
  have hx₀x : x₀ ≤ x := (le_max_left _ _).trans hx
  have hx1 : 1 ≤ x := (le_max_right _ _).trans hx
  have hlarge' : max Rmin 0 * (2 : ℝ) ^ p * x ^ p ≤ Real.exp x := hlarge x hx₀x
  have hden : (1 + x) ^ p ≤ (2 * x) ^ p :=
    pow_le_pow_left₀ (by linarith : (0 : ℝ) ≤ 1 + x) (by linarith : 1 + x ≤ 2 * x) p
  have hx2 : 0 < 2 * x := by linarith
  have hpos_den : 0 < (2 * x) ^ p := pow_pos hx2 p
  have hlarge'' : max Rmin 0 * (2 * x) ^ p ≤ Real.exp x := by
    calc
      max Rmin 0 * (2 * x) ^ p = max Rmin 0 * ((2 : ℝ) ^ p * x ^ p) := by rw [mul_pow]
      _ = max Rmin 0 * (2 : ℝ) ^ p * x ^ p := by ring
      _ ≤ Real.exp x := hlarge'
  have hbase : max Rmin 0 ≤ Real.exp x / (2 * x) ^ p :=
    (le_div_iff₀ hpos_den).mpr hlarge''
  have hdiv : Real.exp x / (2 * x) ^ p ≤ Real.exp x / (1 + x) ^ p :=
    div_le_div_of_nonneg_left (Real.exp_pos _).le (pow_pos (by linarith : (0 : ℝ) < 1 + x) p) hden
  exact (le_max_left Rmin 0).trans (hbase.trans hdiv)

private lemma smallSlope_real_strict (A₀ σ R₀ Rz : ℝ) (hA₀ : 0 < A₀) (hσ : 0 < σ)
    (hRz : R₀ * (σ + 1) * 64 / (σ * A₀ * 31) + 1 ≤ Rz) :
    (A₀ * σ / 64) * Rz + R₀ < σ * ((A₀ / 2) * Rz - R₀) := by
  have hden : 0 < σ * A₀ * 31 := mul_pos (mul_pos hσ hA₀) (by norm_num)
  have hdiv : R₀ * (σ + 1) * 64 / (σ * A₀ * 31) ≤ Rz - 1 := by linarith
  have hmul : R₀ * (σ + 1) * 64 ≤ (Rz - 1) * (σ * A₀ * 31) := (div_le_iff₀ hden).mp hdiv
  have hclear : R₀ * (σ + 1) * 64 < Rz * (σ * A₀ * 31) := by nlinarith
  rw [← sub_pos]
  have h64 : (0 : ℝ) < 64 := by norm_num
  have hscaled : 0 < 64 * (σ * ((A₀ / 2) * Rz - R₀) - ((A₀ * σ / 64) * Rz + R₀)) := by
    have heq : 64 * (σ * ((A₀ / 2) * Rz - R₀) - ((A₀ * σ / 64) * Rz + R₀)) =
        31 * σ * A₀ * Rz - 64 * R₀ * (σ + 1) := by
      field_simp
      ring
    linarith [hclear, heq]
  exact (mul_pos_iff_of_pos_left h64).mp hscaled

private lemma smallSlope_norm_strict (A₀ σ R₀ C₁ α g₀ x : ℝ) (hα : 0 < α) (hC : 0 ≤ C₁)
    (hσ : 0 < σ) (hαdef : α = σ * (A₀ / 2) * Real.exp (-1))
    (hg : C₁ * Real.exp (-g₀) ≤ α / 2) (hx : 2 * R₀ * (σ + 1) / α + 1 ≤ Real.exp x) :
    C₁ * Real.exp (x - g₀) + R₀ < σ * ((A₀ / 2) * Real.exp (x - 1) - R₀) := by
  have hexp : (0 : ℝ) < Real.exp x := Real.exp_pos _
  have hEg : Real.exp (x - g₀) = Real.exp x * Real.exp (-g₀) := by
    rw [sub_eq_add_neg, Real.exp_add]
  have hE1 : Real.exp (x - 1) = Real.exp x * Real.exp (-1) := by
    rw [show x - 1 = x + (-1) by ring, Real.exp_add]
  rw [hEg, hE1]
  have hright : σ * ((A₀ / 2) * (Real.exp x * Real.exp (-1)) - R₀) =
      α * Real.exp x - σ * R₀ := by
    rw [hαdef]
    ring
  rw [hright]
  set e : ℝ := Real.exp x
  have hleft : C₁ * (e * Real.exp (-g₀)) ≤ (α / 2) * e := by
    calc
      C₁ * (e * Real.exp (-g₀)) = (C₁ * Real.exp (-g₀)) * e := by ring
      _ ≤ (α / 2) * e := mul_le_mul_of_nonneg_right hg hexp.le
  have hle : 2 * R₀ * (σ + 1) ≤ (e - 1) * α := by
    have hdiv : 2 * R₀ * (σ + 1) / α ≤ e - 1 := by
      have hx' : 2 * R₀ * (σ + 1) / α + 1 ≤ e := hx
      linarith
    exact (div_le_iff₀ hα).mp hdiv
  have hhalf : R₀ * (σ + 1) < (α / 2) * e := by
    have hα2 : 0 < α / 2 := by linarith
    nlinarith [hle, hα2]
  have hge : (α / 2) * e - R₀ * (σ + 1) ≤
      α * e - σ * R₀ - (C₁ * (e * Real.exp (-g₀)) + R₀) := by
    nlinarith [hleft]
  linarith [hhalf, hge]

private lemma smallSlope_gap_bounds (A₀ σ sum₁ tail : ℝ) (hA₀ : 0 < A₀) (hσ : 0 < σ)
    (hsum : 0 < sum₁) (htail : 0 ≤ tail) :
    ∃ g₀ : ℝ, 0 ≤ g₀ ∧ (sum₁ * Real.exp 1) * Real.exp (-g₀) ≤
        (σ * (A₀ / 2) * Real.exp (-1)) / 2 ∧
      tail * Real.exp 2 * Real.exp (-g₀) ≤ A₀ / 2 := by
  set C₁ : ℝ := sum₁ * Real.exp 1
  set α : ℝ := σ * (A₀ / 2) * Real.exp (-1)
  have hC₁ : 0 < C₁ := mul_pos hsum (Real.exp_pos _)
  have hα : 0 < α := mul_pos (mul_pos hσ (by linarith : 0 < A₀ / 2)) (Real.exp_pos _)
  set gNorm : ℝ := Real.log (2 * C₁ / α)
  set gTail : ℝ := Real.log (1 + 2 * tail * Real.exp 2 / A₀)
  set g₀ : ℝ := max 0 (max gNorm gTail)
  refine ⟨g₀, le_max_left _ _, ?_, ?_⟩
  · have harg : 0 < 2 * C₁ / α := by positivity
    have hexp : Real.exp (-gNorm) = α / (2 * C₁) := by
      rw [Real.exp_neg, Real.exp_log harg]
      field_simp
    have hg : gNorm ≤ g₀ := (le_max_left gNorm gTail).trans (le_max_right 0 _)
    have hexple : Real.exp (-g₀) ≤ Real.exp (-gNorm) := Real.exp_le_exp.mpr (by linarith)
    calc
      C₁ * Real.exp (-g₀) ≤ C₁ * Real.exp (-gNorm) :=
        mul_le_mul_of_nonneg_left hexple hC₁.le
      _ = C₁ * (α / (2 * C₁)) := by rw [hexp]
      _ = α / 2 := by field_simp
  · have harg : 0 < 1 + 2 * tail * Real.exp 2 / A₀ := by
      have hnn : 0 ≤ 2 * tail * Real.exp 2 / A₀ :=
        div_nonneg (mul_nonneg (by positivity) (Real.exp_pos _).le) hA₀.le
      linarith
    have hexp : Real.exp (-gTail) = A₀ / (A₀ + 2 * tail * Real.exp 2) := by
      rw [Real.exp_neg, Real.exp_log harg]
      field_simp
    have hg : gTail ≤ g₀ := (le_max_right gNorm gTail).trans (le_max_right 0 _)
    have hexple : Real.exp (-g₀) ≤ Real.exp (-gTail) := Real.exp_le_exp.mpr (by linarith)
    have hden : 0 < A₀ + 2 * tail * Real.exp 2 := by positivity
    have htail' : tail * Real.exp 2 * Real.exp (-gTail) ≤ A₀ / 2 := by
      rw [hexp]
      have hform : tail * Real.exp 2 * (A₀ / (A₀ + 2 * tail * Real.exp 2)) =
          (tail * Real.exp 2 * A₀) / (A₀ + 2 * tail * Real.exp 2) := by
        field_simp [hden.ne']
      rw [hform, div_le_div_iff₀ hden (by norm_num : (0 : ℝ) < 2)]
      nlinarith [sq_nonneg A₀]
    calc
      tail * Real.exp 2 * Real.exp (-g₀) ≤ tail * Real.exp 2 * Real.exp (-gTail) :=
        mul_le_mul_of_nonneg_left hexple (mul_nonneg htail (Real.exp_pos _).le)
      _ ≤ A₀ / 2 := htail'

private lemma exists_small_slope_box_bound {G : MixedTreeCoefficients S}
    {A : PrimitiveFlagMap (.mixed S C) D} {g : MixedUnbalancedGeometry A 0}
    (κ : MixedSmallConstants g G) :
    ∃ R₀ : ℝ, 1 ≤ R₀ ∧ ∀ w ∈ κ.box, ∀ c : Fin 2,
      ‖((fastChartData A).clock c).value w‖ ≤ R₀ := by
  let center : ComplexSpace n := fun j => (b j : ℂ)
  let Kset : Set (ComplexSpace n) := Metric.closedBall center κ.radius
  have hK_compact : IsCompact Kset := isCompact_closedBall center κ.radius
  have hK_ord : Kset ⊆ (fastChartData A).ordinaryDomain := by
    intro w hw
    apply κ.ball_inside
    exact Metric.mem_ball.mpr
      (lt_of_le_of_lt (Metric.mem_closedBall.mp hw) (by linarith [κ.radius_pos]))
  have hbound_c : ∀ c : Fin 2, ∃ Bc : ℝ, ∀ w ∈ Kset,
      ‖((fastChartData A).clock c).value w‖ ≤ Bc := by
    intro c
    have hK_dom : Kset ⊆ ((fastChartData A).clock c).domain := by
      intro w hw
      have hord := hK_ord hw
      fin_cases c
      · exact hord.1.1.2
      · exact hord.1.2
    have hcont : ContinuousOn (fun w => ‖((fastChartData A).clock c).value w‖) Kset :=
      (((fastChartData A).clock c).analytic.continuousOn.mono hK_dom).norm
    obtain ⟨w₀, _, hw₀⟩ :=
      hK_compact.exists_isMaxOn ⟨center, Metric.mem_closedBall_self (le_of_lt κ.radius_pos)⟩ hcont
    exact ⟨‖((fastChartData A).clock c).value w₀‖, fun w hw => hw₀ hw⟩
  obtain ⟨B₀, hB₀⟩ := hbound_c 0
  obtain ⟨B₁, hB₁⟩ := hbound_c 1
  refine ⟨max 1 (max B₀ B₁), le_max_left _ _, fun w hw c => ?_⟩
  have hwK : w ∈ Kset := Metric.ball_subset_closedBall (κ.box_sub hw).2
  fin_cases c
  · exact (hB₀ w hwK).trans ((le_max_left B₀ B₁).trans (le_max_right 1 _))
  · exact (hB₁ w hwK).trans ((le_max_right B₀ B₁).trans (le_max_right 1 _))

private lemma smallLaterNormBound {R : PacketRequest m n k b} (T : PacketTest F n b R)
    {sign : Bool} {j : Fin m} {z : ℂ} (i : Fin m) (c : Space m)
    (hlow : ∀ l, l < i → c l = 0) (hji : j ≤ i) (hz : z ∈ (T.geometry.room sign j).domain)
    (herr : T.geometry.error.value z.re ≤ 1)
    (hgap : ∀ l, i < l → T.path.referenceLog l z.re ≤ T.path.referenceLog i z.re) :
    ‖∑ l, (c l : ℂ) * (T.geometry.determination sign j).scale l z‖ ≤
      (∑ l, |c l|) * Real.exp 1 * T.path.scale i z.re := by
  let B := T.geometry.determination sign j
  let x := T.path.referenceLog i z.re
  have hterm : ∀ l : Fin m, ‖(c l : ℂ) * B.scale l z‖ ≤
      |c l| * (Real.exp 1 * T.path.scale i z.re) := by
    intro l
    by_cases hli : l < i
    · simp [hlow l hli]
    · have hil : i ≤ l := le_of_not_gt hli
      have hlog_le : T.path.referenceLog l z.re ≤ x := by
        by_cases hilt : i < l
        · exact hgap l hilt
        · have heq : l = i := Fin.le_antisymm (le_of_not_gt hilt) hil
          subst l
          rfl
      have hangle := T.geometry.angular_real sign j l z (hji.trans hil) hz
      have hre : (B.logarithm l z).re ≤ x + 1 := by
        have h := (abs_le.mp hangle).2
        linarith
      have hscale : ‖B.scale l z‖ ≤ Real.exp 1 * T.path.scale i z.re := by
        calc
          ‖B.scale l z‖ = Real.exp (B.logarithm l z).re := by
            simp [BandDetermination.scale, Complex.norm_exp]
          _ ≤ Real.exp (x + 1) := Real.exp_le_exp.mpr hre
          _ = Real.exp 1 * T.path.scale i z.re := by
            rw [Real.exp_add, FreePath.scale]
            ring
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left hscale (abs_nonneg _)
  calc
    ‖∑ l, (c l : ℂ) * B.scale l z‖ ≤ ∑ l, ‖(c l : ℂ) * B.scale l z‖ := norm_sum_le _ _
    _ ≤ ∑ l, |c l| * (Real.exp 1 * T.path.scale i z.re) :=
      Finset.sum_le_sum (fun l _ => hterm l)
    _ = (∑ l, |c l|) * (Real.exp 1 * T.path.scale i z.re) := by rw [Finset.sum_mul]
    _ = (∑ l, |c l|) * Real.exp 1 * T.path.scale i z.re := by ring

private lemma smallClockSideWeight {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) :
    4 * ∑ l : Fin m, |if l = g.leadingNode 0 then 0
      else g.clockRow 0 l / g.clockRow 0 (g.leadingNode 0)| ≤ fastExtraWeight g := by
  classical
  let s : FastSlotIndex g := ⟨.charge, trivial⟩
  have hweight : fastChargeWeight (1 : ℝ) = 1 := by simp [fastChargeWeight]
  have hexp : ∀ l : Fin m,
      fastSlotExponent g (fastOmega S : ℝ) 1 s.1 l = g.clockRow 0 l := by
    intro l
    simp [s, fastSlotExponent, hweight, Pi.smul_apply, smul_eq_mul, one_mul,
      MixedUnbalancedGeometry.clockRow]
  have hterm : ∀ l : Fin m,
      |if l = g.leadingNode 0 then 0 else g.clockRow 0 l / g.clockRow 0 (g.leadingNode 0)| ≤
        ∑ l' : Fin m,
          |fastSlotExponent g (fastOmega S : ℝ) 1 s.1 l| /
            |fastSlotExponent g (fastOmega S : ℝ) 1 s.1 l'| := by
    intro l
    have hle : |if l = g.leadingNode 0 then 0 else g.clockRow 0 l / g.clockRow 0 (g.leadingNode 0)| ≤
        |fastSlotExponent g (fastOmega S : ℝ) 1 s.1 l| /
          |fastSlotExponent g (fastOmega S : ℝ) 1 s.1 (g.leadingNode 0)| := by
      rw [hexp l, hexp (g.leadingNode 0)]
      split_ifs with hl
      · rw [abs_zero]
        positivity
      · simp [abs_div]
    exact hle.trans (Finset.single_le_sum
      (f := fun l' : Fin m =>
        |fastSlotExponent g (fastOmega S : ℝ) 1 s.1 l| /
          |fastSlotExponent g (fastOmega S : ℝ) 1 s.1 l'|)
      (fun l' _ => div_nonneg (abs_nonneg _) (abs_nonneg _))
      (Finset.mem_univ (g.leadingNode 0)))
  have hsum : (∑ l : Fin m, |if l = g.leadingNode 0 then 0
      else g.clockRow 0 l / g.clockRow 0 (g.leadingNode 0)|) ≤
        ∑ l : Fin m, ∑ l' : Fin m,
          |fastSlotExponent g (fastOmega S : ℝ) 1 s.1 l| /
            |fastSlotExponent g (fastOmega S : ℝ) 1 s.1 l'| :=
    Finset.sum_le_sum (fun l _ => hterm l)
  have hslots : (∑ l : Fin m, ∑ l' : Fin m,
      |fastSlotExponent g (fastOmega S : ℝ) 1 s.1 l| /
        |fastSlotExponent g (fastOmega S : ℝ) 1 s.1 l'|) ≤
        ∑ s' : FastSlotIndex g, ∑ l : Fin m, ∑ l' : Fin m,
          |fastSlotExponent g (fastOmega S : ℝ) 1 s'.1 l| /
            |fastSlotExponent g (fastOmega S : ℝ) 1 s'.1 l'| :=
    Finset.single_le_sum
      (f := fun s' : FastSlotIndex g => ∑ l : Fin m, ∑ l' : Fin m,
        |fastSlotExponent g (fastOmega S : ℝ) 1 s'.1 l| /
          |fastSlotExponent g (fastOmega S : ℝ) 1 s'.1 l'|)
      (fun s' _ => Finset.sum_nonneg fun l _ =>
        Finset.sum_nonneg fun l' _ => div_nonneg (abs_nonneg _) (abs_nonneg _))
      (Finset.mem_univ s)
  unfold fastExtraWeight
  exact mul_le_mul_of_nonneg_left (hsum.trans hslots) (by norm_num)

/- Proof sketch. Notation and set-up as in the proved `fastCentral_cover_clocks` (`FastCoverClocks.lean`, lines 366–560):
`L = S₀ + rem₀`, `W = S₁ + rem₁`, `S_c = ∑ l, c_c l · Z_l` with `c_c = g.clockRow c`, `Z_l = B.scale l z`,
`‖rem_c‖ ≤ R₀` on `κ.box`; `i₀ = g.leadingNode 0 < i₁ = g.leadingNode 1`, `A₀ = c₀ i₀ > 0`, `σ = mixedSmallSlope S > 0`,
`x_i = T.path.referenceLog i z.re`. Real part: `Re Z_l > 0` for `l ≥ j` (`G.retained_buffer`) and `c₁ l = 0` for
`l < i₁`, so `Re S₁ ≤ ∑_{l > i₀} |c₁ l| Re Z_l`; `chart_ratio_dominance i₀ (smallSlopeWeight g)` (side weight
`smallSlopeWeight g ≤ W.minimumSideWeight ≤ G.sideWeight`, `smallSlopeWeight_nonneg`, `fastExtraWeight_nonneg`,
`T.side_weight_guard`) gives `smallSlopeWeight g · Re Z_l ≤ Re Z_{i₀}`, hence `Re S₁ ≤ (A₀ σ / 64) Re Z_{i₀}`;
`chart_primary_dominance c₀ i₀` gives `(A₀ / 2) Re Z_{i₀} ≤ Re S₀`. So `Re W ≤ (A₀ σ / 64) Re Z_{i₀} + R₀ <
σ ((A₀ / 2) Re Z_{i₀} - R₀) ≤ σ Re L` once `Re Z_{i₀} ≥ e^{x_{i₀}} / (1 + x_{i₀})^p` (buffer) is large (a
`(.logarithm i₀, x)` threshold). Modulus: `‖S₁‖ ≤ (∑ |c₁|) e · e^{x_{i₁}}` (`fastPrimaryNormBound`); `‖S₀‖ ≥ A₀ ‖Z_{i₀}‖ -
∑_{l > i₀} |c₀ l| ‖Z_l‖` with `‖Z_l‖ = exp (Re log Z_l) ∈ [e^{x_l - 1}, e^{x_l + 1}]` (`G.angular_real`, error `≤ 1`);
gap comparisons `(gapExpression i₀ l, g₀)` for `l > i₀` with `g₀` large give `‖S₀‖ ≥ (A₀ / 2) e^{x_{i₀} - 1}` and
`e^{x_{i₁}} ≤ e^{-g₀} e^{x_{i₀}}`, so `‖W‖ < σ ‖L‖` beyond the thresholds. -/
/-- Up to the leading band of the dominant clock, far room points of chart-room tests whose side weight carries the slope
weight have a small slope `W / L`, in modulus and in real part. Source: `08-mixed.tex:120–206,282–290`. -/
theorem smallCentral_cover_slope {G : MixedTreeCoefficients S} {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) (κ : MixedSmallConstants g G) :
    ∀ (W : PacketRequest m n k b),
      2 + (fastExtraWeight g + smallSlopeWeight g) ≤ W.minimumSideWeight →
        ∀ (M : ℝ) (p : ℕ) (ε : VanishingModulus),
          ∃ (H : RateThreshold m),
            (∀ e ∈ H.comparisons, ChartComparison e) ∧
              ∀ (T : PacketTest F n b W),
                (∀ (sign : Bool) (j : Fin m), ∀ z ∈ (T.geometry.room sign j).domain, T.ordinary.value z ∈ κ.box) →
                  ChartTestRooms ((fastExtension D).restrict κ.radius κ.radius_pos) T →
                    T.geometry.constant ≤ M →
                      T.geometry.bufferPower ≤ p →
                        T.geometry.polylogPower ≤ p →
                          (∀ (u : ℝ), T.geometry.error.value u ≤ ε.value u) →
                            ∀ (sign : Bool) (j : Fin m) (z : ℂ),
                              j ≤ g.leadingNode 0 →
                                z ∈ (T.geometry.room sign j).domain → H.Ready T.path z.re →
                                  ‖((fastChartData A).point (T.input z)).1.2‖ <
                                      mixedSmallSlope S * ‖((fastChartData A).point (T.input z)).1.1‖ ∧
                                    ((fastChartData A).point (T.input z)).1.2.re <
                                      mixedSmallSlope S * ((fastChartData A).point (T.input z)).1.1.re := by
  let i₀ : Fin m := g.leadingNode 0
  let i₁ : Fin m := g.leadingNode 1
  let c₀ : Space m := g.clockRow 0
  let c₁ : Space m := g.clockRow 1
  let A₀ : ℝ := c₀ i₀
  let σ : ℝ := mixedSmallSlope S
  have hi₀₁ : i₀ < i₁ := by
    simpa [i₀, i₁, otherMixedClock] using g.dominant_earlier
  have hA₀ : 0 < A₀ := by
    simpa [A₀, c₀, i₀, MixedUnbalancedGeometry.clockRow, MixedUnbalancedGeometry.leadingCoeff] using
      g.leading_pos 0
  have hσ : 0 < σ := by
    unfold σ mixedSmallSlope
    positivity
  have hlow₀ : ∀ l, l < i₀ → c₀ l = 0 := by
    simpa [c₀, i₀, MixedUnbalancedGeometry.clockRow] using g.leading_before 0
  have hlow₁ : ∀ l, l < i₁ → c₁ l = 0 := by
    simpa [c₁, i₁, MixedUnbalancedGeometry.clockRow] using g.leading_before 1
  have hpos₁ : 0 < c₁ i₁ := by
    simpa [c₁, i₁, MixedUnbalancedGeometry.clockRow, MixedUnbalancedGeometry.leadingCoeff] using
      g.leading_pos 1
  have hm : 0 < m := Nat.zero_lt_of_lt i₀.isLt
  let last : Fin m := ⟨m - 1, by omega⟩
  let sum₁ : ℝ := ∑ l, |c₁ l|
  have hsumpos : 0 < sum₁ := by
    have hle : |c₁ i₁| ≤ sum₁ := by
      simpa [sum₁] using
        Finset.single_le_sum (f := fun l : Fin m => |c₁ l|) (fun _ _ => abs_nonneg _)
          (Finset.mem_univ i₁)
    rw [abs_of_pos hpos₁] at hle
    exact lt_of_lt_of_le hpos₁ hle
  let tail : ℝ := ∑ l ∈ Finset.univ.filter (fun l => i₀ < l), |c₀ l|
  have htail_nn : 0 ≤ tail := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  obtain ⟨R₀, _, hclock_bound⟩ := exists_small_slope_box_bound κ
  obtain ⟨g₀, hg₀nn, hgNorm, hgTail⟩ :=
    smallSlope_gap_bounds A₀ σ sum₁ tail hA₀ hσ hsumpos htail_nn
  let C₁ : ℝ := sum₁ * Real.exp 1
  let α : ℝ := σ * (A₀ / 2) * Real.exp (-1)
  have hα : 0 < α := by positivity
  have hC₁ : 0 ≤ C₁ := by positivity
  let Rmin : ℝ := R₀ * (σ + 1) * 64 / (σ * A₀ * 31) + 1
  let Emin : ℝ := 2 * R₀ * (σ + 1) / α + 1
  have hKdef : smallSlopeWeight g = 64 * (1 + sum₁) / (A₀ * σ) := by
    have hsum : sum₁ = ∑ l, |(A.primary (g.primaryIndex 1)).coefficient l| := by
      simp only [sum₁, c₁, MixedUnbalancedGeometry.clockRow]
    have hlead : A₀ = g.leadingCoeff 0 := by
      simp only [A₀, c₀, i₀, MixedUnbalancedGeometry.clockRow, MixedUnbalancedGeometry.leadingCoeff]
    have hpos_den : 0 < g.leadingCoeff 0 * mixedSmallSlope S :=
      mul_pos (by simpa [MixedUnbalancedGeometry.leadingCoeff] using g.leading_pos 0) hσ
    unfold smallSlopeWeight
    rw [abs_of_pos hpos_den, ← hsum, ← hlead, show mixedSmallSlope S = σ from rfl]
  have hKpos : 0 < smallSlopeWeight g := by
    rw [hKdef]
    positivity
  have hfactor : sum₁ / smallSlopeWeight g ≤ A₀ * σ / 64 := by
    rw [hKdef]
    have hrew : sum₁ / (64 * (1 + sum₁) / (A₀ * σ)) =
        sum₁ * (A₀ * σ) / (64 * (1 + sum₁)) := by
      have h1 : (64 * (1 + sum₁) : ℝ) ≠ 0 := ne_of_gt (by positivity)
      have h2 : A₀ * σ ≠ 0 := mul_ne_zero hA₀.ne' hσ.ne'
      field_simp [h1, h2]
    rw [hrew]
    refine (div_le_div_iff₀ (by positivity) (by norm_num)).mpr ?_
    have hbase : sum₁ ≤ 1 + sum₁ := by linarith
    have hmul :=
      mul_le_mul_of_nonneg_right hbase (by positivity : (0 : ℝ) ≤ A₀ * σ * 64)
    calc
      sum₁ * (A₀ * σ) * 64 = sum₁ * (A₀ * σ * 64) := by ring
      _ ≤ (1 + sum₁) * (A₀ * σ * 64) := hmul
      _ = (A₀ * σ) * (64 * (1 + sum₁)) := by ring
  intro W hW M p ε
  obtain ⟨Xpoly, _, hpoly⟩ := exists_exp_over_poly p Rmin
  obtain ⟨u₁, hu₁⟩ : ∃ u₁ : ℝ, ∀ u ≥ u₁, ε.value u ≤ 1 :=
    Filter.mem_atTop_sets.mp (ε.tends_zero (Iic_mem_nhds zero_lt_one))
  let X : ℝ := max Xpoly (max 1 (Real.log Emin))
  obtain ⟨Hratio, hHratio, hratioDom⟩ :=
    chart_ratio_dominance (C := D) i₀ (smallSlopeWeight g) (smallSlopeWeight_nonneg g) ε
  obtain ⟨Hprim, hHprim, hprimDom⟩ :=
    chart_primary_dominance (C := D) c₀ i₀ hA₀ hlow₀ M p ε
  let Hlogs : RateThreshold m :=
    ⟨[(.logarithm i₀, X), (.logarithm last, Real.exp u₁)]⟩
  let Hgap : RateThreshold m := ⟨allGapComparisons m g₀⟩
  let H : RateThreshold m :=
    thresholdJoin Hratio (thresholdJoin Hprim (thresholdJoin Hlogs Hgap))
  have hHlogs : ∀ e ∈ Hlogs.comparisons, ChartComparison e := by
    intro e he
    simp only [Hlogs, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · exact Or.inl ⟨i₀, rfl⟩
    · exact Or.inl ⟨last, rfl⟩
  have hHgap : ∀ e ∈ Hgap.comparisons, ChartComparison e := by
    intro e he
    obtain ⟨a, b, hab, rfl⟩ := mem_allGapComparisons.mp he
    exact Or.inr ⟨a, b, hab, rfl⟩
  have hHchart : ∀ e ∈ H.comparisons, ChartComparison e :=
    thresholdJoin_comparisons hHratio
      (thresholdJoin_comparisons hHprim (thresholdJoin_comparisons hHlogs hHgap))
  refine ⟨H, hHchart, ?_⟩
  intro T hbox hrooms hM hbuf hpolylog herr sign j z hji hz hr
  let G := T.geometry
  let B := G.determination sign j
  let u := z.re
  simp only [H, ready_thresholdJoin] at hr
  rcases hr with ⟨hrratio, hrprim, hrlogs, hrgap⟩
  have hroomstart : (G.room sign j).start < u := hz.1
  have hstart : T.path.start < u := by
    have hcommon : G.commonStart < u := by
      rw [← G.common_start sign j]
      exact hroomstart
    exact lt_of_le_of_lt G.path_start hcommon
  have hready_last : Real.exp u₁ ≤ T.path.referenceLog last u :=
    hrlogs (.logarithm last, Real.exp u₁) (by simp [Hlogs])
  have hlast : T.path.smallestNode = last := by
    apply Fin.ext
    have hs := T.path.smallest_last
    simp only [last]
    omega
  rw [← hlast, T.path.smallest_log u hstart, Real.exp_le_exp] at hready_last
  have hu₁_le : u₁ ≤ u := hready_last
  have herr_one : G.error.value u ≤ 1 := (herr u).trans (hu₁ u hu₁_le)
  have hgap_all : ∀ a b : Fin m, a < b →
      g₀ ≤ T.path.referenceLog a u - T.path.referenceLog b u := by
    intro a b hab
    have h := hrgap (gapExpression a b, g₀)
      (by simpa [Hgap] using (mem_allGapComparisons.mpr ⟨a, b, hab, rfl⟩))
    change g₀ ≤ T.path.referenceLog a u + -1 * T.path.referenceLog b u at h
    linarith
  have hKside : smallSlopeWeight g ≤ G.sideWeight := by
    have h1 : smallSlopeWeight g ≤ 2 + (fastExtraWeight g + smallSlopeWeight g) := by
      linarith [fastExtraWeight_nonneg g]
    exact h1.trans (hW.trans T.side_weight_guard)
  have hside : 2 + 4 * ∑ l : Fin m, |if l = i₀ then 0 else c₀ l / c₀ i₀| ≤ G.sideWeight := by
    have h4 : 4 * ∑ l : Fin m, |if l = i₀ then 0 else c₀ l / c₀ i₀| ≤ fastExtraWeight g := by
      simpa [i₀, c₀] using smallClockSideWeight g
    have h2 : 2 + 4 * ∑ l : Fin m, |if l = i₀ then 0 else c₀ l / c₀ i₀| ≤
        2 + (fastExtraWeight g + smallSlopeWeight g) := by
      linarith [h4, smallSlopeWeight_nonneg g]
    exact h2.trans (hW.trans T.side_weight_guard)
  let Erestrict := (fastExtension D).restrict κ.radius κ.radius_pos
  have hratio_raw := hratioDom Erestrict T hrooms hKside (fun u _ => herr u) sign j z hji hz hrratio
  have hdom₀' := hprimDom Erestrict T hrooms hside hM hbuf hpolylog herr sign j z hji hz hrprim
  have hbg : ∀ l, B.background z l = Erestrict.background (T.ordinary.value z) l :=
    hrooms.1 sign j z hz
  have hscales : ∀ l, flagScales Erestrict (T.input z) l = B.scale l z :=
    fun l => flagScales_input_eq_scale Erestrict T hz hbg l
  have hscalesFast : ∀ l, flagScales (fastExtension D) (T.input z) l = B.scale l z :=
    fun l => flagScales_input_eq_scale (fastExtension D) T hz
      (by simpa [Erestrict, FlagChartExtension.restrict] using hbg) l
  have hord_input : complexOrdinaryPart (T.input z) = T.ordinary.value z := by
    funext q
    dsimp [complexOrdinaryPart, PacketTest.input]
    exact Fin.append_left _ _ q
  let q₀ : ℂ := ((fastChartData A).point (T.input z)).1.1
  let q₁ : ℂ := ((fastChartData A).point (T.input z)).1.2
  let rem₀ : ℂ := ((fastChartData A).clock 0).value (T.ordinary.value z)
  let rem₁ : ℂ := ((fastChartData A).clock 1).value (T.ordinary.value z)
  let S₀ : ℂ := ∑ l : Fin m, (c₀ l : ℂ) * B.scale l z
  let S₁ : ℂ := ∑ l : Fin m, (c₁ l : ℂ) * B.scale l z
  have hq₀ : q₀ = S₀ + rem₀ := by
    dsimp [q₀, S₀, MixedChartData.point, flagComplexClock, rem₀]
    rw [hord_input]
    congr 1
    apply Finset.sum_congr rfl
    intro l _
    rw [g.primary_eq 0, hscalesFast l]
    rfl
  have hq₁ : q₁ = S₁ + rem₁ := by
    dsimp [q₁, S₁, MixedChartData.point, flagComplexClock, rem₁]
    rw [hord_input]
    congr 1
    apply Finset.sum_congr rfl
    intro l _
    rw [g.primary_eq 1, hscalesFast l]
    rfl
  have hwbox : T.ordinary.value z ∈ κ.box := hbox sign j z hz
  have hrem₀_norm : ‖rem₀‖ ≤ R₀ := hclock_bound _ hwbox 0
  have hrem₁_norm : ‖rem₁‖ ≤ R₀ := hclock_bound _ hwbox 1
  let x := T.path.referenceLog i₀ u
  let Rz := (B.scale i₀ z).re
  have hready_x : X ≤ x := hrlogs (.logarithm i₀, X) (by simp [Hlogs])
  have hx_poly : Xpoly ≤ x := (le_max_left _ _).trans hready_x
  have hx_gt : 1 < x := G.reference_positive sign j i₀ u hroomstart
  have hRz_pos : 0 < Rz := by
    refine lt_of_lt_of_le ?_ (G.retained_buffer sign j i₀ z hji hz)
    refine div_pos ?_ ?_
    · simp only [FreePath.scale]
      exact Real.exp_pos _
    · exact pow_pos (by linarith [hx_gt]) _
  have hpow : (1 + x) ^ G.bufferPower ≤ (1 + x) ^ p :=
    pow_le_pow_right₀ (by linarith [hx_gt]) hbuf
  have hden_le : Real.exp x / (1 + x) ^ p ≤ Real.exp x / (1 + x) ^ G.bufferPower :=
    div_le_div_of_nonneg_left (Real.exp_pos _).le (pow_pos (by linarith [hx_gt]) _) hpow
  have hret : Real.exp x / (1 + x) ^ G.bufferPower ≤ Rz := by
    simpa [FreePath.scale, x] using G.retained_buffer sign j i₀ z hji hz
  have hRz_ge : Rmin ≤ Rz := (hpoly x hx_poly).trans (hden_le.trans hret)
  have hratio_scale : ∀ l, i₀ < l → smallSlopeWeight g * (B.scale l z).re ≤ Rz := by
    intro l hl
    have h1 := hratio_raw l hl
    rw [hscales l, hscales i₀] at h1
    exact h1
  have hS₁_re : S₁.re ≤ (A₀ * σ / 64) * Rz := by
    have hterm : ∀ l : Fin m,
        ((c₁ l : ℂ) * B.scale l z).re ≤ |c₁ l| * (Rz / smallSlopeWeight g) := by
      intro l
      by_cases hl : l < i₁
      · have hc : c₁ l = 0 := hlow₁ l hl
        have hL : ((c₁ l : ℂ) * B.scale l z).re = 0 := by simp [hc]
        have hR : |c₁ l| * (Rz / smallSlopeWeight g) = 0 := by simp [hc]
        linarith
      · have hil₁ : i₁ ≤ l := le_of_not_gt hl
        have hi₀l : i₀ < l := lt_of_lt_of_le hi₀₁ hil₁
        have hjl : j ≤ l := hji.trans hi₀l.le
        have hK_re := hratio_scale l hi₀l
        have hre_nonneg : 0 ≤ (B.scale l z).re := by
          refine le_of_lt ?_
          refine lt_of_lt_of_le ?_ (G.retained_buffer sign j l z hjl hz)
          refine div_pos ?_ ?_
          · simp only [FreePath.scale]
            exact Real.exp_pos _
          · exact pow_pos (by linarith [G.reference_positive sign j l u hroomstart]) _
        have hmul : (B.scale l z).re * smallSlopeWeight g ≤ Rz := by
          rw [mul_comm]
          exact hK_re
        have hre_le : (B.scale l z).re ≤ Rz / smallSlopeWeight g :=
          (le_div_iff₀ hKpos).mpr hmul
        calc
          ((c₁ l : ℂ) * B.scale l z).re = c₁ l * (B.scale l z).re := Complex.re_ofReal_mul _ _
          _ ≤ |c₁ l| * (B.scale l z).re :=
            mul_le_mul_of_nonneg_right (le_abs_self _) hre_nonneg
          _ ≤ |c₁ l| * (Rz / smallSlopeWeight g) :=
            mul_le_mul_of_nonneg_left hre_le (abs_nonneg _)
    have hmul_div : sum₁ * (Rz / smallSlopeWeight g) = (sum₁ / smallSlopeWeight g) * Rz := by
      field_simp [hKpos.ne']
    calc
      S₁.re = (∑ l, (c₁ l : ℂ) * B.scale l z).re := rfl
      _ = ∑ l, ((c₁ l : ℂ) * B.scale l z).re := by rw [Complex.re_sum]
      _ ≤ ∑ l, |c₁ l| * (Rz / smallSlopeWeight g) :=
        Finset.sum_le_sum (fun l _ => hterm l)
      _ = (∑ l, |c₁ l|) * (Rz / smallSlopeWeight g) := by rw [Finset.sum_mul]
      _ = sum₁ * (Rz / smallSlopeWeight g) := rfl
      _ = (sum₁ / smallSlopeWeight g) * Rz := hmul_div
      _ ≤ (A₀ * σ / 64) * Rz := mul_le_mul_of_nonneg_right hfactor hRz_pos.le
  have hhalf : (A₀ / 2) * Rz ≤ S₀.re := by
    simpa [S₀, A₀, Rz] using hdom₀'
  have hrem₀_re : -R₀ ≤ rem₀.re :=
    (abs_le.mp ((Complex.abs_re_le_norm rem₀).trans hrem₀_norm)).1
  have hrem₁_re : rem₁.re ≤ R₀ :=
    (le_abs_self _).trans ((Complex.abs_re_le_norm rem₁).trans hrem₁_norm)
  have hq₀_re : (A₀ / 2) * Rz - R₀ ≤ q₀.re := by
    rw [hq₀, Complex.add_re]
    linarith [hhalf, hrem₀_re]
  have hq₁_re : q₁.re ≤ (A₀ * σ / 64) * Rz + R₀ := by
    rw [hq₁, Complex.add_re]
    linarith [hS₁_re, hrem₁_re]
  have hreal : q₁.re < σ * q₀.re := by
    calc
      q₁.re ≤ (A₀ * σ / 64) * Rz + R₀ := hq₁_re
      _ < σ * ((A₀ / 2) * Rz - R₀) := smallSlope_real_strict A₀ σ R₀ Rz hA₀ hσ hRz_ge
      _ ≤ σ * q₀.re := mul_le_mul_of_nonneg_left hq₀_re hσ.le
  have hS₁_le : ‖S₁‖ ≤ C₁ * Real.exp (x - g₀) := by
    have hji₁ : j ≤ i₁ := hji.trans hi₀₁.le
    have hgap₁ : ∀ l, i₁ < l → T.path.referenceLog l u ≤ T.path.referenceLog i₁ u := by
      intro l hl
      have hg := hgap_all i₁ l hl
      linarith [hg₀nn]
    have hbound := smallLaterNormBound T i₁ c₁ hlow₁ hji₁ hz herr_one hgap₁
    have hbound' : ‖S₁‖ ≤ C₁ * Real.exp (T.path.referenceLog i₁ u) := by
      simpa [S₁, C₁, FreePath.scale] using hbound
    have hx₁_le : T.path.referenceLog i₁ u ≤ x - g₀ := by
      have hg := hgap_all i₀ i₁ hi₀₁
      linarith
    exact hbound'.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hx₁_le) hC₁)
  have hWup : ‖q₁‖ ≤ C₁ * Real.exp (x - g₀) + R₀ := by
    rw [hq₁]
    calc
      ‖S₁ + rem₁‖ ≤ ‖S₁‖ + ‖rem₁‖ := norm_add_le _ _
      _ ≤ C₁ * Real.exp (x - g₀) + R₀ := add_le_add hS₁_le hrem₁_norm
  let lead : ℂ := (c₀ i₀ : ℂ) * B.scale i₀ z
  let tailSum : ℂ := ∑ l ∈ Finset.univ.erase i₀, (c₀ l : ℂ) * B.scale l z
  have hsplit : S₀ = lead + tailSum := by
    simpa [S₀, lead, tailSum] using
      (Finset.add_sum_erase Finset.univ (fun l : Fin m => (c₀ l : ℂ) * B.scale l z)
        (Finset.mem_univ i₀)).symm
  have hlead_ge : A₀ * Real.exp (x - 1) ≤ ‖lead‖ := by
    have hangle := G.angular_real sign j i₀ z hji hz
    have hre_low : x - 1 ≤ (B.logarithm i₀ z).re := by
      linarith [herr_one, (abs_le.mp hangle).1]
    have hZnorm : ‖B.scale i₀ z‖ = Real.exp (B.logarithm i₀ z).re := by
      simp [BandDetermination.scale, Complex.norm_exp]
    have hZ : Real.exp (x - 1) ≤ ‖B.scale i₀ z‖ := by
      rw [hZnorm]
      exact Real.exp_le_exp.mpr hre_low
    have hnorm_lead : ‖lead‖ = A₀ * ‖B.scale i₀ z‖ := by
      unfold lead
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hA₀]
    rw [hnorm_lead]
    exact mul_le_mul_of_nonneg_left hZ hA₀.le
  have htail_sum_eq : (∑ l ∈ Finset.univ.erase i₀, |c₀ l|) = tail := by
    symm
    refine Finset.sum_subset ?_ ?_
    · intro l hl
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
      exact Finset.mem_erase.mpr ⟨Ne.symm (ne_of_lt hl), Finset.mem_univ l⟩
    · intro l hl hnot
      have hne : l ≠ i₀ := (Finset.mem_erase.mp hl).1
      have hnotlt : ¬ i₀ < l := by
        intro hlt
        exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ l, hlt⟩)
      have hlt : l < i₀ := lt_of_le_of_ne (le_of_not_gt hnotlt) hne
      exact abs_eq_zero.mpr (hlow₀ l hlt)
  have htail_norm : ‖tailSum‖ ≤ tail * Real.exp (x - g₀ + 1) := by
    have hterm : ∀ l ∈ Finset.univ.erase i₀,
        ‖(c₀ l : ℂ) * B.scale l z‖ ≤ |c₀ l| * Real.exp (x - g₀ + 1) := by
      intro l hl
      have hne : l ≠ i₀ := (Finset.mem_erase.mp hl).1
      by_cases hlt : l < i₀
      · have hc : c₀ l = 0 := hlow₀ l hlt
        have hL : ‖(c₀ l : ℂ) * B.scale l z‖ = 0 := by simp [hc]
        have hR : |c₀ l| * Real.exp (x - g₀ + 1) = 0 := by simp [hc]
        linarith
      · have hgt : i₀ < l := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hne)
        have hjl : j ≤ l := hji.trans hgt.le
        have hangle := G.angular_real sign j l z hjl hz
        have hre_hi : (B.logarithm l z).re ≤ T.path.referenceLog l u + 1 := by
          linarith [herr_one, (abs_le.mp hangle).2]
        have hlog_le : T.path.referenceLog l u ≤ x - g₀ := by
          have hg := hgap_all i₀ l hgt
          linarith
        have hZ : ‖B.scale l z‖ ≤ Real.exp (x - g₀ + 1) := by
          calc
            ‖B.scale l z‖ = Real.exp (B.logarithm l z).re := by
              simp [BandDetermination.scale, Complex.norm_exp]
            _ ≤ Real.exp (T.path.referenceLog l u + 1) := Real.exp_le_exp.mpr hre_hi
            _ ≤ Real.exp (x - g₀ + 1) := Real.exp_le_exp.mpr (by linarith)
        calc
          ‖(c₀ l : ℂ) * B.scale l z‖ = |c₀ l| * ‖B.scale l z‖ := by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          _ ≤ |c₀ l| * Real.exp (x - g₀ + 1) :=
            mul_le_mul_of_nonneg_left hZ (abs_nonneg _)
    calc
      ‖tailSum‖ ≤ ∑ l ∈ Finset.univ.erase i₀, ‖(c₀ l : ℂ) * B.scale l z‖ := norm_sum_le _ _
      _ ≤ ∑ l ∈ Finset.univ.erase i₀, |c₀ l| * Real.exp (x - g₀ + 1) :=
        Finset.sum_le_sum hterm
      _ = (∑ l ∈ Finset.univ.erase i₀, |c₀ l|) * Real.exp (x - g₀ + 1) := by
        rw [Finset.sum_mul]
      _ = tail * Real.exp (x - g₀ + 1) := by rw [htail_sum_eq]
  have htail_small : tail * Real.exp (x - g₀ + 1) ≤ (A₀ / 2) * Real.exp (x - 1) := by
    have hexp : Real.exp (x - g₀ + 1) =
        Real.exp 2 * Real.exp (-g₀) * Real.exp (x - 1) := by
      have hsum : x - g₀ + 1 = 2 + -g₀ + (x - 1) := by ring
      rw [hsum, Real.exp_add, Real.exp_add]
    calc
      tail * Real.exp (x - g₀ + 1) =
          tail * (Real.exp 2 * Real.exp (-g₀) * Real.exp (x - 1)) := by rw [hexp]
      _ = (tail * Real.exp 2 * Real.exp (-g₀)) * Real.exp (x - 1) := by ring
      _ ≤ (A₀ / 2) * Real.exp (x - 1) :=
        mul_le_mul_of_nonneg_right hgTail (Real.exp_pos _).le
  have htail_le : ‖tailSum‖ ≤ (A₀ / 2) * Real.exp (x - 1) := htail_norm.trans htail_small
  have hS₀_ge : (A₀ / 2) * Real.exp (x - 1) ≤ ‖S₀‖ := by
    have hlead_sub : lead = S₀ - tailSum := by
      rw [hsplit]
      ring
    have hdiff : ‖lead‖ - ‖tailSum‖ ≤ ‖S₀‖ := by
      have h := norm_sub_le S₀ tailSum
      rw [← hlead_sub] at h
      linarith
    linarith [hlead_ge, htail_le, hdiff]
  have hLlow : (A₀ / 2) * Real.exp (x - 1) - R₀ ≤ ‖q₀‖ := by
    have hsub : ‖S₀‖ - ‖rem₀‖ ≤ ‖q₀‖ := by
      have hS : S₀ = q₀ - rem₀ := by
        rw [hq₀]
        ring
      have h := norm_sub_le q₀ rem₀
      rw [← hS] at h
      linarith
    linarith [hS₀_ge, hsub, hrem₀_norm]
  have hlog_le : Real.log Emin ≤ x :=
    (le_max_right 1 (Real.log Emin)).trans ((le_max_right Xpoly _).trans hready_x)
  have hEpos : 0 < Emin := by
    have hfrac : 0 < 2 * R₀ * (σ + 1) / α := by positivity
    linarith
  have hexp_x : Emin ≤ Real.exp x := by
    rw [← Real.exp_log hEpos]
    exact Real.exp_le_exp.mpr hlog_le
  have hmid := smallSlope_norm_strict A₀ σ R₀ C₁ α g₀ x hα hC₁ hσ rfl hgNorm hexp_x
  have hnorm : ‖q₁‖ < σ * ‖q₀‖ :=
    calc
      ‖q₁‖ ≤ C₁ * Real.exp (x - g₀) + R₀ := hWup
      _ < σ * ((A₀ / 2) * Real.exp (x - 1) - R₀) := hmid
      _ ≤ σ * ‖q₀‖ := mul_le_mul_of_nonneg_left hLlow hσ.le
  refine ⟨?_, ?_⟩
  · simpa [q₁, q₀, σ] using hnorm
  · simpa [q₁, q₀, σ] using hreal

end Hilbert16.MixedLayers
