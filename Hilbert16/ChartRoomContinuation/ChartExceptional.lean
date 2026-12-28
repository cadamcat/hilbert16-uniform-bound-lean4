import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.ChartRoomContinuation.Assembly
import Hilbert16.ChartRoomContinuation.ChartEnteringValue
import Hilbert16.FlagPaths.RealCalc
import Hilbert16.FlagPaths.TowerCompare
/-! # The exceptional logarithmic rate on a single selected path -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Filter Set Hilbert16.Blueprint Hilbert16.FlagPaths Hilbert16.OneRateLayers
open scoped Topology

/-- At every finite power, the entering logarithmic rate on a fixed path
is absorbed by a vanishing fraction of the real scale divided by the
prescribed polynomial. Source: `02-flags.tex:793–835`. -/
theorem interpolatedPath_exceptional_moduli
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : RealFlagCoordinates F n b} (E : FlagChartExtension C)
    {R : PacketRequest m n k b} {t : PacketTest F n b R} (I : InterpolatedMember E t)
    (rules : FollowsFreeRules t.path) :
    ∃ mods : ℕ → VanishingModulus, ∀ᶠ u in atTop,
      ∀ (j : Fin m) (hj : 0 < j.val) (p : ℕ),
        Real.log (2 + t.path.rate ⟨j.val - 1, by omega⟩ u) ≤
          (mods p).value u * t.path.scale j u / (1 + t.path.referenceLog j u) ^ p := by
  classical
  let P := t.path
  let G := t.geometry
  have coefficients (j : Fin m) : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ u in atTop,
      ∀ hj : 0 < j.val, Real.log (2 + P.rate ⟨j.val - 1, by omega⟩ u) ≤
        K * (1 + P.referenceLog j u) := by
    by_cases hj : 0 < j.val
    · let i : Fin m := ⟨j.val - 1, by omega⟩
      obtain ⟨B, B₁, values⟩ := interpolatedPath_entering_value E I rules (i := i) (j := j) (by
        dsimp [i]
        omega)
      have Bpos : 0 < B := zero_lt_one.trans_le B₁
      let K := Real.log (3 * B ^ 2) + 2
      have constant : 0 ≤ Real.log (3 * B ^ 2) := Real.log_nonneg (by nlinarith)
      refine ⟨K, by dsimp [K]; linarith, ?_⟩
      filter_upwards [values, eventually_gt_atTop G.commonStart,
        (G.reference_diverges i).eventually (eventually_mul_plog_le_sq G.constant G.polylogPower),
        (G.reference_diverges i).eventually_ge_atTop 1,
        (G.reference_diverges j).eventually_ge_atTop 0] with u hu past rateBound hi hj₀ _
      have start : (G.room true i).start < u := by rwa [G.common_start true i]
      have positive := G.rates_positive true i u start
      have rate := (G.real_rate_bounds true i i u start).2.trans rateBound
      have sqValue := pow_le_pow_left₀ (zero_le_one.trans hi) hu 2
      have expBound : 2 + P.rate i u ≤ 3 * B ^ 2 * Real.exp (2 * P.referenceLog j u) := by
        have sq : (B * P.scale j u) ^ 2 = B ^ 2 * Real.exp (2 * P.referenceLog j u) := by
          rw [mul_pow, FreePath.scale, ← Real.exp_nat_mul]
          norm_num
        calc
          _ ≤ 3 * P.referenceLog i u ^ 2 := by nlinarith
          _ ≤ 3 * (B * P.scale j u) ^ 2 := mul_le_mul_of_nonneg_left sqValue (by norm_num)
          _ = _ := by rw [sq]; ring
      have logBound : Real.log (2 + P.rate i u) ≤ K * (1 + P.referenceLog j u) := by
        calc
          _ ≤ Real.log (3 * B ^ 2 * Real.exp (2 * P.referenceLog j u)) :=
            Real.log_le_log (by linarith) expBound
          _ = Real.log (3 * B ^ 2) + 2 * P.referenceLog j u := by
            rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]
          _ ≤ _ := by dsimp [K]; nlinarith
      exact logBound
    · exact ⟨0, le_rfl, Eventually.of_forall fun _ h => (hj h).elim⟩
  choose K nonneg bounds using coefficients
  let W := (∑ j, K j)
  have Wnonneg : 0 ≤ W := Finset.sum_nonneg fun j _ => nonneg j
  let ε (p : ℕ) (j : Fin m) (u : ℝ) :=
    W * (1 + |P.referenceLog j u|) ^ (p + 1) * Real.exp (-(P.referenceLog j u))
  have small (p : ℕ) (j : Fin m) : Tendsto (ε p j) atTop (𝓝 0) := by
    have top := G.reference_diverges j
    have shift : Tendsto (fun u => 1 + P.referenceLog j u) atTop atTop :=
      tendsto_atTop_add_const_left _ 1 top
    have limit := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (p + 1)).comp shift).const_mul
      (W * Real.exp 1)
    rw [mul_zero] at limit
    refine limit.congr' ?_
    filter_upwards [top.eventually_ge_atTop 0] with u hu
    change (W * Real.exp 1) * ((1 + P.referenceLog j u) ^ (p + 1) *
      Real.exp (-(1 + P.referenceLog j u))) =
        W * (1 + |P.referenceLog j u|) ^ (p + 1) * Real.exp (-(P.referenceLog j u))
    rw [abs_of_nonneg hu, show -(1 + P.referenceLog j u) = -1 + -(P.referenceLog j u) by ring,
      Real.exp_add]
    have h : Real.exp 1 * Real.exp (-1) = 1 := by rw [← Real.exp_add]; norm_num
    calc
      _ = Real.exp 1 * Real.exp (-1) *
          (W * (1 + P.referenceLog j u) ^ (p + 1) * Real.exp (-(P.referenceLog j u))) := by ring
      _ = _ := by rw [h, one_mul]
  let mods (p : ℕ) : VanishingModulus := ⟨fun u => ∑ j, ε p j u,
    fun u => Finset.sum_nonneg fun j _ => by dsimp [ε]; positivity,
    by simpa only [Finset.sum_const_zero] using
         (tendsto_finsetSum Finset.univ (fun j (_ : j ∈ Finset.univ) => small p j))⟩
  refine ⟨mods, ?_⟩
  filter_upwards [eventually_all.mpr bounds,
    eventually_all.mpr fun j => (G.reference_diverges j).eventually_ge_atTop 0] with u hu hpos j hj p
  have hK : K j ≤ W := Finset.single_le_sum (fun j _ => nonneg j) (Finset.mem_univ _)
  have hsum : ε p j u ≤ (mods p).value u := by
    change ε p j u ≤ ∑ l, ε p l u
    exact Finset.single_le_sum (f := fun l => ε p l u)
      (fun l _ => by dsimp [ε]; positivity) (Finset.mem_univ j)
  have term : ε p j u * P.scale j u / (1 + P.referenceLog j u) ^ p =
      W * (1 + P.referenceLog j u) := by
    dsimp only [ε, FreePath.scale]
    rw [abs_of_nonneg (hpos j), mul_assoc (W * (1 + P.referenceLog j u) ^ (p + 1)),
      ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one, pow_succ]
    field_simp [show (1 + P.referenceLog j u) ≠ 0 by linarith [hpos j]]
  calc
    _ ≤ K j * (1 + P.referenceLog j u) := hu j hj
    _ ≤ W * (1 + P.referenceLog j u) := mul_le_mul_of_nonneg_right hK (by linarith [hpos j])
    _ = _ := term.symm
    _ ≤ _ := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hsum (Real.exp_pos _).le) (by positivity [hpos j])

#print axioms interpolatedPath_exceptional_moduli

end Hilbert16.FramePolynomial.ChartRoomAssembly
