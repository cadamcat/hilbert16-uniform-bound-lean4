import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.Terminal
import Hilbert16.Blueprint.FlagCalculus.TerminalComparison
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Separation.Pending.TerminalFamilyWindowBound
import Hilbert16.Separation.Pending.TerminalLateralLimits
import Hilbert16.Separation.Pending.WindowBarrierBound
/-!
# The real-ray limit from either lateral side

At the real anchor the last logarithm has angle zero, so the window estimate interpolates
a small lateral bound `η` on one side and the a priori bound `M` on the other into
`√(ηM)` up to vanishing angular slack and end barriers. Letting `η → 0` identifies the
real-ray limit with the coefficient of either side.
Source: 03-separation.tex:1171–1197,1410–1427.
-/

noncomputable section

namespace Hilbert16.Separation

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {V : PacketPathSupply C D}
  {p : Fin m} {ell : Space m} {a : ℝ} {last : p.val + 1 = m}

/-- The glued value at the real anchor tends to the coefficient of either side at the probed
ordinary point. Source: 03-separation.tex:1171–1197,1410–1427. -/
theorem terminal_real_limit (A : ControlledTerminalFamily V p ell a last)
    (B : TerminalCauchyWindows A) (t : Space n) (window : TerminalOrdinaryWindow A t)
    (sign : Bool) :
    Tendsto (fun q => A.value q (A.anchor q)) atTop (𝓝 (A.coefficient sign t)) := by
  apply Metric.tendsto_atTop.2
  intro ε hε
  let c := A.coefficient sign t
  let M := B.correctedBound + ‖c‖
  have hM : 0 < M := by
    exact lt_of_lt_of_le B.correctedBound_positive
      (le_add_of_nonneg_right (norm_nonneg c))
  let η := (ε / 16) ^ 2 / M
  have hη : 0 < η := by
    dsimp [η]
    positivity
  have hηM : η * M = (ε / 16) ^ 2 := by
    dsimp [η]
    field_simp [ne_of_gt hM]
  have hroot : Real.sqrt (η * M) = ε / 16 := by
    rw [hηM, Real.sqrt_sq (by positivity)]
  have hroot_error : 4 * Real.sqrt (η * M) = ε / 4 := by
    rw [hroot]
    ring

  have hleft : Tendsto A.left atTop atTop := by
    apply tendsto_atTop.2
    intro x
    filter_upwards [A.anchors_far.eventually_ge_atTop (x + A.backstep)] with q hq
    exact le_trans (by linarith) (A.left_backstep q)
  have hcorrection : Tendsto
      (fun q => B.correctionConstant * Real.exp (-A.left q)) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_apply] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp hleft).const_mul B.correctionConstant
  have hcorrection_small : ∀ᶠ q in atTop,
      B.correctionConstant * Real.exp (-A.left q) < ε / 4 :=
    hcorrection.eventually (eventually_lt_nhds (by positivity))

  let ηp := if sign then η else M
  let ηm := if sign then M else η
  have hηp : 0 < ηp := by
    cases sign <;> simp [ηp] <;> positivity
  have hηm : 0 < ηm := by
    cases sign <;> simp [ηm] <;> positivity
  have hηprod : ηp * ηm = η * M := by
    cases sign <;> simp [ηp, ηm] <;> ring
  let d := |Real.log η - Real.log M|
  have hlogdiff : |Real.log ηp - Real.log ηm| = d := by
    cases sign <;> simp [ηp, ηm, d, abs_sub_comm]
  have hlogs : Real.log ηp + Real.log ηm = Real.log η + Real.log M := by
    calc
      Real.log ηp + Real.log ηm = Real.log (ηp * ηm) := by
        rw [Real.log_mul (ne_of_gt hηp) (ne_of_gt hηm)]
      _ = Real.log (η * M) := congrArg Real.log hηprod
      _ = Real.log η + Real.log M :=
        Real.log_mul (ne_of_gt hη) (ne_of_gt hM)

  let L := Real.log 2
  have hL : 0 < L := Real.log_pos (by norm_num)
  let δ := min (Real.pi / 8) (Real.pi * L / (8 * (d + 1)))
  have hδ : 0 < δ := lt_min (by positivity)
    (div_pos (mul_pos Real.pi_pos hL) (by positivity))
  have hδπ : δ < Real.pi / 4 := by
    have hδupper := min_le_left (Real.pi / 8) (Real.pi * L / (8 * (d + 1)))
    nlinarith [Real.pi_pos]
  have hδupper : δ ≤ Real.pi * L / (8 * (d + 1)) :=
    min_le_right _ _
  let κ : ℝ := 1 / 2
  have hκ : 0 < κ := by norm_num [κ]
  have hκδ : κ * (Real.pi / 2 + δ) < Real.pi / 2 := by
    norm_num [κ]
    nlinarith [Real.pi_pos, hδπ]

  let β := (Real.log ηp - Real.log ηm) / (Real.pi - 2 * δ)
  let γ := (Real.log ηp + Real.log ηm) / 2 + |β| * (2 * δ)
  let K := max 0 ((Real.log M - (γ - |β| * (Real.pi / 2 + δ))) /
    Real.cos (κ * (Real.pi / 2 + δ)))
  have hden : 0 < Real.pi - 2 * δ := by
    nlinarith [Real.pi_pos, hδπ]
  have hβabs : |β| = d / (Real.pi - 2 * δ) := by
    dsimp [β]
    rw [abs_div, abs_of_pos hden, hlogdiff]

  have hratio : 2 * δ / (Real.pi - 2 * δ) ≤ 4 * δ / Real.pi := by
    apply (div_le_iff₀ hden).2
    have hprod : 0 ≤ (2 * δ) * (Real.pi - 4 * δ) :=
      mul_nonneg (by positivity) (by nlinarith [hδπ, Real.pi_pos])
    field_simp [ne_of_gt Real.pi_pos]
    nlinarith [hprod]
  have hδcross : 8 * δ * (d + 1) ≤ Real.pi * L := by
    have hden' : 0 < 8 * (d + 1) := by positivity
    have h := (le_div_iff₀ hden').mp hδupper
    nlinarith [h]
  have hratio_small : 4 * δ / Real.pi ≤ L / (2 * (d + 1)) := by
    apply (div_le_iff₀ Real.pi_pos).2
    calc
      4 * δ ≤ (Real.pi * L) / (2 * (d + 1)) := by
        apply (le_div_iff₀ (by positivity : 0 < 2 * (d + 1))).2
        nlinarith [hδcross]
      _ = (L / (2 * (d + 1))) * Real.pi := by ring
  have hratio_coeff : d / (2 * (d + 1)) ≤ 1 := by
    rw [div_le_iff₀ (by positivity : 0 < 2 * (d + 1))]
    nlinarith [abs_nonneg (Real.log η - Real.log M)]
  have hslack : |β| * (2 * δ) ≤ L := by
    rw [hβabs]
    calc
      d / (Real.pi - 2 * δ) * (2 * δ) = d * (2 * δ / (Real.pi - 2 * δ)) := by
        field_simp [ne_of_gt hden]
      _ ≤ d * (4 * δ / Real.pi) :=
        mul_le_mul_of_nonneg_left hratio (abs_nonneg _)
      _ ≤ d * (L / (2 * (d + 1))) :=
        mul_le_mul_of_nonneg_left hratio_small (abs_nonneg _)
      _ = L * (d / (2 * (d + 1))) := by ring
      _ ≤ L * 1 := mul_le_mul_of_nonneg_left hratio_coeff hL.le
      _ = L := by ring

  have hbase : Real.exp ((Real.log ηp + Real.log ηm) / 2) = Real.sqrt (η * M) := by
    have hbaseExp : (Real.log ηp + Real.log ηm) / 2 =
        Real.log (Real.sqrt (η * M)) := by
      calc
      (Real.log ηp + Real.log ηm) / 2 = (Real.log η + Real.log M) / 2 := by
        rw [hlogs]
      _ = Real.log (Real.sqrt (η * M)) := by
        rw [Real.log_sqrt (mul_nonneg hη.le hM.le),
          Real.log_mul (ne_of_gt hη) (ne_of_gt hM)]
    rw [hbaseExp, Real.exp_log (Real.sqrt_pos.mpr (mul_pos hη hM))]
  have hgamma : Real.exp γ ≤ 2 * Real.sqrt (η * M) := by
    dsimp [γ]
    rw [Real.exp_add, hbase]
    calc
      Real.sqrt (η * M) * Real.exp (|β| * (2 * δ)) ≤
          Real.sqrt (η * M) * Real.exp L :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hslack) (Real.sqrt_nonneg _)
      _ = Real.sqrt (η * M) * 2 := by
        dsimp [L]
        rw [Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      _ = 2 * Real.sqrt (η * M) := by ring

  have hbarrier : Tendsto
      (fun q => 2 * K * Real.exp (-(κ * B.endDistance q))) atTop (𝓝 0) := by
    have hscaled : Tendsto (fun q => κ * B.endDistance q) atTop atTop :=
      B.ends_escape.const_mul_atTop hκ
    have hexp : Tendsto (fun q => Real.exp (-(κ * B.endDistance q))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp hscaled
    simpa only [mul_zero] using hexp.const_mul (2 * K)
  have hbarrier_small : ∀ᶠ q in atTop,
      2 * K * Real.exp (-(κ * B.endDistance q)) < L :=
    hbarrier.eventually (eventually_lt_nhds hL)
  have hexp_barrier : ∀ᶠ q in atTop,
      Real.exp (2 * K * Real.exp (-(κ * B.endDistance q))) < 2 := by
    filter_upwards [hbarrier_small] with q hq
    calc
      Real.exp (2 * K * Real.exp (-(κ * B.endDistance q))) < Real.exp L :=
        Real.exp_lt_exp.mpr hq
      _ = 2 := by
        dsimp [L]
        rw [Real.exp_log (by norm_num : (0 : ℝ) < 2)]

  have hside := terminal_lateral_limits A B t window sign η hη
  have hother : ∀ᶠ q in atTop, ∀ u, |u - A.anchor q| ≤ 1 →
      ‖A.corrected q
        (atHeight (!sign) u (((A.isolated q).narrowing.geometry.room (!sign) p).good u)) - c‖ ≤ M := by
    filter_upwards [B.lateral_covered] with q hcovered
    intro u hu
    let z := atHeight (!sign) u (((A.isolated q).narrowing.geometry.room (!sign) p).good u)
    have hzWindow : z ∈ closure (A.window q) := by
      simpa [z] using hcovered (!sign) u hu
    have hsubset : A.window q ⊆ A.domain q := by
      intro z hz
      exact hz.1
    have hzDomain : z ∈ closure (A.domain q) := (closure_mono hsubset) hzWindow
    calc
      ‖A.corrected q z - c‖ ≤ ‖A.corrected q z‖ + ‖c‖ := norm_sub_le _ _
      _ ≤ M := by
        dsimp [M]
        exact add_le_add_left (B.corrected_bound q z hzDomain) ‖c‖

  have hup : ∀ᶠ q in atTop, ∀ u, |u - A.anchor q| ≤ 1 →
      ‖A.corrected q (atHeight true u (((A.isolated q).narrowing.geometry.room true p).good u)) - c‖ ≤ ηp := by
    cases sign with
    | false => simpa [ηp, Bool.not] using hother
    | true => simpa [ηp] using hside
  have hdown : ∀ᶠ q in atTop, ∀ u, |u - A.anchor q| ≤ 1 →
      ‖A.corrected q
        (atHeight false u (((A.isolated q).narrowing.geometry.room false p).good u)) - c‖ ≤ ηm := by
    cases sign with
    | false => simpa [ηm] using hside
    | true => simpa [ηm, Bool.not] using hother

  have hwindow := terminalFamily_window_bound A B c hδ hδπ hκ hκδ hηp hηm hup hdown
  have hfinal : ∀ᶠ q in atTop,
      dist (A.value q (A.anchor q)) (A.coefficient sign t) < ε := by
    filter_upwards [hwindow, hcorrection_small, hexp_barrier] with q hwindowq hcorrectionq hexpbarrierq
    have hanchor : A.left q < A.anchor q := by
      have := A.window_room q
      linarith
    let w : ℂ := (A.anchor q : ℂ)
    have hwDomain : w ∈ A.domain q := by
      simpa [w] using B.ray_covered q (A.anchor q) hanchor
    have hwWindow : w ∈ A.window q := by
      change w ∈ A.domain q ∧ |w.re - A.anchor q| < 1
      constructor
      · exact hwDomain
      · simp [w]
    have hwClosure : w ∈ closure (A.window q) := subset_closure hwWindow
    have hcoordim : (A.coordinate q w).im = 0 := by
      simpa [w] using B.coordinate_real q (A.anchor q) hanchor
    let ζ := A.coordinate q w
    let Xl := ζ.re - B.endDistance q
    let Xr := ζ.re + B.endDistance q
    have hleftdiff : ζ.re - Xl = B.endDistance q := by
      dsimp [Xl]
      ring
    have hrightdiff : Xr - ζ.re = B.endDistance q := by
      dsimp [Xr]
      ring
    have hmaj : windowMajorant δ κ ηp ηm M Xl Xr ζ =
        γ + 2 * K * Real.exp (-(κ * B.endDistance q)) := by
      simp only [windowMajorant]
      dsimp [β, γ, K]
      rw [hcoordim, hleftdiff, hrightdiff]
      rw [show -κ * B.endDistance q = -(κ * B.endDistance q) by ring]
      ring
    have hcorrected : ‖A.corrected q w - c‖ ≤ ε / 4 := by
      calc
        ‖A.corrected q w - c‖ ≤ Real.exp (windowMajorant δ κ ηp ηm M Xl Xr ζ) := by
          apply hwindowq w hwClosure
          simp [w]
        _ = Real.exp γ * Real.exp (2 * K * Real.exp (-(κ * B.endDistance q))) := by
          rw [hmaj, Real.exp_add]
        _ ≤ (2 * Real.sqrt (η * M)) * 2 := by
          calc
            Real.exp γ * Real.exp (2 * K * Real.exp (-(κ * B.endDistance q))) ≤
                (2 * Real.sqrt (η * M)) * Real.exp (2 * K * Real.exp (-(κ * B.endDistance q))) :=
              mul_le_mul_of_nonneg_right hgamma (Real.exp_nonneg _)
            _ ≤ (2 * Real.sqrt (η * M)) * 2 :=
              mul_le_mul_of_nonneg_left hexpbarrierq.le (by positivity)
        _ = ε / 4 := by
          calc
            (2 * Real.sqrt (η * M)) * 2 = 4 * Real.sqrt (η * M) := by ring
            _ = ε / 4 := hroot_error
    have hvalue_correction :
        dist (A.value q w) (A.corrected q w) < ε / 4 := by
      calc
        dist (A.value q w) (A.corrected q w) =
            dist (A.corrected q w) (A.value q w) := dist_comm _ _
        _ = ‖A.corrected q w - A.value q w‖ := dist_eq_norm _ _
        _ ≤ B.correctionConstant * Real.exp (-A.left q) := B.correction_bound q w
        _ < ε / 4 := hcorrectionq
    have htriangle := dist_triangle (A.value q w) (A.corrected q w) c
    calc
      dist (A.value q w) (A.coefficient sign t) ≤
          dist (A.value q w) (A.corrected q w) + dist (A.corrected q w) c := by
        simpa [c] using htriangle
      _ ≤ ε / 4 + ε / 4 := by
        exact add_le_add (le_of_lt hvalue_correction) (by
          rw [dist_eq_norm]
          exact hcorrected)
      _ < ε := by
        calc
          ε / 4 + ε / 4 = ε / 2 := by ring
          _ < ε := by linarith
  exact eventually_atTop.mp hfinal

end Hilbert16.Separation
