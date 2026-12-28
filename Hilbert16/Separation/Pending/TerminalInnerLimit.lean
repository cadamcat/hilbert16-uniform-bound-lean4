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
# The limit through the whole inner wedge

Once the two lateral coefficients agree, both lateral bounds are small, the interpolation is
flat in the angle, and the window estimate controls the corrected value at every height on
the anchor's vertical, including targets approaching either side.
Source: 03-separation.tex:1198–1209,1410–1427.
-/

noncomputable section

namespace Hilbert16.Separation

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {V : PacketPathSupply C D}
  {p : Fin m} {ell : Space m} {a : ℝ} {last : p.val + 1 = m}

/-- With equal lateral coefficients, the glued value tends to their common value along every
choice of points of the domain on the anchor's vertical.
Source: 03-separation.tex:1198–1209,1410–1427. -/
theorem terminal_inner_limit (A : ControlledTerminalFamily V p ell a last)
    (B : TerminalCauchyWindows A) (t : Space n) (window : TerminalOrdinaryWindow A t)
    (hc : A.coefficient true t = A.coefficient false t) :
    ∀ z : ℕ → ℂ, (∀ q, z q ∈ A.domain q) → (∀ q, (z q).re = A.anchor q) →
      Tendsto (fun q => A.value q (z q)) atTop (𝓝 (A.coefficient true t)) := by
  let c := A.coefficient true t
  let δ : ℝ := Real.pi / 8
  let κ : ℝ := 1 / 2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδπ : δ < Real.pi / 4 := by
    dsimp [δ]
    nlinarith [Real.pi_pos]
  have hκ : 0 < κ := by dsimp [κ]; norm_num
  have hκδ : κ * (Real.pi / 2 + δ) < Real.pi / 2 := by
    dsimp [δ, κ]
    nlinarith [Real.pi_pos]
  have hleft : Tendsto A.left atTop atTop := by
    have hshift : Tendsto (fun q => A.anchor q - A.backstep) atTop atTop := by
      apply tendsto_atTop.2
      intro R
      filter_upwards [A.anchors_far.eventually (eventually_ge_atTop (R + A.backstep))]
        with q hq
      linarith
    apply tendsto_atTop_mono' atTop _ hshift
    filter_upwards [] with q
    exact A.left_backstep q
  have hdec : Tendsto (fun q => Real.exp (-κ * B.endDistance q)) atTop (𝓝 0) := by
    have hneg : Tendsto (fun q => (-κ) * B.endDistance q) atTop atBot :=
      B.ends_escape.const_mul_atTop_of_neg (neg_lt_zero.mpr hκ)
    exact Real.tendsto_exp_atBot.comp hneg
  have hM : 0 < B.correctedBound + ‖c‖ := by
    linarith [B.correctedBound_positive, norm_nonneg c]
  have hηfactor (η : ℝ) (hη : 0 < η) :
      ∀ᶠ q in atTop, Real.exp (2 * max 0
        ((Real.log (B.correctedBound + ‖c‖) - Real.log η) /
          Real.cos (κ * (Real.pi / 2 + δ))) *
          Real.exp (-κ * B.endDistance q)) < 2 := by
    let K := max 0 ((Real.log (B.correctedBound + ‖c‖) - Real.log η) /
      Real.cos (κ * (Real.pi / 2 + δ)))
    have hperturb : Tendsto (fun q => 2 * K * Real.exp (-κ * B.endDistance q))
        atTop (𝓝 0) := by
      simpa only [mul_zero] using hdec.const_mul (2 * K)
    have hfactor : Tendsto (fun q => Real.exp (2 * K * Real.exp (-κ * B.endDistance q)))
        atTop (𝓝 1) := by
      simpa only [Function.comp_def] using
        Real.tendsto_exp_nhds_zero_nhds_one.comp hperturb
    have hlt : (1 : ℝ) < 2 := by norm_num
    simpa only [K] using hfactor.eventually (eventually_lt_nhds hlt)
  have hcorrection : Tendsto
      (fun q => B.correctionConstant * Real.exp (-A.left q)) atTop (𝓝 0) := by
    have hexp : Tendsto (fun q => Real.exp (-A.left q)) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp hleft
    simpa only [mul_zero] using hexp.const_mul B.correctionConstant
  intro z hz hre
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply tendsto_order.2
  constructor
  · intro x hx
    filter_upwards [] with q
    exact lt_of_lt_of_le hx (norm_nonneg _)
  · intro ε hε
    let η := ε / 8
    have hη : 0 < η := by dsimp [η]; positivity
    have hup := terminal_lateral_limits A B t window true η hη
    have hdown₀ := terminal_lateral_limits A B t window false η hη
    have hdown : ∀ᶠ q in atTop, ∀ u, |u - A.anchor q| ≤ 1 →
        ‖A.corrected q
          (atHeight false u (((A.isolated q).narrowing.geometry.room false p).good u)) - c‖ ≤ η := by
      rw [← hc] at hdown₀
      simpa only [c] using hdown₀
    have hwindow := terminalFamily_window_bound A B c hδ hδπ hκ hκδ hη hη hup hdown
    have hsmallCorrection : ∀ᶠ q in atTop,
        B.correctionConstant * Real.exp (-A.left q) < ε / 2 :=
      hcorrection.eventually (eventually_lt_nhds (by linarith))
    have hsmallBarrier := hηfactor η hη
    filter_upwards [hup, hdown, hwindow, hsmallCorrection, hsmallBarrier]
      with q hupq hdownq hwindowq hcorrq hbarrierq
    have hzwindow : z q ∈ A.window q := by
      change z q ∈ A.domain q ∧ |(z q).re - A.anchor q| < 1
      refine ⟨hz q, ?_⟩
      rw [hre q]
      simp
    have hzclosure : z q ∈ closure (A.window q) := subset_closure hzwindow
    have hbound := hwindowq (z q) hzclosure (hre q)
    let K := max 0 ((Real.log (B.correctedBound + ‖c‖) - Real.log η) /
      Real.cos (κ * (Real.pi / 2 + δ)))
    have hmajorant : windowMajorant δ κ η η (B.correctedBound + ‖c‖)
        ((A.coordinate q (z q)).re - B.endDistance q)
        ((A.coordinate q (z q)).re + B.endDistance q)
        (A.coordinate q (z q)) = Real.log η +
          K * (Real.exp (-κ * B.endDistance q) + Real.exp (-κ * B.endDistance q)) := by
      dsimp [windowMajorant]
      have hβ : (Real.log η - Real.log η) / (Real.pi - 2 * δ) = 0 := by simp
      rw [hβ]
      have hγ : (Real.log η + Real.log η) / 2 + |(0 : ℝ)| * (2 * δ) = Real.log η := by ring
      rw [hγ]
      simp only [abs_zero, zero_mul, add_zero, sub_zero]
      have hK : max 0 ((Real.log (B.correctedBound + ‖c‖) - Real.log η) /
          Real.cos (κ * (Real.pi / 2 + δ))) = K := rfl
      rw [hK]
      simp [sub_sub_cancel, add_sub_cancel_left]
    rw [hmajorant] at hbound
    have hexp : Real.exp (Real.log η +
        K * (Real.exp (-κ * B.endDistance q) + Real.exp (-κ * B.endDistance q))) =
        η * Real.exp (2 * K * Real.exp (-κ * B.endDistance q)) := by
      rw [Real.exp_add, Real.exp_log hη]
      congr 1
      ring_nf
    rw [hexp] at hbound
    have hcorrected : ‖A.corrected q (z q) - c‖ ≤ 2 * η := by
      calc
        ‖A.corrected q (z q) - c‖ ≤
            η * Real.exp (2 * K * Real.exp (-κ * B.endDistance q)) := hbound
        _ ≤ η * 2 := mul_le_mul_of_nonneg_left (le_of_lt hbarrierq) hη.le
        _ = 2 * η := by ring
    have htotal : ‖A.value q (z q) - c‖ < ε := by
      calc
        ‖A.value q (z q) - c‖ ≤
            ‖A.value q (z q) - A.corrected q (z q)‖ +
              ‖A.corrected q (z q) - c‖ := by
                calc
                  _ = ‖(A.value q (z q) - A.corrected q (z q)) +
                        (A.corrected q (z q) - c)‖ := by congr 1 <;> ring
                  _ ≤ _ := norm_add_le _ _
        _ ≤ B.correctionConstant * Real.exp (-A.left q) + 2 * η :=
            add_le_add (by simpa only [norm_sub_rev] using B.correction_bound q (z q))
              hcorrected
        _ < ε := by dsimp [η]; nlinarith
    exact htotal

end Hilbert16.Separation
