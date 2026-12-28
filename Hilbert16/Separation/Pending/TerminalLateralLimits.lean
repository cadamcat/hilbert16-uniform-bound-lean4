import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.Terminal
import Hilbert16.Blueprint.FlagCalculus.TerminalComparison
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Retest.FormalArray
import Hilbert16.Separation.GoodPhase
import Hilbert16.Separation.Pending.TerminalValueLocal
/-!
# Lateral boundary values of the corrected terminal values

On either last good contour near a far anchor, the corrected glued value is close to that
side's ordinary coefficient at the probed ordinary point: the terminal collar error is
exponentially small in the last join cost, the ordinary test varies slowly on the window,
the coefficient is continuous there, and the Cauchy correction is small after the receding
left column.
Source: 03-separation.tex:1136–1147,1148–1171,1410–1427.
-/

noncomputable section

namespace Hilbert16.Separation

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {V : PacketPathSupply C D}
  {p : Fin m} {ell : Space m} {a : ℝ} {last : p.val + 1 = m}

private lemma exp_exp_div_exp_ge (u : ℝ) : u / 4 ≤ Real.exp (Real.exp u) / Real.exp u := by
  let x := Real.exp u
  have hx : 0 < x := Real.exp_pos u
  have h1 : x / 2 ≤ Real.exp (x / 2) := by
    have := Real.add_one_le_exp (x / 2)
    linarith
  have h2 : (x / 2) * (x / 2) ≤ Real.exp (x / 2) * Real.exp (x / 2) :=
    mul_le_mul h1 h1 (by positivity) (by positivity)
  have h3 : Real.exp (x / 2) * Real.exp (x / 2) = Real.exp x := by
    rw [← Real.exp_add]
    congr 1
    ring
  have h4 : x ^ 2 / 4 ≤ Real.exp x := by
    calc x ^ 2 / 4 = (x / 2) * (x / 2) := by ring
    _ ≤ Real.exp (x / 2) * Real.exp (x / 2) := h2
    _ = Real.exp x := h3
  have h5 : x / 4 ≤ Real.exp x / x := by
    have hx_ne : x ≠ 0 := hx.ne'
    have hdiv : (x ^ 2 / 4) / x = x / 4 := by
      field_simp [hx_ne]
    rw [← hdiv]
    exact div_le_div_of_nonneg_right h4 hx.le
  have hu_le : u ≤ x := by
    have := Real.add_one_le_exp u
    linarith
  have h6 : u / 4 ≤ x / 4 := by linarith
  exact h6.trans h5

private theorem terminalIsolation_commonStart_le_left
    {G : SelectedCoupledPrefix V p ell} {earlier : EarlierTerminalZero G a}
    (I : TerminalIsolation G a last earlier) :
    I.narrowing.geometry.commonStart ≤ I.left := by
  by_contra! h
  set u := (I.left + I.narrowing.geometry.commonStart) / 2 with hu_def
  have hu1 : I.left < u := by linarith [hu_def, h]
  have hu2 : u < I.narrowing.geometry.commonStart := by linarith [hu_def, h]
  have hcov := I.ray_covered true u hu1
  obtain ⟨j, _, hjdom, _⟩ := hcov.1
  have hstart : (I.narrowing.geometry.room true j).start = I.narrowing.geometry.commonStart :=
    I.narrowing.geometry.common_start true j
  have hjre : (I.narrowing.geometry.room true j).start < (u : ℂ).re := hjdom.1
  rw [Complex.ofReal_re, hstart] at hjre
  linarith

private theorem good_mem_terminalCoupledDomain
    {P : FreePath F} (G : AngularGeometry P) (sign : Bool) (u : ℝ)
    (hu : (G.room sign p).start < u) :
    atHeight sign u ((G.room sign p).good u) ∈ terminalCoupledDomain G sign p := by
  let w := atHeight sign u ((G.room sign p).good u)
  have hw_dom : w ∈ (G.room sign p).domain := good_height_mem_band (G.room sign p) hu
  have hsh : signedHeight sign w = (G.room sign p).good u := signedHeight_atHeight sign u _
  have hw_re : w.re = u := atHeight_re sign u _
  have hord := (G.room sign p).ordered u hu
  have hpos_w := (G.room sign p).side_positive u hu
  have hpos_c := (G.room sign p).collar_positive u hu
  have hside : (G.room sign p).good u < (G.room sign p).side u := by linarith
  have hcoupled : w ∈ coupledDomain G sign p := by
    refine ⟨p, le_rfl, hw_dom, ?_⟩
    split_ifs with hlt
    · exfalso; exact lt_irrefl p hlt
    · rw [hsh, hw_re]; exact hside
  refine ⟨hcoupled, ?_⟩
  change signedHeight sign w < (G.room sign p).good w.re + (G.room sign p).collarWidth w.re
  rw [hsh, hw_re]
  linarith

private theorem terminalFamily_value_eq_isolated_value
    (A : ControlledTerminalFamily V p ell a last) (q : ℕ) (sign : Bool) (z : ℂ)
    (hz : z ∈ terminalCoupledDomain (A.isolated q).narrowing.geometry sign p) :
    A.value q z = (A.isolated q).value sign z := by
  dsimp only [ControlledTerminalFamily.value]
  cases sign
  · by_cases hpos : z ∈ terminalCoupledDomain (A.isolated q).narrowing.geometry true p
    · simp only [hpos, ↓reduceIte]
      have hmem : z ∈ terminalCoupledDomain (A.isolated q).narrowing.geometry true p ∩
            terminalCoupledDomain (A.isolated q).narrowing.geometry false p := ⟨hpos, hz⟩
      exact (A.isolated q).overlap hmem
    · simp only [hpos, ↓reduceIte]
  · simp only [hz, ↓reduceIte]

private theorem terminalFamily_joinCost_eq (A : ControlledTerminalFamily V p ell a last)
    (q : ℕ) (u : ℝ) (hu : (A.isolated q).next.test.path.start < u) :
    (A.isolated q).next.test.path.joinCost p u = Real.exp (Real.exp u) / Real.exp u := by
  let P := (A.isolated q).next.test.path
  have hs : P.smallestNode = p := by
    have h1 := P.smallest_last
    have h2 : p.val + 1 = m := last
    ext
    omega
  have heq : P.referenceLog p =ᶠ[𝓝 u] Real.exp :=
    Filter.mem_of_superset (isOpen_Ioi.mem_nhds hu) (fun v hv => by
      change P.referenceLog p v = Real.exp v
      rw [← hs]
      exact P.smallest_log v hv)
  have hrate : P.rate p u = Real.exp u := by
    simpa only [FreePath.rate, Real.deriv_exp] using heq.deriv_eq
  have hscale : P.scale p u = Real.exp (Real.exp u) := by
    dsimp [FreePath.scale]
    rw [← hs, P.smallest_log u hu]
  dsimp [FreePath.joinCost]
  rw [hscale, hrate]

/-- Eventually the corrected glued value is within any `η` of the side's coefficient at the
probed ordinary point along that side's last good contour near the anchor.
Source: 03-separation.tex:1136–1171,1410–1427. -/
theorem terminal_lateral_limits (A : ControlledTerminalFamily V p ell a last)
    (B : TerminalCauchyWindows A) (t : Space n) (window : TerminalOrdinaryWindow A t)
    (sign : Bool) :
    ∀ η : ℝ, 0 < η → ∀ᶠ q in atTop, ∀ u, |u - A.anchor q| ≤ 1 →
      ‖A.corrected q
          (atHeight sign u (((A.isolated q).narrowing.geometry.room sign p).good u)) -
        A.coefficient sign t‖ ≤ η := by
  intro η hη
  have hη3 : 0 < η / 3 := by linarith
  let c := C.coefficient sign (Function.update ell p a)
  let t' : ComplexSpace n := fun j => (t j : ℂ)
  have ht'_mem : t' ∈ c.domain := A.coefficient_room sign window.target_room
  have hc_at : AnalyticAt ℂ c.value t' := c.analytic t' ht'_mem
  have hc_cont : ContinuousAt c.value t' := hc_at.continuousAt
  obtain ⟨ρ, hρ_pos, hρ⟩ := Metric.continuousAt_iff.mp hc_cont (η / 3) hη3

  have hslow := window.slow_window 1 ρ zero_lt_one hρ_pos
  have hlat := B.lateral_covered

  let C1 := B.correctionConstant * Real.exp A.backstep
  have hC1_pos : 0 < C1 := mul_pos B.correctionConstant_positive (Real.exp_pos _)
  have hdiv1_pos : 0 < (η / 3) / C1 := div_pos hη3 hC1_pos
  let M1 := -Real.log ((η / 3) / C1)
  have htend1 : ∀ᶠ q in atTop, M1 ≤ A.anchor q :=
    tendsto_atTop.mp A.anchors_far M1

  have hbound_pos : 0 < A.bound := A.bound_positive
  have hprec_pos : 0 < A.precision := A.precision_positive
  have hdiv2_pos : 0 < (η / 3) / A.bound := div_pos hη3 hbound_pos
  let M2 := 1 + 4 * (-Real.log ((η / 3) / A.bound) / A.precision)
  have htend2 : ∀ᶠ q in atTop, M2 ≤ A.anchor q :=
    tendsto_atTop.mp A.anchors_far M2

  filter_upwards [hslow, hlat, htend1, htend2] with q hslow_q hlat_q hM1 hM2 u hu
  have hu_abs := abs_le.mp hu
  have hu_ge : A.anchor q - 1 ≤ u := by linarith [hu_abs.1]
  have hu_le : u ≤ A.anchor q + 1 := by linarith [hu_abs.2]

  let I := A.isolated q
  let G := I.narrowing.geometry
  let P := I.next.test.path
  let w := atHeight sign u ((G.room sign p).good u)

  have hu_left : A.left q < u := by
    have := A.window_room q
    linarith
  have hu_Ileft : I.left < u := by
    have := A.left_after q
    linarith
  have hstart_le : G.commonStart ≤ I.left := terminalIsolation_commonStart_le_left I
  have hu_start : (G.room sign p).start < u := by
    rw [G.common_start sign p]
    linarith
  have hu_Pstart : P.start < u := by
    have := G.path_start
    linarith

  have hw_mem : w ∈ terminalCoupledDomain G sign p :=
    good_mem_terminalCoupledDomain G sign u hu_start
  have hval_eq : A.value q w = I.value sign w :=
    terminalFamily_value_eq_isolated_value A q sign w hw_mem

  -- Term 1: Cauchy correction bound
  have hT1 : ‖A.corrected q w - A.value q w‖ ≤ η / 3 := by
    have hcorr := B.correction_bound q w
    have hleft : A.anchor q - A.backstep ≤ A.left q := A.left_backstep q
    have hexp_le : Real.exp (-A.left q) ≤ Real.exp (A.backstep - A.anchor q) := by
      apply Real.exp_le_exp.mpr
      linarith
    rw [Real.exp_sub] at hexp_le
    have hC1 : B.correctionConstant * Real.exp (-A.left q) ≤ C1 * Real.exp (-A.anchor q) := by
      dsimp [C1]
      calc B.correctionConstant * Real.exp (-A.left q)
        _ ≤ B.correctionConstant * (Real.exp A.backstep / Real.exp (A.anchor q)) :=
          mul_le_mul_of_nonneg_left hexp_le B.correctionConstant_positive.le
        _ = (B.correctionConstant * Real.exp A.backstep) * Real.exp (-A.anchor q) := by
          rw [Real.exp_neg, div_eq_mul_inv]
          ring
    have hM1_exp : Real.exp (-A.anchor q) ≤ (η / 3) / C1 := by
      have hneg : -A.anchor q ≤ Real.log ((η / 3) / C1) := by linarith [hM1]
      have h := Real.exp_le_exp.mpr hneg
      rw [Real.exp_log hdiv1_pos] at h
      exact h
    have hterm1 : C1 * Real.exp (-A.anchor q) ≤ η / 3 := by
      calc C1 * Real.exp (-A.anchor q)
        _ ≤ C1 * ((η / 3) / C1) := mul_le_mul_of_nonneg_left hM1_exp hC1_pos.le
        _ = η / 3 := mul_div_cancel₀ (η / 3) hC1_pos.ne'
    exact hcorr.trans (hC1.trans hterm1)

  -- Term 2: Lateral boundary error bound
  let ord := I.next.test.ordinary.value
  have hT2 : ‖A.value q w - c.value (ord w)‖ ≤ η / 3 := by
    rw [hval_eq]
    have hI_bound := I.boundary_error sign u hu_Ileft
    have hjoin_eq : P.joinCost p u = Real.exp (Real.exp u) / Real.exp u :=
      terminalFamily_joinCost_eq A q u hu_Pstart
    have hcost_ge : (A.anchor q - 1) / 4 ≤ P.joinCost p u := by
      rw [hjoin_eq]
      exact (div_le_div_of_nonneg_right hu_ge (by positivity)).trans (exp_exp_div_exp_ge u)
    have hprec_le : A.precision ≤ I.precision := A.precision_bound q
    have hcost_nonneg : 0 ≤ P.joinCost p u := by
      rw [hjoin_eq]
      exact div_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
    have hscale_cost : A.precision * ((A.anchor q - 1) / 4) ≤ I.precision * P.joinCost p u := by
      calc A.precision * ((A.anchor q - 1) / 4)
        _ ≤ A.precision * P.joinCost p u :=
          mul_le_mul_of_nonneg_left hcost_ge hprec_pos.le
        _ ≤ I.precision * P.joinCost p u :=
          mul_le_mul_of_nonneg_right hprec_le hcost_nonneg
    have hM2_ge : -Real.log ((η / 3) / A.bound) ≤ A.precision * ((A.anchor q - 1) / 4) := by
      have : 4 * (-Real.log ((η / 3) / A.bound) / A.precision) ≤ A.anchor q - 1 := by linarith [hM2]
      have : -Real.log ((η / 3) / A.bound) / A.precision ≤ (A.anchor q - 1) / 4 := by linarith
      have hcancel := (div_le_iff₀ hprec_pos).mp this
      linarith
    have hlog_le : -Real.log ((η / 3) / A.bound) ≤ I.precision * P.joinCost p u :=
      hM2_ge.trans hscale_cost
    have hneg_le : -I.precision * P.joinCost p u ≤ Real.log ((η / 3) / A.bound) := by
      linarith
    have hexp_join : Real.exp (-I.precision * P.joinCost p u) ≤ (η / 3) / A.bound := by
      have h := Real.exp_le_exp.mpr hneg_le
      rw [Real.exp_log hdiv2_pos] at h
      exact h
    have hconst_le : I.constant ≤ A.bound := A.constant_bound q
    have hmul_le : I.constant * Real.exp (-I.precision * P.joinCost p u) ≤ η / 3 := by
      calc I.constant * Real.exp (-I.precision * P.joinCost p u)
        _ ≤ A.bound * ((η / 3) / A.bound) :=
          mul_le_mul hconst_le hexp_join (Real.exp_pos _).le hbound_pos.le
        _ = η / 3 := mul_div_cancel₀ (η / 3) hbound_pos.ne'
    exact hI_bound.trans hmul_le

  -- Term 3: Ordinary window continuity
  have hT3 : ‖c.value (ord w) - c.value t'‖ ≤ η / 3 := by
    have hw_win : w ∈ closure (A.window q) := hlat_q sign u hu
    have hwin_sub : A.window q ⊆ A.domain q := inter_subset_left
    have hw_dom_cl : w ∈ closure (A.domain q) := closure_mono hwin_sub hw_win
    have hw_re : |w.re - A.anchor q| ≤ 1 := by
      rw [atHeight_re]
      exact hu
    have hord_dist := hslow_q w hw_dom_cl hw_re
    have hdist_eq : dist (ord w) t' = ‖ord w - t'‖ := dist_eq_norm (ord w) t'
    have hdist_lt : dist (ord w) t' < ρ := by
      rw [hdist_eq]
      exact hord_dist
    have hc_dist := hρ hdist_lt
    rw [dist_eq_norm] at hc_dist
    exact hc_dist.le

  -- Combine with triangle inequality
  have hcoeff_eq : A.coefficient sign t = c.value t' := rfl
  rw [hcoeff_eq]
  have hsplit : A.corrected q w - c.value t' =
      (A.corrected q w - A.value q w) +
        ((A.value q w - c.value (ord w)) + (c.value (ord w) - c.value t')) := by
    ring
  rw [hsplit]
  have htri1 := norm_add_le (A.corrected q w - A.value q w)
    ((A.value q w - c.value (ord w)) + (c.value (ord w) - c.value t'))
  have htri2 := norm_add_le (A.value q w - c.value (ord w)) (c.value (ord w) - c.value t')
  linarith

end Hilbert16.Separation
