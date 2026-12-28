import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.Terminal
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.HolomorphicProxies.Top.DerivativeBounds
import Hilbert16.PackageProofs.TerminalCauchyWindows.ClosedValue
import Hilbert16.PackageProofs.TerminalCauchyWindows.CoordinateData
import Hilbert16.Retest.FormalArray
import Hilbert16.Separation.LateralGluing
/-!
# Small terminal collar errors

The last good contour lies in its actual lateral coupled domain. Its last
join cost is exp(exp(u))/exp(u), so common bounds and positive precisions
give one vanishing error modulus before the family member is chosen.
Source: 03-separation.tex:1136–1171,1335–1374; 02-flags.tex:288–364,581–634.
-/

noncomputable section

namespace Hilbert16.PackageProofs.TerminalWindowLimits

open Set Filter Hilbert16.Blueprint Hilbert16.Separation
open Hilbert16.PackageProofs.TerminalCauchyWindows
open scoped Topology

theorem exp_exp_div_exp_ge (u : ℝ) : u / 4 ≤ Real.exp (Real.exp u) / Real.exp u := by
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

theorem good_mem_terminalCoupledDomain
    {m k : ℕ} {F : FlagSignature m k} {p : Fin m} {P : FreePath F} (G : AngularGeometry P) (sign : Bool) (u : ℝ)
    (hu : (G.room sign p).start < u) :
    atHeight sign u ((G.room sign p).good u) ∈ terminalCoupledDomain G sign p := by
  let w := atHeight sign u ((G.room sign p).good u)
  have hw_dom : w ∈ (G.room sign p).domain := TerminalCauchyWindows.good_height_mem_band (G.room sign p) hu
  have hsh : signedHeight sign w = (G.room sign p).good u := by
    cases sign <;> simp [signedHeight, atHeight, lateralSign, w]
  have hw_re : w.re = u := TerminalCauchyWindows.atHeight_re sign u _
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

/-- A common exponential modulus for the actual terminal collar errors.
Source: 03-separation.tex:1136–1147,1335–1374. -/
def terminal_error_modulus (M P : ℝ) (hM : 0 ≤ M) (hP : 0 < P) : VanishingModulus where
  value := fun u => M * Real.exp (-((P / 4) * u))
  nonnegative := fun u => mul_nonneg hM (Real.exp_pos _).le
  tends_zero := by
    have hscaled : Tendsto (fun u : ℝ => (P / 4) * u) atTop atTop :=
      tendsto_id.const_mul_atTop (by positivity)
    simpa only [mul_zero, Function.comp_apply] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp hscaled).const_mul M

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {V : PacketPathSupply C D}
  {p : Fin m} {ell : Space m} {a : ℝ} {last : p.val + 1 = m}
  {Q : SelectedCoupledPrefix V p ell} {earlier : EarlierTerminalZero Q a}

/-- The actual last join cost has its common exponential expression.
Source: 02-flags.tex:288–364. -/
theorem terminal_last_joinCost_eq (I : TerminalIsolation Q a last earlier)
    {u : ℝ} (hu : I.left < u) :
    I.next.test.path.joinCost p u = Real.exp (Real.exp u) / Real.exp u := by
  have hnode : I.next.test.path.smallestNode = p := by
    apply Fin.ext
    have := I.next.test.path.smallest_last
    omega
  have href : I.next.test.path.referenceLog p u = Real.exp u := by
    simpa only [hnode] using
      I.next.test.path.smallest_log u (I.left_after_start.trans hu)
  simp only [FreePath.joinCost, FreePath.scale, href, terminal_last_rate_eq_exp I hu]

/-- Common constant and precision bounds give an actual glued-value collar
error bounded by the common vanishing modulus at every admissible height.
Source: 03-separation.tex:1136–1147,1335–1374. -/
theorem terminal_good_contour_error (I : TerminalIsolation Q a last earlier)
    (sign : Bool) {u M P : ℝ} (hu : I.left < u) (hM : 0 ≤ M) (hP : 0 < P)
    (hconstant : I.constant ≤ M) (hprecision : P ≤ I.precision) :
    ‖lateralGlue (fun side => terminalCoupledDomain I.narrowing.geometry side p) I.value
        (atHeight sign u ((I.narrowing.geometry.room sign p).good u)) -
      (C.coefficient sign (Function.update ell p a)).value
        (I.next.test.ordinary.value
          (atHeight sign u ((I.narrowing.geometry.room sign p).good u)))‖ ≤
      (terminal_error_modulus M P hM hP).value u := by
  have hstart : (I.narrowing.geometry.room sign p).start < u := by
    rw [I.narrowing.geometry.common_start]
    exact terminal_commonStart_lt_left I hu
  have hmem := good_mem_terminalCoupledDomain I.narrowing.geometry sign u hstart
  rw [lateralGlue_eqOn I.overlap sign hmem]
  have hcostge : u / 4 ≤ I.next.test.path.joinCost p u := by
    rw [terminal_last_joinCost_eq I hu]
    exact exp_exp_div_exp_ge u
  have hcostnonneg : 0 ≤ I.next.test.path.joinCost p u := by
    rw [terminal_last_joinCost_eq I hu]
    positivity
  have hscaled : P * (u / 4) ≤ I.precision * I.next.test.path.joinCost p u := by
    exact (mul_le_mul_of_nonneg_left hcostge hP.le).trans
      (mul_le_mul_of_nonneg_right hprecision hcostnonneg)
  have hexp : Real.exp (-I.precision * I.next.test.path.joinCost p u) ≤
      Real.exp (-((P / 4) * u)) := by
    apply Real.exp_le_exp.mpr
    nlinarith [hscaled]
  exact (I.boundary_error sign u hu).trans
    (mul_le_mul hconstant hexp (Real.exp_pos _).le hM)

end Hilbert16.PackageProofs.TerminalWindowLimits
