import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Smallness.FitsFrame
import Hilbert16.Blueprint.Terminal.Smallness.TerminalAnalyticFrame
import Hilbert16.BoxKernels.PowerNozero.Family
import Hilbert16.BoxKernels.SimpleZero.Form
import Hilbert16.BoxKernels.SimpleZero.FormProof.Linearization
import Hilbert16.Challenge
import Hilbert16.PowerAnnuli.Additive.AdditivePoint
import Hilbert16.PowerAnnuli.Additive.AdditiveSpec
import Hilbert16.PowerAnnuli.Additive.Pending.ActionDeriv
import Hilbert16.PowerAnnuli.Additive.Pending.GammaConst
import Hilbert16.PowerAnnuli.Additive.Pending.ResidualField
import Hilbert16.PowerAnnuli.Additive.Pending.WeightBetween
import Hilbert16.PowerAnnuli.Additive.ResidualBase
import Hilbert16.PowerAnnuli.Additive.ResidualLemmas
import Hilbert16.PowerAnnuli.Additive.ResidualPath
import Hilbert16.PowerAnnuli.AnnularDiagonal
import Hilbert16.PowerAnnuli.ClassCovers
import Hilbert16.PowerAnnuli.Engines
import Hilbert16.PowerAnnuli.LayerLarge.FieldDefs
import Hilbert16.PowerAnnuli.LayerLarge.Point
import Hilbert16.PowerAnnuli.LayerLarge.RoomDefs
import Hilbert16.PowerAnnuli.LogBase
import Hilbert16.PowerAnnuli.LogLargeBase
import Hilbert16.PowerAnnuli.Pending.LogPowerDynamics
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBMiddleReference
import Hilbert16.TerminalAnnuli.AnnulusData
import Hilbert16.TerminalAnnuli.ChartDynamics
import Hilbert16.TerminalAnnuli.L3Cell
import Hilbert16.TerminalAnnuli.MixedField
import Hilbert16.TerminalAnnuli.ReparamIcc
/-!
# Residual layer points of trimmed bounded-ratio passages
-/

noncomputable section

namespace Hilbert16.PowerAnnuli

open Set Metric Hilbert16.Blueprint Hilbert16.TerminalAnnuli
open Hilbert16.BoxKernels (argOrd argProf argOrdC argProfC baseBoxC mkArg mkArgC sgnB)

private theorem ly_complexify_mkArg {k r : ℕ} (ω : Space k) (X : Space r) (z : ℝ) :
    complexify (mkArg ω X z) = mkArgC (complexify ω) (complexify X) (z : ℂ) := by
  ext i
  refine Fin.addCases (fun m => ?_) (fun m => ?_) i
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) m <;>
      simp [mkArg, mkArgC, complexify]
  · simp [mkArg, mkArgC, complexify]

private theorem ly_rpow_mul {x y p : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Real.rpow x p * Real.rpow y p = Real.rpow (x * y) p := by
  change x ^ p * y ^ p = (x * y) ^ p
  exact (Real.mul_rpow hx.le hy.le).symm

private theorem ly_weightAt_formula {d a : ℕ} {A : PolynomialFieldFamily d a}
    {P : ScalarIdentityPiece A} {ε : ℝ} (N : AnnulusData P ε)
    (V : PolynomialVectorField) (z : Plane) :
    weightAt N V z = |N.amplitude (A.parameter V)| * clockAt P V z := by
  simp [weightAt, logPowerWeight, clockAt, append_castAdd_param]

private theorem ly_argOrd_mkArg {k r : ℕ} (ω : Space k) (X : Space r) (z : ℝ) :
    argOrd (mkArg ω X z) = ω := by
  funext i
  simp [argOrd, mkArg]

private theorem ly_argProf_mkArg {k r : ℕ} (ω : Space k) (X : Space r) (z : ℝ) :
    argProf (mkArg ω X z) = X := by
  funext j
  simp [argProf, mkArg]

private theorem ly_last_mkArg {k r : ℕ} (ω : Space k) (X : Space r) (z : ℝ) :
    mkArg ω X z (Fin.last _) = z := by
  have hlast : (Fin.last (k + r) : Fin (k + r + 1)) =
      Fin.natAdd (k + r) (0 : Fin 1) := rfl
  rw [hlast]
  simp [mkArg]

private theorem ly_accPt_Icc {a b x : ℝ} (hax : a < x) (hxb : x < b) :
    AccPt x (Filter.principal (Icc a b)) := by
  rw [accPt_iff_nhds]
  intro U hU
  have hIoo : Ioo a b ∈ nhds x := Ioo_mem_nhds hax hxb
  have hboth : U ∩ Ioo a b ∈ nhds x := Filter.inter_mem hU hIoo
  obtain ⟨δ, hδpos, hball⟩ := Metric.mem_nhds_iff.mp hboth
  let e := min (δ / 2) ((b - x) / 2)
  let y := x + e
  have hepos : 0 < e := by
    dsimp [e]
    exact lt_min (by positivity) (by linarith)
  have heδ : e < δ := by
    dsimp [e]
    have h := min_le_left (δ / 2) ((b - x) / 2)
    linarith
  have hyball : y ∈ ball x δ := by
    rw [Metric.mem_ball, Real.dist_eq]
    rw [show x + e - x = e by ring, abs_of_pos hepos]
    exact heδ
  have hyIoo : y ∈ Ioo a b := by
    constructor
    · dsimp [y]; linarith [hepos]
    · dsimp [y, e]
      have h := min_le_right (δ / 2) ((b - x) / 2)
      linarith
  have hyne : y ≠ x := by dsimp [y]; linarith [hepos]
  have hyU : y ∈ U ∩ Ioo a b := hball hyball
  exact ⟨y, ⟨hyU.1, ⟨hyIoo.1.le, hyIoo.2.le⟩⟩, hyne⟩

private theorem ly_rpow_abs_bound {R x p : ℝ} (hR : 1 ≤ R)
    (hlo : R⁻¹ ≤ x) (hhi : x ≤ R) :
    |Real.rpow x p| ≤ Real.rpow R |p| := by
  have hRpos : 0 < R := lt_of_lt_of_le one_pos hR
  have hxpos : 0 < x := lt_of_lt_of_le (inv_pos.mpr hRpos) hlo
  have hloglo : -Real.log R ≤ Real.log x := by
    have h := Real.log_le_log (inv_pos.mpr hRpos) hlo
    rw [Real.log_inv] at h
    exact h
  have hloghi : Real.log x ≤ Real.log R := Real.log_le_log hxpos hhi
  have hprod : Real.log x * p ≤ Real.log R * |p| := by
    by_cases hp : 0 ≤ p
    · calc
        Real.log x * p ≤ Real.log R * p := mul_le_mul_of_nonneg_right hloghi hp
        _ = Real.log R * |p| := by rw [abs_of_nonneg hp]
    · have hp' : p ≤ 0 := le_of_not_ge hp
      calc
        Real.log x * p ≤ (-Real.log R) * p := mul_le_mul_of_nonpos_right hloglo hp'
        _ = Real.log R * |p| := by rw [abs_of_nonpos hp']; ring
  calc
    |Real.rpow x p| = Real.rpow x p := abs_of_pos (Real.rpow_pos_of_pos hxpos p)
    _ = Real.exp (Real.log x * p) := Real.rpow_def_of_pos hxpos p
    _ ≤ Real.exp (Real.log R * |p|) := Real.exp_le_exp.mpr hprod
    _ = Real.rpow R |p| := (Real.rpow_def_of_pos hRpos _).symm

private theorem ly_phys_slot_value {d a : ℕ} {A : PolynomialFieldFamily d a}
    {P : ScalarIdentityPiece A} {ε : ℝ} {N : AnnulusData P ε}
    {ω₀ : Space N.factor.ordinaryCount} {ρ₁ ρ₃ M C : ℝ}
    (Rd : AnnResidual N ω₀ ρ₁ ρ₃ M C)
    {V : PolynomialVectorField} {curve : ℝ → Plane} {start finish s : ℝ}
    (hpath : ResidualPath Rd V curve start finish) (hs : s ∈ Icc start finish)
    (j : Fin N.profiles.count) :
    Rd.slotAt V curve s j = N.profiles.value (A.parameter V)
      (chartAlong P V curve s).1 (chartAlong P V curve s).2 j *
        Real.rpow (Rd.shift (argAt N V curve s)).re
          ((N.profiles.clockPower j : ℚ) : ℝ) := by
  let z := argAt N V curve s
  let τ := (chartAlong P V curve s).1
  let u := (chartAlong P V curve s).2
  have hbox : z ∈ baseBoxC (complexify ω₀) ρ₁ := by simpa [z] using hpath.box s hs
  have harg : z = complexify (N.factor.arguments (A.parameter V)
      (N.profiles.value (A.parameter V) τ u) 0) := by
    simp [z, argAt, annArgC, τ, u, WeakFactor.arguments, mkArg, complexify]
  have hboxReal : complexify (N.factor.arguments (A.parameter V)
      (N.profiles.value (A.parameter V) τ u) 0) ∈ baseBoxC (complexify ω₀) ρ₁ := by
    rw [← harg]
    exact hbox
  have him : (Rd.shift z).im = 0 := by
    have h := Rd.shift_real (N.factor.arguments (A.parameter V)
      (N.profiles.value (A.parameter V) τ u) 0) hboxReal
    rw [harg]
    exact h
  have hshift : Rd.shift z = ((Rd.shift z).re : ℂ) := by
    apply Complex.ext <;> simp [him]
  have hnear := Rd.shift_near z hbox
  have hre : |(Rd.shift z).re - 1| ≤ 1 / 2 := by
    calc
      |(Rd.shift z).re - 1| = |(Rd.shift z - 1).re| := by simp
      _ ≤ ‖Rd.shift z - 1‖ := Complex.abs_re_le_norm _
      _ ≤ 1 / 2 := hnear
  have hpos : 0 < (Rd.shift z).re := by
    have := abs_le.mp hre
    linarith
  have hpow : Rd.shift z ^ ((N.profiles.clockPower j : ℚ) : ℂ) =
      (Real.rpow (Rd.shift z).re ((N.profiles.clockPower j : ℚ) : ℝ) : ℂ) := by
    have hcast : ((N.profiles.clockPower j : ℚ) : ℂ) =
        (((N.profiles.clockPower j : ℚ) : ℝ) : ℂ) := by norm_cast
    calc
      Rd.shift z ^ ((N.profiles.clockPower j : ℚ) : ℂ) =
          ((Rd.shift z).re : ℂ) ^ ((N.profiles.clockPower j : ℚ) : ℂ) := by
        rw [hshift]
        simp only [Complex.ofReal_re]
      _ = ((Rd.shift z).re : ℂ) ^
          (((N.profiles.clockPower j : ℚ) : ℝ) : ℂ) := by rw [hcast]
      _ = (Real.rpow (Rd.shift z).re ((N.profiles.clockPower j : ℚ) : ℝ) : ℂ) :=
        (Complex.ofReal_cpow (le_of_lt hpos) _).symm
  have hprof : argProfC z j = (N.profiles.value (A.parameter V) τ u j : ℂ) := by
    simp [z, argAt, annArgC, argProfC, τ, u, mkArg, complexify]
  unfold AnnularResidual.slotAt
  rw [hprof, hpow]
  rw [← Complex.ofReal_mul, Complex.ofReal_re]

set_option maxHeartbeats 1000000 in
private theorem ly_phys_slot_ratio {d a : ℕ} {A : PolynomialFieldFamily d a}
    {P : ScalarIdentityPiece A} {ε : ℝ} {N : AnnulusData P ε}
    {ω₀ : Space N.factor.ordinaryCount} {ρ₁ ρ₃ M C : ℝ}
    (Rd : AnnResidual N ω₀ ρ₁ ρ₃ M C)
    {V : PolynomialVectorField} {curve : ℝ → Plane} {start finish s s₀ : ℝ}
    (hpath : ResidualPath Rd V curve start finish)
    (hs : s ∈ Icc start finish) (hs₀ : s₀ ∈ Icc start finish)
    (j : Fin N.profiles.count) :
    Rd.slotAt V curve s j = Rd.slotAt V curve s₀ j *
      Real.rpow (Rd.wAt V curve s / Rd.wAt V curve s₀)
        ((N.profiles.clockPower j : ℚ) : ℝ) *
      Real.exp ((N.profiles.statePower j : ℚ) *
        (Real.log (chartAlong P V curve s).2 - Real.log (chartAlong P V curve s₀).2)) := by
  let τ : ℝ → ℝ := fun q => (chartAlong P V curve q).1
  let u : ℝ → ℝ := fun q => (chartAlong P V curve q).2
  let sh : ℝ → ℝ := fun q => (Rd.shift (argAt N V curve q)).re
  let H : ℝ → ℝ := fun q => (Rd.pot (zeroProfA (argAt N V curve q))).re
  let ar : ℝ → ComplexSpace (N.factor.ordinaryCount + N.profiles.count + 1) :=
    fun q => argAt N V curve q
  have hρ₁ : 0 < ρ₁ := by
    have hb := hpath.box s hs
    exact lt_of_le_of_lt (norm_nonneg _) hb.1
  have hbox (q : ℝ) (hq : q ∈ Icc start finish) :
      ar q ∈ baseBoxC (complexify ω₀) ρ₁ := by simpa [ar] using hpath.box q hq
  have hzeroBox (q : ℝ) (hq : q ∈ Icc start finish) :
      zeroProfA (ar q) ∈ baseBoxC (complexify ω₀) ρ₁ :=
    zeroProfA_mem hρ₁ (hbox q hq)
  have hOrdArg (q : ℝ) : argOrdC (ar q) = complexify (N.factor.ordinary (A.parameter V)) := by
    change argOrdC (complexify (mkArg (N.factor.ordinary (A.parameter V))
      (N.profiles.value (A.parameter V) (τ q) (u q)) 0)) = _
    rw [ly_complexify_mkArg]
    exact ordA_mkArgC _ _ _
  have hOrd (q : ℝ) : argOrdC (zeroProfA (ar q)) =
      complexify (N.factor.ordinary (A.parameter V)) := by
    rw [zeroProfA, ordA_mkArgC, hOrdArg]
  have hProf (q : ℝ) : argProfC (zeroProfA (ar q)) = 0 := by
    rw [zeroProfA, profA_mkArgC]
  have hHsame : H s = H s₀ := by
    apply congrArg Complex.re
    exact Rd.pot_read (zeroProfA (ar s)) (zeroProfA (ar s₀))
      (by rw [hOrd s, hOrd s₀]) (by rw [hProf s, hProf s₀])
  have hAne (q : ℝ) (hq : q ∈ Icc start finish) :
      N.amplitude (A.parameter V) ≠ 0 := by
    have h := N.amplitude_nonzero
      (Fin.append (A.parameter V) (planeCoordinates (curve q))) (hpath.region q hq)
    simpa [append_castAdd_param] using h
  have hApos (q : ℝ) (hq : q ∈ Icc start finish) :
      0 < |N.amplitude (A.parameter V)| := abs_pos.mpr (hAne q hq)
  have hτpos (q : ℝ) (hq : q ∈ Icc start finish) : 0 < τ q := by
    exact P.positive_clock _ (hpath.region q hq)
  have huPos (q : ℝ) (hq : q ∈ Icc start finish) : 0 < u q := by
    exact N.positive_state _ (hpath.region q hq)
  have hshiftReal (q : ℝ) (hq : q ∈ Icc start finish) :
      Rd.shift (ar q) = (sh q : ℂ) := by
    have harg : ar q = complexify (N.factor.arguments (A.parameter V)
        (N.profiles.value (A.parameter V) (τ q) (u q)) 0) := by
      simp [ar, argAt, annArgC, τ, u, WeakFactor.arguments, mkArg, complexify]
    have hboxReal : complexify (N.factor.arguments (A.parameter V)
        (N.profiles.value (A.parameter V) (τ q) (u q)) 0) ∈
        baseBoxC (complexify ω₀) ρ₁ := by
      rw [← harg]
      exact hbox q hq
    have him : (Rd.shift (ar q)).im = 0 := by
      have h := Rd.shift_real (N.factor.arguments (A.parameter V)
          (N.profiles.value (A.parameter V) (τ q) (u q)) 0) hboxReal
      rw [harg]
      exact h
    apply Complex.ext
    · rfl
    · simpa [sh] using him
  have hshAbs (q : ℝ) (hq : q ∈ Icc start finish) : |sh q - 1| ≤ 1 / 2 := by
    have hnear := Rd.shift_near (ar q) (hbox q hq)
    calc
      |sh q - 1| = |(Rd.shift (ar q) - 1).re| := by simp [sh, ar]
      _ ≤ ‖Rd.shift (ar q) - 1‖ := Complex.abs_re_le_norm _
      _ ≤ 1 / 2 := hnear
  have hshPos (q : ℝ) (hq : q ∈ Icc start finish) : 0 < sh q := by
    have := abs_le.mp (hshAbs q hq)
    linarith
  have hHnear (q : ℝ) (hq : q ∈ Icc start finish) : |H q - 1| ≤ 1 / 2 := by
    have hpot := Rd.base_eq (ar q) (hbox q hq)
    have hdiag := Rd.diag_near (zeroProfA (ar q)) (hzeroBox q hq)
    have hre : (Rd.pot (zeroProfA (ar q)) - 1).re = H q - 1 := by
      simp [H, ar, Complex.sub_re]
    have hdiag' : ‖Rd.pot (zeroProfA (ar q)) - 1‖ ≤ 1 / 2 := by
      rw [hpot]
      exact hdiag
    calc
      |H q - 1| = |(Rd.pot (zeroProfA (ar q)) - 1).re| := by rw [hre]
      _ ≤ ‖Rd.pot (zeroProfA (ar q)) - 1‖ := Complex.abs_re_le_norm _
      _ ≤ 1 / 2 := hdiag'
  have hHpos (q : ℝ) (hq : q ∈ Icc start finish) : 0 < H q := by
    have := abs_le.mp (hHnear q hq)
    linarith
  have hwFormula (q : ℝ) : Rd.wAt V curve q =
      weightAt N V (curve q) * H q * sh q := by
    rw [AnnularResidual.wAt, ly_weightAt_formula N V (curve q)]
    dsimp [H, sh, clockAt, chartAlong]
  have hwpos (q : ℝ) (hq : q ∈ Icc start finish) : 0 < Rd.wAt V curve q := by
    rw [hwFormula q, ly_weightAt_formula N V (curve q)]
    simp only [clockAt]
    have hclock : 0 < (P.coordinate (Fin.append (A.parameter V)
        (planeCoordinates (curve q)))).1 := by
      simpa [τ, chartAlong] using hτpos q hq
    exact mul_pos (mul_pos (mul_pos (hApos q hq) hclock) (hHpos q hq)) (hshPos q hq)
  have hwr : Rd.wAt V curve s / Rd.wAt V curve s₀ =
      (τ s * sh s) / (τ s₀ * sh s₀) := by
    rw [hwFormula s, hwFormula s₀, hHsame,
      ly_weightAt_formula N V (curve s), ly_weightAt_formula N V (curve s₀)]
    simp only [clockAt, τ, chartAlong]
    field_simp [ne_of_gt (hApos s hs), ne_of_gt (hτpos s hs),
      ne_of_gt (hτpos s₀ hs₀), ne_of_gt (hHpos s hs), ne_of_gt (hHpos s₀ hs₀),
      ne_of_gt (hshPos s hs), ne_of_gt (hshPos s₀ hs₀)]
    <;> ring
  have hprofC (q : ℝ) : argProfC (ar q) j =
      (N.profiles.value (A.parameter V) (τ q) (u q) j : ℂ) := by
    simp [ar, argAt, annArgC, argProfC, τ, u, mkArg, complexify]
  have hslot (q : ℝ) (hq : q ∈ Icc start finish) :
      Rd.slotAt V curve q j = N.profiles.value (A.parameter V) (τ q) (u q) j *
        Real.rpow (sh q) ((N.profiles.clockPower j : ℚ) : ℝ) := by
    have hpow : Rd.shift (ar q) ^ ((N.profiles.clockPower j : ℚ) : ℂ) =
        (Real.rpow (sh q) ((N.profiles.clockPower j : ℚ) : ℝ) : ℂ) := by
      have hcast : ((N.profiles.clockPower j : ℚ) : ℂ) =
          (((N.profiles.clockPower j : ℚ) : ℝ) : ℂ) := by norm_cast
      calc
        Rd.shift (ar q) ^ ((N.profiles.clockPower j : ℚ) : ℂ) =
            (sh q : ℂ) ^ ((N.profiles.clockPower j : ℚ) : ℂ) := by rw [hshiftReal q hq]
        _ = (sh q : ℂ) ^ (((N.profiles.clockPower j : ℚ) : ℝ) : ℂ) := by rw [hcast]
        _ = (Real.rpow (sh q) ((N.profiles.clockPower j : ℚ) : ℝ) : ℂ) :=
          (Complex.ofReal_cpow (le_of_lt (hshPos q hq)) _).symm
    unfold AnnularResidual.slotAt
    rw [hprofC q, hpow]
    rw [← Complex.ofReal_mul, Complex.ofReal_re]
  let α : ℝ := (N.profiles.clockPower j : ℚ)
  let b : ℝ := (N.profiles.statePower j : ℚ)
  have hα : α = ((N.profiles.clockPower j : ℚ) : ℝ) := by rfl
  have hb : b = ((N.profiles.statePower j : ℚ) : ℝ) := by rfl
  have hval (q : ℝ) (hq : q ∈ Icc start finish) :
      N.profiles.value (A.parameter V) (τ q) (u q) j =
        N.profiles.coefficient j (A.parameter V) *
          Real.exp (α * Real.log (τ q) + b * Real.log (u q)) := by
    simpa [α, b] using profiles_value_eq_exp N.profiles (A.parameter V) (τ q) (u q)
      (hτpos q hq) (huPos q hq) j
  have hprofileRatio : N.profiles.value (A.parameter V) (τ s) (u s) j =
      N.profiles.value (A.parameter V) (τ s₀) (u s₀) j *
        Real.rpow (τ s / τ s₀) α *
        Real.exp (b * (Real.log (u s) - Real.log (u s₀))) := by
    rw [hval s hs, hval s₀ hs₀]
    have hτratio : Real.rpow (τ s / τ s₀) α =
        Real.exp (Real.log (τ s / τ s₀) * α) :=
      Real.rpow_def_of_pos (div_pos (hτpos s hs) (hτpos s₀ hs₀)) α
    rw [hτratio, Real.log_div (hτpos s hs).ne' (hτpos s₀ hs₀).ne']
    have hExp : Real.exp (α * Real.log (τ s) + b * Real.log (u s)) =
        Real.exp (α * Real.log (τ s₀) + b * Real.log (u s₀)) *
          Real.exp ((Real.log (τ s) - Real.log (τ s₀)) * α) *
          Real.exp (b * (Real.log (u s) - Real.log (u s₀))) := by
      calc
        _ = Real.exp ((α * Real.log (τ s₀) + b * Real.log (u s₀)) +
            ((Real.log (τ s) - Real.log (τ s₀)) * α) +
            b * (Real.log (u s) - Real.log (u s₀))) := by congr 1 <;> ring
        _ = _ := by rw [Real.exp_add, Real.exp_add]
    calc
      _ = N.profiles.coefficient j (A.parameter V) *
          (Real.exp (α * Real.log (τ s₀) + b * Real.log (u s₀)) *
            Real.exp ((Real.log (τ s) - Real.log (τ s₀)) * α) *
            Real.exp (b * (Real.log (u s) - Real.log (u s₀)))) := by rw [hExp]
      _ = _ := by ring
  have hshiftRatio : Real.rpow (sh s) α = Real.rpow (sh s₀) α *
      Real.rpow (sh s / sh s₀) α := by
    calc
      Real.rpow (sh s) α = Real.rpow (sh s₀ * (sh s / sh s₀)) α := by
        congr 1
        field_simp [ne_of_gt (hshPos s₀ hs₀)]
      _ = Real.rpow (sh s₀) α * Real.rpow (sh s / sh s₀) α :=
        (ly_rpow_mul (hshPos s₀ hs₀) (div_pos (hshPos s hs) (hshPos s₀ hs₀))).symm
  have hclockShift : (τ s / τ s₀) * (sh s / sh s₀) =
      Rd.wAt V curve s / Rd.wAt V curve s₀ := by
    rw [hwr]
    field_simp [ne_of_gt (hτpos s₀ hs₀), ne_of_gt (hshPos s₀ hs₀)]
    <;> ring
  rw [hslot s hs, hslot s₀ hs₀, hprofileRatio, hshiftRatio]
  calc
    _ = N.profiles.value (A.parameter V) (τ s₀) (u s₀) j *
        Real.rpow (sh s₀) α *
        (Real.rpow (τ s / τ s₀) α * Real.rpow (sh s / sh s₀) α) *
        Real.exp (b * (Real.log (u s) - Real.log (u s₀))) := by ring
    _ = N.profiles.value (A.parameter V) (τ s₀) (u s₀) j *
        Real.rpow (sh s₀) α *
        Real.rpow ((τ s / τ s₀) * (sh s / sh s₀)) α *
        Real.exp (b * (Real.log (u s) - Real.log (u s₀))) := by
          rw [ly_rpow_mul (div_pos (hτpos s hs) (hτpos s₀ hs₀))
            (div_pos (hshPos s hs) (hshPos s₀ hs₀))]
    _ = N.profiles.value (A.parameter V) (τ s₀) (u s₀) j *
        Real.rpow (sh s₀) α *
        Real.rpow (Rd.wAt V curve s / Rd.wAt V curve s₀) α *
        Real.exp (b * (Real.log (u s) - Real.log (u s₀))) := by rw [hclockShift]
      _ = _ := by rw [hα]

set_option maxHeartbeats 1000000 in
private theorem ly_phys_ratioA_eq {d a : ℕ} {A : PolynomialFieldFamily d a}
    {P : ScalarIdentityPiece A} {ε : ℝ} {N : AnnulusData P ε}
    {ω₀ : Space N.factor.ordinaryCount} {ρ₁ ρ₃ M C : ℝ}
    (Rd : AnnResidual N ω₀ ρ₁ ρ₃ M C)
    {V : PolynomialVectorField} {curve : ℝ → Plane} {start finish s : ℝ}
    (hpath : ResidualPath Rd V curve start finish) (hs : s ∈ Icc start finish) :
    (ratioA Rd.pot Rd.rest Rd.shift (argAt N V curve s)).re =
      Rd.gammaAt V curve s / Rd.wAt V curve s := by
  have hbox : argAt N V curve s ∈ baseBoxC (complexify ω₀) ρ₁ := by
    exact hpath.box s hs
  have hρ₁ : 0 < ρ₁ := lt_of_le_of_lt (norm_nonneg _) hbox.1
  have hzeroBox : zeroProfA (argAt N V curve s) ∈ baseBoxC (complexify ω₀) ρ₁ :=
    zeroProfA_mem hρ₁ hbox
  let xR : Space (N.factor.ordinaryCount + N.profiles.count + 1) :=
    N.factor.arguments (A.parameter V)
      (N.profiles.value (A.parameter V) (chartAlong P V curve s).1
        (chartAlong P V curve s).2) 0
  have hxR : argAt N V curve s = complexify xR := by
    dsimp [xR, argAt, annArgC, chartAlong]
    rfl
  let xR0 : Space (N.factor.ordinaryCount + N.profiles.count + 1) :=
    N.factor.arguments (A.parameter V) 0 0
  have hxRlast : xR (Fin.last _) = 0 := by
    change (Fin.append (Fin.append (N.factor.ordinary (A.parameter V))
      (N.profiles.value (A.parameter V) (chartAlong P V curve s).1
        (chartAlong P V curve s).2)) (fun _ : Fin 1 => (0 : ℝ)))
      (Fin.natAdd (N.factor.ordinaryCount + N.profiles.count) (0 : Fin 1)) = 0
    simp
  have hxR0 : complexify xR0 = zeroProfA (argAt N V curve s) := by
    rw [hxR]
    unfold zeroProfA
    funext i
    refine Fin.addCases (fun m => ?_) (fun m => ?_) i
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) m
      · change (Fin.append (Fin.append (N.factor.ordinary (A.parameter V))
          (0 : Space N.profiles.count)) (fun _ : Fin 1 => (0 : ℝ)))
          (Fin.castAdd 1 (Fin.castAdd N.profiles.count j)) =
          (Fin.append (Fin.append (argOrdC (complexify xR))
            (0 : ComplexSpace N.profiles.count))
            (fun _ : Fin 1 => (complexify xR) (Fin.last _)))
          (Fin.castAdd 1 (Fin.castAdd N.profiles.count j))
        simp [argOrdC, xR, WeakFactor.arguments, complexify, hxRlast]
      · change (Fin.append (Fin.append (N.factor.ordinary (A.parameter V))
          (0 : Space N.profiles.count)) (fun _ : Fin 1 => (0 : ℝ)))
          (Fin.castAdd 1 (Fin.natAdd N.factor.ordinaryCount j)) =
          (Fin.append (Fin.append (argOrdC (complexify xR))
            (0 : ComplexSpace N.profiles.count))
            (fun _ : Fin 1 => (complexify xR) (Fin.last _)))
          (Fin.castAdd 1 (Fin.natAdd N.factor.ordinaryCount j))
        simp [argOrdC, xR, WeakFactor.arguments, complexify, hxRlast]
    · have hm : m = 0 := Subsingleton.elim _ _
      subst hm
      change (Fin.append (Fin.append (N.factor.ordinary (A.parameter V))
        (0 : Space N.profiles.count)) (fun _ : Fin 1 => (0 : ℝ)))
        (Fin.natAdd (N.factor.ordinaryCount + N.profiles.count) 0) =
        (Fin.append (Fin.append (argOrdC (complexify xR))
          (0 : ComplexSpace N.profiles.count))
          (fun _ : Fin 1 => (complexify xR) (Fin.last _)))
        (Fin.natAdd (N.factor.ordinaryCount + N.profiles.count) 0)
      have hlast : Fin.last (N.factor.ordinaryCount + N.profiles.count) =
          Fin.natAdd (N.factor.ordinaryCount + N.profiles.count) (0 : Fin 1) := rfl
      rw [hlast]
      simp [argOrdC, xR, xR0, WeakFactor.arguments, complexify, hxRlast]
  have hboxR : complexify xR ∈ baseBoxC (complexify ω₀) ρ₁ := by
    rw [← hxR]
    exact hbox
  have hzeroBoxR0 : complexify xR0 ∈ baseBoxC (complexify ω₀) ρ₁ := by
    rw [hxR0]
    exact hzeroBox
  have hrestIm : (Rd.rest (argAt N V curve s)).im = 0 := by
    have h := Rd.rest_real xR hboxR
    rw [hxR]
    exact h
  have hshiftIm : (Rd.shift (argAt N V curve s)).im = 0 := by
    have h := Rd.shift_real xR hboxR
    rw [hxR]
    exact h
  have hpotIm : (Rd.pot (zeroProfA (argAt N V curve s))).im = 0 := by
    have h := Rd.pot_real xR0 hzeroBoxR0
    rw [← hxR0]
    exact h
  have hrestOf : Rd.rest (argAt N V curve s) = (Rd.rest (argAt N V curve s)).re := by
    apply Complex.ext <;> simp [hrestIm]
  have hshiftOf : Rd.shift (argAt N V curve s) = (Rd.shift (argAt N V curve s)).re := by
    apply Complex.ext <;> simp [hshiftIm]
  have hpotOf : Rd.pot (zeroProfA (argAt N V curve s)) =
      (Rd.pot (zeroProfA (argAt N V curve s))).re := by
    apply Complex.ext <;> simp [hpotIm]
  have hpotBound : |(Rd.pot (zeroProfA (argAt N V curve s))).re - 1| ≤ 1 / 2 := by
    rw [Rd.base_eq (argAt N V curve s) hbox]
    calc
      |(diagInput N.factor.field.value N.profiles.statePower
          (zeroProfA (argAt N V curve s))).re - 1| =
          |(diagInput N.factor.field.value N.profiles.statePower
            (zeroProfA (argAt N V curve s)) - 1).re| := by simp
      _ ≤ ‖diagInput N.factor.field.value N.profiles.statePower
            (zeroProfA (argAt N V curve s)) - 1‖ := Complex.abs_re_le_norm _
      _ ≤ 1 / 2 := Rd.diag_near (zeroProfA (argAt N V curve s)) hzeroBox
  have hpotPos : 0 < (Rd.pot (zeroProfA (argAt N V curve s))).re := by
    have := abs_le.mp hpotBound
    linarith
  have hshiftBound : |(Rd.shift (argAt N V curve s)).re - 1| ≤ 1 / 2 := by
    calc
      |(Rd.shift (argAt N V curve s)).re - 1| =
          |(Rd.shift (argAt N V curve s) - 1).re| := by simp
      _ ≤ ‖Rd.shift (argAt N V curve s) - 1‖ := Complex.abs_re_le_norm _
      _ ≤ 1 / 2 := Rd.shift_near (argAt N V curve s) hbox
  have hshiftPos : 0 < (Rd.shift (argAt N V curve s)).re := by
    have := abs_le.mp hshiftBound
    linarith
  have hTpos : 0 < (chartAlong P V curve s).1 := P.positive_clock _ (hpath.region s hs)
  have hAne : N.amplitude (A.parameter V) ≠ 0 := by
    have h := N.amplitude_nonzero
      (Fin.append (A.parameter V) (planeCoordinates (curve s))) (hpath.region s hs)
    simpa [append_castAdd_param] using h
  have hratioValue : (ratioA Rd.pot Rd.rest Rd.shift (argAt N V curve s)).re =
      (Rd.rest (argAt N V curve s)).re /
        ((Rd.pot (zeroProfA (argAt N V curve s))).re *
          (Rd.shift (argAt N V curve s)).re) := by
    unfold ratioA
    rw [hrestOf, hpotOf, hshiftOf]
    rw [← Complex.ofReal_mul, Complex.div_ofReal_re, Complex.ofReal_re]
    simp
  rw [hratioValue]
  dsimp [AnnularResidual.gammaAt, AnnularResidual.wAt]
  rw [hrestOf, hpotOf, hshiftOf]
  simp only [Complex.ofReal_re]
  field_simp [hAne, hTpos.ne', hpotPos.ne', hshiftPos.ne']
  <;> ring

set_option maxHeartbeats 5000000 in
/- Proof sketch. Constants: `amax = Σ_{q ∈ F.profilePowers} |q.1|`, `bmin` the least nonzero
`|q.2|` (or `1`), `bmax = Σ |q.2|`, `C' = K.Cr`; `β = bmin / 4`, `K₁ = 64^{amax+1} · e · 4`,
`Cw₁ = 2`, `η₁ = min (1 / (64 C' (bmax + 1) (Kz + 1))) (min (K.Zc / Kz) (K.Yc / (4 C')))`.
Along the path `‖X‖ < ε` (`N.bounds`), so `|h - 1|, |slot_j|, |γ / w| ≤ C' ε`
(`shift_lin`, `slot_size`, `ratio_size`), `|H₀ - 1| ≤ 1/2` (`base_eq`, `diag_near`), and
`H₀` is constant (it reads only the ordinary block). Action: by `action_deriv` and
`gamma_const`, `d A / d w₀ = F⁰ ∈ [1/2, 3/2]` (`w₀ = weightAt = |A| T`, `weightAt_eq`), where
`A(s) - A(s₀) = actInc s₀ s`; hence `actInc` is strictly monotone in `w₀` along the path and
`|actInc tr t₂ - actInc tr t₁| ≥ |w₀(t₂) - w₀(t₁)| / 2` (second claim), and the orientation
`σ` of `w₀` is that of the action. Centers: `|z(t₁)| ≤ Kz ε ≤ Zc`; ordinary block within `ρO`;
pure inner slots and `δ = γ / w_in` at most `C' ε ≤ Yc`; `M = L / w_in ≤ w_out / w_in - 1 +
|δ| log (w_out / w_in) ≤ 9 (1 + 2 C' ε) - 1 + 3 C' ε ≤ 9` (the weights at `t₁, t₂` lie between
the end weights, `subarc_weight_between`, ratio `≤ 9`), `M ≥ 0`. Amplitudes: for a left slot
(`κ σ b_j < 0`), `X_j(t₁) = X_j(start) (T(t₁)/T(start))^{a_j} e^{b_j z(t₁)}
e^{κ b_j (A(t₁) - A(start))}` (`v = log u = v_start + z + κ (A - A_start)`), and
`κ b_j (A(t₁) - A(start)) = -|b_j| |A(t₁) - A(start)| ≤ -|b_j| Δ / 2`; the clock ratio is at
most `9`, `e^{|b_j| |z|} ≤ e`, `h^{a_j} ≤ 2^{|a_j|}`, the anchoring factor `(Q / w)^{a_j}` has
`Q / w ∈ [1/2, 2]` (`Q = w_in + L`, `|δ log (w_out/w_in)| ≤ 3 C' ε`); so the amplitude is
`≤ ε K₁ e^{-βΔ}`. Right slots symmetrically between `t₂` and `finish`, with
`z(finish) ≤ Kz ε` from the drift hypothesis. -/
/-- On an actual residual path with bounded end-weight ratio and the residual
below a multiple of the tolerance, trimmed by weight increments at least `Δ`
at both ends, the realized center of the residual layer passage lies in the
center set, the action length dominates a quarter of the weight increment, and
both layer amplitudes decay like `e^{-βΔ}`. Source: 10-terminal.tex:519-554. -/
theorem ly_phys_admitted (F : TerminalAnalyticFrame) (K : LyConst) (Kz : ℝ) (hKz : 0 < Kz)
    (hZc : 0 < K.Zc) (hYc : 0 < K.Yc) :
    ∃ K₁ β Cw₁ η₁ : ℝ, 0 < K₁ ∧ 0 < β ∧ 0 < Cw₁ ∧ 0 < η₁ ∧
      ∀ {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A} {ε : ℝ}
        (N : AnnulusData P ε), N.FitsFrame F → N.clockPower = 1 → N.statePower = 1 →
        0 < ε → ε ≤ η₁ →
        ∀ {ω₀ : Space N.factor.ordinaryCount}
          (W : LyRoom N.factor.field.value N.profiles.clockPower N.profiles.statePower ω₀ K)
          {V : PolynomialVectorField} {curve : ℝ → Plane} {start finish : ℝ},
          ResidualPath W.Rd V curve start finish →
          ‖N.factor.ordinary (A.parameter V) - ω₀‖ ≤ K.ρO →
          (∀ s ∈ Icc start finish, Cw₁ ≤ weightAt N V (curve s)) →
          weightHi N V curve start finish ≤ 9 * weightLo N V curve start finish →
          (∀ s ∈ Icc start finish, |W.Rd.zAt V curve start s| ≤ Kz * ε) →
          ∀ σ : Bool, (σ = true ↔ weightAt N V (curve start) < weightAt N V (curve finish)) →
          ∀ {t₁ t₂ Δ : ℝ}, start ≤ t₁ → t₁ < t₂ → t₂ ≤ finish → 0 ≤ Δ →
          Δ ≤ |weightAt N V (curve t₁) - weightAt N V (curve start)| →
          Δ ≤ |weightAt N V (curve finish) - weightAt N V (curve t₂)| →
          W.Rd.lyCenter σ V curve start t₁ t₂ ∈ W.centerSet ∧
            |weightAt N V (curve t₂) - weightAt N V (curve t₁)| ≤
              4 * W.Rd.lyLen V curve start t₁ t₂ ∧
            ‖W.Rd.lyLeftAmp (ampSign N V * sgnB σ) σ V curve start t₁ t₂‖ ≤
              K₁ * ε * Real.exp (-(β * Δ)) ∧
            ‖W.Rd.lyRightAmp (ampSign N V * sgnB σ) σ V curve start t₁ t₂‖ ≤
              K₁ * ε * Real.exp (-(β * Δ)) := by
  classical
  let amax : ℝ := ∑ q ∈ F.profilePowers, |((q.1 : ℚ) : ℝ)|
  let bmax : ℝ := ∑ q ∈ F.profilePowers, |((q.2 : ℚ) : ℝ)|
  let betaSet := F.profilePowers.filter (fun q : ℚ × ℚ => q.2 ≠ 0)
  let bmin : ℝ := if h : betaSet.Nonempty then
      (betaSet.image (fun q : ℚ × ℚ => |((q.2 : ℚ) : ℝ)|)).min' (h.image _)
    else 1
  let K₁ : ℝ := 4 * Real.exp 1 * Real.rpow 64 (amax + 1)
  let β : ℝ := bmin / 4
  let Cw₁ : ℝ := 2
  let η₁ : ℝ := min (1 / (64 * K.Cr * (bmax + 1) * (Kz + 1)))
      (min (K.Zc / Kz) (K.Yc / (4 * K.Cr)))
  have hAmaxNonneg : 0 ≤ amax := by dsimp [amax]; positivity
  have hBmaxNonneg : 0 ≤ bmax := by dsimp [bmax]; positivity
  have hβpos : 0 < bmin := by
    dsimp [bmin]
    split_ifs with h
    · rw [Finset.lt_min'_iff]
      intro y hy
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hy
      exact abs_pos.mpr (by exact_mod_cast (Finset.mem_filter.mp hq).2)
    · norm_num
  have hCrpos : 0 < K.Cr := lt_of_lt_of_le one_pos K.Cr_ge
  have hEtaPartPos : 0 < 1 / (64 * K.Cr * (bmax + 1) * (Kz + 1)) := by positivity
  have hEtaZPos : 0 < K.Zc / Kz := div_pos hZc hKz
  have hEtaYPos : 0 < K.Yc / (4 * K.Cr) := div_pos hYc (by positivity)
  have hη₁pos : 0 < η₁ := lt_min hEtaPartPos (lt_min hEtaZPos hEtaYPos)
  have hK₁pos : 0 < K₁ := by dsimp [K₁]; positivity
  refine ⟨K₁, β, Cw₁, η₁, hK₁pos, ?_, by norm_num [Cw₁], hη₁pos, ?_⟩
  · dsimp [β]
    positivity
  · intro d a A P ε N hfit hc hm hε hη ω₀ W V curve start finish hpath hOrd hClockLo
      hWeightRatio hZ σ hσ t₁ t₂ Δ hStart h12 hFinish hΔ hΔStart hΔFinish
    let Rd := W.Rd
    let wt : ℝ → ℝ := fun q => weightAt N V (curve q)
    let w : ℝ → ℝ := fun q => Rd.wAt V curve q
    let act : ℝ → ℝ := fun q => Rd.actInc V curve start q
    let low : ℝ → ℝ := fun q => act q - (1 / 2 : ℝ) * wt q
    have hProfile : ∀ j : Fin N.profiles.count,
        (N.profiles.clockPower j, N.profiles.statePower j) ∈ F.profilePowers := hfit.1.2
    have hAmax (j : Fin N.profiles.count) :
        |((N.profiles.clockPower j : ℚ) : ℝ)| ≤ amax := by
      dsimp [amax]
      calc
        |((N.profiles.clockPower j : ℚ) : ℝ)| =
            (fun q : ℚ × ℚ => |((q.1 : ℚ) : ℝ)|)
              (N.profiles.clockPower j, N.profiles.statePower j) := by simp
        _ ≤ ∑ q ∈ F.profilePowers, |((q.1 : ℚ) : ℝ)| :=
          Finset.single_le_sum (fun q hq => abs_nonneg ((q.1 : ℚ) : ℝ)) (hProfile j)
    have hBmax (j : Fin N.profiles.count) :
        |((N.profiles.statePower j : ℚ) : ℝ)| ≤ bmax := by
      dsimp [bmax]
      calc
        |((N.profiles.statePower j : ℚ) : ℝ)| =
            (fun q : ℚ × ℚ => |((q.2 : ℚ) : ℝ)|)
              (N.profiles.clockPower j, N.profiles.statePower j) := by simp
        _ ≤ ∑ q ∈ F.profilePowers, |((q.2 : ℚ) : ℝ)| :=
          Finset.single_le_sum (fun q hq => abs_nonneg ((q.2 : ℚ) : ℝ)) (hProfile j)
    have hbmin_le (j : Fin N.profiles.count) (hj : N.profiles.statePower j ≠ 0) :
        bmin ≤ |((N.profiles.statePower j : ℚ) : ℝ)| := by
      let q : ℚ × ℚ := (N.profiles.clockPower j, N.profiles.statePower j)
      have hq : q ∈ F.profilePowers := by simpa [q] using hProfile j
      have hq' : q ∈ betaSet := Finset.mem_filter.mpr ⟨hq, hj⟩
      dsimp [bmin]
      rw [dif_pos ⟨q, hq'⟩]
      exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨q, hq', by simp [q]⟩)
    have hOrdinary : ‖N.factor.ordinary (A.parameter V) - ω₀‖ ≤ K.ρO := hOrd
    have hD : 0 < (bmax + 1) * (Kz + 1) := by positivity
    have hEtaA : ε ≤ 1 / (64 * K.Cr * (bmax + 1) * (Kz + 1)) :=
      hη.trans (min_le_left _ _)
    have hEtaZ : ε ≤ K.Zc / Kz :=
      le_trans hη (le_trans (min_le_right _ _) (min_le_left _ _))
    have hEtaY : ε ≤ K.Yc / (4 * K.Cr) :=
      le_trans hη (le_trans (min_le_right _ _) (min_le_right _ _))
    have hCeps : K.Cr * ε ≤ 1 / (64 * (bmax + 1) * (Kz + 1)) := by
      calc
        K.Cr * ε ≤ K.Cr * (1 / (64 * K.Cr * (bmax + 1) * (Kz + 1))) :=
          mul_le_mul_of_nonneg_left hEtaA hCrpos.le
        _ = 1 / (64 * (bmax + 1) * (Kz + 1)) := by
          field_simp [ne_of_gt hCrpos, ne_of_gt hD]
          <;> ring
    have hCeps64 : K.Cr * ε ≤ 1 / 64 := by
      have hnonneg : 0 ≤ K.Cr * ε := mul_nonneg hCrpos.le hε.le
      have hBplus : 1 ≤ bmax + 1 := by linarith [hBmaxNonneg]
      have hKplus : 1 ≤ Kz + 1 := by linarith [hKz.le]
      have hDge : 1 ≤ (bmax + 1) * (Kz + 1) := by
        calc
          (1 : ℝ) = 1 * 1 := by ring
          _ ≤ (bmax + 1) * (Kz + 1) :=
            mul_le_mul hBplus hKplus (by norm_num) (by positivity)
      have hbound : (bmax + 1) * (Kz + 1) * (K.Cr * ε) ≤ 1 / 64 := by
        calc
          _ ≤ (bmax + 1) * (Kz + 1) *
              (1 / (64 * (bmax + 1) * (Kz + 1))) :=
                mul_le_mul_of_nonneg_left hCeps (by positivity)
          _ = 1 / 64 := by field_simp [ne_of_gt hD] <;> ring
      simpa only [one_mul] using (mul_le_mul_of_nonneg_right hDge hnonneg).trans hbound
    have hBzEps : bmax * Kz * ε ≤ 1 / 64 := by
      have hDge : bmax * Kz ≤ (bmax + 1) * (Kz + 1) := by
        nlinarith [hBmaxNonneg, hKz.le]
      have hmul := mul_le_mul_of_nonneg_right hDge hε.le
      have hscaled : (bmax + 1) * (Kz + 1) * ε ≤ 1 / 64 := by
        calc
          _ ≤ (bmax + 1) * (Kz + 1) *
              (1 / (64 * K.Cr * (bmax + 1) * (Kz + 1))) :=
                mul_le_mul_of_nonneg_left hEtaA (by positivity)
          _ = 1 / (64 * K.Cr) := by
            field_simp [ne_of_gt hD, ne_of_gt hCrpos] <;> ring
          _ ≤ 1 / 64 := by
            apply (div_le_div_iff₀ (by positivity) (by norm_num)).2
            nlinarith [K.Cr_ge]
      exact hmul.trans hscaled
    have hZeps : Kz * ε ≤ K.Zc := by
      calc
        Kz * ε ≤ Kz * (K.Zc / Kz) := mul_le_mul_of_nonneg_left hEtaZ hKz.le
        _ = K.Zc := by field_simp [hKz.ne']
    have hYeps : 4 * K.Cr * ε ≤ K.Yc := by
      calc
        4 * K.Cr * ε ≤ 4 * K.Cr * (K.Yc / (4 * K.Cr)) :=
          mul_le_mul_of_nonneg_left hEtaY (by positivity)
        _ = K.Yc := by field_simp [ne_of_gt hCrpos]
    have hStartFinish : start < finish :=
      lt_of_lt_of_le (lt_of_le_of_lt hStart h12) hFinish
    have hStartMem : start ∈ Icc start finish := left_mem_Icc.mpr hStartFinish.le
    have hFinishMem : finish ∈ Icc start finish := right_mem_Icc.mpr hStartFinish.le
    have ht₁ : t₁ ∈ Icc start finish := ⟨hStart, h12.le.trans hFinish⟩
    have ht₂ : t₂ ∈ Icc start finish := ⟨hStart.trans h12.le, hFinish⟩
    have hAmpNe : N.amplitude (A.parameter V) ≠ 0 := by
      have h := N.amplitude_nonzero
        (Fin.append (A.parameter V) (planeCoordinates (curve start))) (hpath.region start hStartMem)
      simpa [append_castAdd_param] using h
    have hAmpPos : 0 < |N.amplitude (A.parameter V)| := abs_pos.mpr hAmpNe
    have hWtPos (q : ℝ) (hq : q ∈ Icc start finish) : 0 < wt q := by
      change 0 < weightAt N V (curve q)
      rw [ly_weightAt_formula N V (curve q)]
      exact mul_pos hAmpPos (P.positive_clock _ (hpath.region q hq))
    let hwtPrime (q : ℝ) : ℝ :=
      |N.amplitude (A.parameter V)| *
        P.clockVelocity (Fin.append (A.parameter V) (planeCoordinates (curve q)))
    have hwtD (q : ℝ) (hq : q ∈ Icc start finish) : HasDerivAt wt (hwtPrime q) q := by
      have hclockD := (log_power_dynamics N hc hm V hpath.degree curve q
        (hpath.solution q hq) (hpath.region q hq)).1
      have hfun : wt = fun x => |N.amplitude (A.parameter V)| * clockAt P V (curve x) := by
        funext x
        exact ly_weightAt_formula N V (curve x)
      rw [hfun]
      simpa [hwtPrime, clockAt] using hclockD.const_mul (|N.amplitude (A.parameter V)|)
    have hwtPrimeNe (q : ℝ) (hq : q ∈ Icc start finish) : hwtPrime q ≠ 0 :=
      mul_ne_zero (ne_of_gt hAmpPos) (P.clock_nonzero _ (hpath.region q hq))
    have hzero : ∀ q ∈ Icc start finish,
        HasDerivAt (fun _ : ℝ => (0 : ℝ)) (0 * hwtPrime q) q := by
      intro q _
      simpa using hasDerivAt_const q (0 : ℝ)
    obtain ⟨_, hwtmono, _, _⟩ :=
      clock_reparam_Icc (θ := wt) (v := fun _ : ℝ => (0 : ℝ)) (θ' := hwtPrime)
        hStartFinish hwtD hwtPrimeNe hzero
    have hwtBetween (q : ℝ) (hq : q ∈ Icc start finish) :
        min (wt start) (wt finish) ≤ wt q ∧ wt q ≤ max (wt start) (wt finish) := by
      rcases hwtmono with hmono | hanti
      · have hleft : wt start ≤ wt q := by
          rcases eq_or_lt_of_le hq.1 with rfl | hlt
          · exact le_rfl
          · exact (hmono hStartMem hq hlt).le
        have hright : wt q ≤ wt finish := by
          rcases eq_or_lt_of_le hq.2 with rfl | hlt
          · exact le_rfl
          · exact (hmono hq hFinishMem hlt).le
        exact ⟨(min_le_left _ _).trans hleft, hright.trans (le_max_right _ _)⟩
      · have hleft : wt q ≤ wt start := by
          rcases eq_or_lt_of_le hq.1 with rfl | hlt
          · exact le_rfl
          · exact (hanti hStartMem hq hlt).le
        have hright : wt finish ≤ wt q := by
          rcases eq_or_lt_of_le hq.2 with rfl | hlt
          · exact le_rfl
          · exact (hanti hq hFinishMem hlt).le
        exact ⟨(min_le_right _ _).trans hright, hleft.trans (le_max_left _ _)⟩
    have hLoPos : 0 < min (wt start) (wt finish) := by
      exact lt_min (hWtPos start hStartMem) (hWtPos finish hFinishMem)
    have hWeightPair (q r : ℝ) (hq : q ∈ Icc start finish)
        (hr : r ∈ Icc start finish) : wt q ≤ 9 * wt r := by
      have hqhi := (hwtBetween q hq).2
      have hrlo := (hwtBetween r hr).1
      have hratio := hWeightRatio
      have hhi : max (wt start) (wt finish) ≤
          9 * min (wt start) (wt finish) := by simpa [weightHi, weightLo, wt] using hratio
      have h := calc wt q ≤ max (wt start) (wt finish) := hqhi
        _ ≤ 9 * min (wt start) (wt finish) := hhi
        _ ≤ 9 * wt r := mul_le_mul_of_nonneg_left hrlo (by norm_num)
      exact h
    have hweightRatio10 (q r : ℝ) (hq : q ∈ Icc start finish)
        (hr : r ∈ Icc start finish) : wt q / wt r ≤ 9 := by
      apply (div_le_iff₀ (hWtPos r hr)).2
      exact hWeightPair q r hq hr
    have hσorient : (σ = true ∧ wt start < wt finish) ∨
        (σ = false ∧ wt finish < wt start) := by
      by_cases hσb : σ
      · left
        exact ⟨hσb, hσ.mp hσb⟩
      · right
        have hnot : ¬ wt start < wt finish := by
          intro hlt
          have := hσ.mpr hlt
          exact hσb this
        rcases hwtmono with hmwt | hanti
        · have hlt := hmwt hStartMem hFinishMem hStartFinish
          exact (hnot hlt).elim
        · exact ⟨(Bool.eq_false_iff.mpr hσb), hanti hStartMem hFinishMem hStartFinish⟩
    have hwtPrimeSign (q : ℝ) (hq : q ∈ Ioo start finish) :
        (if σ then 0 < hwtPrime q else hwtPrime q < 0) := by
      have hqI : q ∈ Icc start finish := ⟨hq.1.le, hq.2.le⟩
      have hacc := ly_accPt_Icc hq.1 hq.2
      rcases hwtmono with hmwt | hanti
      · have hnonneg := (hwtD q hqI).hasDerivWithinAt.nonneg_of_monotoneOn hacc hmwt.monotoneOn
        have hne := hwtPrimeNe q hqI
        have hpos : 0 < hwtPrime q := lt_of_le_of_ne hnonneg (Ne.symm hne)
        rcases hσorient with ⟨htrue, _⟩ | ⟨_, hgt⟩
        · simpa [htrue] using hpos
        · have hlt := hmwt hStartMem hFinishMem hStartFinish
          linarith
      · have hnonpos := (hwtD q hqI).hasDerivWithinAt.nonpos_of_antitoneOn hacc hanti.antitoneOn
        have hne := hwtPrimeNe q hqI
        have hneg : hwtPrime q < 0 := by rcases lt_or_gt_of_ne hne with h | h <;> linarith [hnonpos]
        rcases hσorient with ⟨_, hlt⟩ | ⟨hfalse, _⟩
        · have hgt := hanti hStartMem hFinishMem hStartFinish
          linarith
        · simpa [hfalse] using hneg
    let H : ℝ → ℝ := fun q => (Rd.pot (zeroProfA (argAt N V curve q))).re
    let sh : ℝ → ℝ := fun q => (Rd.shift (argAt N V curve q)).re
    have hprofC (q : ℝ) : argProfC (argAt N V curve q) =
        complexify (N.profiles.value (A.parameter V)
          (chartAlong P V curve q).1 (chartAlong P V curve q).2) := by
      ext j
      simp [argAt, annArgC, argProfC, mkArg, complexify]
    have hprofNorm (q : ℝ) (hq : q ∈ Icc start finish) :
        ‖argProfC (argAt N V curve q)‖ < ε := by
      rw [hprofC, norm_complexify]
      obtain ⟨hX, -, -⟩ := N.bounds _ (hpath.region q hq)
      exact (pi_norm_lt_iff hε).2 fun j => by
        rw [Real.norm_eq_abs]
        simpa [chartAlong, append_castAdd_param] using hX j
    have hOrdArg (q : ℝ) : argOrdC (argAt N V curve q) =
        complexify (N.factor.ordinary (A.parameter V)) := by
      dsimp [argAt, annArgC]
      rw [ly_complexify_mkArg, ordA_mkArgC]
    have hOrd (q : ℝ) : argOrdC (zeroProfA (argAt N V curve q)) =
        complexify (N.factor.ordinary (A.parameter V)) := by
      rw [zeroProfA, ordA_mkArgC, hOrdArg]
    have hProfZero (q : ℝ) : argProfC (zeroProfA (argAt N V curve q)) = 0 := by
      rw [zeroProfA, profA_mkArgC]
    have hHsame (q r : ℝ) : H q = H r := by
      apply congrArg Complex.re
      exact Rd.pot_read (zeroProfA (argAt N V curve q))
        (zeroProfA (argAt N V curve r)) (by rw [hOrd q, hOrd r])
        (by rw [hProfZero q, hProfZero r])
    have hshiftClose (q : ℝ) (hq : q ∈ Icc start finish) :
        |sh q - 1| ≤ K.Cr * ε := by
      have hnear := Rd.shift_lin (argAt N V curve q) (hpath.box q hq)
      have hnear' : ‖Rd.shift (argAt N V curve q) - 1‖ ≤ K.Cr * ε :=
        hnear.trans (mul_le_mul_of_nonneg_left (hprofNorm q hq).le hCrpos.le)
      calc
        |sh q - 1| = |(Rd.shift (argAt N V curve q) - 1).re| := by simp [sh]
        _ ≤ ‖Rd.shift (argAt N V curve q) - 1‖ := Complex.abs_re_le_norm _
        _ ≤ K.Cr * ε := hnear'
    have hshBounds (q : ℝ) (hq : q ∈ Icc start finish) :
        63 / 64 ≤ sh q ∧ sh q ≤ 65 / 64 := by
      have hb := abs_le.mp (hshiftClose q hq)
      constructor <;> linarith [hCeps64]
    have hshPos (q : ℝ) (hq : q ∈ Icc start finish) : 0 < sh q :=
      lt_of_lt_of_le (by norm_num) (hshBounds q hq).1
    have hHNear (q : ℝ) (hq : q ∈ Icc start finish) : |H q - 1| ≤ 1 / 2 := by
      have hbox := hpath.box q hq
      have hzbox : zeroProfA (argAt N V curve q) ∈ baseBoxC (complexify ω₀) K.ρ₁ := by
        exact zeroProfA_mem (lt_of_le_of_lt (norm_nonneg _) hbox.1) hbox
      have hbase := Rd.base_eq (argAt N V curve q) hbox
      have hdiag := Rd.diag_near (zeroProfA (argAt N V curve q)) hzbox
      have hre : (Rd.pot (zeroProfA (argAt N V curve q)) - 1).re = H q - 1 := by
        simp [H, Complex.sub_re]
      rw [← hre, hbase]
      exact (Complex.abs_re_le_norm _).trans hdiag
    have hHPos (q : ℝ) (hq : q ∈ Icc start finish) : 0 < H q := by
      have hb := abs_le.mp (hHNear q hq)
      linarith
    have hwFormula (q : ℝ) : w q = wt q * H q * sh q := by
      dsimp [w, wt, AnnularResidual.wAt, H, sh, weightAt, logPowerWeight, clockAt, chartAlong]
      rw [append_castAdd_param]
    have hwPos (q : ℝ) (hq : q ∈ Icc start finish) : 0 < w q := by
      rw [hwFormula q]
      exact mul_pos (mul_pos (hWtPos q hq) (hHPos q hq)) (hshPos q hq)
    have hwRatio (q r : ℝ) (hq : q ∈ Icc start finish)
        (hr : r ∈ Icc start finish) :
        w q / w r = (wt q / wt r) * (sh q / sh r) := by
      rw [hwFormula q, hwFormula r, hHsame q r]
      field_simp [ne_of_gt (hWtPos q hq), ne_of_gt (hWtPos r hr),
        ne_of_gt (hHPos q hq), ne_of_gt (hHPos r hr),
        ne_of_gt (hshPos q hq), ne_of_gt (hshPos r hr)]
      <;> ring
    have hwtRatioLower (q r : ℝ) (hq : q ∈ Icc start finish)
        (hr : r ∈ Icc start finish) : 1 / 9 ≤ wt q / wt r := by
      apply (le_div_iff₀ (hWtPos r hr)).2
      have hpair := hWeightPair r q hr hq
      calc
        (1 / 9 : ℝ) * wt r ≤ (1 / 9 : ℝ) * (9 * wt q) :=
          mul_le_mul_of_nonneg_left hpair (by norm_num)
        _ = wt q := by ring
    have hshRatioUpper (q r : ℝ) (hq : q ∈ Icc start finish)
        (hr : r ∈ Icc start finish) : sh q / sh r ≤ 65 / 63 := by
      apply (div_le_iff₀ (hshPos r hr)).2
      have hq' := (hshBounds q hq).2
      have hr' := (hshBounds r hr).1
      calc
        sh q ≤ 65 / 64 := hq'
        _ = (65 / 63 : ℝ) * (63 / 64) := by norm_num
        _ ≤ (65 / 63 : ℝ) * sh r :=
          mul_le_mul_of_nonneg_left hr' (by norm_num)
    have hshRatioLower (q r : ℝ) (hq : q ∈ Icc start finish)
        (hr : r ∈ Icc start finish) : 63 / 65 ≤ sh q / sh r := by
      apply (le_div_iff₀ (hshPos r hr)).2
      have hq' := (hshBounds q hq).1
      have hr' := (hshBounds r hr).2
      calc
        (63 / 65 : ℝ) * sh r ≤ (63 / 65 : ℝ) * (65 / 64) :=
          mul_le_mul_of_nonneg_left hr' (by norm_num)
        _ = 63 / 64 := by norm_num
        _ ≤ sh q := hq'
    have hwRatioBounds (q r : ℝ) (hq : q ∈ Icc start finish)
        (hr : r ∈ Icc start finish) : 1 / 10 ≤ w q / w r ∧ w q / w r ≤ 10 := by
      rw [hwRatio q r hq hr]
      constructor
      · have h1 := hwtRatioLower q r hq hr
        have h2 := hshRatioLower q r hq hr
        calc
          (1 / 10 : ℝ) ≤ (1 / 9) * (63 / 65) := by norm_num
          _ ≤ (wt q / wt r) * (sh q / sh r) :=
            mul_le_mul h1 h2 (by norm_num) (le_of_lt (div_pos (hWtPos q hq) (hWtPos r hr)))
      · have h1 := hweightRatio10 q r hq hr
        have h2 := hshRatioUpper q r hq hr
        calc
          (wt q / wt r) * (sh q / sh r) ≤ 9 * (65 / 63) :=
            mul_le_mul h1 h2 (le_of_lt (div_pos (hshPos q hq) (hshPos r hr))) (by norm_num)
          _ ≤ 10 := by norm_num
    have hRatioABound (q : ℝ) (hq : q ∈ Icc start finish) :
        |Rd.gammaAt V curve q / w q| ≤ K.Cr * ε := by
      calc
        |Rd.gammaAt V curve q / w q| =
            |(ratioA Rd.pot Rd.rest Rd.shift (argAt N V curve q)).re| := by
              exact (congrArg abs (ly_phys_ratioA_eq Rd hpath hq)).symm
        _ ≤ ‖ratioA Rd.pot Rd.rest Rd.shift (argAt N V curve q)‖ :=
          Complex.abs_re_le_norm _
        _ ≤ K.Cr * ‖argProfC (argAt N V curve q)‖ :=
          Rd.ratio_size (argAt N V curve q) (hpath.box q hq)
        _ ≤ K.Cr * ε := mul_le_mul_of_nonneg_left (hprofNorm q hq).le hCrpos.le
    have hDeltaSmall (q : ℝ) (hq : q ∈ Icc start finish) :
        |Rd.gammaAt V curve q / w q| ≤ 1 / 64 :=
      (hRatioABound q hq).trans hCeps64
    have hdiagBounds (q : ℝ) (hq : q ∈ Icc start finish) :
        1 / 2 ≤ diagRe N V curve q ∧ diagRe N V curve q ≤ 3 / 2 := by
      have hnear := Rd.diag_near (argAt N V curve q) (hpath.box q hq)
      have hdiff : |diagRe N V curve q - 1| ≤ 1 / 2 := by
        calc
          |diagRe N V curve q - 1| =
              |(diagInput N.factor.field.value N.profiles.statePower
                (argAt N V curve q) - 1).re| := by simp [diagRe]
          _ ≤ ‖diagInput N.factor.field.value N.profiles.statePower
                (argAt N V curve q) - 1‖ := Complex.abs_re_le_norm _
          _ ≤ 1 / 2 := hnear
      have hb := abs_le.mp hdiff
      exact ⟨by linarith, by linarith⟩
    have hActD (q : ℝ) (hq : q ∈ Icc start finish) :
        HasDerivAt act (hwtPrime q * diagRe N V curve q) q := by
      obtain ⟨w', hwd, -, hAction⟩ := Rd.action_deriv hc hm hpath q hq
      have hγ := Rd.gamma_const hc hm hpath start hStartMem q hq
      have hratio := ly_phys_ratioA_eq Rd hpath hq
      have hrel : w' + Rd.gammaAt V curve start * (w' / w q) =
          hwtPrime q * diagRe N V curve q := by
        calc
          w' + Rd.gammaAt V curve start * (w' / w q) =
              w' * (1 + Rd.gammaAt V curve start / w q) := by ring
          _ = w' * (1 + (ratioA Rd.pot Rd.rest Rd.shift
              (argAt N V curve q)).re) := by rw [hγ, ← hratio]
          _ = hwtPrime q * diagRe N V curve q := by
            simpa [hwtPrime, diagRe] using hAction
      have hstartPos : 0 < w start := hwPos start hStartMem
      have hlog0 := (hwd.div_const (w start)).log
        (div_pos (hwPos q hq) hstartPos).ne'
      have hlog : HasDerivAt (fun x => Real.log (w x / w start)) (w' / w q) q := by
        apply hlog0.congr_deriv
        dsimp [w]
        have hstartPos' : 0 < Rd.wAt V curve start := by simpa [w] using hstartPos
        have hqPos' : 0 < Rd.wAt V curve q := by simpa [w] using hwPos q hq
        field_simp [hstartPos'.ne', hqPos'.ne'] <;> ring
      have hraw : HasDerivAt
          (fun x => w x - w start + Rd.gammaAt V curve start * Real.log (w x / w start))
          (w' + Rd.gammaAt V curve start * (w' / w q)) q := by
        have hraw0 := (hwd.sub_const (w start)).add
          (hlog.const_mul (Rd.gammaAt V curve start))
        exact hraw0
      have hder := hraw.congr_deriv hrel
      simpa [act, AnnularResidual.actInc, w] using hder
    have hlowD (q : ℝ) (hq : q ∈ Icc start finish) :
        HasDerivAt low (hwtPrime q * (diagRe N V curve q - 1 / 2)) q := by
      have h := (hActD q hq).sub ((hwtD q hq).const_mul (1 / 2 : ℝ))
      have hderiv : hwtPrime q * diagRe N V curve q -
          (1 / 2 : ℝ) * hwtPrime q =
            hwtPrime q * (diagRe N V curve q - 1 / 2) := by ring
      have h' := h.congr_deriv hderiv
      have hfun : low = act - (fun x => (1 / 2 : ℝ) * wt x) := by
        funext x
        rfl
      rw [hfun]
      exact h'
    have hlowCont : ContinuousOn low (Icc start finish) := by
      intro q hq
      exact (hlowD q hq).continuousAt.continuousWithinAt
    have hlowDiff : DifferentiableOn ℝ low (interior (Icc start finish)) := by
      intro q hq
      have hqI : q ∈ Icc start finish := by
        have hq' : q ∈ Ioo start finish := by simpa [interior_Icc] using hq
        exact ⟨hq'.1.le, hq'.2.le⟩
      exact (hlowD q hqI).differentiableAt.differentiableWithinAt
    have hlowForward : σ = true → MonotoneOn low (Icc start finish) := by
      intro hσtrue
      apply monotoneOn_of_deriv_nonneg (convex_Icc start finish) hlowCont hlowDiff
      intro q hq
      have hq' : q ∈ Ioo start finish := by simpa [interior_Icc] using hq
      have hqI : q ∈ Icc start finish := ⟨hq'.1.le, hq'.2.le⟩
      rw [(hlowD q hqI).deriv]
      have hprime := hwtPrimeSign q hq'
      simp [hσtrue] at hprime
      have hd := (hdiagBounds q hqI).1
      exact mul_nonneg hprime.le (by linarith)
    have hlowBackward : σ = false → AntitoneOn low (Icc start finish) := by
      intro hσfalse
      apply antitoneOn_of_deriv_nonpos (convex_Icc start finish) hlowCont hlowDiff
      intro q hq
      have hq' : q ∈ Ioo start finish := by simpa [interior_Icc] using hq
      have hqI : q ∈ Icc start finish := ⟨hq'.1.le, hq'.2.le⟩
      rw [(hlowD q hqI).deriv]
      have hprime := hwtPrimeSign q hq'
      simp [hσfalse] at hprime
      have hd := (hdiagBounds q hqI).1
      exact mul_nonpos_of_nonpos_of_nonneg hprime.le (by linarith)
    have hwCont : ContinuousOn w (Icc start finish) := by
      intro q hq
      obtain ⟨wp, hwd, -, -⟩ := Rd.action_deriv hc hm hpath q hq
      exact hwd.continuousAt.continuousWithinAt
    have hwForward : σ = true → StrictMonoOn w (Icc start finish) := by
      intro hσtrue
      apply strictMonoOn_of_deriv_pos (convex_Icc start finish) hwCont
      intro q hq
      have hq' : q ∈ Ioo start finish := by simpa [interior_Icc] using hq
      have hqI : q ∈ Icc start finish := ⟨hq'.1.le, hq'.2.le⟩
      obtain ⟨wp, hwd, -, hAction⟩ := Rd.action_deriv hc hm hpath q hqI
      have hratio := ly_phys_ratioA_eq Rd hpath hqI
      have hnear : |(ratioA Rd.pot Rd.rest Rd.shift (argAt N V curve q)).re| ≤ 1 / 64 := by
        calc
          |(ratioA Rd.pot Rd.rest Rd.shift (argAt N V curve q)).re| =
              |Rd.gammaAt V curve q / w q| := congrArg abs hratio
          _ ≤ 1 / 64 := hDeltaSmall q hqI
      have hfac : 0 < 1 + (ratioA Rd.pot Rd.rest Rd.shift (argAt N V curve q)).re := by
        have hb := abs_le.mp hnear
        have hlow : (63 / 64 : ℝ) ≤
            1 + (ratioA Rd.pot Rd.rest Rd.shift (argAt N V curve q)).re := by
          linarith only [hb.1]
        exact lt_of_lt_of_le (by norm_num) hlow
      have hwtp := hwtPrimeSign q hq'
      simp [hσtrue] at hwtp
      have hdiag : 0 < diagRe N V curve q := by linarith [(hdiagBounds q hqI).1]
      have hrhs : 0 < hwtPrime q * diagRe N V curve q := mul_pos hwtp hdiag
      have hwp : 0 < wp := by
        by_contra hn
        have hle : wp ≤ 0 := le_of_not_gt hn
        have hleft : wp * (1 + (ratioA Rd.pot Rd.rest Rd.shift
            (argAt N V curve q)).re) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle hfac.le
        rw [hAction] at hleft
        linarith only [hleft, hrhs]
      rw [hwd.deriv]
      exact hwp
    have hwBackward : σ = false → StrictAntiOn w (Icc start finish) := by
      intro hσfalse
      apply strictAntiOn_of_deriv_neg (convex_Icc start finish) hwCont
      intro q hq
      have hq' : q ∈ Ioo start finish := by simpa [interior_Icc] using hq
      have hqI : q ∈ Icc start finish := ⟨hq'.1.le, hq'.2.le⟩
      obtain ⟨wp, hwd, -, hAction⟩ := Rd.action_deriv hc hm hpath q hqI
      have hratio := ly_phys_ratioA_eq Rd hpath hqI
      have hnear : |(ratioA Rd.pot Rd.rest Rd.shift (argAt N V curve q)).re| ≤ 1 / 64 := by
        calc
          |(ratioA Rd.pot Rd.rest Rd.shift (argAt N V curve q)).re| =
              |Rd.gammaAt V curve q / w q| := congrArg abs hratio
          _ ≤ 1 / 64 := hDeltaSmall q hqI
      have hfac : 0 < 1 + (ratioA Rd.pot Rd.rest Rd.shift (argAt N V curve q)).re := by
        have hb := abs_le.mp hnear
        have hlow : (63 / 64 : ℝ) ≤
            1 + (ratioA Rd.pot Rd.rest Rd.shift (argAt N V curve q)).re := by
          linarith only [hb.1]
        exact lt_of_lt_of_le (by norm_num) hlow
      have hwtp := hwtPrimeSign q hq'
      simp [hσfalse] at hwtp
      have hdiag : 0 < diagRe N V curve q := by linarith [(hdiagBounds q hqI).1]
      have hrhs : hwtPrime q * diagRe N V curve q < 0 := mul_neg_of_neg_of_pos hwtp hdiag
      have hwp : wp < 0 := by
        by_contra hn
        have hle : 0 ≤ wp := le_of_not_gt hn
        have hleft : 0 ≤ wp * (1 + (ratioA Rd.pot Rd.rest Rd.shift
            (argAt N V curve q)).re) := mul_nonneg hle hfac.le
        rw [hAction] at hleft
        linarith only [hleft, hrhs]
      rw [hwd.deriv]
      exact hwp
    have hwOrient : (σ = true ∧ StrictMonoOn w (Icc start finish)) ∨
        (σ = false ∧ StrictAntiOn w (Icc start finish)) := by
      cases σ with
      | false => exact Or.inr ⟨rfl, hwBackward rfl⟩
      | true => exact Or.inl ⟨rfl, hwForward rfl⟩
    have hwtOrient : (σ = true ∧ StrictMonoOn wt (Icc start finish)) ∨
        (σ = false ∧ StrictAntiOn wt (Icc start finish)) := by
      rcases hσorient with ⟨hσtrue, hlt⟩ | ⟨hσfalse, hgt⟩
      · rcases hwtmono with hmwt | hanti
        · exact Or.inl ⟨hσtrue, hmwt⟩
        · have hrev := hanti hStartMem hFinishMem hStartFinish
          linarith
      · rcases hwtmono with hmwt | hanti
        · have hrev := hmwt hStartMem hFinishMem hStartFinish
          linarith
        · exact Or.inr ⟨hσfalse, hanti⟩
    have hActOrder (x y : ℝ) (hx : x ∈ Icc start finish)
        (hy : y ∈ Icc start finish) (hxy : x ≤ y) :
        (σ = true → act x ≤ act y) ∧ (σ = false → act y ≤ act x) := by
      constructor
      · intro hσtrue
        have hlow := (hlowForward hσtrue) hx hy hxy
        have hwt' : wt x ≤ wt y := by
          rcases hwtOrient with ⟨h, hmwt⟩ | ⟨h, ha⟩
          · exact hmwt.monotoneOn hx hy hxy
          · cases (hσtrue.symm.trans h)
        dsimp [low] at hlow
        linarith
      · intro hσfalse
        have hlow := (hlowBackward hσfalse) hx hy hxy
        have hwt' : wt y ≤ wt x := by
          rcases hwtOrient with ⟨h, hmwt⟩ | ⟨h, ha⟩
          · cases (hσfalse.symm.trans h)
          · exact ha.antitoneOn hx hy hxy
        dsimp [low] at hlow
        linarith
    have hActWeightLower (x y : ℝ) (hx : x ∈ Icc start finish)
        (hy : y ∈ Icc start finish) (hxy : x ≤ y) :
        |wt y - wt x| / 2 ≤ |act y - act x| := by
      by_cases heq : x = y
      · subst y
        simp
      · have hxy' : x < y := lt_of_le_of_ne hxy (by
          intro hyx
          exact heq hyx)
        rcases hwtOrient with ⟨hσtrue, hmwt⟩ | ⟨hσfalse, hanti⟩
        · have hwt' := hmwt.monotoneOn hx hy hxy
          have hlow := (hlowForward hσtrue) hx hy hxy
          have hact' : 0 ≤ act y - act x := by
            dsimp [low] at hlow
            nlinarith
          rw [abs_of_nonneg (sub_nonneg.mpr hwt'), abs_of_nonneg hact']
          dsimp [low] at hlow
          nlinarith
        · have hwt' := hanti.antitoneOn hx hy hxy
          have hlow := (hlowBackward hσfalse) hx hy hxy
          have hact' : act y - act x ≤ 0 := by
            dsimp [low] at hlow
            nlinarith
          rw [abs_of_nonpos (sub_nonpos.mpr hwt'), abs_of_nonpos hact']
          dsimp [low] at hlow
          nlinarith
    have hwtStrictDir : (σ = true ∧ wt t₁ < wt t₂) ∨
        (σ = false ∧ wt t₂ < wt t₁) := by
      rcases hwtOrient with ⟨hσtrue, hmwt⟩ | ⟨hσfalse, hanti⟩
      · exact Or.inl ⟨hσtrue, hmwt ht₁ ht₂ h12⟩
      · exact Or.inr ⟨hσfalse, hanti ht₁ ht₂ h12⟩
    have hactStrictDir : (σ = true ∧ act t₁ < act t₂) ∨
        (σ = false ∧ act t₂ < act t₁) := by
      rcases hwtStrictDir with ⟨hσtrue, hwtlt⟩ | ⟨hσfalse, hwtlt⟩
      · left
        have hlow := (hlowForward hσtrue) ht₁ ht₂ h12.le
        have hactNonneg : act t₁ ≤ act t₂ := by dsimp [low] at hlow; nlinarith
        have hstrict : act t₁ ≠ act t₂ := by
          intro heq
          have hzero : |act t₂ - act t₁| = 0 := by rw [heq]; simp
          have hlower := hActWeightLower t₁ t₂ ht₁ ht₂ h12.le
          have hpos : 0 < |wt t₂ - wt t₁| :=
            abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hwtlt.ne))
          rw [hzero] at hlower
          nlinarith [hlower, hpos]
        exact ⟨hσtrue, lt_of_le_of_ne hactNonneg (by
          intro hreverse
          exact hstrict hreverse)⟩
      · right
        have hlow := (hlowBackward hσfalse) ht₁ ht₂ h12.le
        have hactNonneg : act t₂ ≤ act t₁ := by dsimp [low] at hlow; nlinarith
        have hstrict : act t₂ ≠ act t₁ := by
          intro heq
          have hzero : |act t₂ - act t₁| = 0 := by rw [heq]; simp
          have hlower := hActWeightLower t₁ t₂ ht₁ ht₂ h12.le
          have hpos : 0 < |wt t₂ - wt t₁| :=
            abs_pos.mpr (sub_ne_zero.mpr hwtlt.ne)
          rw [hzero] at hlower
          nlinarith [hlower, hpos]
        exact ⟨hσfalse, lt_of_le_of_ne hactNonneg (by
          intro hreverse
          exact hstrict hreverse)⟩
    have hTrimStart : Δ / 2 ≤ |act t₁ - act start| := by
      have hlower := hActWeightLower start t₁ hStartMem ht₁ hStart
      nlinarith [hlower, hΔStart]
    have hTrimFinish : Δ / 2 ≤ |act finish - act t₂| := by
      have hlower := hActWeightLower t₂ finish ht₂ hFinishMem hFinish
      nlinarith [hlower, hΔFinish]
    have hActEndpointOrder :
        (σ = true → act start ≤ act t₁ ∧ act t₂ ≤ act finish) ∧
        (σ = false → act t₁ ≤ act start ∧ act finish ≤ act t₂) := by
      constructor
      · intro hσtrue
        obtain ⟨h1, h2⟩ := hActOrder start t₁ hStartMem ht₁ hStart
        obtain ⟨h3, h4⟩ := hActOrder t₂ finish ht₂ hFinishMem hFinish
        exact ⟨h1 hσtrue, h3 hσtrue⟩
      · intro hσfalse
        obtain ⟨h1, h2⟩ := hActOrder start t₁ hStartMem ht₁ hStart
        obtain ⟨h3, h4⟩ := hActOrder t₂ finish ht₂ hFinishMem hFinish
        exact ⟨h2 hσfalse, h4 hσfalse⟩
    let κ : ℝ := ampSign N V
    let aExp (j : Fin N.profiles.count) : ℝ :=
      ((N.profiles.clockPower j : ℚ) : ℝ)
    let bExp (j : Fin N.profiles.count) : ℝ :=
      ((N.profiles.statePower j : ℚ) : ℝ)
    have hκabs : |κ| = 1 := by
      dsimp [κ, ampSign]
      split_ifs <;> norm_num
    have hsgnSq : sgnB σ * sgnB σ = 1 := Hilbert16.BoxKernels.sgnB_sq σ
    have hsgnAbs : |sgnB σ| = 1 := by cases σ <;> simp [sgnB]
    have hActStartZero : act start = 0 := by
      simp [act, AnnularResidual.actInc, w, (hwPos start hStartMem).ne']
    have hSlotAtBound (q : ℝ) (hq : q ∈ Icc start finish)
        (j : Fin N.profiles.count) :
        |Rd.slotAt V curve q j| ≤ ε * Real.rpow 2 |aExp j| := by
      have hvalue : |N.profiles.value (A.parameter V)
          (chartAlong P V curve q).1 (chartAlong P V curve q).2 j| < ε := by
        obtain ⟨hX, -, -⟩ := N.bounds _ (hpath.region q hq)
        simpa [chartAlong, append_castAdd_param] using hX j
      have hslot := ly_phys_slot_value Rd hpath hq j
      rw [hslot, abs_mul]
      have hpow : |Real.rpow (Rd.shift (argAt N V curve q)).re (aExp j)| ≤
          Real.rpow 2 |aExp j| := by
        apply ly_rpow_abs_bound (R := 2) (by norm_num)
        · have h : (63 / 64 : ℝ) ≤ (Rd.shift (argAt N V curve q)).re := by
            simpa [sh] using (hshBounds q hq).1
          have hhalf : (2 : ℝ)⁻¹ ≤ 63 / 64 := by norm_num
          exact hhalf.trans h
        · have h : (Rd.shift (argAt N V curve q)).re ≤ 65 / 64 := by
            simpa [sh] using (hshBounds q hq).2
          have hupper : (65 / 64 : ℝ) ≤ 2 := by norm_num
          exact h.trans hupper
      exact mul_le_mul hvalue.le hpow (abs_nonneg _) hε.le
    have hSlotScaleNonneg (j : Fin N.profiles.count) :
        0 ≤ ε * Real.rpow 2 |aExp j| :=
      mul_nonneg hε.le (Real.rpow_nonneg (by norm_num) _)
    have hAmplitudeScaleNonneg (j : Fin N.profiles.count) :
        0 ≤ ε * Real.rpow 2 |aExp j| * Real.rpow 10 |aExp j| := by
      exact mul_nonneg (mul_nonneg hε.le (Real.rpow_nonneg (by norm_num) _))
        (Real.rpow_nonneg (by norm_num) _)
    have hLeftRslotFormula (j : Fin N.profiles.count) :
        Rd.rslotAt V curve start t₁ j = Rd.slotAt V curve start j *
          Real.rpow (w t₁ / w start) (aExp j) *
          Real.exp (κ * bExp j * act t₁) := by
      rw [AnnularResidual.rslotAt,
        ly_phys_slot_ratio Rd hpath ht₁ hStartMem j]
      have hz : Real.log (chartAlong P V curve t₁).2 -
          Real.log (chartAlong P V curve start).2 - Rd.zAt V curve start t₁ =
          κ * act t₁ := by
        dsimp [κ, act, AnnularResidual.zAt, AnnularResidual.actInc, w]
        ring
      have harg : bExp j * (Real.log (chartAlong P V curve t₁).2 -
          Real.log (chartAlong P V curve start).2) -
          ((N.profiles.statePower j : ℚ) : ℝ) * Rd.zAt V curve start t₁ =
          κ * bExp j * act t₁ := by
        calc
          _ = bExp j * (Real.log (chartAlong P V curve t₁).2 -
              Real.log (chartAlong P V curve start).2 - Rd.zAt V curve start t₁) := by
                dsimp [bExp]
                ring
          _ = bExp j * (κ * act t₁) := by rw [hz]
          _ = κ * bExp j * act t₁ := by ring
      calc
        _ = Rd.slotAt V curve start j * Real.rpow (w t₁ / w start) (aExp j) *
            (Real.exp (((N.profiles.statePower j : ℚ) : ℝ) *
              (Real.log (chartAlong P V curve t₁).2 -
                Real.log (chartAlong P V curve start).2)) *
              Real.exp (-((N.profiles.statePower j : ℚ) : ℝ) * Rd.zAt V curve start t₁)) := by ring
        _ = Rd.slotAt V curve start j * Real.rpow (w t₁ / w start) (aExp j) *
            Real.exp (bExp j * (Real.log (chartAlong P V curve t₁).2 -
              Real.log (chartAlong P V curve start).2) -
              ((N.profiles.statePower j : ℚ) : ℝ) * Rd.zAt V curve start t₁) := by
                rw [← Real.exp_add]
                congr 2
                ring
        _ = Rd.slotAt V curve start j * Real.rpow (w t₁ / w start) (aExp j) *
            Real.exp (κ * bExp j * act t₁) := by rw [harg]
        _ = _ := by ring
    have hRightRslotFormula (j : Fin N.profiles.count) :
        Rd.rslotAt V curve start t₂ j = Rd.slotAt V curve finish j *
          Real.rpow (w t₂ / w finish) (aExp j) *
          Real.exp (κ * bExp j * (act t₂ - act finish) -
            bExp j * Rd.zAt V curve start finish) := by
      rw [AnnularResidual.rslotAt,
        ly_phys_slot_ratio Rd hpath ht₂ hFinishMem j]
      have hz : Real.log (chartAlong P V curve t₂).2 -
          Real.log (chartAlong P V curve finish).2 - Rd.zAt V curve start t₂ =
          κ * (act t₂ - act finish) - Rd.zAt V curve start finish := by
        dsimp [κ, act, AnnularResidual.zAt, AnnularResidual.actInc, w]
        ring
      have harg : bExp j * (Real.log (chartAlong P V curve t₂).2 -
          Real.log (chartAlong P V curve finish).2) -
          ((N.profiles.statePower j : ℚ) : ℝ) * Rd.zAt V curve start t₂ =
          κ * bExp j * (act t₂ - act finish) -
            bExp j * Rd.zAt V curve start finish := by
        calc
          _ = bExp j * (Real.log (chartAlong P V curve t₂).2 -
              Real.log (chartAlong P V curve finish).2 - Rd.zAt V curve start t₂) := by
                dsimp [bExp]
                ring
          _ = bExp j * (κ * (act t₂ - act finish) - Rd.zAt V curve start finish) := by rw [hz]
          _ = κ * bExp j * (act t₂ - act finish) - bExp j * Rd.zAt V curve start finish := by ring
      calc
        _ = Rd.slotAt V curve finish j * Real.rpow (w t₂ / w finish) (aExp j) *
            (Real.exp (((N.profiles.statePower j : ℚ) : ℝ) *
              (Real.log (chartAlong P V curve t₂).2 -
                Real.log (chartAlong P V curve finish).2)) *
              Real.exp (-((N.profiles.statePower j : ℚ) : ℝ) * Rd.zAt V curve start t₂)) := by ring
        _ = Rd.slotAt V curve finish j * Real.rpow (w t₂ / w finish) (aExp j) *
            Real.exp (bExp j * (Real.log (chartAlong P V curve t₂).2 -
              Real.log (chartAlong P V curve finish).2) -
              ((N.profiles.statePower j : ℚ) : ℝ) * Rd.zAt V curve start t₂) := by
                rw [← Real.exp_add]
                congr 2
                ring
        _ = Rd.slotAt V curve finish j * Real.rpow (w t₂ / w finish) (aExp j) *
            Real.exp (κ * bExp j * (act t₂ - act finish) -
              bExp j * Rd.zAt V curve start finish) := by rw [harg]
        _ = _ := by ring
    let tin : ℝ := if σ then t₁ else t₂
    let tout : ℝ := if σ then t₂ else t₁
    let win : ℝ := w tin
    let wout : ℝ := w tout
    let L : ℝ := Rd.lyLen V curve start t₁ t₂
    let δ : ℝ := Rd.gammaAt V curve start / win
    let r : ℝ := wout / win
    have htin : tin ∈ Icc start finish := by
      by_cases hσb : σ
      · simpa [tin, hσb] using ht₁
      · simpa [tin, hσb] using ht₂
    have htout : tout ∈ Icc start finish := by
      cases σ
      · simpa [tout] using ht₁
      · simpa [tout] using ht₂
    have hwinPos : 0 < win := by simpa [win] using hwPos tin htin
    have hwoutPos : 0 < wout := by simpa [wout] using hwPos tout htout
    have hWinLt : win < wout := by
      cases σ with
      | false =>
        have h := (hwBackward rfl) ht₁ ht₂ h12
        simpa [win, wout, tin, tout] using h
      | true =>
        have h := (hwForward rfl) ht₁ ht₂ h12
        simpa [win, wout, tin, tout] using h
    have hrpos : 0 < r := div_pos hwoutPos hwinPos
    have hrone : 1 < r := by
      have hdiv := div_lt_div_of_pos_right hWinLt hwinPos
      simpa [r, wout, win, hwinPos.ne'] using hdiv
    have hrbound : r ≤ 585 / 63 := by
      have hwt := hweightRatio10 tout tin htout htin
      have hsh := hshRatioUpper tout tin htout htin
      calc
        r = (wt tout / wt tin) * (sh tout / sh tin) := by
          simpa [r, wout, win] using hwRatio tout tin htout htin
        _ ≤ 9 * (65 / 63) := mul_le_mul hwt hsh
          (div_nonneg (le_of_lt (hshPos tout htout)) (le_of_lt (hshPos tin htin)))
          (by norm_num)
        _ = 585 / 63 := by norm_num
    have hLformula : L = act tout - act tin := by
      cases σ with
      | false =>
        rcases hactStrictDir with ⟨hσtrue, hlt⟩ | ⟨hσfalse, hlt⟩
        · cases hσtrue
        · have hlt' : act t₂ < act t₁ := by simpa using hlt
          change |act t₂ - act t₁| = act t₁ - act t₂
          rw [abs_of_neg (sub_neg.mpr hlt')]
          ring
      | true =>
        rcases hactStrictDir with ⟨hσtrue, hlt⟩ | ⟨hσfalse, hlt⟩
        · have hlt' : act t₁ < act t₂ := by simpa using hlt
          change |act t₂ - act t₁| = act t₂ - act t₁
          exact abs_of_nonneg (sub_nonneg.mpr hlt'.le)
        · cases hσfalse
    have hγtin : Rd.gammaAt V curve start = Rd.gammaAt V curve tin :=
      Rd.gamma_const hc hm hpath start hStartMem tin htin
    have hδBound : |δ| ≤ 1 / 64 := by
      dsimp [δ, win]
      rw [hγtin]
      exact hDeltaSmall tin htin
    have hlogAction : act tout - act tin = wout - win +
        Rd.gammaAt V curve start * Real.log (wout / win) := by
      have hlog : Real.log (w tout / w start) - Real.log (w tin / w start) =
          Real.log (wout / win) := by
        calc
          _ = Real.log ((w tout / w start) / (w tin / w start)) := by
            rw [← Real.log_div (div_pos (hwPos tout htout) (hwPos start hStartMem)).ne'
              (div_pos (hwPos tin htin) (hwPos start hStartMem)).ne']
          _ = Real.log (wout / win) := by
            congr 1
            simpa [wout, win] using
              (div_div_div_cancel_right₀ (ne_of_gt (hwPos start hStartMem))
                (w tout) (w tin))
      calc
        act tout - act tin =
            (w tout - w start + Rd.gammaAt V curve start *
              Real.log (w tout / w start)) -
            (w tin - w start + Rd.gammaAt V curve start *
              Real.log (w tin / w start)) := by
                dsimp [act, AnnularResidual.actInc]
        _ = wout - win + Rd.gammaAt V curve start *
              (Real.log (w tout / w start) - Real.log (w tin / w start)) := by
                dsimp [wout, win]
                ring
        _ = wout - win + Rd.gammaAt V curve start * Real.log (wout / win) := by
              rw [hlog]
    have hMformula : L / win = r - 1 + δ * Real.log r := by
      rw [hLformula, hlogAction]
      dsimp [r, δ]
      field_simp [ne_of_gt hwinPos]
      <;> ring
    have hlogr : 0 ≤ Real.log r := Real.log_nonneg hrone.le
    have hlogr' : Real.log r ≤ r - 1 := by
      have h := Real.log_le_sub_one_of_pos hrpos
      linarith
    have hδlog : δ * Real.log r ≤ (1 / 64) * (r - 1) := by
      calc
        δ * Real.log r ≤ |δ| * Real.log r :=
          mul_le_mul_of_nonneg_right (le_abs_self δ) hlogr
        _ ≤ (1 / 64) * Real.log r := mul_le_mul_of_nonneg_right hδBound hlogr
        _ ≤ (1 / 64) * (r - 1) := mul_le_mul_of_nonneg_left hlogr' (by norm_num)
    have hRminus : r - 1 ≤ 522 / 63 := by linarith [hrbound]
    have hMbound : L / win ≤ 9 := by
      rw [hMformula]
      calc
        r - 1 + δ * Real.log r ≤ r - 1 + (1 / 64) * (r - 1) := by linarith
        _ = (65 / 64) * (r - 1) := by ring
        _ ≤ (65 / 64) * (522 / 63) :=
          mul_le_mul_of_nonneg_left hRminus (by norm_num)
        _ ≤ 9 := by norm_num
    have hslotAbs (q : ℝ) (hq : q ∈ Icc start finish) (j : Fin N.profiles.count) :
        |Rd.slotAt V curve q j| ≤ K.Cr * ε := by
      have hsize := Rd.slot_size (argAt N V curve q) (hpath.box q hq) j
      calc
        |Rd.slotAt V curve q j| =
            |(argProfC (argAt N V curve q) j *
              Rd.shift (argAt N V curve q) ^ ((N.profiles.clockPower j : ℚ) : ℂ)).re| := rfl
        _ ≤ ‖argProfC (argAt N V curve q) j *
              Rd.shift (argAt N V curve q) ^ ((N.profiles.clockPower j : ℚ) : ℂ)‖ :=
            Complex.abs_re_le_norm _
        _ ≤ K.Cr * ‖argProfC (argAt N V curve q) j‖ := hsize
        _ ≤ K.Cr * ε := by
          apply mul_le_mul_of_nonneg_left _ hCrpos.le
          exact (norm_le_pi_norm (argProfC (argAt N V curve q)) j).trans
            (hprofNorm q hq).le
    have hdeltaCenter : |Rd.gammaAt V curve start / win| ≤ K.Cr * ε := by
      have hγ := Rd.gamma_const hc hm hpath start hStartMem tin htin
      dsimp [win]
      rw [hγ]
      exact hRatioABound tin htin
    have hParamProf : argProf (Rd.lyParam σ V curve start t₁ t₂) =
        Fin.snoc (fun j => if N.profiles.statePower j = 0 then
          Rd.slotAt V curve tin j else 0) (Rd.gammaAt V curve start / win) := by
      dsimp [AnnularResidual.lyParam]
      rw [ly_argProf_mkArg]
      simp [AnnularResidual.lyIn, tin, win, w]
    have hParamOrd : argOrd (Rd.lyParam σ V curve start t₁ t₂) =
        N.factor.ordinary (A.parameter V) := by
      dsimp [AnnularResidual.lyParam]
      rw [ly_argOrd_mkArg]
    have hParamLast : (Rd.lyParam σ V curve start t₁ t₂) (Fin.last _) = L / win := by
      dsimp [AnnularResidual.lyParam]
      rw [ly_last_mkArg]
      simp [AnnularResidual.lyIn, L, tin, win, w]
    have hLnonneg : 0 ≤ L := by
      dsimp [L, AnnularResidual.lyLen]
      positivity
    have hParamProfileNorm :
        ‖argProf (Rd.lyParam σ V curve start t₁ t₂)‖ ≤ K.Yc := by
      rw [hParamProf]
      apply (pi_norm_le_iff_of_nonneg hYc.le).2
      intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp only [Fin.snoc_last, Real.norm_eq_abs]
        have hle : K.Cr * ε ≤ K.Yc := by
          have hnonneg := mul_nonneg hCrpos.le hε.le
          nlinarith only [hYeps, hnonneg]
        exact hdeltaCenter.trans hle
      · simp only [Fin.snoc_castSucc, Real.norm_eq_abs]
        split_ifs with hstate
        · have hle : K.Cr * ε ≤ K.Yc := by
            have hnonneg := mul_nonneg hCrpos.le hε.le
            nlinarith only [hYeps, hnonneg]
          exact (hslotAbs tin htin j).trans hle
        · simpa using hYc.le
    have hcenter : Rd.lyCenter σ V curve start t₁ t₂ ∈ W.centerSet := by
      simp only [LyRoom.centerSet, Set.mem_setOf_eq, AnnularResidual.lyCenter]
      refine ⟨?_, ?_, hParamProfileNorm, ?_⟩
      · exact (hZ t₁ ht₁).trans hZeps
      · rw [hParamOrd]
        exact hOrdinary
      · rw [hParamLast]
        exact ⟨div_nonneg hLnonneg hwinPos.le, hMbound⟩
    have hlen : |wt t₂ - wt t₁| ≤ 4 * L := by
      change |wt t₂ - wt t₁| ≤ 4 * |act t₂ - act t₁|
      have hlower := hActWeightLower t₁ t₂ ht₁ ht₂ h12.le
      calc
        |wt t₂ - wt t₁| = 2 * (|wt t₂ - wt t₁| / 2) := by ring
        _ ≤ 2 * |act t₂ - act t₁| := mul_le_mul_of_nonneg_left hlower (by norm_num)
        _ ≤ 4 * |act t₂ - act t₁| := by nlinarith [abs_nonneg (act t₂ - act t₁)]
    have hMoveStart : Δ / 2 ≤ sgnB σ * (act t₁ - act start) := by
      cases σ with
      | false =>
        have hsign := (hActEndpointOrder.2 rfl).1
        have habs : |act t₁ - act start| = -(act t₁ - act start) :=
          abs_of_nonpos (sub_nonpos.mpr hsign)
        rw [habs] at hTrimStart
        simpa [sgnB] using hTrimStart
      | true =>
        have hsign := (hActEndpointOrder.1 rfl).1
        have habs : |act t₁ - act start| = act t₁ - act start :=
          abs_of_nonneg (sub_nonneg.mpr hsign)
        rw [habs] at hTrimStart
        simpa [sgnB] using hTrimStart
    have hMoveFinish : Δ / 2 ≤ -(sgnB σ * (act t₂ - act finish)) := by
      cases σ with
      | false =>
        have hsign := (hActEndpointOrder.2 rfl).2
        have habs : |act finish - act t₂| = act t₂ - act finish :=
          by
            calc
              |act finish - act t₂| = -(act finish - act t₂) :=
                abs_of_nonpos (sub_nonpos.mpr hsign)
              _ = act t₂ - act finish := by ring
        rw [habs] at hTrimFinish
        simpa [sgnB] using hTrimFinish
      | true =>
        have hsign := (hActEndpointOrder.1 rfl).2
        have habs : |act finish - act t₂| = act finish - act t₂ :=
          abs_of_nonneg (sub_nonneg.mpr hsign)
        rw [habs] at hTrimFinish
        simpa [sgnB] using hTrimFinish
    have hLeftDecay (j : Fin N.profiles.count)
        (hj : leftSide (κ * sgnB σ) N.profiles.statePower j) :
        κ * bExp j * (act t₁ - act start) ≤ -|bExp j| * (Δ / 2) := by
      change (κ * sgnB σ) * (N.profiles.statePower j : ℝ) < 0 at hj
      have hsame : κ * bExp j * (act t₁ - act start) =
          ((κ * sgnB σ) * bExp j) * (sgnB σ * (act t₁ - act start)) := by
        calc
          _ = κ * (sgnB σ * sgnB σ) * bExp j * (act t₁ - act start) := by
            rw [hsgnSq]
            ring
          _ = _ := by ring
      have hmag : |(κ * sgnB σ) * bExp j| = |bExp j| := by
        rw [abs_mul, abs_mul, hκabs, hsgnAbs]
        ring
      have hcoeff : (κ * sgnB σ) * bExp j < 0 := by simpa [bExp] using hj
      have hcoeffEq : (κ * sgnB σ) * bExp j = -|bExp j| := by
        have h := abs_of_neg hcoeff
        rw [hmag] at h
        linarith
      rw [hsame]
      calc
        ((κ * sgnB σ) * bExp j) * (sgnB σ * (act t₁ - act start)) ≤
            ((κ * sgnB σ) * bExp j) * (Δ / 2) :=
          mul_le_mul_of_nonpos_left hMoveStart hcoeff.le
        _ = -|bExp j| * (Δ / 2) := by rw [hcoeffEq] <;> ring
    have hRightDecay (j : Fin N.profiles.count)
        (hj : rightSide (κ * sgnB σ) N.profiles.statePower j) :
        κ * bExp j * (act t₂ - act finish) ≤ -|bExp j| * (Δ / 2) := by
      change 0 < (κ * sgnB σ) * (N.profiles.statePower j : ℝ) at hj
      have hsame : κ * bExp j * (act t₂ - act finish) =
          -(((κ * sgnB σ) * bExp j) * (-(sgnB σ * (act t₂ - act finish)))) := by
        calc
          _ = κ * (sgnB σ * sgnB σ) * bExp j * (act t₂ - act finish) := by
            rw [hsgnSq]
            ring
          _ = _ := by ring
      have hmag : |(κ * sgnB σ) * bExp j| = |bExp j| := by
        rw [abs_mul, abs_mul, hκabs, hsgnAbs]
        ring
      have hcoeff : 0 < (κ * sgnB σ) * bExp j := by simpa [bExp] using hj
      have hcoeffEq : (κ * sgnB σ) * bExp j = |bExp j| := by
        have h := abs_of_pos hcoeff
        rw [hmag] at h
        exact h.symm
      rw [hsame]
      have hmul := mul_le_mul_of_nonneg_left hMoveFinish hcoeff.le
      calc
        -(((κ * sgnB σ) * bExp j) * (-(sgnB σ * (act t₂ - act finish)))) ≤
            -(((κ * sgnB σ) * bExp j) * (Δ / 2)) := neg_le_neg hmul
        _ = -|bExp j| * (Δ / 2) := by rw [hcoeffEq] <;> ring
    have hLeftExpBound (j : Fin N.profiles.count)
        (hj : leftSide (κ * sgnB σ) N.profiles.statePower j) :
        Real.exp (κ * bExp j * act t₁) ≤ Real.exp (-(β * Δ)) := by
      apply Real.exp_le_exp.mpr
      have hb : N.profiles.statePower j ≠ 0 := by
        intro hzero
        simp [leftSide, hzero] at hj
      have hβ : β ≤ |bExp j| / 2 := by
        have hbm := hbmin_le j hb
        dsimp [β]
        have h1 : bmin / 4 ≤ |bExp j| / 4 :=
          div_le_div_of_nonneg_right hbm (by norm_num)
        have h2 : |bExp j| / 4 ≤ |bExp j| / 2 := by
          calc
            |bExp j| / 4 = |bExp j| * (1 / 4) := by ring
            _ ≤ |bExp j| * (1 / 2) :=
              mul_le_mul_of_nonneg_left (by norm_num) (abs_nonneg _)
            _ = |bExp j| / 2 := by ring
        exact h1.trans h2
      have hdec := hLeftDecay j hj
      have hdec' : κ * bExp j * act t₁ ≤ -|bExp j| * (Δ / 2) := by
        calc
          κ * bExp j * act t₁ = κ * bExp j * (act t₁ - act start) := by
            rw [hActStartZero]
            ring
          _ ≤ -|bExp j| * (Δ / 2) := hdec
      have hbd := mul_le_mul_of_nonneg_right hβ hΔ
      calc
        κ * bExp j * act t₁ ≤ -|bExp j| * (Δ / 2) := hdec'
        _ = -((|bExp j| / 2) * Δ) := by ring
        _ ≤ -(β * Δ) := neg_le_neg hbd
    have hRightExpBound (j : Fin N.profiles.count)
        (hj : rightSide (κ * sgnB σ) N.profiles.statePower j) :
        Real.exp (κ * bExp j * (act t₂ - act finish) -
          bExp j * Rd.zAt V curve start finish) ≤
          Real.exp 1 * Real.exp (-(β * Δ)) := by
      have hb : N.profiles.statePower j ≠ 0 := by
        intro hzero
        simp [rightSide, hzero] at hj
      have hβ : β ≤ |bExp j| / 2 := by
        have hbm := hbmin_le j hb
        dsimp [β]
        have h1 : bmin / 4 ≤ |bExp j| / 4 :=
          div_le_div_of_nonneg_right hbm (by norm_num)
        have h2 : |bExp j| / 4 ≤ |bExp j| / 2 := by
          calc
            |bExp j| / 4 = |bExp j| * (1 / 4) := by ring
            _ ≤ |bExp j| * (1 / 2) :=
              mul_le_mul_of_nonneg_left (by norm_num) (abs_nonneg _)
            _ = |bExp j| / 2 := by ring
        exact h1.trans h2
      have hdec := hRightDecay j hj
      have hbd := mul_le_mul_of_nonneg_right hβ hΔ
      have hres : -bExp j * Rd.zAt V curve start finish ≤ 1 := by
        have hZfinish := hZ finish hFinishMem
        have hprod : |bExp j| * |Rd.zAt V curve start finish| ≤ bmax * (Kz * ε) :=
          mul_le_mul (hBmax j) hZfinish (abs_nonneg _) hBmaxNonneg
        have hresabs : |-bExp j * Rd.zAt V curve start finish| ≤ 1 / 64 := by
          calc
            _ = |bExp j| * |Rd.zAt V curve start finish| := by rw [abs_mul, abs_neg]
            _ ≤ bmax * (Kz * ε) := hprod
            _ = bmax * Kz * ε := by ring
            _ ≤ 1 / 64 := hBzEps
        calc
          -bExp j * Rd.zAt V curve start finish ≤
              |-bExp j * Rd.zAt V curve start finish| := le_abs_self _
          _ ≤ 1 / 64 := hresabs
          _ ≤ 1 := by norm_num
      have haction : κ * bExp j * (act t₂ - act finish) ≤ -(β * Δ) := by
        calc
          κ * bExp j * (act t₂ - act finish) ≤ -|bExp j| * (Δ / 2) := hdec
          _ = -((|bExp j| / 2) * Δ) := by ring
          _ ≤ -(β * Δ) := neg_le_neg hbd
      have harg : κ * bExp j * (act t₂ - act finish) -
          bExp j * Rd.zAt V curve start finish =
          κ * bExp j * (act t₂ - act finish) +
            (-bExp j * Rd.zAt V curve start finish) := by ring
      calc
        Real.exp (κ * bExp j * (act t₂ - act finish) -
            bExp j * Rd.zAt V curve start finish) =
          Real.exp (κ * bExp j * (act t₂ - act finish)) *
            Real.exp (-bExp j * Rd.zAt V curve start finish) := by
              calc
                _ = Real.exp (κ * bExp j * (act t₂ - act finish) +
                    (-bExp j * Rd.zAt V curve start finish)) := congrArg Real.exp harg
                _ = _ := Real.exp_add _ _
        _ ≤ Real.exp (-(β * Δ)) * Real.exp 1 :=
          mul_le_mul (Real.exp_le_exp.mpr haction)
            (Real.exp_le_exp.mpr hres) (le_of_lt (Real.exp_pos _))
            (le_of_lt (Real.exp_pos _))
        _ = Real.exp 1 * Real.exp (-(β * Δ)) :=
          mul_comm (Real.exp (-(β * Δ))) (Real.exp 1)
    let Q := Rd.lyQ σ V curve start t₁ t₂
    have hQDef : Q = Rd.lyQ σ V curve start t₁ t₂ := rfl
    have hQFormula : Q = win + L := by
      unfold Q AnnularResidual.lyQ
      by_cases hσb : σ <;>
        simp [AnnularResidual.lyIn, tin, win, L, w, hσb]
    have hQPos : 0 < Q := by
      rw [hQFormula]
      exact add_pos_of_pos_of_nonneg hwinPos hLnonneg
    have hQwinBounds : 1 ≤ Q / win ∧ Q / win ≤ 10 := by
      constructor
      · apply (le_div_iff₀ hwinPos).2
        rw [hQFormula]
        nlinarith [hLnonneg]
      · apply (div_le_iff₀ hwinPos).2
        have hLupper : L ≤ 9 * win := (div_le_iff₀ hwinPos).1 hMbound
        rw [hQFormula]
        nlinarith [hLupper]
    have hQStartBounds (hσfalse : σ = false) :
        1 / 10 ≤ Q / w start ∧ Q / w start ≤ 10 := by
      have hStartInner : start < tin := by simpa [tin, hσfalse] using lt_of_le_of_lt hStart h12
      have hOuter : win < w start := by
        have h := (hwBackward hσfalse) hStartMem htin hStartInner
        simpa [win] using h
      have hRatio := hwRatioBounds start tin hStartMem htin
      have hQlower : win ≤ Q := by
        rw [hQFormula]
        nlinarith [hLnonneg]
      have hQupper : Q ≤ 10 * win := by
        have hLupper : L ≤ 9 * win := (div_le_iff₀ hwinPos).1 hMbound
        rw [hQFormula]
        nlinarith [hLupper]
      constructor
      · apply (le_div_iff₀ (hwPos start hStartMem)).2
        have hupper : w start ≤ 10 * win := (div_le_iff₀ hwinPos).1 hRatio.2
        calc
          (1 / 10 : ℝ) * w start ≤ (1 / 10 : ℝ) * (10 * win) :=
            mul_le_mul_of_nonneg_left hupper (by norm_num)
          _ = win := by ring
          _ ≤ Q := hQlower
      · apply (div_le_iff₀ (hwPos start hStartMem)).2
        calc Q ≤ 10 * win := hQupper
          _ ≤ 10 * w start := mul_le_mul_of_nonneg_left hOuter.le (by norm_num)
    have hQFinishBounds (hσtrue : σ = true) :
        1 / 10 ≤ Q / w finish ∧ Q / w finish ≤ 10 := by
      have hFinishInner : tin < finish := by
        simpa [tin, hσtrue] using lt_of_lt_of_le h12 hFinish
      have hOuter : win < w finish := by
        have h := (hwForward hσtrue) htin hFinishMem hFinishInner
        simpa [win] using h
      have hRatio := hwRatioBounds finish tin hFinishMem htin
      have hQlower : win ≤ Q := by
        rw [hQFormula]
        nlinarith [hLnonneg]
      have hQupper : Q ≤ 10 * win := by
        have hLupper : L ≤ 9 * win := (div_le_iff₀ hwinPos).1 hMbound
        rw [hQFormula]
        nlinarith [hLupper]
      constructor
      · apply (le_div_iff₀ (hwPos finish hFinishMem)).2
        have hupper : w finish ≤ 10 * win := (div_le_iff₀ hwinPos).1 hRatio.2
        calc
          (1 / 10 : ℝ) * w finish ≤ (1 / 10 : ℝ) * (10 * win) :=
            mul_le_mul_of_nonneg_left hupper (by norm_num)
          _ = win := by ring
          _ ≤ Q := hQlower
      · apply (div_le_iff₀ (hwPos finish hFinishMem)).2
        calc Q ≤ 10 * win := hQupper
          _ ≤ 10 * w finish := mul_le_mul_of_nonneg_left hOuter.le (by norm_num)
    have hPowerProductBound (j : Fin N.profiles.count) :
        Real.rpow 2 |aExp j| * Real.rpow 10 |aExp j| ≤ Real.rpow 64 (amax + 1) := by
      calc
        Real.rpow 2 |aExp j| * Real.rpow 10 |aExp j| = Real.rpow 20 |aExp j| := by
          calc
            _ = Real.rpow (2 * 10) |aExp j| :=
              (Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2)
                (by norm_num : (0 : ℝ) ≤ 10)).symm
            _ = Real.rpow 20 |aExp j| := by congr 1 <;> norm_num
        _ ≤ Real.rpow 64 |aExp j| :=
          Real.rpow_le_rpow (by norm_num) (by norm_num) (abs_nonneg _)
        _ ≤ Real.rpow 64 (amax + 1) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [hAmax j])
    have hScaleBound (j : Fin N.profiles.count) (x : ℝ) (hx : 0 ≤ x) :
        ε * Real.rpow 2 |aExp j| * Real.rpow 10 |aExp j| * Real.exp 1 * x ≤
          K₁ * ε * x := by
      calc
        ε * Real.rpow 2 |aExp j| * Real.rpow 10 |aExp j| * Real.exp 1 * x =
            (Real.rpow 2 |aExp j| * Real.rpow 10 |aExp j|) *
              (ε * Real.exp 1 * x) := by ring
        _ ≤ Real.rpow 64 (amax + 1) * (ε * Real.exp 1 * x) := by
          have hxFactor : 0 ≤ ε * Real.exp 1 * x :=
            mul_nonneg (mul_nonneg hε.le (le_of_lt (Real.exp_pos 1))) hx
          exact mul_le_mul_of_nonneg_right (hPowerProductBound j) hxFactor
        _ ≤ 4 * Real.rpow 64 (amax + 1) * (ε * Real.exp 1 * x) := by
          have hpowNonneg : 0 ≤ Real.rpow 64 (amax + 1) :=
            Real.rpow_nonneg (by norm_num) _
          have hxFactor : 0 ≤ ε * Real.exp 1 * x :=
            mul_nonneg (mul_nonneg hε.le (le_of_lt (Real.exp_pos 1))) hx
          have hnonneg := mul_nonneg hpowNonneg hxFactor
          nlinarith
        _ = K₁ * ε * x := by dsimp [K₁]; ring
    have hScaleNoE (j : Fin N.profiles.count) (x : ℝ) (hx : 0 ≤ x) :
        ε * Real.rpow 2 |aExp j| * Real.rpow 10 |aExp j| * x ≤ K₁ * ε * x := by
      have hone : 1 ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
      have hbase : 0 ≤ ε * Real.rpow 2 |aExp j| * Real.rpow 10 |aExp j| := by
        exact mul_nonneg (mul_nonneg hε.le (Real.rpow_nonneg (by norm_num) _))
          (Real.rpow_nonneg (by norm_num) _)
      calc
        ε * Real.rpow 2 |aExp j| * Real.rpow 10 |aExp j| * x =
            (ε * Real.rpow 2 |aExp j| * Real.rpow 10 |aExp j|) * 1 * x := by ring
        _ ≤ (ε * Real.rpow 2 |aExp j| * Real.rpow 10 |aExp j|) * Real.exp 1 * x := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hone hbase) hx
        _ ≤ K₁ * ε * x := hScaleBound j x hx
    have hLeftCoord (j : Fin N.profiles.count) :
        |Rd.lyLeftAmp (κ * sgnB σ) σ V curve start t₁ t₂ j| ≤
          K₁ * ε * Real.exp (-(β * Δ)) := by
      unfold AnnularResidual.lyLeftAmp
      by_cases hside : leftSide (κ * sgnB σ) N.profiles.statePower j
      · simp only [if_pos hside]
        by_cases hσb : σ
        · simp only [if_pos hσb, mul_one]
          rw [hLeftRslotFormula]
          have hratio := hwRatioBounds t₁ start ht₁ hStartMem
          have hpow : |Real.rpow (w t₁ / w start) (aExp j)| ≤
              Real.rpow 10 |aExp j| :=
            ly_rpow_abs_bound (R := 10) (by norm_num)
              (by simpa using hratio.1) hratio.2
          have hslot := hSlotAtBound start hStartMem j
          have hExp := hLeftExpBound j hside
          have hprod : |Rd.slotAt V curve start j| *
              |Real.rpow (w t₁ / w start) (aExp j)| ≤
                ε * Real.rpow 2 |aExp j| * Real.rpow 10 |aExp j| :=
            mul_le_mul hslot hpow (abs_nonneg _) (hSlotScaleNonneg j)
          calc
            |Rd.slotAt V curve start j * Real.rpow (w t₁ / w start) (aExp j) *
                Real.exp (κ * bExp j * act t₁)| =
              |Rd.slotAt V curve start j| *
                |Real.rpow (w t₁ / w start) (aExp j)| *
                Real.exp (κ * bExp j * act t₁) := by
                  rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
            _ ≤ ε * Real.rpow 2 |aExp j| * Real.rpow 10 |aExp j| *
                Real.exp (κ * bExp j * act t₁) := by
                  exact mul_le_mul_of_nonneg_right hprod (le_of_lt (Real.exp_pos _))
            _ ≤ ε * Real.rpow 2 |aExp j| * Real.rpow 10 |aExp j| *
                Real.exp (-(β * Δ)) :=
                  mul_le_mul_of_nonneg_left hExp (hAmplitudeScaleNonneg j)
            _ ≤ K₁ * ε * Real.exp (-(β * Δ)) := hScaleNoE j _ (le_of_lt (Real.exp_pos _))
        · simp only [if_neg hσb, mul_one]
          rw [← hQDef]
          rw [hLeftRslotFormula]
          have hσfalse : σ = false := by cases σ <;> simp_all
          have hqBounds := hQStartBounds hσfalse
          have hpow : |Real.rpow (Q / w start) (aExp j)| ≤
              Real.rpow 10 |aExp j| :=
            ly_rpow_abs_bound (R := 10) (by norm_num)
              (by simpa using hqBounds.1) hqBounds.2
          have hslot := hSlotAtBound start hStartMem j
          have hExp := hLeftExpBound j hside
          have hcomb : Real.rpow (w t₁ / w start) (aExp j) *
              Real.rpow (Q / w t₁) (aExp j) = Real.rpow (Q / w start) (aExp j) := by
            rw [ly_rpow_mul (div_pos (hwPos t₁ ht₁) (hwPos start hStartMem))
              (div_pos hQPos (hwPos t₁ ht₁))]
            congr 1
            field_simp [ne_of_gt (hwPos t₁ ht₁), ne_of_gt (hwPos start hStartMem)]
            <;> ring
          have hcombAmp :
              (Rd.slotAt V curve start j * Real.rpow (w t₁ / w start) (aExp j) *
                Real.exp (κ * bExp j * act t₁)) * Real.rpow (Q / w t₁) (aExp j) =
              Rd.slotAt V curve start j * Real.rpow (Q / w start) (aExp j) *
                Real.exp (κ * bExp j * act t₁) := by
            calc
              _ = Rd.slotAt V curve start j *
                  (Real.rpow (w t₁ / w start) (aExp j) * Real.rpow (Q / w t₁) (aExp j)) *
                    Real.exp (κ * bExp j * act t₁) := by ring
              _ = _ := by rw [hcomb]
          rw [hcombAmp]
          have hprod : |Rd.slotAt V curve start j| *
              |Real.rpow (Q / w start) (aExp j)| ≤
                ε * Real.rpow 2 |aExp j| * Real.rpow 10 |aExp j| :=
            mul_le_mul hslot hpow (abs_nonneg _) (hSlotScaleNonneg j)
          calc
            |Rd.slotAt V curve start j * Real.rpow (Q / w start) (aExp j) *
                Real.exp (κ * bExp j * act t₁)| =
              |Rd.slotAt V curve start j| *
                |Real.rpow (Q / w start) (aExp j)| *
                Real.exp (κ * bExp j * act t₁) := by
                  rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
            _ ≤ ε * Real.rpow 2 |aExp j| * Real.rpow 10 |aExp j| *
                Real.exp (κ * bExp j * act t₁) := by
                  exact mul_le_mul_of_nonneg_right hprod (le_of_lt (Real.exp_pos _))
            _ ≤ ε * Real.rpow 2 |aExp j| * Real.rpow 10 |aExp j| *
                Real.exp (-(β * Δ)) :=
                  mul_le_mul_of_nonneg_left hExp (hAmplitudeScaleNonneg j)
            _ ≤ K₁ * ε * Real.exp (-(β * Δ)) := hScaleNoE j _ (le_of_lt (Real.exp_pos _))
      · simp only [if_neg hside]
        simpa using le_of_lt (mul_pos (mul_pos hK₁pos hε) (Real.exp_pos _))
    have hRightCoord (j : Fin N.profiles.count) :
        |Rd.lyRightAmp (κ * sgnB σ) σ V curve start t₁ t₂ j| ≤
          K₁ * ε * Real.exp (-(β * Δ)) := by
      unfold AnnularResidual.lyRightAmp
      by_cases hside : rightSide (κ * sgnB σ) N.profiles.statePower j
      · simp only [if_pos hside]
        by_cases hσb : σ
        · simp only [if_pos hσb]
          rw [← hQDef, hRightRslotFormula]
          have hqBounds := hQFinishBounds hσb
          have hpow : |Real.rpow (Q / w finish) (aExp j)| ≤
              Real.rpow 10 |aExp j| :=
            ly_rpow_abs_bound (R := 10) (by norm_num)
              (by simpa using hqBounds.1) hqBounds.2
          have hslot := hSlotAtBound finish hFinishMem j
          have hExp := hRightExpBound j hside
          have hcomb : Real.rpow (w t₂ / w finish) (aExp j) *
              Real.rpow (Q / w t₂) (aExp j) = Real.rpow (Q / w finish) (aExp j) := by
            rw [ly_rpow_mul (div_pos (hwPos t₂ ht₂) (hwPos finish hFinishMem))
              (div_pos hQPos (hwPos t₂ ht₂))]
            congr 1
            field_simp [ne_of_gt (hwPos t₂ ht₂), ne_of_gt (hwPos finish hFinishMem)]
            <;> ring
          have hcombAmp :
              (Rd.slotAt V curve finish j * Real.rpow (w t₂ / w finish) (aExp j) *
                Real.exp (κ * bExp j * (act t₂ - act finish) -
                  bExp j * Rd.zAt V curve start finish)) * Real.rpow (Q / w t₂) (aExp j) =
              Rd.slotAt V curve finish j * Real.rpow (Q / w finish) (aExp j) *
                Real.exp (κ * bExp j * (act t₂ - act finish) -
                  bExp j * Rd.zAt V curve start finish) := by
            calc
              _ = Rd.slotAt V curve finish j *
                  (Real.rpow (w t₂ / w finish) (aExp j) * Real.rpow (Q / w t₂) (aExp j)) *
                    Real.exp (κ * bExp j * (act t₂ - act finish) -
                      bExp j * Rd.zAt V curve start finish) := by ring
              _ = _ := by rw [hcomb]
          rw [hcombAmp]
          have hprod : |Rd.slotAt V curve finish j| *
              |Real.rpow (Q / w finish) (aExp j)| ≤
                ε * Real.rpow 2 |aExp j| * Real.rpow 10 |aExp j| :=
            mul_le_mul hslot hpow (abs_nonneg _) (hSlotScaleNonneg j)
          calc
            |Rd.slotAt V curve finish j * Real.rpow (Q / w finish) (aExp j) *
                Real.exp (κ * bExp j * (act t₂ - act finish) -
                  bExp j * Rd.zAt V curve start finish)| =
              |Rd.slotAt V curve finish j| *
                |Real.rpow (Q / w finish) (aExp j)| *
                Real.exp (κ * bExp j * (act t₂ - act finish) -
                  bExp j * Rd.zAt V curve start finish) := by
                    rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
            _ ≤ ε * Real.rpow 2 |aExp j| * Real.rpow 10 |aExp j| *
                Real.exp (κ * bExp j * (act t₂ - act finish) -
                  bExp j * Rd.zAt V curve start finish) :=
                  mul_le_mul_of_nonneg_right hprod (le_of_lt (Real.exp_pos _))
            _ ≤ ε * Real.rpow 2 |aExp j| * Real.rpow 10 |aExp j| *
                (Real.exp 1 * Real.exp (-(β * Δ))) :=
                  mul_le_mul_of_nonneg_left hExp (hAmplitudeScaleNonneg j)
            _ ≤ K₁ * ε * Real.exp (-(β * Δ)) := by
              calc
                _ = ε * Real.rpow 2 |aExp j| * Real.rpow 10 |aExp j| *
                    Real.exp 1 * Real.exp (-(β * Δ)) := by ring
                _ ≤ K₁ * ε * Real.exp (-(β * Δ)) :=
                  hScaleBound j (Real.exp (-(β * Δ))) (le_of_lt (Real.exp_pos _))
        · simp only [if_neg hσb, mul_one]
          rw [hRightRslotFormula]
          have hratio := hwRatioBounds t₂ finish ht₂ hFinishMem
          have hpow : |Real.rpow (w t₂ / w finish) (aExp j)| ≤
              Real.rpow 10 |aExp j| :=
            ly_rpow_abs_bound (R := 10) (by norm_num)
              (by simpa using hratio.1) hratio.2
          have hslot := hSlotAtBound finish hFinishMem j
          have hExp := hRightExpBound j hside
          have hprod : |Rd.slotAt V curve finish j| *
              |Real.rpow (w t₂ / w finish) (aExp j)| ≤
                ε * Real.rpow 2 |aExp j| * Real.rpow 10 |aExp j| :=
            mul_le_mul hslot hpow (abs_nonneg _) (hSlotScaleNonneg j)
          calc
            |Rd.slotAt V curve finish j * Real.rpow (w t₂ / w finish) (aExp j) *
                Real.exp (κ * bExp j * (act t₂ - act finish) -
                  bExp j * Rd.zAt V curve start finish)| =
              |Rd.slotAt V curve finish j| *
                |Real.rpow (w t₂ / w finish) (aExp j)| *
                Real.exp (κ * bExp j * (act t₂ - act finish) -
                  bExp j * Rd.zAt V curve start finish) := by
                    rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
            _ ≤ ε * Real.rpow 2 |aExp j| * Real.rpow 10 |aExp j| *
                Real.exp (κ * bExp j * (act t₂ - act finish) -
                  bExp j * Rd.zAt V curve start finish) :=
                  mul_le_mul_of_nonneg_right hprod (le_of_lt (Real.exp_pos _))
            _ ≤ ε * Real.rpow 2 |aExp j| * Real.rpow 10 |aExp j| *
                (Real.exp 1 * Real.exp (-(β * Δ))) :=
                  mul_le_mul_of_nonneg_left hExp (hAmplitudeScaleNonneg j)
            _ ≤ K₁ * ε * Real.exp (-(β * Δ)) := by
              calc
                _ = ε * Real.rpow 2 |aExp j| * Real.rpow 10 |aExp j| *
                    Real.exp 1 * Real.exp (-(β * Δ)) := by ring
                _ ≤ K₁ * ε * Real.exp (-(β * Δ)) :=
                  hScaleBound j (Real.exp (-(β * Δ))) (le_of_lt (Real.exp_pos _))
      · simp only [if_neg hside]
        simpa using le_of_lt (mul_pos (mul_pos hK₁pos hε) (Real.exp_pos _))
    have hAmpBoundPos : 0 < K₁ * ε * Real.exp (-(β * Δ)) :=
      mul_pos (mul_pos hK₁pos hε) (Real.exp_pos _)
    have hLeftNorm : ‖Rd.lyLeftAmp (κ * sgnB σ) σ V curve start t₁ t₂‖ ≤
        K₁ * ε * Real.exp (-(β * Δ)) := by
      rw [pi_norm_le_iff_of_nonneg hAmpBoundPos.le]
      intro j
      rw [Real.norm_eq_abs]
      exact hLeftCoord j
    have hRightNorm : ‖Rd.lyRightAmp (κ * sgnB σ) σ V curve start t₁ t₂‖ ≤
        K₁ * ε * Real.exp (-(β * Δ)) := by
      rw [pi_norm_le_iff_of_nonneg hAmpBoundPos.le]
      intro j
      rw [Real.norm_eq_abs]
      exact hRightCoord j
    refine ⟨hcenter, ?_, ?_, ?_⟩
    · simpa [L, wt] using hlen
    · simpa [κ] using hLeftNorm
    · simpa [κ] using hRightNorm

end Hilbert16.PowerAnnuli
