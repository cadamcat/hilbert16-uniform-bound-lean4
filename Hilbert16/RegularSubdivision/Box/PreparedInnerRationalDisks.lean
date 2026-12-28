import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.Preparation.Statements
import Hilbert16.RegularSubdivision.Box.BoxRecursion
import Hilbert16.ScalarSubdivision.ActualScalarDefinability
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.ClockChange
import Hilbert16.ScalarSubdivision.ClockChangeAfterScaling
import Hilbert16.ScalarSubdivision.ClockDerivatives
import Hilbert16.ScalarSubdivision.ClockRationalBoxJets
import Hilbert16.ScalarSubdivision.CriticalBranchCoefficients
import Hilbert16.ScalarSubdivision.CriticalBranchPhysicalField
import Hilbert16.ScalarSubdivision.Definability
import Hilbert16.ScalarSubdivision.DefinableCoefficients
import Hilbert16.ScalarSubdivision.DefinableComposition
import Hilbert16.ScalarSubdivision.DefinableOperations
import Hilbert16.ScalarSubdivision.DefinablePolynomialCalculus
import Hilbert16.ScalarSubdivision.DefinableRational
import Hilbert16.ScalarSubdivision.DefinableRationalPowers
import Hilbert16.ScalarSubdivision.DefinableTuples
import Hilbert16.ScalarSubdivision.MovingCenter
import Hilbert16.ScalarSubdivision.MovingCenterRationalData
import Hilbert16.ScalarSubdivision.PhysicalRadiusCuts
import Hilbert16.ScalarSubdivision.PreparedClock
import Hilbert16.ScalarSubdivision.PreparedClockRationalDisks
import Hilbert16.ScalarSubdivision.PreparedInnerCore
import Hilbert16.ScalarSubdivision.PreparedInverseClockDomains
import Hilbert16.ScalarSubdivision.PreparedPureScales
import Hilbert16.ScalarSubdivision.PreparedSlopeData
import Hilbert16.ScalarSubdivision.PreparedStateScaling
import Hilbert16.ScalarSubdivision.RationalAnalytic
import Hilbert16.ScalarSubdivision.RationalClockCoefficientDefinability
import Hilbert16.ScalarSubdivision.RationalDataDefinability
import Hilbert16.ScalarSubdivision.RationalDiskData
import Hilbert16.ScalarSubdivision.RationalScalarData
import Hilbert16.ScalarSubdivision.ReclockedRationalData
import Hilbert16.ScalarSubdivision.RescaledRational
import Hilbert16.ScalarSubdivision.ScalarRestrictions
import Hilbert16.ScalarSubdivision.ShiftedPureStateScaling
import Hilbert16.ScalarSubdivision.StateScaling
import Hilbert16.ScalarSubdivision.StateScalingRationalData
import Hilbert16.ScalarSubdivision.TranslatedRational
/-! # Rational scalar and pole-free disk data on prepared inner core pieces -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (GloballySubanalytic GloballySubanalyticOn PreparedFamily parameterBase)

variable {d a n N : ℕ} {A : PolynomialFieldFamily d a}
  {V : Set (Space (a + 1))} {f : Fin N → Space (a + 1) → ℝ}

theorem PreparedFamily.clockScale_definableOn_reg (hV : GloballySubanalytic V)
    (Q : PreparedFamily V f) (i : Fin N) :
    GloballySubanalyticOn V (fun v => PreparedFamily.clockScale Q i (Fin.init v) (v (Fin.last a))) := by
  have hparam : ∀ v ∈ V, Fin.init v ∈ parameterBase V :=
    fun v hv => ⟨v (Fin.last a), by simpa only [Fin.snoc_init_self] using hv⟩
  have hcoeff : GloballySubanalyticOn V (fun v => Q.coefficient i (Fin.init v)) := by
    have h := globallySubanalyticOn_polynomial_preimage (Q.coefficientDefinable i)
      (fun k => MvPolynomial.X k.castSucc)
    simp only [MvPolynomial.eval_X] at h
    exact globallySubanalyticOn_mono h hV hparam
  have hcenter : GloballySubanalyticOn V (fun v => Q.center (Fin.init v)) := by
    have h := globallySubanalyticOn_polynomial_preimage Q.centerDefinable
      (fun k => MvPolynomial.X k.castSucc)
    simp only [MvPolynomial.eval_X] at h
    exact globallySubanalyticOn_mono h hV hparam
  have ht : GloballySubanalyticOn V (fun v => v (Fin.last a)) := by
    simpa using globallySubanalytic_polynomialGraphOn hV (MvPolynomial.X (Fin.last a))
  have hdiff : GloballySubanalyticOn V (fun v => v (Fin.last a) - Q.center (Fin.init v)) := by
    simpa only [one_mul] using globallySubanalyticOn_signed_sub ht hcenter 1
  have hdist : GloballySubanalyticOn V
      (fun v => Q.side * (v (Fin.last a) - Q.center (Fin.init v))) :=
    globallySubanalyticOn_const_mul hdiff Q.side
  exact globallySubanalyticOn_mul hcoeff
    (globallySubanalyticOn_rpow_rat hdist (fun v hv => (Q.centerSign v hv).le) (Q.exponent i))

theorem PreparedFamily.clockScale_logDeriv_definableOn_reg (hV : GloballySubanalytic V)
    (Q : PreparedFamily V f) (i : Fin N)
    (hne : ∀ p ∈ parameterBase V, Q.coefficient i p ≠ 0) :
    GloballySubanalyticOn V (fun v => v (Fin.last a) *
      deriv (PreparedFamily.clockScale Q i (Fin.init v)) (v (Fin.last a)) /
        PreparedFamily.clockScale Q i (Fin.init v) (v (Fin.last a))) := by
  have hparam : ∀ v ∈ V, Fin.init v ∈ parameterBase V :=
    fun v hv => ⟨v (Fin.last a), by simpa only [Fin.snoc_init_self] using hv⟩
  have hcenter : GloballySubanalyticOn V (fun v => Q.center (Fin.init v)) := by
    have h := globallySubanalyticOn_polynomial_preimage Q.centerDefinable
      (fun k => MvPolynomial.X k.castSucc)
    simp only [MvPolynomial.eval_X] at h
    exact globallySubanalyticOn_mono h hV hparam
  have ht : GloballySubanalyticOn V (fun v => v (Fin.last a)) := by
    simpa using globallySubanalytic_polynomialGraphOn hV (MvPolynomial.X (Fin.last a))
  have hdiff : GloballySubanalyticOn V (fun v => v (Fin.last a) - Q.center (Fin.init v)) := by
    simpa only [one_mul] using globallySubanalyticOn_signed_sub ht hcenter 1
  have hexp : GloballySubanalyticOn V (fun _ => (Q.exponent i : ℝ)) := by
    simpa using globallySubanalytic_polynomialGraphOn hV (MvPolynomial.C (Q.exponent i : ℝ))
  have hfun := globallySubanalyticOn_mul (globallySubanalyticOn_div ht hdiff) hexp
  apply globallySubanalyticOn_eqOn hfun
  intro v hv
  have hlog := shiftedPureScale_logarithmic_derivative (Q.coefficient i) Q.center Q.side
    (Q.exponent i) (Fin.init v) (hne _ (hparam v hv)) (Q.centerSign v hv)
  have hgap : v (Fin.last a) - Q.center (Fin.init v) ≠ 0 := by
    intro hzero
    have hpos := Q.centerSign v hv
    rw [hzero, mul_zero] at hpos
    exact lt_irrefl 0 hpos
  change v (Fin.last a) / (v (Fin.last a) - Q.center (Fin.init v)) * (Q.exponent i : ℝ) =
    v (Fin.last a) * deriv (shiftedPureScale (Q.coefficient i) Q.center Q.side (Q.exponent i) (Fin.init v))
      (v (Fin.last a)) /
      shiftedPureScale (Q.coefficient i) Q.center Q.side (Q.exponent i) (Fin.init v) (v (Fin.last a))
  rw [← hlog]
  field_simp [hgap]

def preparedScaleCutoffBase_reg (Q : PreparedFamily V f) (i : Fin N) (δ : ℝ) : Set (Space (a + 1)) :=
  {v | (v ∈ V ∧ 0 < PreparedFamily.clockScale Q i (Fin.init v) (v (Fin.last a))) ∧
    (v ∈ V ∧ PreparedFamily.clockScale Q i (Fin.init v) (v (Fin.last a)) < δ)}

theorem preparedScaleCutoffBase_definable_reg (hV : GloballySubanalytic V)
    (Q : PreparedFamily V f) (i : Fin N) (δ : ℝ) :
    GloballySubanalytic (preparedScaleCutoffBase_reg Q i δ) := by
  have hc (c : ℝ) : GloballySubanalyticOn V (fun _ => c) := by
    simpa using globallySubanalytic_polynomialGraphOn hV (MvPolynomial.C c)
  have hs := PreparedFamily.clockScale_definableOn_reg hV Q i
  exact (globallySubanalytic_lt (hc 0) hs).inter (globallySubanalytic_lt hs (hc δ))

theorem preparedInnerClockBase_definable_reg (hV : GloballySubanalytic V)
    (Q : PreparedFamily V f) (i : Fin N) (δ : ℝ) :
    GloballySubanalytic (previousClockBase Q.center Q.side ⁻¹' preparedScaleCutoffBase_reg Q i δ) := by
  let B := previousClockBase Q.center Q.side ⁻¹' V
  have hB : GloballySubanalytic B := PreparedFamily.previousClockBase_preimage_definable Q hV
  have hc : GloballySubanalyticOn B (fun v => Q.center (Fin.init v)) :=
    PreparedFamily.previousClockBase_center_definable Q hV
  have htuple (j : Fin (a + 1)) :
      GloballySubanalyticOn B (fun v => previousClockBase Q.center Q.side v j) := by
    refine Fin.lastCases ?_ (fun k => ?_) j
    · have ht : GloballySubanalyticOn B (fun v => v (Fin.last a)) := by
        simpa using globallySubanalytic_polynomialGraphOn hB (MvPolynomial.X (Fin.last a))
      simpa only [previousClockBase, Fin.snoc_last] using
        globallySubanalyticOn_add hc (globallySubanalyticOn_const_mul ht Q.side)
    · simpa only [previousClockBase, Fin.snoc_castSucc, Fin.init, MvPolynomial.eval_X] using
        globallySubanalytic_polynomialGraphOn hB (MvPolynomial.X k.castSucc)
  have h := globallySubanalytic_definable_preimage hB
    (fun j v => previousClockBase Q.center Q.side v j) htuple
    (preparedScaleCutoffBase_definable_reg hV Q i δ)
  convert h using 1
  ext v
  simp only [B, preparedScaleCutoffBase_reg, mem_preimage, mem_setOf_eq]
  change (previousClockBase Q.center Q.side v ∈ V ∧
      0 < PreparedFamily.clockScale Q i (Fin.init (previousClockBase Q.center Q.side v))
        (previousClockBase Q.center Q.side v (Fin.last a))) ∧
    (previousClockBase Q.center Q.side v ∈ V ∧
      PreparedFamily.clockScale Q i (Fin.init (previousClockBase Q.center Q.side v))
        (previousClockBase Q.center Q.side v (Fin.last a)) < δ) ↔ _
  tauto

namespace ScalarBoxState_reg

variable (s : ScalarBoxState_reg A) {θ : ℝ}
  (C : RegularCriticalBranch s.piece s.box n θ)
  (hV : V ⊆ C.center.base) (hdef : GloballySubanalytic V)
  (hopen : ∀ p : Space a, IsOpen {t : ℝ | Fin.snoc p t ∈ V})
  (Q : PreparedFamily V f) (i : Fin N)
  (hne : ∀ p ∈ parameterBase V, Q.coefficient i p ≠ 0)

def innerCoreRationalData_reg (δ H : ℝ) :
    RationalScalarData (preparedInnerCorePiece C.positiveCenterPiece hdef hopen Q i hne δ H)
      (max (max s.M s.q) (s.q + 1)) s.q :=
  let R₁ := s.rationalData.movingCenter C.center.value (Or.inl rfl)
    (clockBandDomain s.piece C.center 1)
  let D_scale := preparedStateScalingDomain C.positiveCenterPiece hdef hopen Q i hne
  let R₂ := R₁.stateScaling (PreparedFamily.clockScale Q i) D_scale
  let D_clock := clockChangeDomain_afterStateScaling _ D_scale Q.center Q.side
    (preparedClockDomain C.positiveCenterPiece hdef hopen Q) Subset.rfl
  let R₃ := R₂.clockChange Q.center Q.sideSign D_clock
  R₃.restrict (preparedInnerCoreRegion C.positiveCenterPiece hdef hopen Q i hne δ H)
    (fun _ hx => hx.1)
    (preparedInnerCoreRegion_fiber_open C.positiveCenterPiece hdef hopen Q i hne δ H)
    (preparedInnerCoreRegion_definable C.positiveCenterPiece hdef hopen Q i hne δ H)

def innerCoreDiskData_reg {δ H : ℝ} (hH : 0 < H) (hroom : δ * H ≤ s.box.radius / 4) :
    RationalDiskData (s.innerCoreRationalData_reg C hdef hopen Q i hne δ H) H where
  base := previousClockBase Q.center Q.side ⁻¹' preparedScaleCutoffBase_reg Q i δ
  base_definable := preparedInnerClockBase_definable_reg hdef Q i δ
  base_actual x hx := by
    let D_scale := preparedStateScalingDomain C.positiveCenterPiece hdef hopen Q i hne
    let D_clock := clockChangeDomain_afterStateScaling _ D_scale Q.center Q.side
      (preparedClockDomain C.positiveCenterPiece hdef hopen Q) Subset.rfl
    change previousClockBase Q.center Q.side
      (clockBasePoint (clockChangePiece
        (stateScalingPiece C.positiveCenterPiece (PreparedFamily.clockScale Q i) D_scale)
        Q.center Q.sideSign D_clock) x) ∈ preparedScaleCutoffBase_reg Q i δ
    rw [previousClockBase_actual, stateScalingPiece_clockBasePoint]
    have hclock : clockBasePoint C.positiveCenterPiece x ∈ V := hx.1.2
    have hscale : PreparedFamily.clockScale Q i (Fin.init (clockBasePoint C.positiveCenterPiece x))
        (clockBasePoint C.positiveCenterPiece x (Fin.last a)) =
        preparedScaleValue C.positiveCenterPiece Q i x := by
      simp only [preparedScaleValue, clockBasePoint_eq, Fin.init_snoc, Fin.snoc_last]
    exact ⟨⟨hclock, by rw [hscale]; exact hx.2.1⟩, ⟨hclock, by rw [hscale]; exact hx.2.2.1⟩⟩
  radius_positive := hH
  state_small x hx := hx.2.2.2
  denominator_regular v hv z hz := by
    let w := previousClockBase Q.center Q.side v
    have hwV : w ∈ V := hv.1.1
    have hpos : 0 < PreparedFamily.clockScale Q i (Fin.init w) (w (Fin.last a)) := hv.1.2
    have hlt : PreparedFamily.clockScale Q i (Fin.init w) (w (Fin.last a)) < δ := hv.2.2
    change (rescaledDenominator
      (translatedPolynomial (s.rationalData.denominator w)
        (C.center.value (Fin.init w) (w (Fin.last a))) 1)
      (PreparedFamily.clockScale Q i (Fin.init w) (w (Fin.last a)))).eval₂
      Complex.ofRealHom z ≠ 0
    rw [eval₂_rescaledDenominator]
    apply mul_ne_zero (by exact_mod_cast ne_of_gt hpos)
    rw [eval₂_translatedPolynomial, Complex.ofReal_one, one_mul]
    have hwBase : w ∈ s.diskData.base :=
      s.diskData.clockDomain_subset_base (C.clock_domain w (hV hwV))
    apply s.diskData.denominator_regular w hwBase
    rw [Metric.mem_ball, dist_zero_right] at hz ⊢
    have hcenter : |C.center.value (Fin.init w) (w (Fin.last a))| < s.box.radius := by
      simpa only [ClockBandCenter.value, Fin.snoc_init_self] using C.center_room w (hV hwV)
    have hprod : |PreparedFamily.clockScale Q i (Fin.init w) (w (Fin.last a))| * ‖z‖ ≤
        δ * (2 * H) := by
      rw [abs_of_pos hpos]
      exact mul_le_mul hlt.le hz.le (norm_nonneg z) (hpos.trans hlt).le
    calc
      ‖(C.center.value (Fin.init w) (w (Fin.last a)) : ℂ) +
          (PreparedFamily.clockScale Q i (Fin.init w) (w (Fin.last a)) : ℂ) * z‖ ≤
          |C.center.value (Fin.init w) (w (Fin.last a))| +
            |PreparedFamily.clockScale Q i (Fin.init w) (w (Fin.last a))| * ‖z‖ := by
        simpa only [Complex.norm_real, Real.norm_eq_abs, norm_mul] using
          norm_add_le (C.center.value (Fin.init w) (w (Fin.last a)) : ℂ)
            ((PreparedFamily.clockScale Q i (Fin.init w) (w (Fin.last a)) : ℂ) * z)
      _ < s.box.radius + δ * (2 * H) := by linarith
      _ ≤ 2 * s.box.radius := by linarith [s.box.radius_positive]

theorem innerCoreRational_definable_reg {δ H : ℝ} (hH : 0 < H) (hroom : δ * H ≤ s.box.radius / 4) :
    (s.innerCoreRationalData_reg C hdef hopen Q i hne δ H).DefinableOn
      (s.innerCoreDiskData_reg C hV hdef hopen Q i hne hH hroom).base := by
  have hsubV : V ⊆ s.diskData.base :=
    fun v hv => s.diskData.clockDomain_subset_base (C.clock_domain v (hV hv))
  have hR0 : s.rationalData.DefinableOn V :=
    ⟨s.rational_definable.1.mono hdef hsubV, s.rational_definable.2.mono hdef hsubV⟩
  have hc : GloballySubanalyticOn V (fun v => C.center.value (Fin.init v) (v (Fin.last a))) := by
    simpa only [ClockBandCenter.value, Fin.snoc_init_self] using
      globallySubanalyticOn_mono C.center.center_definable hdef hV
  have hdc : GloballySubanalyticOn V
      (fun v => deriv (C.center.value (Fin.init v)) (v (Fin.last a))) :=
    globallySubanalyticOn_mono C.center.derivative_definable hdef hV
  let R₁ := s.rationalData.movingCenter C.center.value (Or.inl rfl)
    (clockBandDomain s.piece C.center 1)
  have hR1 : R₁.DefinableOn V :=
    s.rationalData.movingCenter_definable C.center.value (Or.inl rfl)
      (clockBandDomain s.piece C.center 1) hdef hR0 hc hdc
  let D_scale := preparedStateScalingDomain C.positiveCenterPiece hdef hopen Q i hne
  let R₂ := R₁.stateScaling (PreparedFamily.clockScale Q i) D_scale
  have hR2 : R₂.DefinableOn V :=
    R₁.stateScaling_definable (PreparedFamily.clockScale Q i) D_scale hdef hR1
      (PreparedFamily.clockScale_definableOn_reg hdef Q i)
      (PreparedFamily.clockScale_logDeriv_definableOn_reg hdef Q i hne)
  let D_clock := clockChangeDomain_afterStateScaling _ D_scale Q.center Q.side
    (preparedClockDomain C.positiveCenterPiece hdef hopen Q) Subset.rfl
  let R₃ := R₂.clockChange Q.center Q.sideSign D_clock
  have hR3 : R₃.DefinableOn (previousClockBase Q.center Q.side ⁻¹' V) :=
    R₂.clockChange_definable Q.center Q.sideSign D_clock
      (PreparedFamily.previousClockBase_preimage_definable Q hdef) hR2
      (PreparedFamily.previousClockBase_center_definable Q hdef) (fun _ hv => hv)
  have hbase_sub : (s.innerCoreDiskData_reg C hV hdef hopen Q i hne hH hroom).base ⊆
      previousClockBase Q.center Q.side ⁻¹' V := fun _ hv => hv.1.1
  have hbase_def := (s.innerCoreDiskData_reg C hV hdef hopen Q i hne hH hroom).base_definable
  exact ⟨hR3.1.mono hbase_def hbase_sub, hR3.2.mono hbase_def hbase_sub⟩

end ScalarBoxState_reg

#print axioms PreparedFamily.clockScale_definableOn_reg
#print axioms PreparedFamily.clockScale_logDeriv_definableOn_reg
#print axioms preparedScaleCutoffBase_definable_reg
#print axioms preparedInnerClockBase_definable_reg
#print axioms ScalarBoxState_reg.innerCoreRationalData_reg
#print axioms ScalarBoxState_reg.innerCoreDiskData_reg
#print axioms ScalarBoxState_reg.innerCoreRational_definable_reg

end Hilbert16.ScalarSubdivision
