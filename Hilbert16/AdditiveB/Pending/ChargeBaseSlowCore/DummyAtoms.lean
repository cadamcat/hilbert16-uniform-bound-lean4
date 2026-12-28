import Hilbert16.AdditiveA.ComplexPassage
import Hilbert16.AdditiveB.ChargeBaseFlow
import Hilbert16.AdditiveB.ChargeCoreFraction
import Hilbert16.AdditiveB.ChargeDescription
import Hilbert16.AdditiveB.ComplexPassage
import Hilbert16.AdditiveB.PassageDefs
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.AtomInner
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.AtomMul
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.AtomOuter
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.AtomSpanAdd
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.AtomSpanMul
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.Atoms
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.BoxMono
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.DummyAtoms.PureLeftState
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.DummyAtoms.WordInner
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.DummyAtoms.WordOuter
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.DummyAtoms.WordTransfer
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.DummyEndpoint
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.DummyInitial
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.DummyMirror
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.DummyRecursion
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.DummyRegular
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.DummyTaylor
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.DummyTransfer
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.FringeTerm
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.InnerParamComp
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.InnerParamDeriv
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.InnerParamInverse
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.InnerTransformZero
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.MonomialFlow
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.NilpotentTransfer
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.ResidualAnchorWide
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.ResidualCongr
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.ResidualInnerParam
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.ResidualOuterSlot
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.ResidualPureLeft
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.TaylorComp
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.TransferDefs
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveLibraries.AdditiveBCommonPrimitives
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBResidualTransformation
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBRoomData2
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBFormalCoefficients
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowCoefficientLibrary
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
/-! # The dummy-charge coefficients as finite sums of atoms -/

noncomputable section

namespace Hilbert16.AdditiveB

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.AdditiveA (additiveAClockRoom additiveInnerRoom chargeArguments chargePower
  chargeFringeSum chargeFringeTerm chargeSeries chargeProfileSum chargeBoundedTerm inverseAction)
open scoped BigOperators

/-- The order-`n` Cauchy coefficient of the budget-`n` dummy flow is, up to `e^{-c ‖Q‖}`, a finite sum of atom values.
Source: `06-additive.tex:1147–1196`. -/
theorem exists_dummyCoeff_atoms
    {S : AdditiveBSpec} {T : AdditiveBResidualTransformation S}
    {A : AdditiveBSlowCoefficientLibrary T} (P : AdditiveBCommonPrimitives A) {c' θ : ℝ}
    (hc' : 0 < c') (hcc : c' ≤ additiveBChargeCoreFraction (additiveBRoomData S))
    (Pc : AdditiveBComplexPassage P c' θ) {a : ℕ} {K : ScalarKernel a}
    (C : AdditiveBCertificate K S) (hθC : additiveBChargeTheta' θ Pc ≤ C.threshold)
    (hamp : C.amplitude ≤ c' * min (min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt)
        (P.ordinaryRadius / T.stateRadius * A.formal.fastRadius))
    (hin : C.inputRadius ≤ c' * P.ordinaryRadius)
    (hpar : C.parameterSlack ≤ c' * P.ordinaryRadius)
    (T_cut_dummy : Bool → ℕ → ℝ)
    (u_dummy : Bool → ℕ → ℝ → ℂ → ℂ → AdditiveBBoundedPoint S → ℂ → ℝ → ℂ)
    (coeff : Bool → ℕ → ℕ → ℝ → ℂ → ℂ → AdditiveBBoundedPoint S → ℂ)
    (hcoeff_def : ∀ (upper : Bool) (K_budget n : ℕ) (R : ℝ) (q Q : ℂ)
      (y : AdditiveBBoundedPoint S),
      coeff upper K_budget n R q Q y =
        cauchyTaylorCoeff (dummyRadius T K_budget Q)
          (dummyEndpointValue T K_budget upper R q Q y (u_dummy upper K_budget R q Q y)) n)
    (hdummy_flow : ∀ (upper : Bool) (K_budget : ℕ) (q Q : ℂ),
      (q, Q) ∈ additiveWideClockRoom (additiveBChargeTheta0 Pc) (additiveBChargeSlope0 S Pc)
        (additiveBChargeAngle0 Pc) upper →
      T_cut_dummy upper K_budget < ‖Q‖ →
      ∀ y ∈ additiveBBoundedBox S
        (7 / 4 * (c' * min (min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt)
        (P.ordinaryRadius / T.stateRadius * A.formal.fastRadius)))
        (7 / 4 * (c' * P.ordinaryRadius)) (7 / 4 * (c' * P.ordinaryRadius)),
      ∀ R : ℝ, ‖Q‖ ≤ 4 * 2 * R → R ≤ 4 * 2 * ‖Q‖ →
        IsDummyTruncatedFlow T K_budget upper R q Q y (u_dummy upper K_budget R q Q y)) :
    let d := additiveBDenominator S
    let r := additiveBChargeRadius d
    let θ₀ := additiveBChargeTheta0 Pc
    let s₀ := additiveBChargeSlope0 S Pc
    let α₀ := additiveBChargeAngle0 Pc
    let room := additiveBChargeRoom C
      (7 / 4 * (c' * min (min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt)
        (P.ordinaryRadius / T.stateRadius * A.formal.fastRadius)))
      (7 / 4 * (c' * P.ordinaryRadius)) (7 / 4 * (c' * P.ordinaryRadius))
    ∀ (upper : Bool) (n : ℕ), ∃ (count : ℕ) (At : Fin count → SlowChargeAtom d r θ₀ s₀ α₀ room upper),
      ∃ T_link decay constant : ℝ, 0 < decay ∧ 0 < constant ∧
      ∀ q Q : ℂ, (q, Q) ∈ additiveWideClockRoom θ₀ s₀ α₀ upper → T_link < ‖Q‖ →
        ∀ w ∈ room, ∀ R : ℝ, ‖Q‖ ≤ 4 * 2 * R → R ≤ 4 * 2 * ‖Q‖ → ‖q‖ < 2 * R →
          ‖coeff upper n n R q Q (additiveBComplexBounded C w) - ∑ k : Fin count, (At k).value R q Q w‖ ≤
            constant * Real.exp (-(decay * ‖Q‖)) := by
  have _ := And.intro hθC (And.intro hamp (And.intro hin hpar))
  intro d r θ₀ s₀ α₀ room upper n
  have hflow : ∀ q Q : ℂ, (q, Q) ∈ additiveWideClockRoom θ₀ s₀ α₀ upper →
      T_cut_dummy upper n < ‖Q‖ → ∀ w ∈ room, ∀ R : ℝ,
        ‖Q‖ ≤ 4 * 2 * R → R ≤ 4 * 2 * ‖Q‖ →
          IsDummyTruncatedFlow T n upper R q Q (additiveBComplexBounded C w)
            (u_dummy upper n R q Q (additiveBComplexBounded C w)) :=
    fun q Q hqQ hQ w hw R hQR hRQ =>
      hdummy_flow upper n q Q hqQ hQ (additiveBComplexBounded C w)
        (chargeRoom_to_boundedBox_full P C hw) R hQR hRQ
  exact isAtomic_coeff_of_words P hc' hcc Pc C upper n
    (u_dummy upper n) (coeff upper n n) (T_cut_dummy upper n)
    (hcoeff_def upper n n) hflow
    (fun α => isAtomic_endpointPolynomial_coeff P hc' hcc Pc C upper n
      (u_dummy upper n) (T_cut_dummy upper n) hflow α)
    (fun hL w_word k => isAtomic_wordFundamental_outer P hc' hcc Pc C upper n
      (u_dummy upper n) (T_cut_dummy upper n) hflow hL w_word k)
    (fun hL w_word i m him => isAtomic_wordFundamental_inner P hc' hcc Pc C upper n
      (u_dummy upper n) (T_cut_dummy upper n) hflow hL w_word i m him)

end Hilbert16.AdditiveB
