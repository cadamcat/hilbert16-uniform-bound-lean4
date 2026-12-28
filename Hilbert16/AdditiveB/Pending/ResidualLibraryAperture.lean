import Hilbert16.Blueprint.Elimination.AdditiveLibraries.AdditiveBCommonPrimitives
import Hilbert16.Blueprint.Elimination.AdditiveLibraries.AdditiveBLibrarySize
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBResidualTransformation
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBFormalCoefficients
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowCoefficientLibrary
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Terminal.Expressions
/-! # Admissible numerical bounds of the residual library below the lateral aperture -/

noncomputable section

namespace Hilbert16.AdditiveB

open Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/- Proof sketch. As `Hilbert16.AdditiveA.exists_library_size`
(`Hilbert16/AdditiveA/Pending/LibrarySize.lean:23`), with the amplitude room
`m := min (min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt)
  (P.ordinaryRadius / T.stateRadius * A.formal.fastRadius)` (positive by
`P.profileRadius_positive`, `A.formal.fastRadius_positive`, `T.geometry.tilt_positive`,
`P.ordinaryRadius_positive`, `T.stateRadius_positive`;
`m ≤ min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt` by `min_le_left`). Take
`threshold := θ`, `amplitude := κ * m`, `inputRadius := κ * P.ordinaryRadius`,
`parameterRadius := κ * P.ordinaryRadius`. With `κ ≤ 1/32`, `16 κ m ≤ m / 2`. Profile room:
`P.profile_inside` (`8 P.ρ < A.formal.profileRadius`), `A.formal.profileRoom`
(`8 A.ρ < T.profileRadius`), `A.formal.fastRoom` (`2 A.fast < T.fastRadius`); amplitude below
`1/4` from `m ≤ T.geometry.tilt < 1/8` (`T.geometry.tilt_small`). Input room: `P.ordinary_inside`,
`A.formal.ordinaryRoom` (`8 A.o < min T.parameterRadius T.stateRadius`), `T.stateRadius_small`.
Parameter room: the same with `T.parameterRadius_small`. All by `lt_min`, `min_le_left/right`,
`linarith`. -/
/-- Any positive fraction at most `1/32` of the common profile and fast rooms, of the lateral
aperture, and of the state-to-ordinary shift room (for the amplitude), and of the common ordinary
room (for the input and parameter bounds), with any threshold above the lateral one, is an
admissible numerical bound of the residual library.
Source: `06-additive.tex:11–15,129–170,193–205,1160–1169`. -/
theorem exists_residual_library_size_aperture {S : AdditiveBSpec}
    {T : AdditiveBResidualTransformation S} {A : AdditiveBSlowCoefficientLibrary T}
    (P : AdditiveBCommonPrimitives A) (κ θ : ℝ)
    (hκ : 0 < κ) (hκsmall : κ ≤ 1 / 32) (hθ : max 1 T.geometry.threshold < θ) :
    ∃ B : AdditiveBLibrarySize P, B.threshold = θ ∧
      B.amplitude = κ * min (min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt)
        (P.ordinaryRadius / T.stateRadius * A.formal.fastRadius) ∧
      B.inputRadius = κ * P.ordinaryRadius ∧
      B.parameterRadius = κ * P.ordinaryRadius := by
  let m : ℝ := min (min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt)
    (P.ordinaryRadius / T.stateRadius * A.formal.fastRadius)
  have hm : 0 < m :=
    lt_min (lt_min (lt_min P.profileRadius_positive A.formal.fastRadius_positive)
      T.geometry.tilt_positive)
      (mul_pos (div_pos P.ordinaryRadius_positive T.stateRadius_positive)
        A.formal.fastRadius_positive)
  have hfactor : 16 * κ ≤ (1 / 2 : ℝ) := by linarith
  have hampBound : 16 * (κ * m) ≤ m / 2 := by
    calc
      16 * (κ * m) = (16 * κ) * m := by ring
      _ ≤ (1 / 2) * m := mul_le_mul_of_nonneg_right hfactor hm.le
      _ = m / 2 := by ring
  have hscaled_lt (r : ℝ) (hmr : m ≤ r) (hr : 0 < r) :
      16 * (κ * m) < r := by
    calc
      16 * (κ * m) ≤ m / 2 := hampBound
      _ = (1 / 2 : ℝ) * m := by ring
      _ ≤ (1 / 2 : ℝ) * r := mul_le_mul_of_nonneg_left hmr (by norm_num)
      _ = r / 2 := by ring
      _ < r := by linarith
  have hPprofile : 16 * (κ * m) < P.profileRadius := by
    apply hscaled_lt
    · dsimp [m]
      exact le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_left _ _))
    · exact P.profileRadius_positive
  have hFast : 16 * (κ * m) < A.formal.fastRadius := by
    apply hscaled_lt
    · dsimp [m]
      exact le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_right _ _))
    · exact A.formal.fastRadius_positive
  have hTilt : m ≤ T.geometry.tilt := by
    dsimp [m]
    exact le_trans (min_le_left _ _) (min_le_right _ _)
  have hampSmall : κ * m < 1 / 4 := by
    have hsmall : κ * m ≤ m / 32 := by nlinarith [hampBound]
    calc
      κ * m ≤ m / 32 := hsmall
      _ ≤ T.geometry.tilt / 32 := by
        exact div_le_div_of_nonneg_right hTilt (by norm_num)
      _ < 1 / 4 := by linarith [T.geometry.tilt_small]
  have hPprofileFormal : P.profileRadius < A.formal.profileRadius := by
    linarith [P.profile_inside, P.profileRadius_positive]
  have hFormalProfileT : A.formal.profileRadius < T.profileRadius := by
    linarith [A.formal.profileRoom, A.formal.profileRadius_positive]
  have hFormalFastT : A.formal.fastRadius < T.fastRadius := by
    linarith [A.formal.fastRoom, A.formal.fastRadius_positive]
  have hTprofile : 16 * (κ * m) < T.profileRadius :=
    lt_trans hPprofile (lt_trans hPprofileFormal hFormalProfileT)
  have hTfast : 16 * (κ * m) < T.fastRadius :=
    lt_trans hFast hFormalFastT
  have hFormalProfile : 16 * (κ * m) < A.formal.profileRadius :=
    lt_trans hPprofile hPprofileFormal

  have hinputBound : 16 * (κ * P.ordinaryRadius) ≤ P.ordinaryRadius / 2 := by
    calc
      16 * (κ * P.ordinaryRadius) = (16 * κ) * P.ordinaryRadius := by ring
      _ ≤ (1 / 2) * P.ordinaryRadius :=
        mul_le_mul_of_nonneg_right hfactor P.ordinaryRadius_positive.le
      _ = P.ordinaryRadius / 2 := by ring
  have hinputP : 16 * (κ * P.ordinaryRadius) < P.ordinaryRadius := by
    calc
      16 * (κ * P.ordinaryRadius) ≤ P.ordinaryRadius / 2 := hinputBound
      _ < P.ordinaryRadius := by linarith [P.ordinaryRadius_positive]
  have hPordinaryFormal : P.ordinaryRadius < A.formal.ordinaryRadius := by
    linarith [P.ordinary_inside, P.ordinaryRadius_positive]
  have hFormalOrdinaryT : A.formal.ordinaryRadius < min T.parameterRadius T.stateRadius := by
    linarith [A.formal.ordinaryRoom, A.formal.ordinaryRadius_positive]
  have hFormalOrdinaryParam : A.formal.ordinaryRadius < T.parameterRadius :=
    lt_of_lt_of_le hFormalOrdinaryT (min_le_left _ _)
  have hFormalOrdinaryState : A.formal.ordinaryRadius < T.stateRadius :=
    lt_of_lt_of_le hFormalOrdinaryT (min_le_right _ _)
  have hinputFormal : 16 * (κ * P.ordinaryRadius) < A.formal.ordinaryRadius :=
    lt_trans hinputP hPordinaryFormal
  have hinputTstate : 16 * (κ * P.ordinaryRadius) < T.stateRadius :=
    lt_trans hinputFormal hFormalOrdinaryState
  have hTstateS : T.stateRadius < S.stateRadius := by
    linarith [T.stateRadius_small, S.stateRadius_positive]
  have hinputSstate : 16 * (κ * P.ordinaryRadius) < S.stateRadius :=
    lt_trans hinputTstate hTstateS

  have hTparamS : T.parameterRadius < S.parameterRadius := T.parameterRadius_small
  have hinputTparam : 16 * (κ * P.ordinaryRadius) < T.parameterRadius :=
    lt_trans hinputFormal hFormalOrdinaryParam
  have hinputSparam : 16 * (κ * P.ordinaryRadius) < S.parameterRadius :=
    lt_trans hinputTparam hTparamS
  refine ⟨{
    threshold := θ
    threshold_large := hθ
    amplitude := κ * m
    amplitude_positive := mul_pos hκ hm
    amplitude_small := hampSmall
    profile_room := lt_min hTprofile
      (lt_min hTfast (lt_min hFormalProfile (lt_min hFast hPprofile)))
    inputRadius := κ * P.ordinaryRadius
    inputRadius_positive := mul_pos hκ P.ordinaryRadius_positive
    input_room := lt_min hinputSstate
      (lt_min hinputTstate (lt_min hinputFormal hinputP))
    parameterRadius := κ * P.ordinaryRadius
    parameterRadius_positive := mul_pos hκ P.ordinaryRadius_positive
    parameter_room := lt_min hinputSparam
      (lt_min hinputTparam (lt_min hinputFormal hinputP))
  }, rfl, ?_, rfl, rfl⟩
  simp [m]

end Hilbert16.AdditiveB
