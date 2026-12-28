import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Presentations
import Hilbert16.Challenge
import Hilbert16.TerminalAnnuli.AnnulusData
import Hilbert16.TerminalAnnuli.AnnulusDataDyn
import Hilbert16.TerminalAnnuli.GenLayerArgs
import Hilbert16.TerminalAnnuli.GenLayerLetter
import Hilbert16.TerminalAnnuli.L3Branch
import Hilbert16.TerminalAnnuli.L3Factor
import Hilbert16.TerminalAnnuli.L3FactorField
import Hilbert16.TerminalAnnuli.L3Flat
import Hilbert16.TerminalAnnuli.L3MxBase
import Hilbert16.TerminalAnnuli.L3PathBounds
import Hilbert16.TerminalAnnuli.L3PathEst
import Hilbert16.TerminalAnnuli.L3PathFull
import Hilbert16.TerminalAnnuli.L3PathPack
import Hilbert16.TerminalAnnuli.L3SpecData
import Hilbert16.TerminalAnnuli.L3Zero
import Hilbert16.TerminalAnnuli.LogAtlas
import Hilbert16.TerminalAnnuli.LogRecovery
import Hilbert16.TerminalAnnuli.SubarcClock
/-!
# Path data of a small-slope cell

The path package of an increasing piece of an actual path, bundled: the
logarithmic state as a function of the oriented clock, the straightened
slope `κ s`, the letter values, the straightened profile bound, the
straightened law and the displacement bound. Profiles of the straightened
state then grow or decay from either end at their straight-line rate, up to
the displacement.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Set Metric Hilbert16.Blueprint
open scoped Real

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}

/-- Path data of an increasing piece of an actual path in a cell. -/
structure L3Path {C : LogChartAtlas P} {ε : ℝ} {N : AnnulusData P ε} (Z : L3CellData C N)
    {κ : ℚ} (R : L3Rates Z.S0 (l3aq C N) N.profiles.statePower κ) (i j : Fin C.count)
    (V : PolynomialVectorField) (γ : ℝ → Plane) (α β : ℝ) where
  W : ℝ → ℝ
  s : ℝ
  s_pos : 0 < s
  s_le : s ≤ R.slope
  inc : (C.sign : ℝ) * logClockAlong P V γ α < (C.sign : ℝ) * logClockAlong P V γ β
  ubase : Fin.append (Z.par V) (endpointPair (γ α) (γ β)) ∈ gUBase Z.G i j Z.T Z.L (l3aq C N)
  ΘL : gΘL (G := Z.G) i (Fin.append (Z.par V) (endpointPair (γ α) (γ β))) =
    (C.sign : ℝ) * logClockAlong P V γ α
  ΥL : gΥL (G := Z.G) i (Fin.append (Z.par V) (endpointPair (γ α) (γ β))) =
    Z.T.straightState (N.factor.ordinary (A.parameter V)) (annulusChiD N (A.parameter V))
      (W ((C.sign : ℝ) * logClockAlong P V γ α))
  ΘR : gΘR (G := Z.G) j (Fin.append (Z.par V) (endpointPair (γ α) (γ β))) =
    (C.sign : ℝ) * logClockAlong P V γ β
  ΥR : gΥR (G := Z.G) j (Fin.append (Z.par V) (endpointPair (γ α) (γ β))) =
    Z.T.straightState (N.factor.ordinary (A.parameter V)) (annulusChiD N (A.parameter V))
      (W ((C.sign : ℝ) * logClockAlong P V γ β))
  phat : gPhat Z.G i Z.T Z.L (l3aq C N) (Fin.append (Z.par V) (endpointPair (γ α) (γ β))) =
    (κ : ℝ) * s
  ybound : ∀ ϑ ∈ Icc ((C.sign : ℝ) * logClockAlong P V γ α) ((C.sign : ℝ) * logClockAlong P V γ β),
    ∀ j, |logTrajProfiles (l3aq C N) N.profiles.statePower (annulusChiD N (A.parameter V)) ϑ
      (Z.T.straightState (N.factor.ordinary (A.parameter V)) (annulusChiD N (A.parameter V))
        (W ϑ)) j| ≤ Z.y0
  law : ∀ ϑ ∈ Icc ((C.sign : ℝ) * logClockAlong P V γ α) ((C.sign : ℝ) * logClockAlong P V γ β),
    HasDerivAt (fun θ => Z.T.straightState (N.factor.ordinary (A.parameter V))
        (annulusChiD N (A.parameter V)) (W θ))
      (((κ : ℝ) * s) * Z.T.field.realValue (Fin.append (Fin.append
        (N.factor.ordinary (A.parameter V))
        (logTrajProfiles (l3aq C N) N.profiles.statePower (annulusChiD N (A.parameter V)) ϑ
          (Z.T.straightState (N.factor.ordinary (A.parameter V))
            (annulusChiD N (A.parameter V)) (W ϑ)))) (fun _ : Fin 1 => (0 : ℝ)))) ϑ
  flat : ∀ ϑ ∈ Icc ((C.sign : ℝ) * logClockAlong P V γ α) ((C.sign : ℝ) * logClockAlong P V γ β),
    Z.T.flatField.realValue (Fin.append (Fin.append (N.factor.ordinary (A.parameter V))
        (logTrajProfiles (l3aq C N) N.profiles.statePower (annulusChiD N (A.parameter V)) ϑ
          (Z.T.straightState (N.factor.ordinary (A.parameter V))
            (annulusChiD N (A.parameter V)) (W ϑ)))) (fun _ : Fin 1 => (0 : ℝ))) =
      Z.T.field.realValue (Fin.append (Fin.append (N.factor.ordinary (A.parameter V))
        (logTrajProfiles (l3aq C N) N.profiles.statePower (annulusChiD N (A.parameter V)) ϑ
          (Z.T.straightState (N.factor.ordinary (A.parameter V))
            (annulusChiD N (A.parameter V)) (W ϑ)))) (fun _ : Fin 1 => (0 : ℝ)))
  disp : ∀ ϑ ∈ Icc ((C.sign : ℝ) * logClockAlong P V γ α) ((C.sign : ℝ) * logClockAlong P V γ β),
    |Z.T.straightState (N.factor.ordinary (A.parameter V)) (annulusChiD N (A.parameter V)) (W ϑ) -
      Z.T.straightState (N.factor.ordinary (A.parameter V)) (annulusChiD N (A.parameter V))
        (W ((C.sign : ℝ) * logClockAlong P V γ α)) -
      (κ : ℝ) * s * (ϑ - (C.sign : ℝ) * logClockAlong P V γ α)| ≤ Z.Zb R.slope R.am

/-- Path data exist for increasing pieces of actual paths in a cell. -/
theorem l3_path_data {C : LogChartAtlas P} {ε : ℝ} {N : AnnulusData P ε} (Z : L3CellData C N)
    (hm : N.statePower = 1) (hc : N.clockPower = 0) (hε : ε < N.factor.radius / 2)
    (hs : Z.T.PathSmall ε) (hε0 : ε ≤ Z.ε₀) {κ : ℚ}
    (R : L3Rates Z.S0 (l3aq C N) N.profiles.statePower κ) (hRβ : R.βmax = Z.T.βmax)
    (hry : (N.profiles.count : ℝ) * Z.y0 < Z.T.rF) (hy0r : Z.y0 < Z.T.rF)
    (hsmallK : R.βmax * R.slope * (Z.T.fastK * Z.y0) ≤ R.am / 4)
    (i j : Fin C.count) (V : PolynomialVectorField) (hV : V.DegreeLE d)
    (γ : ℝ → Plane) {α β : ℝ} (hαβ : α < β)
    (hγ : ∀ s ∈ Icc α β, HasDerivAt γ (V.toFun (γ s)) s)
    (hreg : ∀ s ∈ Icc α β, Fin.append (A.parameter V) (planeCoordinates (γ s)) ∈ P.region)
    (hinc : (C.sign : ℝ) * logClockAlong P V γ α < (C.sign : ℝ) * logClockAlong P V γ β)
    (hord : complexify (N.factor.ordinary (A.parameter V)) ∈ ball Z.T.o0 (Z.T.δ / 2))
    (hord4 : complexify (N.factor.ordinary (A.parameter V)) ∈ ball Z.T.o0 (Z.T.δ / 4))
    (hdomL : Fin.append (C.param V) (planeCoordinates (γ α)) ∈ C.domain i)
    (hdomR : Fin.append (C.param V) (planeCoordinates (γ β)) ∈ C.domain j)
    (hsgn : 0 < (κ : ℝ) * signedAmpD C N (A.parameter V))
    (hslope : |signedAmpD C N (A.parameter V)| * (3 / 2) ≤ R.slope) :
    Nonempty (L3Path Z R i j V γ α β) := by
  obtain ⟨hub, W, s, hspos, hsle, hΘL, hΥL, hΘR, hΥR, hphat, hy, hlaw, hdisp⟩ :=
    l3_path_full Z hm hc hε hs hε0 R hRβ hry hy0r hsmallK i j V hV γ hαβ hγ hreg hinc hord hord4
      hdomL hdomR hsgn hslope
  have hK := Z.T.fastK_nonneg
  have hy0nn : 0 ≤ Z.y0 := by
    unfold L3CellData.y0; exact mul_nonneg hs.pos.le (Real.exp_pos _).le
  refine ⟨⟨W, s, hspos, hsle, hinc, hub, hΘL, hΥL, hΘR, hΥR, hphat, hy,
    fun ϑ hϑ => (hlaw ϑ hϑ).1, fun ϑ hϑ => (hlaw ϑ hϑ).2, fun ϑ hϑ => ?_⟩⟩
  refine (hdisp ϑ hϑ).trans ?_
  unfold L3CellData.Zb
  have hm : 0 ≤ 2 / (R.am / 2) := by have := R.am_pos; positivity
  have h2 : 0 ≤ 2 * (N.profiles.count * Z.y0) := by positivity
  apply mul_le_mul_of_nonneg_right _ hm
  apply mul_le_mul_of_nonneg_right _ h2
  exact mul_le_mul_of_nonneg_right hsle hK

/-- Growth of a logarithmic profile under a displacement bound. -/
theorem profile_disp_le (χj aj βj θ1 θ2 v1 v2 q Zd : ℝ)
    (hz : |v2 - v1 - q * (θ2 - θ1)| ≤ Zd) :
    |χj * Real.exp (aj * θ2 + βj * v2)| ≤
      |χj * Real.exp (aj * θ1 + βj * v1)| *
        Real.exp ((aj + βj * q) * (θ2 - θ1) + |βj| * Zd) := by
  rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _), mul_assoc,
    ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  apply Real.exp_le_exp.mpr
  have : βj * (v2 - v1 - q * (θ2 - θ1)) ≤ |βj| * Zd :=
    (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hz (abs_nonneg _))
  nlinarith

#print axioms l3_path_data
#print axioms profile_disp_le

end Hilbert16.TerminalAnnuli
