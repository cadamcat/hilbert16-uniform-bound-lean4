import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.PackageProofs.RetainedContours.Construction.Band
import Hilbert16.PackageProofs.RetainedContours.Construction.BandPart1
import Hilbert16.PackageProofs.RetainedContours.Construction.Regime
import Hilbert16.PackageProofs.RetainedContours.Construction.RoomEstPart1
import Hilbert16.PackageProofs.RetainedContours.Construction.RoomEstPart4
import Hilbert16.PackageProofs.RetainedContours.Construction.RoomPart1
import Hilbert16.PackageProofs.RetainedContours.Construction.Slice
/-! # The own-scale cost of a good collar -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Hilbert16.Blueprint Hilbert16.PackageProofs.RetainedContours

/-- The own-scale cost in a good collar is bounded using any geometry
constant at least four. Source `02-flags.tex:581–597` and
`04-calculus.tex:795–812`. -/
theorem initialSetup_good_cost
    {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    {D : Bool → Fin m → BandDetermination P} {N : ℕ} {width start : ℝ}
    {H : PathEstimates P D N width start} (T : Setup H)
    (sign : Bool) (j : Fin m) {u t c : ℝ} (late : T.S0 < u) (constant : 4 ≤ c)
    (collar : |t - T.good sign j u| < T.cw j u) :
    ((D sign j).scale j (atHeight sign u t)).re ≤ c * T.ε j * P.joinCost j u := by
  obtain ⟨_, _, height, _, cosine⟩ := T.collar_props sign j late collar
  have regime := T.reg late
  have rate := regime.rate_pos' j
  have epsilon := T.ε_pos j
  have logBound := (rl_bounds regime T.hw sign (le_refl j) height).2
  have expBound : Real.exp (rl (D sign j) sign j u t) ≤
      Real.exp (P.referenceLog j u) * (51 / 50) := by
    calc
      _ ≤ Real.exp (P.referenceLog j u + H.error.value u) := Real.exp_le_exp.mpr logBound
      _ = Real.exp (P.referenceLog j u) * Real.exp (H.error.value u) := Real.exp_add _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (exp_err_le regime) (Real.exp_pos _).le
  rw [scale_re_eq, FreePath.joinCost, FreePath.scale]
  calc
    _ ≤ Real.exp (rl (D sign j) sign j u t) * ((126 / 100) * T.ε j / P.rate j u) :=
      mul_le_mul_of_nonneg_left cosine (Real.exp_pos _).le
    _ ≤ Real.exp (P.referenceLog j u) * (51 / 50) * ((126 / 100) * T.ε j / P.rate j u) :=
      mul_le_mul_of_nonneg_right expBound (by positivity)
    _ = ((51 / 50) * (126 / 100)) * T.ε j * (Real.exp (P.referenceLog j u) / P.rate j u) := by
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply mul_le_mul_of_nonneg_right _ epsilon.le
      linarith only [constant]

#print axioms initialSetup_good_cost

end Hilbert16.FramePolynomial.ChartRoomAssembly
