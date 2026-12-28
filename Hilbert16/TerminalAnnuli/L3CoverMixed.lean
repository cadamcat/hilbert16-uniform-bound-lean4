import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Cases.ScalarSubarc
import Hilbert16.Blueprint.Terminal.Presentations
import Hilbert16.Challenge
import Hilbert16.TerminalAnnuli.AnnulusData
import Hilbert16.TerminalAnnuli.AnnulusDataDyn
import Hilbert16.TerminalAnnuli.GenMixedLetter
import Hilbert16.TerminalAnnuli.L2Room
import Hilbert16.TerminalAnnuli.L3Factor
import Hilbert16.TerminalAnnuli.L3MxBase
import Hilbert16.TerminalAnnuli.L3PathBounds
import Hilbert16.TerminalAnnuli.L3PathData
import Hilbert16.TerminalAnnuli.L3PathFull
import Hilbert16.TerminalAnnuli.L3Rep
import Hilbert16.TerminalAnnuli.L3SpecData
import Hilbert16.TerminalAnnuli.L3Zero
import Hilbert16.TerminalAnnuli.LogAtlas
import Hilbert16.TerminalAnnuli.LogReverse
import Hilbert16.TerminalAnnuli.LogSpec
import Hilbert16.TerminalAnnuli.MixedExistence
import Hilbert16.TerminalAnnuli.MixedField
import Hilbert16.TerminalAnnuli.MixedKernel
import Hilbert16.TerminalAnnuli.RoomFit
import Hilbert16.TerminalAnnuli.SubarcClock
/-!
# Single trimmed mixed letters of a small-slope cell

Given the straightened passage data of an increasing subarc and the room
facts for its ends, the subarc is represented by the trimmed mixed letter
over the charts of its ends. Passage data and the slope-relative room facts
are produced at cover assembly (from `l3_path_data` and the slope rewrite);
here they are hypotheses, so every proof is a short application.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Set Metric Hilbert16.Blueprint

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}

/-! Heartbeat budget: see `L3CoverCell` (same unfolding through the
straightening construction when letters meet cells). -/
set_option maxHeartbeats 1000000 in

/-- An increasing subarc with passage data and admitted ends is represented
by its trimmed mixed letter. -/
theorem l3_m_single (C : LogChartAtlas P) {ε : ℝ} (N : AnnulusData P ε)
    (Z : L3CellData C N) (q : Space N.factor.ordinaryCount)
    (hT0 : Z.T.o0 = complexify q)
    {κ : ℚ} (R : L3Rates Z.S0 (l3aq C N) N.profiles.statePower κ)
    (hm : N.statePower = 1) (hc : N.clockPower = 0)
    (hε : ε < N.factor.radius / 2)
    (hs : Z.T.PathSmall ε)
    (hRβ : R.βmax = Z.T.βmax)
    (o0r : Space N.factor.ordinaryCount)
    (ho0r : ‖complexify o0r - Z.T.o0‖ ≤ Z.T.δ / 4)
    (pc Amax : ℝ) (hA : 0 < Amax) (Rz ρη ρX : ℝ) (hRz : 0 < Rz) (hρη0 : 0 < ρη)
    (hρX0 : 0 < ρX)
    (hρη : ρη ≤ Z.T.δ / 4)
    (hρX : ρX * Real.exp (Z.T.βmax * Rz) ≤ min Z.T.r0 Z.T.rF)
    (hAmax : |pc| + ρη ≤ Amax)
    (M1 : MixedRoom (l3SpecData Z.T R Z.hβ o0r ho0r pc Amax hA Rz ρη ρX hRz hρη0
      hρX0 hρη hρX hAmax).spec)
    (M2 : MixedRoom (l3SpecData Z.T R Z.hβ o0r ho0r pc Amax hA Rz ρη ρX hRz hρη0
      hρX0 hρη hρX hAmax).reverse.spec)
    (hamp1 : Z.y0 * Real.exp (R.βmax * (2 * Z.Zb R.slope R.am)) < M1.amp)
    (hamp2 : Z.y0 * Real.exp (R.βmax * (2 * Z.Zb R.slope R.am)) < M2.amp)
    (hmax1 : R.slope < M1.maxSlope) (hmax2 : R.slope < M2.maxSlope)
    (hpc1 : |pc| + R.slope < M1.pSlack) (hpc2 : |pc| + R.slope < M2.pSlack)
    (hfit1 : RoomFit M1) (hfit2 : RoomFit M2)
    (βmin : ℝ) (hβmin : ∀ j ∈ Z.S0, βmin ≤ |(N.profiles.statePower j : ℝ)|)
    (M : MixedRoom (l3SpecData Z.T R Z.hβ o0r ho0r pc Amax hA Rz ρη ρX hRz hρη0
      hρX0 hρη hρX hAmax).spec)
    (lib : RetestablePrimitiveLibrary (.mixed (l3SpecData Z.T R Z.hβ o0r ho0r pc Amax hA
      Rz ρη ρX hRz hρη0 hρX0 hρη hρX hAmax).spec (M.certificate rfl)))
    (ΔW : ℝ) (hΔW : 0 < ΔW)
    (Lit : L3LiteralSystems C N)
    (V : PolynomialVectorField) (curve : ℝ → Plane) (start finish : ℝ)
    (h : ScalarSubarc P V curve start finish)
    (i j : Fin C.count) (PD : L3Path Z R i j V curve start finish)
    (hclose : ‖N.factor.ordinary (A.parameter V) - q‖ < Z.T.δ / 2)
    (ho1 : ‖N.factor.ordinary (A.parameter V) - o0r‖ < M1.pSlack)
    (ho2 : ‖N.factor.ordinary (A.parameter V) - o0r‖ < M2.pSlack)
    (hsgn : 0 < (κ : ℝ) * signedAmpD C N (A.parameter V))
    (hampM : Z.y0 * Real.exp (-(min βmin (R.am / 2 / R.slope) * ΔW) +
      R.βmax * (4 * Z.Zb R.slope R.am)) < M.amp)
    (hmaxM : R.slope < M.maxSlope)
    (hηM : ‖(Fin.snoc (α := fun _ => ℝ) (N.factor.ordinary (A.parameter V))
      ((κ : ℝ) * PD.s) : Space (N.factor.ordinaryCount + 1)) -
      Fin.snoc (α := fun _ => ℝ) o0r pc‖ < M.pSlack)
    (hlong : 2 * ΔW < PD.s * ((C.sign : ℝ) * logClockAlong P V curve finish -
      (C.sign : ℝ) * logClockAlong P V curve start))
    (Tmax : ℝ) (hTmax : 0 < Tmax) (htmax : ΔW / PD.s < Tmax) :
    Nonempty (TerminalSubarc
      (gMLetter (G := Z.G) (i := i) (j := j) (T := Z.T) (L := Z.L) (aq := l3aq C N)
        (D := l3SpecData Z.T R Z.hβ o0r ho0r pc Amax hA Rz ρη ρX hRz hρη0 hρX0 hρη
          hρX hAmax) (M1 := M1) (M2 := M2) (ΔW := ΔW) (κ := (κ : ℝ)) (M := M) (Tmax := Tmax) lib
        (Lit.mixed Z _ M1 M2 ΔW (κ : ℝ) M Tmax lib hΔW hTmax hfit1 hfit2 i j)
        N.factor.ordinary (signedAmpD C N) (annulusChiD N))
      V curve start finish) := by
  have hord : complexify (N.factor.ordinary (A.parameter V)) ∈ ball Z.T.o0 (Z.T.δ / 2) := by
    have hsub : complexify (N.factor.ordinary (A.parameter V)) - complexify q
        = complexify (N.factor.ordinary (A.parameter V) - q) := by
      ext l
      simp [complexify, Pi.sub_apply, Complex.ofReal_sub]
    rw [hT0, mem_ball, dist_eq_norm, hsub, norm_complexify]
    exact hclose
  exact l3_m_rep C N Lit Z hm hc hε hs R hRβ o0r ho0r pc Amax hA Rz ρη ρX hRz hρη0
    hρX0 hρη hρX hAmax M1 M2 hamp1 hamp2 hmax1 hmax2 hpc1 hpc2 hfit1 hfit2 βmin hβmin M lib ΔW
    hΔW V curve start finish h i j PD hord ho1 ho2 hsgn hampM hmaxM hηM hlong Tmax hTmax htmax

#print axioms l3_m_single

end Hilbert16.TerminalAnnuli
