import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Cases.ScalarSubarc
import Hilbert16.Blueprint.Terminal.LetterSystems
import Hilbert16.Blueprint.Terminal.Presentations
import Hilbert16.Challenge
import Hilbert16.TerminalAnnuli.AnnulusData
import Hilbert16.TerminalAnnuli.GenLayerArgs
import Hilbert16.TerminalAnnuli.GenN
import Hilbert16.TerminalAnnuli.GenNSubarc
import Hilbert16.TerminalAnnuli.L2Room
import Hilbert16.TerminalAnnuli.L3Branch
import Hilbert16.TerminalAnnuli.L3Factor
import Hilbert16.TerminalAnnuli.L3Flat
import Hilbert16.TerminalAnnuli.L3FwdBwd
import Hilbert16.TerminalAnnuli.L3MxBase
import Hilbert16.TerminalAnnuli.L3NBase
import Hilbert16.TerminalAnnuli.L3NZero
import Hilbert16.TerminalAnnuli.L3PathBounds
import Hilbert16.TerminalAnnuli.L3PathData
import Hilbert16.TerminalAnnuli.L3PathFull
import Hilbert16.TerminalAnnuli.L3SpecData
import Hilbert16.TerminalAnnuli.L3Zero
import Hilbert16.TerminalAnnuli.L3ZeroCommon
import Hilbert16.TerminalAnnuli.LayerKernel
import Hilbert16.TerminalAnnuli.LayerRoom
import Hilbert16.TerminalAnnuli.LayerTrims
import Hilbert16.TerminalAnnuli.LogAtlas
import Hilbert16.TerminalAnnuli.LogLayerField
import Hilbert16.TerminalAnnuli.LogLayerSpec
import Hilbert16.TerminalAnnuli.LogReverse
import Hilbert16.TerminalAnnuli.LogSpec
import Hilbert16.TerminalAnnuli.MixedExistence
import Hilbert16.TerminalAnnuli.SubarcClock
/-!
# Representation of long small-slope subarcs by chained mixed letters

Given the finite expression system of a chained mixed letter, an increasing
subarc of a cell long enough for two trims and two one-rate stretches of
clock-ratio length `Δ_W`, with its slope below the one-rate threshold
ratio, is represented by the chained letter over the charts of its ends.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Set Metric Hilbert16.Blueprint
open scoped Real

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}

variable {C : LogChartAtlas P} {ε : ℝ} {N : AnnulusData P ε} (Z : L3CellData C N)
  {κ : ℚ} (R : L3Rates Z.S0 (l3aq C N) N.profiles.statePower κ)
  (hRβ : R.βmax = Z.T.βmax) (βmin : ℝ) (hβmin : ∀ j ∈ Z.S0, βmin ≤ |(N.profiles.statePower j : ℝ)|)
  (o0r : Space N.factor.ordinaryCount) (ho0r : ‖complexify o0r - Z.T.o0‖ ≤ Z.T.δ / 4) (pc : ℝ)
  (Amax : ℝ) (hA : 0 < Amax) (Rz ρη ρX : ℝ) (hRz : 0 < Rz) (hρη0 : 0 < ρη) (hρX0 : 0 < ρX)
  (hρη : ρη ≤ Z.T.δ / 4)
  (hρX : ρX * Real.exp (Z.T.βmax * Rz) ≤ min Z.T.r0 Z.T.rF) (hAmax : |pc| + ρη ≤ Amax)

local notation "DD" =>
  l3SpecData Z.T R Z.hβ o0r ho0r pc Amax hA Rz ρη ρX hRz hρη0 hρX0 hρη hρX hAmax

include hRβ hβmin in
/-- Long increasing subarcs of small slope are represented by chained mixed
letters. -/
theorem l3_n_rep (hm : N.statePower = 1) (hc : N.clockPower = 0) (hε : ε < N.factor.radius / 2)
    (hs : Z.T.PathSmall ε)
    (M1 : MixedRoom (DD).spec) (M2 : MixedRoom (DD).reverse.spec)
    (M : MixedRoom (DD).spec) (Δ : ℝ) (hΔ : 0 < Δ) (ΔW : ℝ) (hΔW : 0 < ΔW)
    {uL uR oL oR : ℕ}
    (LU : LogLayerData uL uR Z.S0.card N.profiles.count N.factor.ordinaryCount)
    (MU : LayerRoom LU.spec) (hFU : LayerFit LU (l3aq C N)) (hLUF : LU.factor = Z.T.flatField)
    (hLUβ : LU.I.β = N.profiles.statePower) (hLUκ : LU.I.κ = κ)
    (hτLU : ∀ i, LU.I.τ (.inl i) ∉ Z.S0 ∧ l3aq C N (LU.I.τ (.inl i)) < 0)
    (hτRU : ∀ i, LU.I.τ (.inr (.inl i)) ∉ Z.S0 ∧ ¬ l3aq C N (LU.I.τ (.inr (.inl i))) < 0)
    (LO : LogLayerData oL oR Z.S0.card N.profiles.count N.factor.ordinaryCount)
    (MO : LayerRoom LO.spec) (hFO : LayerFit LO (l3aq C N)) (hLOF : LO.factor = Z.T.flatField)
    (hLOβ : LO.I.β = N.profiles.statePower) (hLOκ : LO.I.κ = κ)
    (hτLO : ∀ i, LO.I.τ (.inl i) ∉ Z.S0 ∧ l3aq C N (LO.I.τ (.inl i)) < 0)
    (hτRO : ∀ i, LO.I.τ (.inr (.inl i)) ∉ Z.S0 ∧ ¬ l3aq C N (LO.I.τ (.inr (.inl i))) < 0)
    (hthr : 0 < MO.thr) (lib : RetestablePrimitiveLibrary (.layer LO.spec (MO.certificate hthr)))
    (V : PolynomialVectorField) (curve : ℝ → Plane) (start finish : ℝ)
    (h : ScalarSubarc P V curve start finish) (i j : Fin C.count)
    (sys : TerminalLetterSystem (gNPresentation Z.G i j Z.T Z.L (l3aq C N) (DD) M1 M2 Δ LU MU M
      LO MO ΔW (κ : ℝ)))
    (PD : L3Path Z R i j V curve start finish)
    (hord : complexify (N.factor.ordinary (A.parameter V)) ∈ ball Z.T.o0 (Z.T.δ / 2))
    (hsgn : 0 < (κ : ℝ) * signedAmpD C N (A.parameter V))
    (hamp1 : Z.y0 * Real.exp (R.βmax * (2 * Z.Zb R.slope R.am)) < M1.amp)
    (hamp2 : Z.y0 * Real.exp (R.βmax * (2 * Z.Zb R.slope R.am)) < M2.amp)
    (hmax1 : R.slope < M1.maxSlope) (hmax2 : R.slope < M2.maxSlope)
    (hpc1 : |pc| + R.slope < M1.pSlack) (hpc2 : |pc| + R.slope < M2.pSlack)
    (hordc1 : ‖N.factor.ordinary (A.parameter V) - o0r‖ < M1.pSlack)
    (hordc2 : ‖N.factor.ordinary (A.parameter V) - o0r‖ < M2.pSlack)
    (hampU : Z.y0 * Real.exp (-(R.am / 2) * Δ + R.βmax * (4 * Z.Zb R.slope R.am)) < MU.amp)
    (hampO : Z.y0 * Real.exp (-(R.am / 2) * Δ + R.βmax * (4 * Z.Zb R.slope R.am)) < MO.amp)
    (hampM : Z.y0 * Real.exp (-(min βmin (R.am / 2 / R.slope) * ΔW) +
      R.βmax * (4 * Z.Zb R.slope R.am)) < M.amp)
    (hmaxM : R.slope < M.maxSlope)
    (hηM : ‖(Fin.snoc (α := fun _ => ℝ) (N.factor.ordinary (A.parameter V)) ((κ : ℝ) * PD.s) :
      Space (N.factor.ordinaryCount + 1)) - Fin.snoc (α := fun _ => ℝ) o0r pc‖ < M.pSlack)
    (hrU : (LU.Da : ℝ) * MU.thr < ΔW / PD.s) (hrO : (LO.Da : ℝ) * MO.thr < ΔW / PD.s)
    (hηU : ‖layerPar (N.factor.ordinary (A.parameter V)) ((κ : ℝ) * PD.s)
      (fun s' => annulusChiD N (A.parameter V) (LU.I.τ (.inr (.inr s'))) *
        Real.exp ((l3aq C N (LU.I.τ (.inr (.inr s'))) : ℝ) *
            ((C.sign : ℝ) * logClockAlong P V curve start + Δ) +
          ((LU.I.β (LU.I.τ (.inr (.inr s')))) : ℝ) *
            PD.Wt ((C.sign : ℝ) * logClockAlong P V curve start + Δ)))
      ((LU.I.κ : ℝ) * ((κ : ℝ) * PD.s) *
        (((C.sign : ℝ) * logClockAlong P V curve start + Δ + ΔW / PD.s) -
        ((C.sign : ℝ) * logClockAlong P V curve start + Δ))) - LU.parameterCenter‖ < MU.pSlack)
    (hηO : ‖layerPar (N.factor.ordinary (A.parameter V)) ((κ : ℝ) * PD.s)
      (fun s' => annulusChiD N (A.parameter V) (LO.I.τ (.inr (.inr s'))) *
        Real.exp ((l3aq C N (LO.I.τ (.inr (.inr s'))) : ℝ) *
            ((C.sign : ℝ) * logClockAlong P V curve finish - Δ - ΔW / PD.s) +
          ((LO.I.β (LO.I.τ (.inr (.inr s')))) : ℝ) *
            PD.Wt ((C.sign : ℝ) * logClockAlong P V curve finish - Δ - ΔW / PD.s)))
      ((LO.I.κ : ℝ) * ((κ : ℝ) * PD.s) * (((C.sign : ℝ) * logClockAlong P V curve finish - Δ) -
        ((C.sign : ℝ) * logClockAlong P V curve finish - Δ - ΔW / PD.s))) -
        LO.parameterCenter‖ < MO.pSlack)
    (hlong : 2 * Δ + 2 * (ΔW / PD.s) <
      (C.sign : ℝ) * logClockAlong P V curve finish - (C.sign : ℝ) * logClockAlong P V curve start) :
    Nonempty (TerminalSubarc
      (gNLetter Z.G i j Z.T Z.L (l3aq C N) (DD) M1 M2 Δ LU MU M LO MO ΔW (κ : ℝ) hthr lib sys
        N.factor.ordinary (signedAmpD C N) (annulusChiD N))
      V curve start finish) := by
  have hfI : finish ∈ Icc start finish := right_mem_Icc.mpr h.ordered.le
  have hy0 : 0 ≤ Z.y0 := by
    unfold L3CellData.y0; exact mul_nonneg hs.pos.le (Real.exp_pos _).le
  have hκa := R.κ_abs
  have hκ2 : (κ : ℝ) * κ = 1 := by rcases R.κ_cases with h' | h' <;> simp [h']
  have hbase := l3_n_base Z hy0 R hRβ βmin hβmin o0r ho0r pc Amax hA Rz ρη ρX hRz hρη0 hρX0 hρη
    hρX hAmax M1 M2 M Δ hΔ ΔW hΔW LU MU hFU hLUF hLUβ hLUκ hτLU hτRU LO MO hLOβ hτLO hτRO PD hord
    hamp1 hamp2 hmax1 hmax2 hpc1 hpc2 hordc1 hordc2 hampU hampO hampM hmaxM hηM hrU hrO hηU hηO
    hlong
  refine gen_n_terminal_subarc Z.G i j Z.T Z.L (l3aq C N) _ M1 M2 Δ LU MU M LO MO ΔW (κ : ℝ)
    hthr lib sys hΔ N.factor.ordinary (signedAmpD C N) (annulusChiD N) V h.degree curve start
    finish h (N.positive_state _ (h.admissible finish hfI)) ?_ ?_ (Z.T.field_zero_one _ hord) hbase
    (l3_n_zero Z hm hc hε hs _ rfl rfl rfl R.κ_cases M1 M2 Δ hΔ LU MU hFU hLUF hLUβ hLUκ M LO MO
      hFO hLOF hLOβ hLOκ ΔW (κ : ℝ) hΔW i j V h.degree hsgn hord)
  · show (κ : ℝ) * |_| = _
    rw [PD.phat, abs_mul, hκa, one_mul, abs_of_pos PD.s_pos]
  · show (κ : ℝ) * _ = |_|
    rw [PD.phat, abs_mul, hκa, one_mul, abs_of_pos PD.s_pos, ← mul_assoc, hκ2, one_mul]

#print axioms l3_n_rep

end Hilbert16.TerminalAnnuli
