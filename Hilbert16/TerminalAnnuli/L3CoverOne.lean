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
import Hilbert16.TerminalAnnuli.GenOLetter
import Hilbert16.TerminalAnnuli.L2Room
import Hilbert16.TerminalAnnuli.L3Factor
import Hilbert16.TerminalAnnuli.L3Flat
import Hilbert16.TerminalAnnuli.L3FwdBwd
import Hilbert16.TerminalAnnuli.L3MxBase
import Hilbert16.TerminalAnnuli.L3PathBounds
import Hilbert16.TerminalAnnuli.L3PathData
import Hilbert16.TerminalAnnuli.L3PathFull
import Hilbert16.TerminalAnnuli.L3Rep
import Hilbert16.TerminalAnnuli.L3SpecData
import Hilbert16.TerminalAnnuli.L3Zero
import Hilbert16.TerminalAnnuli.LayerKernel
import Hilbert16.TerminalAnnuli.LayerRoom
import Hilbert16.TerminalAnnuli.LayerTrims
import Hilbert16.TerminalAnnuli.LogAtlas
import Hilbert16.TerminalAnnuli.LogLayerField
import Hilbert16.TerminalAnnuli.LogLayerSpec
import Hilbert16.TerminalAnnuli.LogReverse
import Hilbert16.TerminalAnnuli.LogSpec
import Hilbert16.TerminalAnnuli.MixedExistence
import Hilbert16.TerminalAnnuli.MixedField
import Hilbert16.TerminalAnnuli.RoomFit
import Hilbert16.TerminalAnnuli.SubarcClock
/-!
# Single mixed-trimmed one-rate letters of a small-slope cell

Given the straightened passage data of an increasing subarc and the room
facts for its ends, the subarc is represented by the mixed-trimmed one-rate
letter over the charts of its ends. As for trimmed mixed letters, passage
data and slope-relative facts are hypotheses discharged at cover assembly.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Set Metric Hilbert16.Blueprint

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}

/-! Heartbeat budget: see `L3CoverCell`. -/
set_option maxHeartbeats 1000000 in

/-- An increasing subarc with passage data and admitted ends is represented
by its mixed-trimmed one-rate letter. -/
theorem l3_o_single (C : LogChartAtlas P) {ε : ℝ} (N : AnnulusData P ε)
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
    (Δ : ℝ) (hΔ : 0 < Δ)
    {oL oR : ℕ} (LO : LogLayerData oL oR Z.S0.card N.profiles.count
      N.factor.ordinaryCount)
    (M : LayerRoom LO.spec) (hthr : 0 < M.thr)
    (lib : RetestablePrimitiveLibrary (.layer LO.spec (M.certificate hthr)))
    (hF : LayerFit LO (l3aq C N)) (hLOF : LO.factor = Z.T.flatField)
    (hLOβ : LO.I.β = N.profiles.statePower) (hLOκ : LO.I.κ = κ)
    (hτL : ∀ i, LO.I.τ (.inl i) ∉ Z.S0 ∧ l3aq C N (LO.I.τ (.inl i)) < 0)
    (hτR : ∀ i, LO.I.τ (.inr (.inl i)) ∉ Z.S0 ∧
      ¬ l3aq C N (LO.I.τ (.inr (.inl i))) < 0)
    (Lit : L3LiteralSystems C N)
    (V : PolynomialVectorField) (curve : ℝ → Plane) (start finish : ℝ)
    (h : ScalarSubarc P V curve start finish)
    (i j : Fin C.count) (PD : L3Path Z R i j V curve start finish)
    (hclose : ‖N.factor.ordinary (A.parameter V) - q‖ < Z.T.δ / 2)
    (ho1 : ‖N.factor.ordinary (A.parameter V) - o0r‖ < M1.pSlack)
    (ho2 : ‖N.factor.ordinary (A.parameter V) - o0r‖ < M2.pSlack)
    (hsgn : 0 < (κ : ℝ) * signedAmpD C N (A.parameter V))
    (hampO : Z.y0 * Real.exp (-(R.am / 2) * Δ + R.βmax * (4 * Z.Zb R.slope R.am)) <
      M.amp)
    (hlong : (LO.Da : ℝ) * M.thr + 2 * Δ <
      (C.sign : ℝ) * logClockAlong P V curve finish -
        (C.sign : ℝ) * logClockAlong P V curve start)
    (hη : ‖layerPar (N.factor.ordinary (A.parameter V)) ((κ : ℝ) * PD.s)
      (fun s' => annulusChiD N (A.parameter V) (LO.I.τ (.inr (.inr s'))) *
        Real.exp ((l3aq C N (LO.I.τ (.inr (.inr s'))) : ℝ) *
            ((C.sign : ℝ) * logClockAlong P V curve start + Δ) +
          ((LO.I.β (LO.I.τ (.inr (.inr s')))) : ℝ) *
            PD.Wt ((C.sign : ℝ) * logClockAlong P V curve start + Δ)))
      ((LO.I.κ : ℝ) * ((κ : ℝ) * PD.s) * (((C.sign : ℝ) * logClockAlong P V curve finish - Δ) -
        ((C.sign : ℝ) * logClockAlong P V curve start + Δ))) - LO.parameterCenter‖ <
      M.pSlack) :
    Nonempty (TerminalSubarc
      (gOLetter (G := Z.G) (i := i) (j := j) (T := Z.T) (L := Z.L) (aq := l3aq C N)
        (D := l3SpecData Z.T R Z.hβ o0r ho0r pc Amax hA Rz ρη ρX hRz hρη0 hρX0 hρη
          hρX hAmax) (M1 := M1) (M2 := M2) (Δ := Δ) (LO := LO) (M := M) hthr lib
        (Lit.one Z _ M1 M2 Δ LO M hthr lib hΔ hfit1 hfit2 i j)
        N.factor.ordinary (signedAmpD C N) (annulusChiD N))
      V curve start finish) := by
  have hord : complexify (N.factor.ordinary (A.parameter V)) ∈ ball Z.T.o0 (Z.T.δ / 2) := by
    have hsub : complexify (N.factor.ordinary (A.parameter V)) - complexify q
        = complexify (N.factor.ordinary (A.parameter V) - q) := by
      ext l
      simp [complexify, Pi.sub_apply, Complex.ofReal_sub]
    rw [hT0, mem_ball, dist_eq_norm, hsub, norm_complexify]
    exact hclose
  exact l3_o_rep C N Lit Z hm hc hε hs R hRβ o0r ho0r pc Amax hA Rz ρη ρX hRz hρη0
    hρX0 hρη hρX hAmax M1 M2 hamp1 hamp2 hmax1 hmax2 hpc1 hpc2 hfit1 hfit2 Δ hΔ LO M hthr lib hF
    hLOF hLOβ hLOκ hτL hτR V curve start finish h i j PD hord ho1 ho2 hsgn hampO
    hlong hη

#print axioms l3_o_single

end Hilbert16.TerminalAnnuli
