import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Cases.ScalarSubarc
import Hilbert16.Blueprint.Terminal.Presentations
import Hilbert16.Challenge
import Hilbert16.TerminalAnnuli.AnnulusData
import Hilbert16.TerminalAnnuli.AnnulusDataDyn
import Hilbert16.TerminalAnnuli.GenMixedShort
import Hilbert16.TerminalAnnuli.L2Room
import Hilbert16.TerminalAnnuli.L3Factor
import Hilbert16.TerminalAnnuli.L3FrameData
import Hilbert16.TerminalAnnuli.L3FrameRates
import Hilbert16.TerminalAnnuli.L3MxBase
import Hilbert16.TerminalAnnuli.L3PathBounds
import Hilbert16.TerminalAnnuli.L3PathEst
import Hilbert16.TerminalAnnuli.L3PathFull
import Hilbert16.TerminalAnnuli.L3Rep
import Hilbert16.TerminalAnnuli.L3SpecData
import Hilbert16.TerminalAnnuli.L3Zero
import Hilbert16.TerminalAnnuli.LogAtlas
import Hilbert16.TerminalAnnuli.LogSpec
import Hilbert16.TerminalAnnuli.MixedExistence
import Hilbert16.TerminalAnnuli.MixedField
import Hilbert16.TerminalAnnuli.RoomFit
import Hilbert16.TerminalAnnuli.SubarcClock
/-!
# One short cell of the small-slope logarithmic catalog

At an actual ordinary center of an annulus fitting a frame, with a sign and
a slope bound, every increasing short subarc whose ordinary block stays near
the center is represented by a short straightened letter over the charts of
its ends. The room and tolerance hypotheses are discharged at cover assembly
from frame-uniform smallness; the expression systems are explicit data.

The per-center statement is proved generic over the cell data (so implicit
inference never unfolds the straightening construction) and instantiated to
frame cells afterwards.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Set Metric Hilbert16.Blueprint

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}

/-! Heartbeat budget: applying the generic letters to a straightening cell
forces definitional unfolding through the straightening construction
(`L3CellData.G`, the `Classical.choose`-laden cell), which is slow but
terminating; the neighboring `L3OBase` uses the same remedy. -/
set_option maxHeartbeats 1000000 in

/-- Short increasing subarcs near a cell center are represented by short
straightened letters over all chart pairs. -/
theorem l3_short_cell_generic (C : LogChartAtlas P) {ε : ℝ} (N : AnnulusData P ε)
    (Z : L3CellData C N) (q : Space N.factor.ordinaryCount)
    (hT0 : Z.T.o0 = complexify q)
    {κ : ℚ} (R : L3Rates Z.S0 (l3aq C N) N.profiles.statePower κ)
    (sl : ℝ) (hRslope : R.slope = sl)
    (hm : N.statePower = 1) (hc : N.clockPower = 0)
    (hε : ε < N.factor.radius / 2)
    (hs : Z.T.PathSmall ε) (hε0 : ε ≤ Z.ε₀)
    (hRβ : R.βmax = Z.T.βmax)
    (hry : (N.profiles.count : ℝ) * Z.y0 < Z.T.rF)
    (hy0r : Z.y0 < Z.T.rF)
    (hsmallK : R.βmax * R.slope * (Z.T.fastK * Z.y0) ≤ R.am / 4)
    (ho0r : ‖complexify q - Z.T.o0‖ ≤ Z.T.δ / 4)
    (pc Amax : ℝ) (hA : 0 < Amax) (Rz ρη ρX : ℝ) (hRz : 0 < Rz) (hρη0 : 0 < ρη)
    (hρX0 : 0 < ρX)
    (hρη : ρη ≤ Z.T.δ / 4)
    (hρX : ρX * Real.exp (Z.T.βmax * Rz) ≤ min Z.T.r0 Z.T.rF)
    (hAmax : |pc| + ρη ≤ Amax)
    (M1 : MixedRoom (l3SpecData Z.T R Z.hβ q ho0r pc Amax hA Rz ρη ρX hRz hρη0 hρX0
      hρη hρX hAmax).spec)
    (hamp : Z.y0 * Real.exp (R.βmax * Z.Zb R.slope R.am) < M1.amp)
    (hmax : sl < M1.maxSlope)
    (hpc : |pc| + sl < M1.pSlack)
    (Lmax : ℝ) (hLmax : 0 < Lmax) (hfit1 : RoomFit M1) (Lit : L3LiteralSystems C N) :
    ∃ rad > 0, ∃ letters : List TerminalLetter, ∀ V, V.DegreeLE d →
      ∀ curve start finish, ScalarSubarc P V curve start finish →
      ‖N.factor.ordinary (A.parameter V) - q‖ < rad →
      0 < (κ : ℝ) * signedAmpD C N (A.parameter V) →
      |signedAmpD C N (A.parameter V)| * (3 / 2) ≤ sl →
      (C.sign : ℝ) * logClockAlong P V curve start <
        (C.sign : ℝ) * logClockAlong P V curve finish →
      (C.sign : ℝ) * logClockAlong P V curve finish -
        (C.sign : ℝ) * logClockAlong P V curve start < Lmax →
      ∃ L ∈ letters, Nonempty (TerminalSubarc L V curve start finish) := by
  classical
  have hδ2 : 0 < Z.T.δ / 2 := div_pos Z.T.δ_pos two_pos
  have hrad : 0 < min M1.pSlack (Z.T.δ / 4) := lt_min M1.pSlack_pos (by linarith)
  let letters : List TerminalLetter :=
    (List.product (List.finRange C.count) (List.finRange C.count)).map fun ij =>
      gMxLetter (G := Z.G) (i := ij.1) (j := ij.2) (T := Z.T) (L := Z.L)
        (aq := l3aq C N)
        (D := l3SpecData Z.T R Z.hβ q ho0r pc Amax hA Rz ρη ρX hRz hρη0 hρX0 hρη
          hρX hAmax) (M1 := M1) (Lmax := Lmax)
        (Lit.short Z
          (l3SpecData Z.T R Z.hβ q ho0r pc Amax hA Rz ρη ρX hRz hρη0 hρX0 hρη hρX
            hAmax) M1 Lmax hLmax hfit1 ij.1 ij.2)
        N.factor.ordinary (signedAmpD C N) (annulusChiD N)
  have hmem : ∀ i j : Fin C.count, gMxLetter (G := Z.G) (i := i) (j := j) (T := Z.T)
      (L := Z.L) (aq := l3aq C N)
      (D := l3SpecData Z.T R Z.hβ q ho0r pc Amax hA Rz ρη ρX hRz hρη0 hρX0 hρη hρX
        hAmax) (M1 := M1) (Lmax := Lmax)
      (Lit.short Z
        (l3SpecData Z.T R Z.hβ q ho0r pc Amax hA Rz ρη ρX hRz hρη0 hρX0 hρη hρX
          hAmax) M1 Lmax hLmax hfit1 i j)
      N.factor.ordinary (signedAmpD C N) (annulusChiD N) ∈ letters := by
    intro i j
    refine List.mem_map.mpr ⟨(i, j),
      List.mem_product.mpr ⟨List.mem_finRange _, List.mem_finRange _⟩, ?_⟩
    rfl
  refine ⟨min M1.pSlack (Z.T.δ / 4), hrad, letters,
    fun V hV curve start finish h hclose hsgn hslope hinc hshort => ?_⟩
  have hordc : ‖N.factor.ordinary (A.parameter V) - q‖ < M1.pSlack :=
    lt_of_lt_of_le hclose (min_le_left _ _)
  have hord : complexify (N.factor.ordinary (A.parameter V)) ∈ ball Z.T.o0 (Z.T.δ / 2) := by
    have hsub : complexify (N.factor.ordinary (A.parameter V)) - complexify q
        = complexify (N.factor.ordinary (A.parameter V) - q) := by
      ext l
      simp [complexify, Pi.sub_apply, Complex.ofReal_sub]
    rw [hT0, mem_ball, dist_eq_norm, hsub, norm_complexify]
    have := lt_of_lt_of_le hclose (min_le_right _ _)
    linarith
  have hord4 : complexify (N.factor.ordinary (A.parameter V)) ∈ ball Z.T.o0 (Z.T.δ / 4) := by
    have hsub : complexify (N.factor.ordinary (A.parameter V)) - complexify q
        = complexify (N.factor.ordinary (A.parameter V) - q) := by
      ext l
      simp [complexify, Pi.sub_apply, Complex.ofReal_sub]
    rw [hT0, mem_ball, dist_eq_norm, hsub, norm_complexify]
    exact lt_of_lt_of_le hclose (min_le_right _ _)
  have hsI : start ∈ Icc start finish := left_mem_Icc.mpr h.ordered.le
  have hfI : finish ∈ Icc start finish := right_mem_Icc.mpr h.ordered.le
  obtain ⟨i, hi⟩ := C.covered V h.degree (curve start) (h.admissible start hsI)
  obtain ⟨j, hj⟩ := C.covered V h.degree (curve finish) (h.admissible finish hfI)
  have hmax' : R.slope < M1.maxSlope := by rw [hRslope]; exact hmax
  have hpc' : |pc| + R.slope < M1.pSlack := by rw [hRslope]; exact hpc
  have hslope' : |signedAmpD C N (A.parameter V)| * (3 / 2) ≤ R.slope := by
    rw [hRslope]; exact hslope
  have hrep := l3_short_rep C N Lit Z hm hc hε hs hε0 R hRβ hry hy0r hsmallK q ho0r
    pc Amax hA Rz ρη ρX hRz hρη0 hρX0 hρη hρX hAmax M1 hamp hmax' hpc' Lmax hLmax hfit1 V curve
    start finish h hinc hshort hord hord4 hordc hsgn hslope'
  obtain ⟨i', j', hrep'⟩ := hrep
  exact ⟨_, hmem i' j', hrep'⟩

#print axioms l3_short_cell_generic

end Hilbert16.TerminalAnnuli
