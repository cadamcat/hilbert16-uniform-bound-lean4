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
import Hilbert16.TerminalAnnuli.AnnulusDataDyn
import Hilbert16.TerminalAnnuli.GenLayerArgs
import Hilbert16.TerminalAnnuli.GenMixedArgs
import Hilbert16.TerminalAnnuli.GenMixedLetter
import Hilbert16.TerminalAnnuli.GenMixedShort
import Hilbert16.TerminalAnnuli.GenMixedSubarc
import Hilbert16.TerminalAnnuli.GenN
import Hilbert16.TerminalAnnuli.GenOLetter
import Hilbert16.TerminalAnnuli.GenOSubarc
import Hilbert16.TerminalAnnuli.L2Room
import Hilbert16.TerminalAnnuli.L3BigRooms
import Hilbert16.TerminalAnnuli.L3Branch
import Hilbert16.TerminalAnnuli.L3Factor
import Hilbert16.TerminalAnnuli.L3Flat
import Hilbert16.TerminalAnnuli.L3FwdBwd
import Hilbert16.TerminalAnnuli.L3LayerRoom2
import Hilbert16.TerminalAnnuli.L3MBase
import Hilbert16.TerminalAnnuli.L3MxBase
import Hilbert16.TerminalAnnuli.L3OBase
import Hilbert16.TerminalAnnuli.L3PathBounds
import Hilbert16.TerminalAnnuli.L3PathData
import Hilbert16.TerminalAnnuli.L3PathEst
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
import Hilbert16.TerminalAnnuli.MixedKernel
import Hilbert16.TerminalAnnuli.RoomFit
import Hilbert16.TerminalAnnuli.SubarcClock
/-!
# Representation of increasing subarcs by straightened letters

The finite expression systems of the straightened letters are explicit
data. Given them, an increasing subarc of a cell is represented by a short
mixed letter, a mixed-trimmed one-rate letter or a trimmed mixed letter over
the charts of its ends, as soon as it lies in the corresponding admitted
base.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Set Metric Hilbert16.Blueprint

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}

/-- Finite expression systems for the straightened letters of an atlas, for
large rooms with state room to spare and library rooms with their
libraries. -/
structure L3LiteralSystems (C : LogChartAtlas P) {ε : ℝ} (N : AnnulusData P ε) where
  short : ∀ (Z : L3CellData C N) {mL mR : ℕ}
    (D : LogSpecData mL mR N.profiles.count N.factor.ordinaryCount) (M1 : MixedRoom D.spec)
    (Lmax : ℝ), 0 < Lmax → RoomFit M1 → ∀ (i j : Fin C.count),
    TerminalLetterSystem (gMxPresentation Z.G i j Z.T Z.L (l3aq C N) D M1 Lmax)
  one : ∀ (Z : L3CellData C N) {mL mR oL oR : ℕ}
    (D : LogSpecData mL mR N.profiles.count N.factor.ordinaryCount) (M1 : MixedRoom D.spec)
    (M2 : MixedRoom D.reverse.spec) (Δ : ℝ)
    (LO : LogLayerData oL oR Z.S0.card N.profiles.count N.factor.ordinaryCount)
    (M : LayerRoom LO.spec) (hthr : 0 < M.thr),
    RetestablePrimitiveLibrary (.layer LO.spec (M.certificate hthr)) →
    0 < Δ → RoomFit M1 → RoomFit M2 → ∀ (i j : Fin C.count),
    TerminalLetterSystem (gOPresentation Z.G i j Z.T Z.L (l3aq C N) D M1 M2 Δ LO M)
  mixed : ∀ (Z : L3CellData C N) {mL mR : ℕ}
    (D : LogSpecData mL mR N.profiles.count N.factor.ordinaryCount) (M1 : MixedRoom D.spec)
    (M2 : MixedRoom D.reverse.spec) (ΔW κr : ℝ) (M : MixedRoom D.spec) (Tmax : ℝ),
    RetestablePrimitiveLibrary (.mixed D.spec (M.certificate rfl)) →
    0 < ΔW → 0 < Tmax → RoomFit M1 → RoomFit M2 → ∀ (i j : Fin C.count),
    TerminalLetterSystem (gMPresentation Z.G i j Z.T Z.L (l3aq C N) D M1 M2 ΔW κr M Tmax)
  chained : ∀ (Z : L3CellData C N) {mL mR uL uR oL oR : ℕ}
    (D : LogSpecData mL mR N.profiles.count N.factor.ordinaryCount) (M1 : MixedRoom D.spec)
    (M2 : MixedRoom D.reverse.spec) (Δ : ℝ)
    (LU : LogLayerData uL uR Z.S0.card N.profiles.count N.factor.ordinaryCount)
    (MU : LayerRoom LU.spec) (M : MixedRoom D.spec)
    (LO : LogLayerData oL oR Z.S0.card N.profiles.count N.factor.ordinaryCount)
    (MO : LayerRoom LO.spec) (ΔW κr : ℝ) (hthrU : 0 < MU.thr) (hthrO : 0 < MO.thr),
    RetestablePrimitiveLibrary (.layer LU.spec (MU.certificate hthrU)) →
    RetestablePrimitiveLibrary (.mixed D.spec (M.certificate rfl)) →
    RetestablePrimitiveLibrary (.layer LO.spec (MO.certificate hthrO)) →
    0 < Δ → 0 < ΔW → RoomFit M1 → RoomFit M2 → ∀ (i j : Fin C.count),
    TerminalLetterSystem
      (gNPresentation Z.G i j Z.T Z.L (l3aq C N) D M1 M2 Δ LU MU M LO MO ΔW κr)

/-- Short increasing subarcs of a cell are represented by short letters. -/
theorem l3_short_rep (C : LogChartAtlas P) {ε : ℝ} (N : AnnulusData P ε)
    (Lit : L3LiteralSystems C N) (Z : L3CellData C N)
    (hm : N.statePower = 1) (hc : N.clockPower = 0) (hε : ε < N.factor.radius / 2)
    (hs : Z.T.PathSmall ε) (hε0 : ε ≤ Z.ε₀) {κ : ℚ}
    (R : L3Rates Z.S0 (l3aq C N) N.profiles.statePower κ) (hRβ : R.βmax = Z.T.βmax)
    (hry : (N.profiles.count : ℝ) * Z.y0 < Z.T.rF) (hy0r : Z.y0 < Z.T.rF)
    (hsmallK : R.βmax * R.slope * (Z.T.fastK * Z.y0) ≤ R.am / 4)
    (o0r : Space N.factor.ordinaryCount) (ho0r : ‖complexify o0r - Z.T.o0‖ ≤ Z.T.δ / 4) (pc : ℝ)
    (Amax : ℝ) (hA : 0 < Amax) (Rz ρη ρX : ℝ) (hRz : 0 < Rz) (hρη0 : 0 < ρη) (hρX0 : 0 < ρX)
    (hρη : ρη ≤ Z.T.δ / 4)
    (hρX : ρX * Real.exp (Z.T.βmax * Rz) ≤ min Z.T.r0 Z.T.rF) (hAmax : |pc| + ρη ≤ Amax)
    (M1 : MixedRoom (l3SpecData Z.T R Z.hβ o0r ho0r pc Amax hA Rz ρη ρX hRz hρη0 hρX0 hρη hρX
      hAmax).spec)
    (hamp : Z.y0 * Real.exp (R.βmax * Z.Zb R.slope R.am) < M1.amp)
    (hmax : R.slope < M1.maxSlope) (hpc : |pc| + R.slope < M1.pSlack) (Lmax : ℝ)
    (hLmax : 0 < Lmax) (hfit1 : RoomFit M1)
    (V : PolynomialVectorField) (curve : ℝ → Plane) (start finish : ℝ)
    (h : ScalarSubarc P V curve start finish)
    (hinc : (C.sign : ℝ) * logClockAlong P V curve start <
      (C.sign : ℝ) * logClockAlong P V curve finish)
    (hshort : (C.sign : ℝ) * logClockAlong P V curve finish -
      (C.sign : ℝ) * logClockAlong P V curve start < Lmax)
    (hord : complexify (N.factor.ordinary (A.parameter V)) ∈ ball Z.T.o0 (Z.T.δ / 2))
    (hord4 : complexify (N.factor.ordinary (A.parameter V)) ∈ ball Z.T.o0 (Z.T.δ / 4))
    (hordc : ‖N.factor.ordinary (A.parameter V) - o0r‖ < M1.pSlack)
    (hsgn : 0 < (κ : ℝ) * signedAmpD C N (A.parameter V))
    (hslope : |signedAmpD C N (A.parameter V)| * (3 / 2) ≤ R.slope) :
    ∃ i j : Fin C.count, Nonempty (TerminalSubarc
      (gMxLetter Z.G i j Z.T Z.L (l3aq C N)
        (l3SpecData Z.T R Z.hβ o0r ho0r pc Amax hA Rz ρη ρX hRz hρη0 hρX0 hρη hρX hAmax) M1 Lmax
        (Lit.short Z _ M1 Lmax hLmax hfit1 i j) N.factor.ordinary (signedAmpD C N) (annulusChiD N))
      V curve start finish) := by
  have hsI : start ∈ Icc start finish := left_mem_Icc.mpr h.ordered.le
  have hfI : finish ∈ Icc start finish := right_mem_Icc.mpr h.ordered.le
  obtain ⟨i, hi⟩ := C.covered V h.degree (curve start) (h.admissible start hsI)
  obtain ⟨j, hj⟩ := C.covered V h.degree (curve finish) (h.admissible finish hfI)
  refine ⟨i, j, ?_⟩
  have hbase := l3_mx_base Z hm hc hε hs hε0 R hRβ hry hy0r hsmallK o0r ho0r pc Amax hA Rz ρη ρX
    hRz hρη0 hρX0 hρη hρX hAmax M1 hamp hmax hpc Lmax i j V h.degree hordc curve h.ordered
    (fun s _ => h.solution s) (fun s hs' => h.admissible s hs') hinc hshort hord hord4 hi hj hsgn hslope
  exact gen_mixed_short_subarc Z.G i j Z.T Z.L (l3aq C N) _ M1 Lmax (Lit.short Z _ M1 Lmax hLmax hfit1 i j)
    N.factor.ordinary (signedAmpD C N) (annulusChiD N) V h.degree curve start finish h
    (N.positive_state _ (h.admissible finish hfI)) hbase
    (l3_mx_zero Z hm hc hε hs _ rfl rfl rfl R.κ_cases M1 Lmax i j V h.degree hsgn hord)

#print axioms l3_short_rep

/-- Long increasing subarcs of bounded clock ratio are represented by trimmed
one-rate letters. -/
theorem l3_o_rep (C : LogChartAtlas P) {ε : ℝ} (N : AnnulusData P ε)
    (Lit : L3LiteralSystems C N) (Z : L3CellData C N)
    (hm : N.statePower = 1) (hc : N.clockPower = 0) (hε : ε < N.factor.radius / 2)
    (hs : Z.T.PathSmall ε) {κ : ℚ}
    (R : L3Rates Z.S0 (l3aq C N) N.profiles.statePower κ) (hRβ : R.βmax = Z.T.βmax)
    (o0r : Space N.factor.ordinaryCount) (ho0r : ‖complexify o0r - Z.T.o0‖ ≤ Z.T.δ / 4) (pc : ℝ)
    (Amax : ℝ) (hA : 0 < Amax) (Rz ρη ρX : ℝ) (hRz : 0 < Rz) (hρη0 : 0 < ρη) (hρX0 : 0 < ρX)
    (hρη : ρη ≤ Z.T.δ / 4)
    (hρX : ρX * Real.exp (Z.T.βmax * Rz) ≤ min Z.T.r0 Z.T.rF) (hAmax : |pc| + ρη ≤ Amax)
    (M1 : MixedRoom (l3SpecData Z.T R Z.hβ o0r ho0r pc Amax hA Rz ρη ρX hRz hρη0 hρX0 hρη hρX hAmax).spec) (M2 : MixedRoom (l3SpecData Z.T R Z.hβ o0r ho0r pc Amax hA Rz ρη ρX hRz hρη0 hρX0 hρη hρX hAmax).reverse.spec)
    (hamp1 : Z.y0 * Real.exp (R.βmax * (2 * Z.Zb R.slope R.am)) < M1.amp)
    (hamp2 : Z.y0 * Real.exp (R.βmax * (2 * Z.Zb R.slope R.am)) < M2.amp)
    (hmax1 : R.slope < M1.maxSlope) (hmax2 : R.slope < M2.maxSlope)
    (hpc1 : |pc| + R.slope < M1.pSlack) (hpc2 : |pc| + R.slope < M2.pSlack)
    (hfit1 : RoomFit M1) (hfit2 : RoomFit M2)
    (Δ : ℝ) (hΔ : 0 < Δ) {oL oR : ℕ}
    (LO : LogLayerData oL oR Z.S0.card N.profiles.count N.factor.ordinaryCount)
    (M : LayerRoom LO.spec) (hthr : 0 < M.thr)
    (lib : RetestablePrimitiveLibrary (.layer LO.spec (M.certificate hthr)))
    (hF : LayerFit LO (l3aq C N)) (hLOF : LO.factor = Z.T.flatField)
    (hLOβ : LO.I.β = N.profiles.statePower) (hLOκ : LO.I.κ = κ)
    (hτL : ∀ i, LO.I.τ (.inl i) ∉ Z.S0 ∧ l3aq C N (LO.I.τ (.inl i)) < 0)
    (hτR : ∀ i, LO.I.τ (.inr (.inl i)) ∉ Z.S0 ∧ ¬ l3aq C N (LO.I.τ (.inr (.inl i))) < 0)
    (V : PolynomialVectorField) (curve : ℝ → Plane) (start finish : ℝ)
    (h : ScalarSubarc P V curve start finish) (i j : Fin C.count)
    (PD : L3Path Z R i j V curve start finish)
    (hord : complexify (N.factor.ordinary (A.parameter V)) ∈ ball Z.T.o0 (Z.T.δ / 2))
    (hordc1 : ‖N.factor.ordinary (A.parameter V) - o0r‖ < M1.pSlack)
    (hordc2 : ‖N.factor.ordinary (A.parameter V) - o0r‖ < M2.pSlack)
    (hsgn : 0 < (κ : ℝ) * signedAmpD C N (A.parameter V))
    (hampO : Z.y0 * Real.exp (-(R.am / 2) * Δ + R.βmax * (4 * Z.Zb R.slope R.am)) < M.amp)
    (hlong : (LO.Da : ℝ) * M.thr + 2 * Δ <
      (C.sign : ℝ) * logClockAlong P V curve finish - (C.sign : ℝ) * logClockAlong P V curve start)
    (hη : ‖layerPar (N.factor.ordinary (A.parameter V)) ((κ : ℝ) * PD.s)
      (fun s' => annulusChiD N (A.parameter V) (LO.I.τ (.inr (.inr s'))) *
        Real.exp ((l3aq C N (LO.I.τ (.inr (.inr s'))) : ℝ) *
            ((C.sign : ℝ) * logClockAlong P V curve start + Δ) +
          ((LO.I.β (LO.I.τ (.inr (.inr s')))) : ℝ) *
            PD.Wt ((C.sign : ℝ) * logClockAlong P V curve start + Δ)))
      ((LO.I.κ : ℝ) * ((κ : ℝ) * PD.s) * (((C.sign : ℝ) * logClockAlong P V curve finish - Δ) -
        ((C.sign : ℝ) * logClockAlong P V curve start + Δ))) - LO.parameterCenter‖ < M.pSlack) :
    Nonempty (TerminalSubarc
      (gOLetter Z.G i j Z.T Z.L (l3aq C N) (l3SpecData Z.T R Z.hβ o0r ho0r pc Amax hA Rz ρη ρX hRz hρη0 hρX0 hρη hρX hAmax) M1 M2 Δ LO M hthr lib
        (Lit.one Z _ M1 M2 Δ LO M hthr lib hΔ hfit1 hfit2 i j) N.factor.ordinary (signedAmpD C N) (annulusChiD N))
      V curve start finish) := by
  have hfI : finish ∈ Icc start finish := right_mem_Icc.mpr h.ordered.le
  have hy0 : 0 ≤ Z.y0 := by
    unfold L3CellData.y0; exact mul_nonneg hs.pos.le (Real.exp_pos _).le
  have hκa := R.κ_abs
  have hκ2 : (κ : ℝ) * κ = 1 := by rcases R.κ_cases with h' | h' <;> simp [h']
  have hbase := l3_o_base Z hy0 R hRβ o0r ho0r pc Amax hA Rz ρη ρX hRz hρη0 hρX0 hρη hρX hAmax
    M1 M2 Δ hΔ LO M hLOβ hτL hτR PD hord hamp1 hamp2 hmax1 hmax2 hpc1 hpc2 hordc1 hordc2 hampO
    hlong hη
  refine gen_o_terminal_subarc Z.G i j Z.T Z.L (l3aq C N) _ M1 M2 Δ LO M hthr lib
    (Lit.one Z _ M1 M2 Δ LO M hthr lib hΔ hfit1 hfit2 i j) hΔ N.factor.ordinary (signedAmpD C N) (annulusChiD N) V
    h.degree curve start finish h (N.positive_state _ (h.admissible finish hfI)) ?_ ?_
    (Z.T.field_zero_one _ hord) hbase
    (l3_o_zero Z hm hc hε hs _ rfl rfl rfl R.κ_cases M1 M2 Δ hΔ LO M hF hLOF hLOβ hLOκ i j V
      h.degree hsgn hord)
  · show (κ : ℝ) * |_| = _
    rw [PD.phat, abs_mul, hκa, one_mul, abs_of_pos PD.s_pos]
  · show (κ : ℝ) * _ = |_|
    rw [PD.phat, abs_mul, hκa, one_mul, abs_of_pos PD.s_pos, ← mul_assoc, hκ2, one_mul]

#print axioms l3_o_rep

/-- Long increasing subarcs of large clock ratio are represented by trimmed
mixed letters. -/
theorem l3_m_rep (C : LogChartAtlas P) {ε : ℝ} (N : AnnulusData P ε)
    (Lit : L3LiteralSystems C N) (Z : L3CellData C N)
    (hm : N.statePower = 1) (hc : N.clockPower = 0) (hε : ε < N.factor.radius / 2)
    (hs : Z.T.PathSmall ε) {κ : ℚ}
    (R : L3Rates Z.S0 (l3aq C N) N.profiles.statePower κ) (hRβ : R.βmax = Z.T.βmax)
    (o0r : Space N.factor.ordinaryCount) (ho0r : ‖complexify o0r - Z.T.o0‖ ≤ Z.T.δ / 4) (pc : ℝ)
    (Amax : ℝ) (hA : 0 < Amax) (Rz ρη ρX : ℝ) (hRz : 0 < Rz) (hρη0 : 0 < ρη) (hρX0 : 0 < ρX)
    (hρη : ρη ≤ Z.T.δ / 4)
    (hρX : ρX * Real.exp (Z.T.βmax * Rz) ≤ min Z.T.r0 Z.T.rF) (hAmax : |pc| + ρη ≤ Amax)
    (M1 : MixedRoom (l3SpecData Z.T R Z.hβ o0r ho0r pc Amax hA Rz ρη ρX hRz hρη0 hρX0 hρη hρX hAmax).spec) (M2 : MixedRoom (l3SpecData Z.T R Z.hβ o0r ho0r pc Amax hA Rz ρη ρX hRz hρη0 hρX0 hρη hρX hAmax).reverse.spec)
    (hamp1 : Z.y0 * Real.exp (R.βmax * (2 * Z.Zb R.slope R.am)) < M1.amp)
    (hamp2 : Z.y0 * Real.exp (R.βmax * (2 * Z.Zb R.slope R.am)) < M2.amp)
    (hmax1 : R.slope < M1.maxSlope) (hmax2 : R.slope < M2.maxSlope)
    (hpc1 : |pc| + R.slope < M1.pSlack) (hpc2 : |pc| + R.slope < M2.pSlack)
    (hfit1 : RoomFit M1) (hfit2 : RoomFit M2)
    (βmin : ℝ) (hβmin : ∀ j ∈ Z.S0, βmin ≤ |(N.profiles.statePower j : ℝ)|)
    (M : MixedRoom (l3SpecData Z.T R Z.hβ o0r ho0r pc Amax hA Rz ρη ρX hRz hρη0 hρX0 hρη hρX hAmax).spec)
    (lib : RetestablePrimitiveLibrary (.mixed (l3SpecData Z.T R Z.hβ o0r ho0r pc Amax hA Rz ρη ρX hRz hρη0 hρX0 hρη hρX hAmax).spec (M.certificate rfl)))
    (ΔW : ℝ) (hΔW : 0 < ΔW)
    (V : PolynomialVectorField) (curve : ℝ → Plane) (start finish : ℝ)
    (h : ScalarSubarc P V curve start finish) (i j : Fin C.count)
    (PD : L3Path Z R i j V curve start finish)
    (hord : complexify (N.factor.ordinary (A.parameter V)) ∈ ball Z.T.o0 (Z.T.δ / 2))
    (hordc1 : ‖N.factor.ordinary (A.parameter V) - o0r‖ < M1.pSlack)
    (hordc2 : ‖N.factor.ordinary (A.parameter V) - o0r‖ < M2.pSlack)
    (hsgn : 0 < (κ : ℝ) * signedAmpD C N (A.parameter V))
    (hampM : Z.y0 * Real.exp (-(min βmin (R.am / 2 / R.slope) * ΔW) +
      R.βmax * (4 * Z.Zb R.slope R.am)) < M.amp)
    (hmaxM : R.slope < M.maxSlope)
    (hηM : ‖(Fin.snoc (α := fun _ => ℝ) (N.factor.ordinary (A.parameter V)) ((κ : ℝ) * PD.s) :
      Space (N.factor.ordinaryCount + 1)) - Fin.snoc (α := fun _ => ℝ) o0r pc‖ < M.pSlack)
    (hlong : 2 * ΔW < PD.s * ((C.sign : ℝ) * logClockAlong P V curve finish -
      (C.sign : ℝ) * logClockAlong P V curve start))
    (Tmax : ℝ) (hTmax : 0 < Tmax) (htmax : ΔW / PD.s < Tmax) :
    Nonempty (TerminalSubarc
      (gMLetter Z.G i j Z.T Z.L (l3aq C N) (l3SpecData Z.T R Z.hβ o0r ho0r pc Amax hA Rz ρη ρX hRz hρη0 hρX0 hρη hρX hAmax) M1 M2 ΔW (κ : ℝ) M Tmax lib
        (Lit.mixed Z _ M1 M2 ΔW (κ : ℝ) M Tmax lib hΔW hTmax hfit1 hfit2 i j) N.factor.ordinary (signedAmpD C N) (annulusChiD N))
      V curve start finish) := by
  have hfI : finish ∈ Icc start finish := right_mem_Icc.mpr h.ordered.le
  have hy0 : 0 ≤ Z.y0 := by
    unfold L3CellData.y0; exact mul_nonneg hs.pos.le (Real.exp_pos _).le
  have hκa := R.κ_abs
  have hκ2 : (κ : ℝ) * κ = 1 := by rcases R.κ_cases with h' | h' <;> simp [h']
  have hbase := l3_m_base Z hy0 R hRβ βmin hβmin o0r ho0r pc Amax hA Rz ρη ρX hRz hρη0 hρX0
    hρη hρX hAmax M1 M2 M ΔW hΔW PD hord hamp1 hamp2 hmax1 hmax2 hpc1 hpc2 hordc1 hordc2 hampM
    hmaxM hηM hlong Tmax htmax
  refine gen_mixed_terminal_subarc Z.G i j Z.T Z.L (l3aq C N) _ M1 M2 ΔW (κ : ℝ) M Tmax lib
    (Lit.mixed Z _ M1 M2 ΔW (κ : ℝ) M Tmax lib hΔW hTmax hfit1 hfit2 i j) hΔW N.factor.ordinary (signedAmpD C N) (annulusChiD N)
    V h.degree curve start finish h (N.positive_state _ (h.admissible finish hfI)) ?_ ?_
    (Z.T.field_zero_one _ hord) hbase
    (l3_m_zero Z hm hc hε hs _ rfl rfl rfl R.κ_cases M1 M2 ΔW (κ : ℝ) hΔW M Tmax i j V h.degree hsgn
      hord)
  · show (κ : ℝ) * |_| = _
    rw [PD.phat, abs_mul, hκa, one_mul, abs_of_pos PD.s_pos]
  · show (κ : ℝ) * _ = |_|
    rw [PD.phat, abs_mul, hκa, one_mul, abs_of_pos PD.s_pos, ← mul_assoc, hκ2, one_mul]

#print axioms l3_m_rep

end Hilbert16.TerminalAnnuli
