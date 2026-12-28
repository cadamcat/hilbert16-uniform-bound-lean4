import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Cases.ScalarSubarc
import Hilbert16.Blueprint.Terminal.Presentations
import Hilbert16.Blueprint.Terminal.Smallness.TerminalAnalyticFrame
import Hilbert16.Challenge
import Hilbert16.TerminalAnnuli.AnnulusData
import Hilbert16.TerminalAnnuli.GenN
import Hilbert16.TerminalAnnuli.L2Rates
import Hilbert16.TerminalAnnuli.L2Room
import Hilbert16.TerminalAnnuli.L3Factor
import Hilbert16.TerminalAnnuli.L3Frame
import Hilbert16.TerminalAnnuli.L3FrameRates
import Hilbert16.TerminalAnnuli.L3FwdBwd
import Hilbert16.TerminalAnnuli.L3GridM
import Hilbert16.TerminalAnnuli.L3GridO
import Hilbert16.TerminalAnnuli.L3LayerFit
import Hilbert16.TerminalAnnuli.L3MCell
import Hilbert16.TerminalAnnuli.L3MxBase
import Hilbert16.TerminalAnnuli.L3NRep
import Hilbert16.TerminalAnnuli.L3NTuple
import Hilbert16.TerminalAnnuli.L3PathBounds
import Hilbert16.TerminalAnnuli.L3PathData
import Hilbert16.TerminalAnnuli.L3PathFull
import Hilbert16.TerminalAnnuli.L3Rep
import Hilbert16.TerminalAnnuli.L3RouteSingle
import Hilbert16.TerminalAnnuli.L3SpecData
import Hilbert16.TerminalAnnuli.L3TopData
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
import Hilbert16.TerminalAnnuli.MixedKernel
import Hilbert16.TerminalAnnuli.RoomFit
import Hilbert16.TerminalAnnuli.SubarcClock
/-!
# Routing a long small-slope subarc to a chained mixed letter

A long increasing subarc whose signed slope is close to a slope cell, and
whose one-rate tuples at the two interior stretches of clock-ratio length
`Δ_W` are close to two one-rate cells, is represented by the chained mixed
letter built from the three cells, for any trim length at least the
one-rate cells' and any `Δ_W` at least the slope cell's, provided the
interior stretches run faster than the one-rate thresholds.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Set Metric Hilbert16.Blueprint

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}

/-- Chained mixed letters over all chart pairs. -/
def l3NList (C : LogChartAtlas P) {ε : ℝ} (N : AnnulusData P ε)
    (Z : L3CellData C N) (κ : ℚ)
    {mL mR uL uR oL oR : ℕ} (D : LogSpecData mL mR N.profiles.count N.factor.ordinaryCount)
    (M1 : MixedRoom D.spec) (M2 : MixedRoom D.reverse.spec) (Δ : ℝ)
    (LU : LogLayerData uL uR Z.S0.card N.profiles.count N.factor.ordinaryCount)
    (MU : LayerRoom LU.spec) (M : MixedRoom D.spec)
    (LO : LogLayerData oL oR Z.S0.card N.profiles.count N.factor.ordinaryCount)
    (MO : LayerRoom LO.spec) (ΔW : ℝ) (hthrU : 0 < MU.thr) (hthrO : 0 < MO.thr)
    (libU : RetestablePrimitiveLibrary (.layer LU.spec (MU.certificate hthrU)))
    (libM : RetestablePrimitiveLibrary (.mixed D.spec (M.certificate rfl)))
    (libO : RetestablePrimitiveLibrary (.layer LO.spec (MO.certificate hthrO)))
    (hΔ : 0 < Δ) (hΔW : 0 < ΔW) (hf1 : RoomFit M1) (hf2 : RoomFit M2)
    (Lit : L3LiteralSystems C N) : List TerminalLetter :=
  (List.product (List.finRange C.count) (List.finRange C.count)).map
    (fun ij : Fin C.count × Fin C.count =>
    gNLetter Z.G ij.1 ij.2 Z.T Z.L (l3aq C N) D M1 M2 Δ LU MU M LO MO ΔW (κ : ℝ) hthrO libO
      (Lit.chained Z D M1 M2 Δ LU MU M LO MO ΔW (κ : ℝ) hthrU hthrO libU libM libO hΔ hΔW
        hf1 hf2 ij.1 ij.2)
      N.factor.ordinary (signedAmpD C N) (annulusChiD N))

set_option maxHeartbeats 100000 in
/-- Every chart pair has its chained mixed letter in the list. -/
theorem l3NList_mem (C : LogChartAtlas P) {ε : ℝ} (N : AnnulusData P ε)
    (Z : L3CellData C N) (κ : ℚ)
    {mL mR uL uR oL oR : ℕ} (D : LogSpecData mL mR N.profiles.count N.factor.ordinaryCount)
    (M1 : MixedRoom D.spec) (M2 : MixedRoom D.reverse.spec) (Δ : ℝ)
    (LU : LogLayerData uL uR Z.S0.card N.profiles.count N.factor.ordinaryCount)
    (MU : LayerRoom LU.spec) (M : MixedRoom D.spec)
    (LO : LogLayerData oL oR Z.S0.card N.profiles.count N.factor.ordinaryCount)
    (MO : LayerRoom LO.spec) (ΔW : ℝ) (hthrU : 0 < MU.thr) (hthrO : 0 < MO.thr)
    (libU : RetestablePrimitiveLibrary (.layer LU.spec (MU.certificate hthrU)))
    (libM : RetestablePrimitiveLibrary (.mixed D.spec (M.certificate rfl)))
    (libO : RetestablePrimitiveLibrary (.layer LO.spec (MO.certificate hthrO)))
    (hΔ : 0 < Δ) (hΔW : 0 < ΔW) (hf1 : RoomFit M1) (hf2 : RoomFit M2)
    (Lit : L3LiteralSystems C N) (i j : Fin C.count) :
    gNLetter Z.G i j Z.T Z.L (l3aq C N) D M1 M2 Δ LU MU M LO MO ΔW (κ : ℝ) hthrO libO
      (Lit.chained Z D M1 M2 Δ LU MU M LO MO ΔW (κ : ℝ) hthrU hthrO libU libM libO hΔ hΔW
        hf1 hf2 i j)
      N.factor.ordinary (signedAmpD C N) (annulusChiD N) ∈
      l3NList C N Z κ D M1 M2 Δ LU MU M LO MO ΔW hthrU hthrO libU libM libO hΔ hΔW hf1 hf2
        Lit :=
  List.mem_map.mpr ⟨(i, j),
    List.mem_product.mpr ⟨List.mem_finRange _, List.mem_finRange _⟩, rfl⟩

/-! Heartbeat budget: see `L3CoverCell`. -/
set_option maxHeartbeats 2000000 in

/-- A long small-slope subarc near a slope cell and two one-rate cells is
represented by their chained mixed letter. -/
theorem l3_n_route (C : LogChartAtlas P) {ε : ℝ} (N : AnnulusData P ε)
    (F : TerminalAnalyticFrame)
    (Z : L3CellData C N) (q : Space N.factor.ordinaryCount)
    (hT0 : Z.T.o0 = complexify q)
    {κ : ℚ} (R : L3Rates Z.S0 (l3aq C N) N.profiles.statePower κ)
    (hm : N.statePower = 1) (hc : N.clockPower = 0)
    (hε : ε < N.factor.radius / 2)
    (hs : Z.T.PathSmall ε)
    (hRβ : R.βmax = Z.T.βmax)
    (sl : ℝ) (hRslope : R.slope = sl) (hRam : R.am = frameAlphaMin F)
    (hsl32 : sl ≤ frameDelta F / 32)
    (hβmin : ∀ j ∈ Z.S0, frameBetaMin F ≤ |(N.profiles.statePower j : ℝ)|)
    (hbig : Z.y0 * Real.exp (R.βmax * (2 * Z.Zb R.slope R.am)) < frameBigC F * ε)
    (hρη : frameDelta F / 4 ≤ Z.T.δ / 4)
    (hρX : frameRhoX3 F * Real.exp (Z.T.βmax * 1) ≤ min Z.T.r0 Z.T.rF)
    (Lit : L3LiteralSystems C N)
    (B : L3MCell C N F Z R sl (2 * min (frameBetaMin F) (frameAlphaMin F / (2 * sl)))
      (Z.y0 * Real.exp (R.βmax * (4 * Z.Zb R.slope R.am))) hρη hρX)
    {nL nR : ℕ} (I : LogLayerIdx nL nR Z.S0.card N.profiles.count)
    (hIβ : I.β = N.profiles.statePower) (hIκ : I.κ = κ)
    (hτs : ∀ s, I.τ (.inr (.inr s)) = (Z.S0.orderIsoOfFin rfl s).1)
    (hτL : ∀ i, I.τ (.inl i) ∉ Z.S0 ∧ l3aq C N (I.τ (.inl i)) < 0)
    (hτR : ∀ i, I.τ (.inr (.inl i)) ∉ Z.S0 ∧ ¬ l3aq C N (I.τ (.inr (.inl i))) < 0)
    (hright : ∀ i, 0 < l3aq C N (I.τ (.inr (.inl i))))
    (hslow : ∀ s, l3aq C N (I.τ (.inr (.inr s))) = 0)
    (wL : Fin nL → ℕ) (wR : Fin nR → ℕ) (Da : ℕ)
    (wL_eq : ∀ i, (wL i : ℝ) = (Da : ℝ) * |(l3aq C N (I.τ (.inl i)) : ℝ)|)
    (wR_eq : ∀ i, (wR i : ℝ) = (Da : ℝ) * |(l3aq C N (I.τ (.inr (.inl i))) : ℝ)|)
    (BU BO : L3OCell Z (Z.y0 * Real.exp (R.βmax * (4 * Z.Zb R.slope R.am))) R.am I wL wR Da)
    (Δ : ℝ) (hΔU : BU.Δ ≤ Δ) (hΔO : BO.Δ ≤ Δ) (ΔW : ℝ) (hΔW : B.ΔW ≤ ΔW)
    (V : PolynomialVectorField) (curve : ℝ → Plane) (start finish : ℝ)
    (h : ScalarSubarc P V curve start finish)
    (i j : Fin C.count) (PD : L3Path Z R i j V curve start finish)
    (hclose : ‖N.factor.ordinary (A.parameter V) - q‖ < Z.T.δ / 2)
    (hsgn : 0 < (κ : ℝ) * signedAmpD C N (A.parameter V))
    (hdist : dist (Fin.snoc (α := fun _ => ℝ) (N.factor.ordinary (A.parameter V))
      ((κ : ℝ) * PD.s) : Space (N.factor.ordinaryCount + 1))
      (Fin.snoc (α := fun _ => ℝ) B.o0r B.pc) < B.rad)
    (hrU : (Da : ℝ) * BU.M.thr < ΔW / PD.s) (hrO : (Da : ℝ) * BO.M.thr < ΔW / PD.s)
    (hdistU : dist
      (Fin.snoc (α := fun _ => ℝ) (N.factor.ordinary (A.parameter V)) ((κ : ℝ) * PD.s),
        (fun s' => annulusChiD N (A.parameter V) (I.τ (.inr (.inr s'))) *
          Real.exp ((l3aq C N (I.τ (.inr (.inr s'))) : ℝ) *
              ((C.sign : ℝ) * logClockAlong P V curve start + Δ) +
            ((I.β (I.τ (.inr (.inr s')))) : ℝ) *
              PD.Wt ((C.sign : ℝ) * logClockAlong P V curve start + Δ))),
        (I.κ : ℝ) * ((κ : ℝ) * PD.s) *
          (((C.sign : ℝ) * logClockAlong P V curve start + Δ + ΔW / PD.s) -
          ((C.sign : ℝ) * logClockAlong P V curve start + Δ))) BU.t < BU.rad)
    (hdistO : dist
      (Fin.snoc (α := fun _ => ℝ) (N.factor.ordinary (A.parameter V)) ((κ : ℝ) * PD.s),
        (fun s' => annulusChiD N (A.parameter V) (I.τ (.inr (.inr s'))) *
          Real.exp ((l3aq C N (I.τ (.inr (.inr s'))) : ℝ) *
              ((C.sign : ℝ) * logClockAlong P V curve finish - Δ - ΔW / PD.s) +
            ((I.β (I.τ (.inr (.inr s')))) : ℝ) *
              PD.Wt ((C.sign : ℝ) * logClockAlong P V curve finish - Δ - ΔW / PD.s))),
        (I.κ : ℝ) * ((κ : ℝ) * PD.s) *
          (((C.sign : ℝ) * logClockAlong P V curve finish - Δ) -
          ((C.sign : ℝ) * logClockAlong P V curve finish - Δ - ΔW / PD.s))) BO.t < BO.rad)
    (hlong : 2 * Δ + 2 * (ΔW / PD.s) <
      (C.sign : ℝ) * logClockAlong P V curve finish -
        (C.sign : ℝ) * logClockAlong P V curve start) :
    Nonempty (TerminalSubarc
      (gNLetter Z.G i j Z.T Z.L (l3aq C N)
        (l3SpecData Z.T R Z.hβ B.o0r B.ho0r B.pc (frameAmax F)
          (frameAmax_pos F) 1 (frameDelta F / 4) (frameRhoX3 F) one_pos
          (div_pos (frameDelta_pos F) four_pos) (frameRhoX3_pos F) hρη hρX B.hAmax)
        B.M1 B.M2 Δ BU.LO BU.M B.M BO.LO BO.M ΔW (κ : ℝ) BO.hpos BO.lib
        (Lit.chained Z _ B.M1 B.M2 Δ BU.LO BU.M B.M BO.LO BO.M ΔW (κ : ℝ) BU.hpos BO.hpos
          BU.lib B.lib BO.lib (lt_of_lt_of_le BU.Δ_pos hΔU) (lt_of_lt_of_le B.ΔW_pos hΔW)
          B.fit1 B.fit2 i j)
        N.factor.ordinary (signedAmpD C N) (annulusChiD N))
      V curve start finish) := by
  have hsl0 : 0 ≤ sl := by rw [← hRslope]; exact R.slope_nonneg
  have hδ0 := frameDelta_pos F
  have hΔpos : 0 < Δ := lt_of_lt_of_le BU.Δ_pos hΔU
  have hΔWpos : 0 < ΔW := lt_of_lt_of_le B.ΔW_pos hΔW
  have hy0 : 0 ≤ Z.y0 := by
    unfold L3CellData.y0; exact mul_nonneg hs.pos.le (Real.exp_pos _).le
  have hnorm : ‖(Fin.snoc (α := fun _ => ℝ) (N.factor.ordinary (A.parameter V))
      ((κ : ℝ) * PD.s) : Space (N.factor.ordinaryCount + 1)) -
      Fin.snoc (α := fun _ => ℝ) B.o0r B.pc‖ < B.rad := by
    rw [← dist_eq_norm]; exact hdist
  have hord : ‖N.factor.ordinary (A.parameter V) - B.o0r‖ < B.rad := by
    have h1 := norm_castSucc_le ((Fin.snoc (α := fun _ => ℝ)
      (N.factor.ordinary (A.parameter V)) ((κ : ℝ) * PD.s) :
        Space (N.factor.ordinaryCount + 1)) - Fin.snoc (α := fun _ => ℝ) B.o0r B.pc)
    have e : ((Fin.snoc (α := fun _ => ℝ) (N.factor.ordinary (A.parameter V))
        ((κ : ℝ) * PD.s) : Space (N.factor.ordinaryCount + 1)) -
        Fin.snoc (α := fun _ => ℝ) B.o0r B.pc) ∘ Fin.castSucc =
        N.factor.ordinary (A.parameter V) - B.o0r := by
      ext l
      simp
    rw [e] at h1
    exact lt_of_le_of_lt h1 hnorm
  have hordC : complexify (N.factor.ordinary (A.parameter V)) ∈ ball Z.T.o0 (Z.T.δ / 2) := by
    have hsub : complexify (N.factor.ordinary (A.parameter V)) - complexify q
        = complexify (N.factor.ordinary (A.parameter V) - q) := by
      ext l
      simp [complexify, Pi.sub_apply, Complex.ofReal_sub]
    rw [hT0, mem_ball, dist_eq_norm, hsub, norm_complexify]
    exact hclose
  have hamp1 : Z.y0 * Real.exp (R.βmax * (2 * Z.Zb R.slope R.am)) < B.M1.amp :=
    lt_of_lt_of_le hbig B.hamp1
  have hamp2 : Z.y0 * Real.exp (R.βmax * (2 * Z.Zb R.slope R.am)) < B.M2.amp :=
    lt_of_lt_of_le hbig B.hamp2
  have hmax1 : R.slope < B.M1.maxSlope := by linarith [B.hm1]
  have hmax2 : R.slope < B.M2.maxSlope := by linarith [B.hm2]
  have hmaxM : R.slope < B.M.maxSlope := by linarith [B.hMs]
  have hpcB : |B.pc| ≤ sl := B.hpc
  have hpc1 : |B.pc| + R.slope < B.M1.pSlack := by linarith [B.hp1]
  have hpc2 : |B.pc| + R.slope < B.M2.pSlack := by linarith [B.hp2]
  have hampM : Z.y0 * Real.exp (-(min (frameBetaMin F) (R.am / 2 / R.slope) * ΔW) +
      R.βmax * (4 * Z.Zb R.slope R.am)) < B.M.amp := by
    have hcap := B.hcap
    have he : 2 * min (frameBetaMin F) (frameAlphaMin F / (2 * sl)) / 2 =
        min (frameBetaMin F) (R.am / 2 / R.slope) := by
      rw [hRam, hRslope, div_div]; ring
    rw [he] at hcap
    have hM := B.M.amp_pos
    have hm0 : 0 ≤ min (frameBetaMin F) (R.am / 2 / R.slope) := by
      have h1 := (frameBetaMin_pos F).le
      have h2 : 0 ≤ R.am / 2 / R.slope := by
        have := R.am_pos; have := R.slope_nonneg; positivity
      exact le_min h1 h2
    have hmono : Real.exp (-(min (frameBetaMin F) (R.am / 2 / R.slope)) * ΔW) ≤
        Real.exp (-(min (frameBetaMin F) (R.am / 2 / R.slope)) * B.ΔW) := by
      apply Real.exp_le_exp.mpr
      nlinarith
    have e : Z.y0 * Real.exp (-(min (frameBetaMin F) (R.am / 2 / R.slope) * ΔW) +
        R.βmax * (4 * Z.Zb R.slope R.am)) =
        Z.y0 * Real.exp (R.βmax * (4 * Z.Zb R.slope R.am)) *
          Real.exp (-(min (frameBetaMin F) (R.am / 2 / R.slope)) * ΔW) := by
      rw [Real.exp_add]; ring_nf
    rw [e]
    have hB0 : 0 ≤ Z.y0 * Real.exp (R.βmax * (4 * Z.Zb R.slope R.am)) := by positivity
    have := mul_le_mul_of_nonneg_left hmono hB0
    linarith
  have hfit : ∀ BB : L3OCell Z (Z.y0 * Real.exp (R.βmax * (4 * Z.Zb R.slope R.am))) R.am I
      wL wR Da, LayerFit BB.LO (l3aq C N) := by
    intro BB
    refine Z.T.layerFit_of BB.LO (l3aq C N) BB.hfac (by rw [BB.hI]; exact hτs) ?_ ?_ ?_ ?_ ?_
    · rw [BB.hwL, BB.hDa, BB.hI]; exact wL_eq
    · rw [BB.hwR, BB.hDa, BB.hI]; exact wR_eq
    · rw [BB.hI]; exact fun i => (hτL i).2
    · rw [BB.hI]; exact hright
    · rw [BB.hI]; exact hslow
  have hampL : ∀ BB : L3OCell Z (Z.y0 * Real.exp (R.βmax * (4 * Z.Zb R.slope R.am))) R.am I
      wL wR Da, BB.Δ ≤ Δ →
      Z.y0 * Real.exp (-(R.am / 2) * Δ + R.βmax * (4 * Z.Zb R.slope R.am)) < BB.M.amp := by
    intro BB hBB
    have hcap := BB.hcapO
    have hmono : Real.exp (-(R.am / 2) * Δ) ≤ Real.exp (-(R.am / 2) * BB.Δ) := by
      apply Real.exp_le_exp.mpr
      have := R.am_pos
      nlinarith
    have hM := BB.M.amp_pos
    rw [Real.exp_add]
    calc Z.y0 * (Real.exp (-(R.am / 2) * Δ) * Real.exp (R.βmax * (4 * Z.Zb R.slope R.am)))
        = Z.y0 * Real.exp (R.βmax * (4 * Z.Zb R.slope R.am)) *
          Real.exp (-(R.am / 2) * Δ) := by ring
      _ ≤ Z.y0 * Real.exp (R.βmax * (4 * Z.Zb R.slope R.am)) *
          Real.exp (-(R.am / 2) * BB.Δ) :=
          mul_le_mul_of_nonneg_left hmono (by positivity)
      _ ≤ BB.M.amp / 2 := hcap
      _ < BB.M.amp := by linarith
  have hηU : ‖layerPar (N.factor.ordinary (A.parameter V)) ((κ : ℝ) * PD.s)
      (fun s' => annulusChiD N (A.parameter V) (BU.LO.I.τ (.inr (.inr s'))) *
        Real.exp ((l3aq C N (BU.LO.I.τ (.inr (.inr s'))) : ℝ) *
            ((C.sign : ℝ) * logClockAlong P V curve start + Δ) +
          ((BU.LO.I.β (BU.LO.I.τ (.inr (.inr s')))) : ℝ) *
            PD.Wt ((C.sign : ℝ) * logClockAlong P V curve start + Δ)))
      ((BU.LO.I.κ : ℝ) * ((κ : ℝ) * PD.s) *
        (((C.sign : ℝ) * logClockAlong P V curve start + Δ + ΔW / PD.s) -
        ((C.sign : ℝ) * logClockAlong P V curve start + Δ))) - BU.LO.parameterCenter‖ <
      BU.M.pSlack := by
    rw [BU.hI, BU.hcen]
    exact lt_of_le_of_lt (layerPar_sub_norm_le _ _ _ _ _)
      (lt_of_lt_of_le hdistU BU.rad_cap)
  have hηO : ‖layerPar (N.factor.ordinary (A.parameter V)) ((κ : ℝ) * PD.s)
      (fun s' => annulusChiD N (A.parameter V) (BO.LO.I.τ (.inr (.inr s'))) *
        Real.exp ((l3aq C N (BO.LO.I.τ (.inr (.inr s'))) : ℝ) *
            ((C.sign : ℝ) * logClockAlong P V curve finish - Δ - ΔW / PD.s) +
          ((BO.LO.I.β (BO.LO.I.τ (.inr (.inr s')))) : ℝ) *
            PD.Wt ((C.sign : ℝ) * logClockAlong P V curve finish - Δ - ΔW / PD.s)))
      ((BO.LO.I.κ : ℝ) * ((κ : ℝ) * PD.s) *
        (((C.sign : ℝ) * logClockAlong P V curve finish - Δ) -
        ((C.sign : ℝ) * logClockAlong P V curve finish - Δ - ΔW / PD.s))) -
        BO.LO.parameterCenter‖ < BO.M.pSlack := by
    rw [BO.hI, BO.hcen]
    exact lt_of_le_of_lt (layerPar_sub_norm_le _ _ _ _ _)
      (lt_of_lt_of_le hdistO BO.rad_cap)
  have hrU' : (BU.LO.Da : ℝ) * BU.M.thr < ΔW / PD.s := by rw [BU.hDa]; exact hrU
  have hrO' : (BO.LO.Da : ℝ) * BO.M.thr < ΔW / PD.s := by rw [BO.hDa]; exact hrO
  exact l3_n_rep Z R hRβ (frameBetaMin F) hβmin B.o0r B.ho0r B.pc (frameAmax F)
    (frameAmax_pos F) 1 (frameDelta F / 4) (frameRhoX3 F) one_pos
    (div_pos (frameDelta_pos F) four_pos) (frameRhoX3_pos F) hρη hρX B.hAmax hm hc hε hs
    B.M1 B.M2 B.M Δ hΔpos ΔW hΔWpos BU.LO BU.M (hfit BU) BU.hfac (by rw [BU.hI]; exact hIβ)
    (by rw [BU.hI]; exact hIκ) (by rw [BU.hI]; exact hτL) (by rw [BU.hI]; exact hτR)
    BO.LO BO.M (hfit BO) BO.hfac (by rw [BO.hI]; exact hIβ) (by rw [BO.hI]; exact hIκ)
    (by rw [BO.hI]; exact hτL) (by rw [BO.hI]; exact hτR) BO.hpos BO.lib V curve start finish h
    i j _ PD hordC hsgn hamp1 hamp2 hmax1 hmax2 hpc1 hpc2 (lt_of_lt_of_le hord B.rad_cap1)
    (lt_of_lt_of_le hord B.rad_cap2) (hampL BU hΔU) (hampL BO hΔO) hampM hmaxM
    (lt_of_lt_of_le hnorm B.rad_cap) hrU' hrO' hηU hηO hlong

#print axioms l3_n_route

end Hilbert16.TerminalAnnuli
