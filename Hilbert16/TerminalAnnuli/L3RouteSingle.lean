import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Cases.ScalarSubarc
import Hilbert16.Blueprint.Terminal.Presentations
import Hilbert16.Blueprint.Terminal.Smallness.TerminalAnalyticFrame
import Hilbert16.Challenge
import Hilbert16.TerminalAnnuli.AnnulusData
import Hilbert16.TerminalAnnuli.AnnulusDataDyn
import Hilbert16.TerminalAnnuli.GenMixedLetter
import Hilbert16.TerminalAnnuli.GenOLetter
import Hilbert16.TerminalAnnuli.L2Rates
import Hilbert16.TerminalAnnuli.L2Room
import Hilbert16.TerminalAnnuli.L3CoverMixed
import Hilbert16.TerminalAnnuli.L3CoverOne
import Hilbert16.TerminalAnnuli.L3Factor
import Hilbert16.TerminalAnnuli.L3Frame
import Hilbert16.TerminalAnnuli.L3FrameRates
import Hilbert16.TerminalAnnuli.L3FwdBwd
import Hilbert16.TerminalAnnuli.L3GridM
import Hilbert16.TerminalAnnuli.L3GridO
import Hilbert16.TerminalAnnuli.L3LayerFit
import Hilbert16.TerminalAnnuli.L3MCell
import Hilbert16.TerminalAnnuli.L3MxBase
import Hilbert16.TerminalAnnuli.L3PathBounds
import Hilbert16.TerminalAnnuli.L3PathData
import Hilbert16.TerminalAnnuli.L3PathFull
import Hilbert16.TerminalAnnuli.L3Rep
import Hilbert16.TerminalAnnuli.L3RouteFacts
import Hilbert16.TerminalAnnuli.L3SpecData
import Hilbert16.TerminalAnnuli.L3TopData
import Hilbert16.TerminalAnnuli.L3Zero
import Hilbert16.TerminalAnnuli.LayerRoom
import Hilbert16.TerminalAnnuli.LayerTrims
import Hilbert16.TerminalAnnuli.LogAtlas
import Hilbert16.TerminalAnnuli.LogLayerField
import Hilbert16.TerminalAnnuli.LogLayerSpec
import Hilbert16.TerminalAnnuli.LogReverse
import Hilbert16.TerminalAnnuli.LogSpec
import Hilbert16.TerminalAnnuli.MixedExistence
import Hilbert16.TerminalAnnuli.RoomFit
import Hilbert16.TerminalAnnuli.SubarcClock
/-!
# Routing a long subarc to a grid cell

A long increasing subarc with passage data is represented by the letter of
a grid cell close to its actual data: a one-rate cell (for bounded main
clock length) close to its one-rate tuple, or a slope cell (for large main
clock length) close to its signed slope. The cell facts recorded on the
grids give every room hypothesis of the single-letter representations.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Set Metric Hilbert16.Blueprint

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}

/-! Heartbeat budget: see `L3CoverCell`. -/
set_option maxHeartbeats 1000000 in

/-- A long subarc near a one-rate cell is represented by its mixed-trimmed
one-rate letter for any trim length at least the cell's. -/
theorem l3_o_route (C : LogChartAtlas P) {ε : ℝ} (N : AnnulusData P ε)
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
    (B : L3OCell Z (Z.y0 * Real.exp (R.βmax * (4 * Z.Zb R.slope R.am))) R.am I wL wR Da)
    (Δ : ℝ) (hΔB : B.Δ ≤ Δ)
    (Lit : L3LiteralSystems C N)
    (V : PolynomialVectorField) (curve : ℝ → Plane) (start finish : ℝ)
    (h : ScalarSubarc P V curve start finish)
    (i j : Fin C.count) (PD : L3Path Z R i j V curve start finish)
    (hclose : ‖N.factor.ordinary (A.parameter V) - q‖ < Z.T.δ / 2)
    (ho1 : ‖N.factor.ordinary (A.parameter V) - o0r‖ < M1.pSlack)
    (ho2 : ‖N.factor.ordinary (A.parameter V) - o0r‖ < M2.pSlack)
    (hsgn : 0 < (κ : ℝ) * signedAmpD C N (A.parameter V))
    (hlong : (Da : ℝ) * B.M.thr + 2 * Δ <
      (C.sign : ℝ) * logClockAlong P V curve finish -
        (C.sign : ℝ) * logClockAlong P V curve start)
    (hdist : dist
      (Fin.snoc (α := fun _ => ℝ) (N.factor.ordinary (A.parameter V)) ((κ : ℝ) * PD.s),
        (fun s' => annulusChiD N (A.parameter V) (I.τ (.inr (.inr s'))) *
          Real.exp ((l3aq C N (I.τ (.inr (.inr s'))) : ℝ) *
              ((C.sign : ℝ) * logClockAlong P V curve start + Δ) +
            ((I.β (I.τ (.inr (.inr s')))) : ℝ) *
              PD.Wt ((C.sign : ℝ) * logClockAlong P V curve start + Δ))),
        (I.κ : ℝ) * ((κ : ℝ) * PD.s) * (((C.sign : ℝ) * logClockAlong P V curve finish - Δ) -
          ((C.sign : ℝ) * logClockAlong P V curve start + Δ))) B.t < B.rad) :
    Nonempty (TerminalSubarc
      (gOLetter (G := Z.G) (i := i) (j := j) (T := Z.T) (L := Z.L) (aq := l3aq C N)
        (D := l3SpecData Z.T R Z.hβ o0r ho0r pc Amax hA Rz ρη ρX hRz hρη0 hρX0 hρη
          hρX hAmax) (M1 := M1) (M2 := M2) (Δ := Δ) (LO := B.LO) (M := B.M) B.hpos B.lib
        (Lit.one Z _ M1 M2 Δ B.LO B.M B.hpos B.lib (lt_of_lt_of_le B.Δ_pos hΔB) hfit1 hfit2 i j)
        N.factor.ordinary (signedAmpD C N) (annulusChiD N))
      V curve start finish) := by
  have hΔ : 0 < Δ := lt_of_lt_of_le B.Δ_pos hΔB
  have hF : LayerFit B.LO (l3aq C N) := by
    refine Z.T.layerFit_of B.LO (l3aq C N) B.hfac (by rw [B.hI]; exact hτs) ?_ ?_ ?_ ?_ ?_
    · rw [B.hwL, B.hDa, B.hI]; exact wL_eq
    · rw [B.hwR, B.hDa, B.hI]; exact wR_eq
    · rw [B.hI]; exact fun i => (hτL i).2
    · rw [B.hI]; exact hright
    · rw [B.hI]; exact hslow
  have hampO : Z.y0 * Real.exp (-(R.am / 2) * Δ + R.βmax * (4 * Z.Zb R.slope R.am)) <
      B.M.amp := by
    have hcap := B.hcapO
    have hmono : Real.exp (-(R.am / 2) * Δ) ≤ Real.exp (-(R.am / 2) * B.Δ) := by
      apply Real.exp_le_exp.mpr
      have := R.am_pos
      nlinarith
    have hy0 : 0 ≤ Z.y0 := by
      unfold L3CellData.y0; exact mul_nonneg hs.pos.le (Real.exp_pos _).le
    have hM := B.M.amp_pos
    rw [Real.exp_add]
    calc Z.y0 * (Real.exp (-(R.am / 2) * Δ) * Real.exp (R.βmax * (4 * Z.Zb R.slope R.am)))
        = Z.y0 * Real.exp (R.βmax * (4 * Z.Zb R.slope R.am)) *
          Real.exp (-(R.am / 2) * Δ) := by ring
      _ ≤ Z.y0 * Real.exp (R.βmax * (4 * Z.Zb R.slope R.am)) *
          Real.exp (-(R.am / 2) * B.Δ) :=
          mul_le_mul_of_nonneg_left hmono (by positivity)
      _ ≤ B.M.amp / 2 := hcap
      _ < B.M.amp := by linarith
  have hlong' : (B.LO.Da : ℝ) * B.M.thr + 2 * Δ <
      (C.sign : ℝ) * logClockAlong P V curve finish -
        (C.sign : ℝ) * logClockAlong P V curve start := by
    rw [B.hDa]; exact hlong
  have hη : ‖layerPar (N.factor.ordinary (A.parameter V)) ((κ : ℝ) * PD.s)
      (fun s' => annulusChiD N (A.parameter V) (B.LO.I.τ (.inr (.inr s'))) *
        Real.exp ((l3aq C N (B.LO.I.τ (.inr (.inr s'))) : ℝ) *
            ((C.sign : ℝ) * logClockAlong P V curve start + Δ) +
          ((B.LO.I.β (B.LO.I.τ (.inr (.inr s')))) : ℝ) *
            PD.Wt ((C.sign : ℝ) * logClockAlong P V curve start + Δ)))
      ((B.LO.I.κ : ℝ) * ((κ : ℝ) * PD.s) *
        (((C.sign : ℝ) * logClockAlong P V curve finish - Δ) -
        ((C.sign : ℝ) * logClockAlong P V curve start + Δ))) - B.LO.parameterCenter‖ <
      B.M.pSlack := by
    rw [B.hI, B.hcen]
    exact lt_of_le_of_lt (layerPar_sub_norm_le _ _ _ _ _)
      (lt_of_lt_of_le hdist B.rad_cap)
  exact l3_o_single C N Z q hT0 R hm hc hε hs hRβ o0r ho0r pc Amax hA Rz ρη ρX hRz hρη0
    hρX0 hρη hρX hAmax M1 M2 hamp1 hamp2 hmax1 hmax2 hpc1 hpc2 hfit1 hfit2 Δ hΔ B.LO B.M B.hpos
    B.lib hF B.hfac (by rw [B.hI]; exact hIβ) (by rw [B.hI]; exact hIκ)
    (by rw [B.hI]; exact hτL) (by rw [B.hI]; exact hτR) Lit V curve start finish h i j PD
    hclose ho1 ho2 hsgn hampO hlong' hη

#print axioms l3_o_route

/-! Heartbeat budget: see `L3CoverCell`. -/
set_option maxHeartbeats 1000000 in

/-- A long subarc near a slope cell is represented by its trimmed mixed
letter. -/
theorem l3_m_route (C : LogChartAtlas P) {ε : ℝ} (N : AnnulusData P ε)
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
    (V : PolynomialVectorField) (curve : ℝ → Plane) (start finish : ℝ)
    (h : ScalarSubarc P V curve start finish)
    (i j : Fin C.count) (PD : L3Path Z R i j V curve start finish)
    (hclose : ‖N.factor.ordinary (A.parameter V) - q‖ < Z.T.δ / 2)
    (hsgn : 0 < (κ : ℝ) * signedAmpD C N (A.parameter V))
    (hdist : dist (Fin.snoc (α := fun _ => ℝ) (N.factor.ordinary (A.parameter V))
      ((κ : ℝ) * PD.s) : Space (N.factor.ordinaryCount + 1))
      (Fin.snoc (α := fun _ => ℝ) B.o0r B.pc) < B.rad)
    (hlong : 2 * B.ΔW < PD.s * ((C.sign : ℝ) * logClockAlong P V curve finish -
      (C.sign : ℝ) * logClockAlong P V curve start))
    (Tmax : ℝ) (hTmax : 0 < Tmax) (htmax : B.ΔW / PD.s < Tmax) :
    Nonempty (TerminalSubarc
      (gMLetter (G := Z.G) (i := i) (j := j) (T := Z.T) (L := Z.L) (aq := l3aq C N)
        (D := l3SpecData Z.T R Z.hβ B.o0r B.ho0r B.pc (frameAmax F)
          (frameAmax_pos F) 1 (frameDelta F / 4) (frameRhoX3 F) one_pos
          (div_pos (frameDelta_pos F) four_pos) (frameRhoX3_pos F) hρη hρX B.hAmax)
        (M1 := B.M1) (M2 := B.M2) (ΔW := B.ΔW) (κ := (κ : ℝ)) (M := B.M) (Tmax := Tmax) B.lib
        (Lit.mixed Z _ B.M1 B.M2 B.ΔW (κ : ℝ) B.M Tmax B.lib B.ΔW_pos hTmax B.fit1 B.fit2 i j)
        N.factor.ordinary (signedAmpD C N) (annulusChiD N))
      V curve start finish) := by
  have hsl0 : 0 ≤ sl := by rw [← hRslope]; exact R.slope_nonneg
  have hδ0 := frameDelta_pos F
  have hpcB : |B.pc| ≤ sl := B.hpc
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
  have hamp1 : Z.y0 * Real.exp (R.βmax * (2 * Z.Zb R.slope R.am)) < B.M1.amp :=
    lt_of_lt_of_le hbig B.hamp1
  have hamp2 : Z.y0 * Real.exp (R.βmax * (2 * Z.Zb R.slope R.am)) < B.M2.amp :=
    lt_of_lt_of_le hbig B.hamp2
  have hmax1 : R.slope < B.M1.maxSlope := by linarith [B.hm1]
  have hmax2 : R.slope < B.M2.maxSlope := by linarith [B.hm2]
  have hmaxM : R.slope < B.M.maxSlope := by linarith [B.hMs]
  have hpc1 : |B.pc| + R.slope < B.M1.pSlack := by linarith [B.hp1]
  have hpc2 : |B.pc| + R.slope < B.M2.pSlack := by linarith [B.hp2]
  have hampM : Z.y0 * Real.exp (-(min (frameBetaMin F) (R.am / 2 / R.slope) * B.ΔW) +
      R.βmax * (4 * Z.Zb R.slope R.am)) < B.M.amp := by
    have hcap := B.hcap
    have he : 2 * min (frameBetaMin F) (frameAlphaMin F / (2 * sl)) / 2 =
        min (frameBetaMin F) (R.am / 2 / R.slope) := by
      rw [hRam, hRslope, div_div]; ring
    rw [he] at hcap
    have hM := B.M.amp_pos
    have e : Z.y0 * Real.exp (-(min (frameBetaMin F) (R.am / 2 / R.slope) * B.ΔW) +
        R.βmax * (4 * Z.Zb R.slope R.am)) =
        Z.y0 * Real.exp (R.βmax * (4 * Z.Zb R.slope R.am)) *
          Real.exp (-(min (frameBetaMin F) (R.am / 2 / R.slope)) * B.ΔW) := by
      rw [Real.exp_add]; ring_nf
    rw [e]
    linarith
  exact l3_m_single C N Z q hT0 R hm hc hε hs hRβ B.o0r B.ho0r B.pc (frameAmax F)
    (frameAmax_pos F) 1 (frameDelta F / 4) (frameRhoX3 F) one_pos
    (div_pos (frameDelta_pos F) four_pos) (frameRhoX3_pos F) hρη hρX B.hAmax B.M1 B.M2
    hamp1 hamp2 hmax1 hmax2 hpc1 hpc2 B.fit1 B.fit2 (frameBetaMin F) hβmin B.M B.lib B.ΔW B.ΔW_pos Lit
    V curve start finish h i j PD hclose (lt_of_lt_of_le hord B.rad_cap1)
    (lt_of_lt_of_le hord B.rad_cap2) hsgn hampM hmaxM
    (lt_of_lt_of_le hnorm B.rad_cap) hlong Tmax hTmax htmax

#print axioms l3_m_route

end Hilbert16.TerminalAnnuli
