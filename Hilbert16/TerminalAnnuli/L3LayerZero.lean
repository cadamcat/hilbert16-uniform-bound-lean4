import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Presentations
import Hilbert16.Challenge
import Hilbert16.TerminalAnnuli.GenAtlas
import Hilbert16.TerminalAnnuli.GenLayerArgs
import Hilbert16.TerminalAnnuli.GenLayerLetter
import Hilbert16.TerminalAnnuli.GenLayerPathZero
import Hilbert16.TerminalAnnuli.GenLayerSubarc
import Hilbert16.TerminalAnnuli.L3Branch
import Hilbert16.TerminalAnnuli.L3Factor
import Hilbert16.TerminalAnnuli.L3FactorDef
import Hilbert16.TerminalAnnuli.L3FactorField
import Hilbert16.TerminalAnnuli.L3Flat
import Hilbert16.TerminalAnnuli.L3GenAtlas
import Hilbert16.TerminalAnnuli.L3Links
import Hilbert16.TerminalAnnuli.L3PathPack
import Hilbert16.TerminalAnnuli.L3Phi0
import Hilbert16.TerminalAnnuli.L3Recover
import Hilbert16.TerminalAnnuli.L3ShiftDeriv
import Hilbert16.TerminalAnnuli.LayerField
import Hilbert16.TerminalAnnuli.LayerRoom
import Hilbert16.TerminalAnnuli.LogAtlas
import Hilbert16.TerminalAnnuli.LogLayerField
import Hilbert16.TerminalAnnuli.LogLayerSpec
import Hilbert16.TerminalAnnuli.LogRecovery
/-!
# One-rate letters of the straightened atlas vanish along actual paths

Over the straightened atlas of a cell, at proposed ends whose underlying
logarithmic chart values are the ends of an actual logarithmic state path
(the state as a function of the signed clock, solving the logarithmic
equation of the cell factor), the one-rate letter of the flat straightened
factor computes the true straightened slope `A / b_L`, and its mismatch
vanishes whenever its branch arguments are admitted.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Hilbert16.Blueprint Set Metric

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
variable (C : LogChartAtlas P) {nL nR r k : ℕ} {S0 : Finset (Fin r)}
variable (ordF : Space a → Space k) (chiF : Space a → Space r)
variable (T : L3Setup k r S0) (ε₀ : ℝ) (hε₀ : 0 ≤ ε₀)
  (hsmall : shiftLip T * (T.βmax * ε₀) ≤ 1 / 2)
variable (i j : Fin C.count)
variable (L : LogLayerData nL nR S0.card r k) (aq : Fin r → ℚ)

local notation "𝔾" => l3GenAtlas C ordF chiF T ε₀ hε₀ hsmall

/-- Letter values at the left end of the straightened atlas. -/
theorem l3_left_values (ampF : Space a → ℝ) (V : PolynomialVectorField) (eL eR : Plane) :
    gΘL (G := 𝔾) i (Fin.append (genLayerParam 𝔾 ordF ampF chiF V) (endpointPair eL eR)) =
      C.clock i (Fin.append (C.param V) (planeCoordinates eL)) ∧
    gΥL (G := 𝔾) i (Fin.append (genLayerParam 𝔾 ordF ampF chiF V) (endpointPair eL eR)) =
      T.straightState (ordF (A.parameter V)) (chiF (A.parameter V))
        (C.state i (Fin.append (C.param V) (planeCoordinates eL))) := by
  constructor
  · simp only [gΘL, gleftPt_letter_pt]
    show l3clock i (Fin.append (l3param C ordF chiF V) (planeCoordinates eL)) = _
    exact l3clock_param ordF chiF i V _
  · simp only [gΥL, gleftPt_letter_pt]
    show l3state T i (Fin.append (l3param C ordF chiF V) (planeCoordinates eL)) = _
    exact l3state_param ordF chiF T i V _

/-- Letter values at the right end of the straightened atlas. -/
theorem l3_right_values (ampF : Space a → ℝ) (V : PolynomialVectorField) (eL eR : Plane) :
    gΘR (G := 𝔾) j (Fin.append (genLayerParam 𝔾 ordF ampF chiF V) (endpointPair eL eR)) =
      C.clock j (Fin.append (C.param V) (planeCoordinates eR)) ∧
    gΥR (G := 𝔾) j (Fin.append (genLayerParam 𝔾 ordF ampF chiF V) (endpointPair eL eR)) =
      T.straightState (ordF (A.parameter V)) (chiF (A.parameter V))
        (C.state j (Fin.append (C.param V) (planeCoordinates eR))) := by
  constructor
  · simp only [gΘR, grightPt_letter_pt]
    show l3clock j (Fin.append (l3param C ordF chiF V) (planeCoordinates eR)) = _
    exact l3clock_param ordF chiF j V _
  · simp only [gΥR, grightPt_letter_pt]
    show l3state T j (Fin.append (l3param C ordF chiF V) (planeCoordinates eR)) = _
    exact l3state_param ordF chiF T j V _

/-- One-rate letters of the straightened atlas vanish along actual paths. -/
theorem l3_layer_zero_on_path (M : LayerRoom L.spec) (ampF : Space a → ℝ)
    (V : PolynomialVectorField) (eL eR : Plane) (θL vL θR vR Amp : ℝ) (hL : θL < θR)
    (hΘL : C.clock i (Fin.append (C.param V) (planeCoordinates eL)) = θL)
    (hΥL : C.state i (Fin.append (C.param V) (planeCoordinates eL)) = vL)
    (hΘR : C.clock j (Fin.append (C.param V) (planeCoordinates eR)) = θR)
    (hΥR : C.state j (Fin.append (C.param V) (planeCoordinates eR)) = vR)
    (hamp : ampF (A.parameter V) = Amp)
    (hτs : ∀ s, L.I.τ (.inr (.inr s)) = (S0.orderIsoOfFin rfl s).1)
    (hβ : ∀ j, ((L.I.β j : ℚ) : ℝ) = T.β j) (ha0 : ∀ j ∈ S0, aq j = 0)
    (hfac : L.factor = T.flatField)
    (hκ : (L.I.κ : ℝ) * |Amp / T.bAt (ordF (A.parameter V)) (chiF (A.parameter V)) vL| =
      Amp / T.bAt (ordF (A.parameter V)) (chiF (A.parameter V)) vL)
    (wL_eq : ∀ i2, (L.wL i2 : ℝ) = (L.Da : ℝ) * |(aq (L.I.τ (.inl i2)) : ℝ)|)
    (wR_eq : ∀ i2, (L.wR i2 : ℝ) = (L.Da : ℝ) * |(aq (L.I.τ (.inr (.inl i2))) : ℝ)|)
    (hleft : ∀ i2, aq (L.I.τ (.inl i2)) < 0)
    (hright : ∀ i2, 0 < aq (L.I.τ (.inr (.inl i2))))
    (hslow : ∀ s, aq (L.I.τ (.inr (.inr s))) = 0)
    (hord : complexify (ordF (A.parameter V)) ∈ ball T.o0 (T.δ / 2))
    (W : ℝ → ℝ) (hWL : W θL = vL) (hWR : W θR = vR)
    (hv : ∀ θ ∈ Icc θL θR, HasDerivAt W (Amp * T.F.realValue (Fin.append (Fin.append
      (ordF (A.parameter V)) (logTrajProfiles aq L.I.β (chiF (A.parameter V)) θ (W θ)))
      (fun _ : Fin 1 => (0 : ℝ)))) θ)
    (hFd : ∀ θ ∈ Icc θL θR, complexify (Fin.append (Fin.append (ordF (A.parameter V))
      (logTrajProfiles aq L.I.β (chiF (A.parameter V)) θ (W θ)))
      (fun _ : Fin 1 => (0 : ℝ))) ∈ T.F.domain)
    (hXs : ∀ θ ∈ Icc θL θR, ‖slowRestrict S0 (complexify
      (logTrajProfiles aq L.I.β (chiF (A.parameter V)) θ (W θ)))‖ ≤ T.δ / 2)
    (hY : ∀ θ ∈ Icc θL θR, ‖slowRestrict S0 (T.straighten (complexify (ordF (A.parameter V)))
      (complexify (logTrajProfiles aq L.I.β (chiF (A.parameter V)) θ (W θ))))‖ < T.r0)
    (hdomP : ∀ θ ∈ Icc θL θR, complexify (Fin.append (Fin.append (ordF (A.parameter V))
      (logTrajProfiles aq L.I.β (chiF (A.parameter V)) θ
        (T.straightState (ordF (A.parameter V)) (chiF (A.parameter V)) (W θ))))
      (fun _ : Fin 1 => (0 : ℝ))) ∈ T.dom)
    (hdom : gBranch 𝔾 i j T L aq (Fin.append (genLayerParam 𝔾 ordF ampF chiF V)
      (endpointPair eL eR)) ∈ M.domain) :
    gMismatch 𝔾 i j T L aq M (Fin.append (genLayerParam 𝔾 ordF ampF chiF V)
      (endpointPair eL eR)) = 0 := by
  set ord := ordF (A.parameter V) with hordd
  set χ := chiF (A.parameter V) with hχd
  set p := Amp / T.bAt ord χ vL with hp
  obtain ⟨hΘL', hΥL'⟩ := l3_left_values C ordF chiF T ε₀ hε₀ hsmall i ampF V eL eR
  obtain ⟨hΘR', hΥR'⟩ := l3_right_values C ordF chiF T ε₀ hε₀ hsmall j ampF V eL eR
  rw [hΘL] at hΘL'
  rw [hΥL] at hΥL'
  rw [hΘR] at hΘR'
  rw [hΥR] at hΥR'
  have hXsL := hXs θL (left_mem_Icc.mpr hL.le)
  have hYL := hY θL (left_mem_Icc.mpr hL.le)
  rw [hWL] at hXsL hYL
  have hb := gBhat_link 𝔾 i T L aq hτs hβ ha0
    (Fin.append (genLayerParam 𝔾 ordF ampF chiF V) (endpointPair eL eR)) ord χ θL vL
    (gord_letter 𝔾 ordF ampF chiF V _) (gchi_letter 𝔾 ordF ampF chiF V _) hΘL' hΥL'
    hord hXsL hYL
  have hphat : gPhat 𝔾 i T L aq (Fin.append (genLayerParam 𝔾 ordF ampF chiF V)
      (endpointPair eL eR)) = p := by
    unfold gPhat gA
    rw [hb, geta_letter, Fin.snoc_last, hamp]
  have hlaw := T.straight_path_law aq L.I.β hβ ha0 ord hord χ Amp W hv hFd hXs hY
  rw [hWL] at hlaw
  refine gMismatch_zero_on_path 𝔾 i j T L aq M ordF ampF chiF V eL eR θL
    (T.straightState ord χ vL) θR (T.straightState ord χ vR) p hL hΘL' hΥL' hΘR' hΥR'
    hphat hκ wL_eq wR_eq hleft hright hslow (fun θ => T.straightState ord χ (W θ))
    (by simp only [hWL]) (by simp only [hWR]) ?_ ?_ hdom
  · intro θ hθ
    rw [hfac, T.flat_realValue_eq _ (hdomP θ hθ)]
    exact hlaw θ hθ
  · intro t _
    rw [hfac]
    refine T.flat_realValue_one _ (fun j hj => ?_)
    simp only [Fin.append_left, Fin.append_right]
    exact L3Setup.llProfilesR0_fast_zero L.I hτs _ _ _ _ j hj

#print axioms l3_left_values
#print axioms l3_right_values
#print axioms l3_layer_zero_on_path

end Hilbert16.TerminalAnnuli
