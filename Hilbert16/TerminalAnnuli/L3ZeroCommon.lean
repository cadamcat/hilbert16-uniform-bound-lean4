import Hilbert16.AdditivePrimitives.TorusAveraging
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Presentations
import Hilbert16.Challenge
import Hilbert16.TerminalAnnuli.AnnulusData
import Hilbert16.TerminalAnnuli.AnnulusDataDyn
import Hilbert16.TerminalAnnuli.ConjAnalytic
import Hilbert16.TerminalAnnuli.GenAtlas
import Hilbert16.TerminalAnnuli.GenLayerArgs
import Hilbert16.TerminalAnnuli.GenLayerSubarc
import Hilbert16.TerminalAnnuli.L3Factor
import Hilbert16.TerminalAnnuli.L3FactorAnalytic
import Hilbert16.TerminalAnnuli.L3FactorDef
import Hilbert16.TerminalAnnuli.L3FactorField
import Hilbert16.TerminalAnnuli.L3GenAtlas
import Hilbert16.TerminalAnnuli.L3LayerZero
import Hilbert16.TerminalAnnuli.L3PathCalc
import Hilbert16.TerminalAnnuli.L3PathLinks
import Hilbert16.TerminalAnnuli.L3PathODE
import Hilbert16.TerminalAnnuli.L3PathPack
import Hilbert16.TerminalAnnuli.L3ShiftDeriv
import Hilbert16.TerminalAnnuli.L3Slow
import Hilbert16.TerminalAnnuli.L3SlowStraight
import Hilbert16.TerminalAnnuli.L3SpecData
import Hilbert16.TerminalAnnuli.L3StraightData
import Hilbert16.TerminalAnnuli.L3Straighten
import Hilbert16.TerminalAnnuli.LogAtlas
/-!
# Common facts for vanishing of straightened letters

Clock values of letters over the straightened atlas are the oriented
logarithmic clocks of the proposed ends; the orbit average along the slow
curve is at least two thirds; a slope of fixed sign satisfies both
orientation identities; and the straightened factor is normalized at zero
profiles near the cell center.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Set Metric Hilbert16.Blueprint

/-- Orientation identities for a slope of the sign of `κ = ±1`. -/
theorem kappa_facts (κ : ℚ) (hκ : κ = 1 ∨ κ = -1) (p : ℝ) (hp : 0 < (κ : ℝ) * p) :
    (κ : ℝ) * |p| = p ∧ (κ : ℝ) * p = |p| := by
  rcases hκ with h | h <;> subst h
  · simp only [Rat.cast_one, one_mul] at hp ⊢
    rw [abs_of_pos hp]; exact ⟨rfl, rfl⟩
  · simp only [Rat.cast_neg, Rat.cast_one, neg_mul, one_mul, neg_pos] at hp ⊢
    rw [abs_of_neg hp]; exact ⟨by ring, rfl⟩

namespace L3Setup

variable {k r : ℕ} {S0 : Finset (Fin r)} (T : L3Setup k r S0)

/-- The orbit average along the slow curve inside the straightening ball is
at least two thirds. -/
theorem bAt_ge (ord : Space k) (χ : Space r) (v : ℝ)
    (hw : slowCurve ord (slowRestrictR (S0 := S0) χ) T.D T.Ws v ∈
      ball (Fin.append T.o0 (0 : ComplexSpace S0.card)) T.δ) :
    2 / 3 ≤ T.bAt ord χ v := by
  have h := (stateShift_facts T.F S0 T.c T.ρ T.ρ_pos T.room T.sym _ T.hw0r T.center T.norm
    (fun i => by simp) T.D T.Ws).2.2.2.1 _ hw
  have hre : |T.bAt ord χ v - 1| ≤ 1 / 3 := by
    unfold bAt
    have e : ((straightAvg (slowWeights T.Ws)
        (fun w => (slowFactor T.F S0 w)⁻¹)
        (slowCurve ord (slowRestrictR (S0 := S0) χ) T.D T.Ws v)) - 1).re =
        (straightAvg (slowWeights T.Ws)
          (fun w => (slowFactor T.F S0 w)⁻¹)
          (slowCurve ord (slowRestrictR (S0 := S0) χ) T.D T.Ws v)).re - 1 := by simp
    rw [← e]
    exact (Complex.abs_re_le_norm _).trans h
  linarith [(abs_le.mp hre).1]

/-- Normalization of the straightened factor at zero profiles. -/
theorem field_zero_one (ord : Space k) (hord : complexify ord ∈ ball T.o0 (T.δ / 2)) :
    T.field.realValue (Fin.append (Fin.append ord (0 : Space r))
      (fun _ : Fin 1 => (0 : ℝ))) = 1 := by
  have hmem := l3_args_mem T (complexify ord) (by rw [mem_ball, dist_eq_norm] at hord; exact hord)
    (0 : ComplexSpace r) (fun j => by simp [T.r0_pos, T.rF_pos])
  have h1 := l3_value_one T _ hmem (fun j _ => by rw [wy_append]; rfl)
  unfold BoundedAnalyticField.realValue
  have e : (fun j => ((Fin.append (Fin.append ord (0 : Space r)) (fun _ : Fin 1 => (0 : ℝ)) j : ℝ)
      : ℂ)) = Fin.append (Fin.append (complexify ord) (0 : ComplexSpace r))
        (fun _ : Fin 1 => (0 : ℂ)) := by
    funext i
    refine Fin.addCases (fun l => ?_) (fun l => ?_) i
    · refine Fin.addCases (fun m => ?_) (fun m => ?_) l <;> simp [complexify]
    · simp
  rw [e, h1]
  simp

end L3Setup

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}

/-- Clock values of letters over the straightened atlas. -/
theorem l3_clock_links (C : LogChartAtlas P) {ε : ℝ} (N : AnnulusData P ε)
    {S0 : Finset (Fin N.profiles.count)} (T : L3Setup N.factor.ordinaryCount N.profiles.count S0)
    (ε₀ : ℝ) (hε₀ : 0 ≤ ε₀) (hsmall : shiftLip T * (T.βmax * ε₀) ≤ 1 / 2)
    (i j : Fin C.count) (ampF : Space a → ℝ)
    (V : PolynomialVectorField) (hV : V.DegreeLE d) (eL eR : Plane)
    (hL : Fin.append (A.parameter V) (planeCoordinates eL) ∈ P.region)
    (hR : Fin.append (A.parameter V) (planeCoordinates eR) ∈ P.region)
    (hy : Fin.append (genLayerParam (l3GenAtlas C N.factor.ordinary (annulusChiD N) T ε₀ hε₀ hsmall)
        N.factor.ordinary ampF (annulusChiD N) V) (endpointPair eL eR) ∈
      genChartSet (G := l3GenAtlas C N.factor.ordinary (annulusChiD N) T ε₀ hε₀ hsmall) i j) :
    gΘL (G := l3GenAtlas C N.factor.ordinary (annulusChiD N) T ε₀ hε₀ hsmall) i
        (Fin.append (genLayerParam (l3GenAtlas C N.factor.ordinary (annulusChiD N) T ε₀ hε₀
          hsmall) N.factor.ordinary ampF (annulusChiD N) V) (endpointPair eL eR)) =
      (C.sign : ℝ) * Real.log (P.coordinate (Fin.append (A.parameter V)
        (planeCoordinates eL))).1 ∧
    gΘR (G := l3GenAtlas C N.factor.ordinary (annulusChiD N) T ε₀ hε₀ hsmall) j
        (Fin.append (genLayerParam (l3GenAtlas C N.factor.ordinary (annulusChiD N) T ε₀ hε₀
          hsmall) N.factor.ordinary ampF (annulusChiD N) V) (endpointPair eL eR)) =
      (C.sign : ℝ) * Real.log (P.coordinate (Fin.append (A.parameter V)
        (planeCoordinates eR))).1 := by
  set G := l3GenAtlas C N.factor.ordinary (annulusChiD N) T ε₀ hε₀ hsmall with hG
  have hdomL : Fin.append (C.param V) (planeCoordinates eL) ∈ C.domain i := by
    have h1 := hy.1
    rw [gleftPt_letter_pt G N.factor.ordinary ampF (annulusChiD N) V eL eR] at h1
    have h2 : cpt (Fin.append (l3param C N.factor.ordinary (annulusChiD N) V)
        (planeCoordinates eL)) ∈ C.domain i := h1.1
    rw [cpt_param] at h2
    exact h2
  have hdomR : Fin.append (C.param V) (planeCoordinates eR) ∈ C.domain j := by
    have h1 := hy.2
    rw [grightPt_letter_pt G N.factor.ordinary ampF (annulusChiD N) V eL eR] at h1
    have h2 : cpt (Fin.append (l3param C N.factor.ordinary (annulusChiD N) V)
        (planeCoordinates eR)) ∈ C.domain j := h1.1
    rw [cpt_param] at h2
    exact h2
  obtain ⟨hΘL0, _⟩ := l3_left_values C N.factor.ordinary (annulusChiD N) T ε₀ hε₀ hsmall i
    ampF V eL eR
  obtain ⟨hΘR0, _⟩ := l3_right_values C N.factor.ordinary (annulusChiD N) T ε₀ hε₀ hsmall j
    ampF V eL eR
  exact ⟨by rw [hΘL0, (C.identity V hV i eL hL hdomL).1],
    by rw [hΘR0, (C.identity V hV j eR hR hdomR).1]⟩

#print axioms kappa_facts
#print axioms L3Setup.bAt_ge
#print axioms L3Setup.field_zero_one
#print axioms l3_clock_links

end Hilbert16.TerminalAnnuli
