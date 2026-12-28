import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.MatchingSystems.TerminalCalculus
import Hilbert16.TerminalModels.ConnectorCoordinateExpressions
import Hilbert16.TerminalModels.ConnectorHomogeneityStatement
import Hilbert16.TerminalModels.ConnectorKernels
import Hilbert16.TerminalModels.ConnectorNormalization
import Hilbert16.TerminalModels.ConnectorPresentations
import Hilbert16.TerminalModels.FieldCoordinates
import Hilbert16.TerminalModels.LiteralArithmetic
/-! # Complete rational strict margins for connector argument domains -/

noncomputable section

namespace Hilbert16.TerminalModels

open Hilbert16.Blueprint Hilbert16.MatchingSystems Set Filter Metric
open scoped Topology

theorem mem_ball_zero_iff_coordinate_squares {n : ℕ} (x : Space n) (r : ℝ) (hr : 0 < r) :
    x ∈ ball 0 r ↔ ∀ j, 0 < r ^ 2 - (x j) ^ 2 := by
  rw [mem_ball, dist_pi_lt_iff hr]
  apply forall_congr'
  intro j
  rw [Real.dist_eq, Pi.zero_apply, sub_zero]
  constructor
  · intro h
    have hsq := (sq_lt_sq₀ (abs_nonneg (x j)) hr.le).mpr h
    simpa only [sq_abs, sub_pos] using hsq
  · intro h
    apply (sq_lt_sq₀ (abs_nonneg (x j)) hr.le).mp
    simpa only [sq_abs] using sub_pos.mp h

def connectorSquaredArguments (d : ℕ) (horizontal : Bool) (sign : ℝ)
    (x : Space (connectorDimension d + 4)) : Space (connectorDimension d + 1) :=
  Fin.snoc (fun j => (normalizedConnectorCoefficients d
    (clockCoefficientArray d (connectorParameters d x) horizontal)
    (stateCoefficientArray d (connectorParameters d x) horizontal)
    (connectorLeftClock d horizontal x) (connectorLeftState d horizontal x) sign 1 j) ^ 2 *
      (sign * connectorDelta d horizontal x) ^ connectorCoefficientWeight d j) 0

theorem connectorSquaredArguments_identity (hhom : connectorSquaredHomogeneityClaim)
    (d : ℕ) (horizontal : Bool) (sign : ℝ) (x : Space (connectorDimension d + 4))
    (hx : x ∈ connectorCoordinateRoom d horizontal sign) :
    connectorSquaredArguments d horizontal sign x = fun j => (connectorArguments d horizontal sign x j) ^ 2 := by
  ext j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simp [connectorSquaredArguments, connectorArguments]
  · simp only [connectorSquaredArguments, connectorArguments, Fin.snoc_castSucc]
    rw [hhom d _ _ _ _ sign (connectorRadius d horizontal sign x) hx.2 i]
    rw [connectorRadius, Real.sq_sqrt hx.1.le]

def connectorBaseMargin (d : ℕ) (K : PolynomialConnectorKernel d) (horizontal : Bool) (sign : ℝ) :
    Fin (2 + (connectorDimension d + 1)) → Space (connectorDimension d + 4) → ℝ :=
  Fin.addCases (fun j x => if j = 0 then sign * connectorDelta d horizontal x
    else (connectorVelocity d horizontal x) ^ 2)
    (fun j x => K.radius ^ 2 - connectorSquaredArguments d horizontal sign x j)

theorem connectorBase_iff_positive_margins (hhom : connectorSquaredHomogeneityClaim)
    (d : ℕ) (K : PolynomialConnectorKernel d) (horizontal : Bool) (sign : ℝ)
    (x : Space (connectorDimension d + 4)) :
    x ∈ connectorBase d K horizontal sign ↔ ∀ j, 0 < connectorBaseMargin d K horizontal sign j x := by
  constructor
  · rintro ⟨hx, hargs⟩ j
    refine Fin.addCases ?_ ?_ j
    · intro i
      fin_cases i
      · exact hx.1
      · exact sq_pos_of_ne_zero hx.2
    · intro i
      simp only [connectorBaseMargin, Fin.addCases_right]
      rw [connectorSquaredArguments_identity hhom d horizontal sign x hx]
      have ha : connectorArguments d horizontal sign x ∈ K.kernel.domain := hargs
      rw [K.domain] at ha
      exact (mem_ball_zero_iff_coordinate_squares _ _ K.radius_positive).mp ha i
  · intro h
    have hs : 0 < sign * connectorDelta d horizontal x := h (Fin.castAdd _ (0 : Fin 2))
    have hv : connectorVelocity d horizontal x ≠ 0 := by
      have hv := h (Fin.castAdd (connectorDimension d + 1) (1 : Fin 2))
      change 0 < (connectorVelocity d horizontal x) ^ 2 at hv
      exact (sq_pos_iff).mp hv
    refine ⟨⟨hs, hv⟩, ?_⟩
    rw [K.domain]
    apply (mem_ball_zero_iff_coordinate_squares _ _ K.radius_positive).mpr
    intro j
    have hj := h (Fin.natAdd 2 j)
    simp only [connectorBaseMargin, Fin.addCases_right] at hj
    rwa [connectorSquaredArguments_identity hhom d horizontal sign x ⟨hs, hv⟩] at hj

def connectorSquaredArgumentExpression {D : ℕ} (d : ℕ) (horizontal : Bool) (sign : ℝ)
    (slot : Fin (connectorDimension d + 4) → Fin D) :
    Fin (connectorDimension d + 1) → EmptyTerminalExpression D :=
  Fin.snoc (fun j => .mul
    (Literal.pow (connectorCoefficientExpression d horizontal sign slot (.constant 1) j) 2)
    (Literal.pow (.mul (.constant sign) (connectorDeltaExpression d horizontal slot))
      (connectorCoefficientWeight d j))) (.constant 0)

def connectorBaseMarginExpression {D : ℕ} (d : ℕ) (K : PolynomialConnectorKernel d)
    (horizontal : Bool) (sign : ℝ) (slot : Fin (connectorDimension d + 4) → Fin D) :
    Fin (2 + (connectorDimension d + 1)) → EmptyTerminalExpression D :=
  Fin.addCases (fun j => if j = 0 then .mul (.constant sign) (connectorDeltaExpression d horizontal slot)
    else Literal.pow (connectorVelocityExpression d horizontal slot) 2)
    (fun j => Literal.sub (.constant (K.radius ^ 2)) (connectorSquaredArgumentExpression d horizontal sign slot j))

@[simp] theorem connectorSquaredArgumentExpression_eval {D : ℕ} (d : ℕ) (horizontal : Bool) (sign : ℝ)
    (slot : Fin (connectorDimension d + 4) → Fin D) (j : Fin (connectorDimension d + 1)) (z : Space D) :
    (connectorSquaredArgumentExpression d horizontal sign slot j).eval z =
      connectorSquaredArguments d horizontal sign (fun k => z (slot k)) j := by
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simp [connectorSquaredArgumentExpression, connectorSquaredArguments, TerminalExpression.eval]
  · simp [connectorSquaredArgumentExpression, connectorSquaredArguments, TerminalExpression.eval]

@[simp] theorem connectorBaseMarginExpression_eval {D : ℕ} (d : ℕ) (K : PolynomialConnectorKernel d)
    (horizontal : Bool) (sign : ℝ) (slot : Fin (connectorDimension d + 4) → Fin D)
    (j : Fin (2 + (connectorDimension d + 1))) (z : Space D) :
    (connectorBaseMarginExpression d K horizontal sign slot j).eval z =
      connectorBaseMargin d K horizontal sign j (fun k => z (slot k)) := by
  refine Fin.addCases ?_ ?_ j
  · intro i
    fin_cases i <;> simp [connectorBaseMarginExpression, connectorBaseMargin, TerminalExpression.eval]
  · intro i
    simp [connectorBaseMarginExpression, connectorBaseMargin, TerminalExpression.eval]

theorem connectorBaseMarginExpression_regular {D : ℕ} (d : ℕ) (K : PolynomialConnectorKernel d)
    (horizontal : Bool) (sign : ℝ) (slot : Fin (connectorDimension d + 4) → Fin D)
    (j : Fin (2 + (connectorDimension d + 1))) (z : Space D)
    (hv : connectorVelocity d horizontal (fun k => z (slot k)) ≠ 0) :
    (connectorBaseMarginExpression d K horizontal sign slot j).RegularAt z := by
  refine Fin.addCases ?_ ?_ j
  · intro i
    fin_cases i
    · exact ⟨trivial, trivial, trivial, trivial⟩
    · exact Literal.regular_pow _ 2 z (connectorVelocityExpression_regular d horizontal slot z)
  · intro i
    rw [connectorBaseMarginExpression, Fin.addCases_right, Literal.regular_sub]
    refine ⟨trivial, ?_⟩
    refine Fin.lastCases ?_ (fun k => ?_) i
    · simp only [connectorSquaredArgumentExpression, Fin.snoc_last, TerminalExpression.RegularAt]
    · simp only [connectorSquaredArgumentExpression, Fin.snoc_castSucc]
      exact ⟨Literal.regular_pow _ 2 z
        (connectorCoefficientExpression_regular d horizontal sign slot (.constant 1) k z trivial hv),
        Literal.regular_pow _ _ z ⟨trivial, trivial, trivial, trivial⟩⟩

theorem connectorBaseMargin_analytic (d : ℕ) (K : PolynomialConnectorKernel d)
    (horizontal : Bool) (sign : ℝ) (j : Fin (2 + (connectorDimension d + 1)))
    (x : Space (connectorDimension d + 4)) (hv : connectorVelocity d horizontal x ≠ 0) :
    AnalyticAt ℝ (connectorBaseMargin d K horizontal sign j) x := by
  have h := Hilbert16.MatchingSystems.TerminalExpression.analyticAt_eval
    (connectorBaseMarginExpression d K horizontal sign id j)
    (connectorBaseMarginExpression_regular d K horizontal sign id j x hv)
  simpa only [show (connectorBaseMarginExpression d K horizontal sign id j).eval =
    connectorBaseMargin d K horizontal sign j by funext z; exact connectorBaseMarginExpression_eval d K horizontal sign id j z] using h

theorem connectorBase_positive_margin_complete (hhom : connectorSquaredHomogeneityClaim)
    (d : ℕ) (K : PolynomialConnectorKernel d) (horizontal : Bool) (sign : ℝ)
    (x : ℕ → Space (connectorDimension d + 4)) (b : Space (connectorDimension d + 4))
    (_ : ∀ k, x k ∈ connectorBase d K horizontal sign) (hlim : Tendsto x atTop (𝓝 b))
    (hm : ∀ j, ∃ c : ℝ, 0 < c ∧ ∀ k, c ≤ connectorBaseMargin d K horizontal sign j (x k)) :
    b ∈ connectorBase d K horizontal sign := by
  have hv : connectorVelocity d horizontal b ≠ 0 := by
    obtain ⟨c, hc, hb⟩ := hm (Fin.castAdd (connectorDimension d + 1) (1 : Fin 2))
    have ht := ((connectorVelocity_analytic d horizontal b).pow 2).continuousAt.tendsto.comp hlim
    have hle : c ≤ (connectorVelocity d horizontal b) ^ 2 := ge_of_tendsto ht (Eventually.of_forall hb)
    exact sq_pos_iff.mp (hc.trans_le hle)
  apply (connectorBase_iff_positive_margins hhom d K horizontal sign b).mpr
  intro j
  obtain ⟨c, hc, hb⟩ := hm j
  exact hc.trans_le (ge_of_tendsto
    ((connectorBaseMargin_analytic d K horizontal sign j b hv).continuousAt.tendsto.comp hlim)
    (Eventually.of_forall hb))

#print axioms connectorBase_iff_positive_margins
#print axioms connectorBase_positive_margin_complete

end Hilbert16.TerminalModels
