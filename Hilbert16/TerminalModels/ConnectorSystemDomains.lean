import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.MatchingSystems.TerminalCalculus
import Hilbert16.TerminalModels.ConnectorHomogeneityStatement
import Hilbert16.TerminalModels.ConnectorKernels
import Hilbert16.TerminalModels.ConnectorLiftedGraphs
import Hilbert16.TerminalModels.ConnectorPresentations
import Hilbert16.TerminalModels.ConnectorSquaredMargins
import Hilbert16.TerminalModels.ConnectorSystemCoordinates
import Hilbert16.TerminalModels.LiteralArithmetic
/-! # Complete finite margins on independent connector system domains -/

noncomputable section

namespace Hilbert16.TerminalModels

open Hilbert16.Blueprint Hilbert16.MatchingSystems Set Filter Metric
open scoped Topology

def connectorSystemDomain (d : ℕ) (K : PolynomialConnectorKernel d) (horizontal : Bool) (sign : ℝ) :
    Set (Space (connectorSystemDimension d)) :=
  {z | connectorSystemBase d z ∈ connectorBase d K horizontal sign ∧
    0 < connectorSystemExtra d z 0 ∧ connectorSystemArguments d z ∈ K.kernel.domain}

theorem connectorSystemDomain_open (d : ℕ) (K : PolynomialConnectorKernel d) (horizontal : Bool) (sign : ℝ) :
    IsOpen (connectorSystemDomain d K horizontal sign) :=
  ((connectorBase_open d K horizontal sign).preimage (connectorSystemBase d).continuous).inter
    ((isOpen_lt continuous_const ((continuous_apply 0).comp (connectorSystemExtra d).continuous)).inter
      (K.kernel.domain_open.preimage (connectorSystemArguments d).continuous))

abbrev connectorSystemMarginCount (d : ℕ) := (2 + (connectorDimension d + 1)) + (1 + (connectorDimension d + 1))

def connectorSystemMargin (d : ℕ) (K : PolynomialConnectorKernel d) (horizontal : Bool) (sign : ℝ) :
    Fin (connectorSystemMarginCount d) → Space (connectorSystemDimension d) → ℝ :=
  Fin.addCases (fun j z => connectorBaseMargin d K horizontal sign j (connectorSystemBase d z))
    (Fin.addCases (fun _ : Fin 1 => fun z => connectorSystemExtra d z 0)
      (fun j z => K.radius ^ 2 - (connectorSystemArguments d z j) ^ 2))

def connectorSystemMarginExpression (d : ℕ) (K : PolynomialConnectorKernel d) (horizontal : Bool) (sign : ℝ) :
    Fin (connectorSystemMarginCount d) → EmptyTerminalExpression (connectorSystemDimension d) :=
  Fin.addCases (connectorBaseMarginExpression d K horizontal sign (connectorSystemBaseSlot d))
    (Fin.addCases (fun _ : Fin 1 => .coordinate (connectorSystemExtraSlot d 0))
      (fun j => Literal.sub (.constant (K.radius ^ 2))
        (Literal.pow (.coordinate (connectorSystemExtraSlot d (connectorArgumentSlot d j))) 2)))

@[simp] theorem connectorSystemMarginExpression_eval (d : ℕ) (K : PolynomialConnectorKernel d)
    (horizontal : Bool) (sign : ℝ) (j : Fin (connectorSystemMarginCount d)) (z : Space (connectorSystemDimension d)) :
    (connectorSystemMarginExpression d K horizontal sign j).eval z = connectorSystemMargin d K horizontal sign j z := by
  refine Fin.addCases ?_ ?_ j
  · intro i
    simp only [connectorSystemMarginExpression, connectorSystemMargin, Fin.addCases_left]
    exact connectorBaseMarginExpression_eval d K horizontal sign (connectorSystemBaseSlot d) i z
  · intro i
    simp only [connectorSystemMarginExpression, connectorSystemMargin, Fin.addCases_right]
    refine Fin.addCases ?_ ?_ i
    · intro k
      simp [TerminalExpression.eval, connectorSystemExtra]
    · intro k
      simp [connectorSystemMarginExpression, connectorSystemMargin, TerminalExpression.eval, connectorSystemArguments]

theorem connectorSystemMarginExpression_regular (d : ℕ) (K : PolynomialConnectorKernel d)
    (horizontal : Bool) (sign : ℝ) (j : Fin (connectorSystemMarginCount d)) (z : Space (connectorSystemDimension d))
    (hv : connectorVelocity d horizontal (connectorSystemBase d z) ≠ 0) :
    (connectorSystemMarginExpression d K horizontal sign j).RegularAt z := by
  refine Fin.addCases ?_ ?_ j
  · intro i
    simp only [connectorSystemMarginExpression, Fin.addCases_left]
    exact connectorBaseMarginExpression_regular d K horizontal sign (connectorSystemBaseSlot d) i z hv
  · intro i
    simp only [connectorSystemMarginExpression, Fin.addCases_right]
    refine Fin.addCases ?_ ?_ i
    · intro k
      simp only [Fin.addCases_left, TerminalExpression.RegularAt]
    · intro k
      simp only [Fin.addCases_right]
      exact (Literal.regular_sub _ _ _).mpr ⟨trivial, Literal.regular_pow _ 2 z trivial⟩

theorem connectorSystemMargin_analytic (d : ℕ) (K : PolynomialConnectorKernel d)
    (horizontal : Bool) (sign : ℝ) (j : Fin (connectorSystemMarginCount d)) (z : Space (connectorSystemDimension d))
    (hv : connectorVelocity d horizontal (connectorSystemBase d z) ≠ 0) :
    AnalyticAt ℝ (connectorSystemMargin d K horizontal sign j) z := by
  have h := Hilbert16.MatchingSystems.TerminalExpression.analyticAt_eval
    (connectorSystemMarginExpression d K horizontal sign j)
    (connectorSystemMarginExpression_regular d K horizontal sign j z hv)
  have heq : (connectorSystemMarginExpression d K horizontal sign j).eval =
      connectorSystemMargin d K horizontal sign j := funext (connectorSystemMarginExpression_eval d K horizontal sign j)
  rwa [heq] at h

theorem connectorSystemDomain_iff_positive_margins (hhom : connectorSquaredHomogeneityClaim)
    (d : ℕ) (K : PolynomialConnectorKernel d) (horizontal : Bool) (sign : ℝ) (z : Space (connectorSystemDimension d)) :
    z ∈ connectorSystemDomain d K horizontal sign ↔ ∀ j, 0 < connectorSystemMargin d K horizontal sign j z := by
  constructor
  · rintro ⟨hb, hs, ha⟩ j
    refine Fin.addCases ?_ ?_ j
    · intro i
      simp only [connectorSystemMargin, Fin.addCases_left]
      exact (connectorBase_iff_positive_margins hhom d K horizontal sign _).mp hb i
    · intro i
      simp only [connectorSystemMargin, Fin.addCases_right]
      refine Fin.addCases ?_ ?_ i
      · intro k
        simpa only [Fin.addCases_left] using hs
      · intro k
        simp only [Fin.addCases_right]
        rw [K.domain] at ha
        exact (mem_ball_zero_iff_coordinate_squares _ _ K.radius_positive).mp ha k
  · intro h
    refine ⟨(connectorBase_iff_positive_margins hhom d K horizontal sign _).mpr
      (fun i => by simpa only [connectorSystemMargin, Fin.addCases_left] using h (Fin.castAdd _ i)),
      by simpa only [connectorSystemMargin, Fin.addCases_right, Fin.addCases_left] using
        h (Fin.natAdd _ (Fin.castAdd _ (0 : Fin 1))), ?_⟩
    rw [K.domain]
    exact (mem_ball_zero_iff_coordinate_squares _ _ K.radius_positive).mpr
      (fun j => by simpa only [connectorSystemMargin, Fin.addCases_right] using h (Fin.natAdd _ (Fin.natAdd 1 j)))

theorem connectorSystem_positive_margin_complete (hhom : connectorSquaredHomogeneityClaim)
    (d : ℕ) (K : PolynomialConnectorKernel d) (horizontal : Bool) (sign : ℝ)
    (z : ℕ → Space (connectorSystemDimension d)) (b : Space (connectorSystemDimension d))
    (_ : ∀ k, z k ∈ connectorSystemDomain d K horizontal sign) (hlim : Tendsto z atTop (𝓝 b))
    (hm : ∀ j, ∃ c : ℝ, 0 < c ∧ ∀ k, c ≤ connectorSystemMargin d K horizontal sign j (z k)) :
    b ∈ connectorSystemDomain d K horizontal sign := by
  have hv : connectorVelocity d horizontal (connectorSystemBase d b) ≠ 0 := by
    obtain ⟨c, hc, hb⟩ := hm (Fin.castAdd _ (Fin.castAdd (connectorDimension d + 1) (1 : Fin 2)))
    have hb' (k : ℕ) : c ≤ (connectorVelocity d horizontal (connectorSystemBase d (z k))) ^ 2 := by
      simpa [connectorSystemMargin, connectorBaseMargin] using hb k
    have ht := (((connectorVelocity_analytic d horizontal _).comp
      ((connectorSystemBase d).analyticAt b)).pow 2).continuousAt.tendsto.comp hlim
    have hle : c ≤ (connectorVelocity d horizontal (connectorSystemBase d b)) ^ 2 :=
      ge_of_tendsto ht (Eventually.of_forall hb')
    exact sq_pos_iff.mp (hc.trans_le hle)
  apply (connectorSystemDomain_iff_positive_margins hhom d K horizontal sign b).mpr
  intro j
  obtain ⟨c, hc, hb⟩ := hm j
  exact hc.trans_le (ge_of_tendsto
    ((connectorSystemMargin_analytic d K horizontal sign j b hv).continuousAt.tendsto.comp hlim)
    (Eventually.of_forall hb))

#print axioms connectorSystem_positive_margin_complete

end Hilbert16.TerminalModels
