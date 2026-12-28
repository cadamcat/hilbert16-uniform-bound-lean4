import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.Graphs.FiniteJetGraphs
/-! # Open independent regular domains of terminal expressions -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.RawPackets

open Set Filter Hilbert16.Blueprint
open scoped Topology

/-- Regularity persists near an independent argument tuple, and the
expression is continuous there. Divisor and analytic-argument restrictions
are retained as open conditions.
Source: 10-terminal.tex:890–945; 11-counting.tex:611–666,724–778. -/
theorem terminalExpression_regular_neighborhood {D calls : ℕ}
    {P : Fin calls → PrimitiveCall D} (e : TerminalExpression P) :
    ∀ x, e.RegularAt x →
      (∀ᶠ y in 𝓝 x, e.RegularAt y) ∧ ContinuousAt e.eval x := by
  induction e with
  | constant c => intro x _; exact ⟨Eventually.of_forall fun _ => trivial, continuousAt_const⟩
  | coordinate i => intro x _; exact ⟨Eventually.of_forall fun _ => trivial,
      (continuous_apply i).continuousAt⟩
  | primitive j word =>
      intro x hx
      have hargs : Continuous (P j).arguments :=
        continuous_pi fun i => continuous_apply ((P j).slot i)
      have hjet := Hilbert16.Graphs.independentJet_analyticOnNhd
        (P j).primitive.kernel.domain_open word (P j).primitive.kernel.transfer
          (P j).primitive.kernel.transfer_analytic
      exact ⟨hargs.continuousAt ((P j).primitive.kernel.domain_open.mem_nhds hx),
        (hjet _ hx).continuousAt.comp hargs.continuousAt⟩
  | affineExponential c coefficient =>
      intro x _
      refine ⟨Eventually.of_forall fun _ => trivial, ?_⟩
      change ContinuousAt (fun x : Space D => Real.exp (c + ∑ i, coefficient i * x i)) x
      apply Real.continuous_exp.continuousAt.comp
      apply continuousAt_const.add
      exact (continuous_finsetSum _ fun i _ => continuous_const.mul
        (continuous_apply i : Continuous (fun y : Space D => y i))).continuousAt
  | rationalPower i exponent =>
      intro x hx
      change (∀ᶠ y in 𝓝 x, 0 < y i) ∧
        ContinuousAt (fun y : Space D => Real.rpow (y i) (exponent : ℝ)) x
      have hcoord : ContinuousAt (fun y : Space D => y i) x := (continuous_apply i).continuousAt
      refine ⟨hcoord (isOpen_Ioi.mem_nhds hx), ?_⟩
      exact ContinuousAt.comp (f := fun y : Space D => y i)
        (Real.continuousAt_rpow_const (x i) (exponent : ℝ) (Or.inl hx.ne')) hcoord
  | add f g ihf ihg =>
      intro x hx
      obtain ⟨hf, hcf⟩ := ihf x hx.1
      obtain ⟨hg, hcg⟩ := ihg x hx.2
      exact ⟨hf.and hg, hcf.add hcg⟩
  | mul f g ihf ihg =>
      intro x hx
      obtain ⟨hf, hcf⟩ := ihf x hx.1
      obtain ⟨hg, hcg⟩ := ihg x hx.2
      exact ⟨hf.and hg, hcf.mul hcg⟩
  | inv f ih =>
      intro x hx
      obtain ⟨hf, hcf⟩ := ih x hx.1
      exact ⟨hf.and (hcf.eventually_ne hx.2), hcf.inv₀ hx.2⟩
  | analytic a op args ih =>
      intro x hx
      have hargs : ContinuousAt (fun y i => (args i).eval y) x :=
        continuousAt_pi.mpr fun i => (ih i x (hx.1 i)).2
      have hregular : ∀ᶠ y in 𝓝 x, ∀ i, (args i).RegularAt y :=
        eventually_all.mpr fun i => (ih i x (hx.1 i)).1
      have hball : ∀ᶠ y in 𝓝 x,
          (fun i => (args i).eval y) ∈ Metric.ball op.center op.radius :=
        hargs (Metric.isOpen_ball.mem_nhds hx.2)
      have hlarge : (fun i => (args i).eval x) ∈ Metric.ball op.center (2 * op.radius) :=
        Metric.ball_subset_ball (by linarith [op.radius_positive]) hx.2
      exact ⟨hregular.and hball, (op.analytic _ hlarge).continuousAt.comp hargs⟩

/-- The full independent regular locus of a finite terminal expression is open.
Source: 10-terminal.tex:890–945; 11-counting.tex:611–666. -/
theorem terminalExpression_regular_open {D calls : ℕ}
    {P : Fin calls → PrimitiveCall D} (e : TerminalExpression P) :
    IsOpen {x | e.RegularAt x} :=
  isOpen_iff_mem_nhds.mpr fun x hx => (terminalExpression_regular_neighborhood e x hx).1

end Hilbert16.RawPackets
