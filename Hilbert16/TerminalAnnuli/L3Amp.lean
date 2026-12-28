import Hilbert16.AdditivePrimitives.TorusAveraging
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.TerminalAnnuli.GenAtlas
import Hilbert16.TerminalAnnuli.L3Factor
import Hilbert16.TerminalAnnuli.L3Slow
import Hilbert16.TerminalAnnuli.L3SlowStraight
import Hilbert16.TerminalAnnuli.L3Straighten
import Hilbert16.TerminalAnnuli.MixedField
/-!
# The orbit-average amplitude of a straightening cell

At ordinary block `o` and slow amplitudes `Xs`, the orbit average `b` is the
torus average of the reciprocal slow factor at the slow-curve point. It is
real analytic (restriction of scalars, complexification, real part) wherever
the point lies in the uniform straightening ball, and within a third of one,
hence nonzero, there.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Hilbert16.Blueprint Set Metric
open scoped Topology

variable {k r : ℕ} {S0 : Finset (Fin r)} (T : L3Setup k r S0)

namespace L3Setup

/-- The slow-curve point of an ordinary block and slow amplitudes. -/
def slowPt (o : Space k) (Xs : Space S0.card) : ComplexSpace (k + S0.card) :=
  Fin.append (complexifyLinear k o) (complexifyLinear S0.card Xs)

/-- The complex orbit average. -/
def bhatC (o : Space k) (Xs : Space S0.card) : ℂ :=
  straightAvg (slowWeights T.Ws)
    (fun w => (slowFactor T.F S0 w)⁻¹) (slowPt o Xs)

/-- The orbit-average amplitude (real part). -/
def bhat (o : Space k) (Xs : Space S0.card) : ℝ := (T.bhatC o Xs).re

/-- The uniform straightening ball. -/
def bhatU : Set (ComplexSpace (k + S0.card)) :=
  ball (Fin.append T.o0 (0 : ComplexSpace S0.card))
    (min (T.ρ / 2) (T.ρ / (32 * T.F.bound)))

theorem bhatU_facts :
    AnalyticOnNhd ℂ (straightAvg (slowWeights T.Ws)
      (fun w => (slowFactor T.F S0 w)⁻¹)) T.bhatU ∧
    ∀ x ∈ T.bhatU,
      ‖straightAvg (slowWeights T.Ws)
        (fun w => (slowFactor T.F S0 w)⁻¹) x - 1‖ ≤ 1 / 3 := by
  obtain ⟨_, hAn, _, _, _, hbound, _⟩ := slow_straightening T.F S0 T.c T.ρ T.ρ_pos
    T.room (Fin.append T.o0 (0 : ComplexSpace S0.card)) T.center T.norm
    (fun i => by simp) T.Ws
  exact ⟨hAn, hbound⟩

theorem slowPt_analytic (o : Space k) (Xs : Space S0.card) :
    AnalyticAt ℝ (fun p : Space k × Space S0.card => slowPt p.1 p.2) (o, Xs) := by
  have h1 : AnalyticAt ℝ (fun p : Space k × Space S0.card => complexifyLinear k p.1)
      (o, Xs) :=
    (complexifyLinear k).analyticAt _ |>.comp analyticAt_fst
  have h2 : AnalyticAt ℝ (fun p : Space k × Space S0.card =>
      complexifyLinear S0.card p.2) (o, Xs) :=
    (complexifyLinear S0.card).analyticAt _ |>.comp analyticAt_snd
  refine AnalyticAt.pi fun idx => ?_
  refine Fin.addCases (fun l => ?_) (fun l => ?_) idx
  · simp only [slowPt, Fin.append_left]
    exact analyticAt_pi_iff.mp h1 l
  · simp only [slowPt, Fin.append_right]
    exact analyticAt_pi_iff.mp h2 l

theorem bhat_analytic (o : Space k) (Xs : Space S0.card)
    (hmem : slowPt o Xs ∈ T.bhatU) :
    AnalyticAt ℝ (fun p : Space k × Space S0.card => T.bhat p.1 p.2) (o, Xs) := by
  have havg : AnalyticAt ℝ (straightAvg (slowWeights T.Ws)
      (fun w => (slowFactor T.F S0 w)⁻¹)) (slowPt o Xs) :=
    (T.bhatU_facts.1 _ hmem).restrictScalars (𝕜 := ℝ)
  have hcomp : AnalyticAt ℝ (fun p : Space k × Space S0.card =>
      straightAvg (slowWeights T.Ws)
        (fun w => (slowFactor T.F S0 w)⁻¹) (slowPt p.1 p.2)) (o, Xs) :=
    AnalyticAt.comp (g := straightAvg (slowWeights T.Ws)
        (fun w => (slowFactor T.F S0 w)⁻¹))
      (f := fun p : Space k × Space S0.card => slowPt p.1 p.2)
      havg (slowPt_analytic o Xs)
  have hre : AnalyticAt ℝ (fun p : Space k × Space S0.card => Complex.reCLM
      (straightAvg (slowWeights T.Ws)
        (fun w => (slowFactor T.F S0 w)⁻¹) (slowPt p.1 p.2))) (o, Xs) :=
    (Complex.reCLM.analyticAt _).comp hcomp
  simpa only [bhat, bhatC, Complex.reCLM_apply] using hre

theorem bhat_sub_one_le (o : Space k) (Xs : Space S0.card)
    (hmem : slowPt o Xs ∈ T.bhatU) : ‖T.bhatC o Xs - 1‖ ≤ 1 / 3 :=
  T.bhatU_facts.2 _ hmem

theorem bhat_ne_zero (o : Space k) (Xs : Space S0.card)
    (hmem : slowPt o Xs ∈ T.bhatU) : T.bhat o Xs ≠ 0 := by
  have h := T.bhat_sub_one_le o Xs hmem
  have hre : |T.bhat o Xs - 1| ≤ 1 / 3 := by
    have e : ((T.bhatC o Xs - 1).re) = T.bhat o Xs - 1 := by simp [bhat, Complex.sub_re]
    rw [← e]
    exact (Complex.abs_re_le_norm _).trans h
  have h2 : (2 / 3 : ℝ) ≤ T.bhat o Xs := by
    have := (abs_le.mp hre).1
    linarith
  intro h0
  rw [h0] at h2
  norm_num at h2

#print axioms bhatU_facts
#print axioms bhat_analytic
#print axioms bhat_ne_zero

end L3Setup

end Hilbert16.TerminalAnnuli
