import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.PackageProofs.HolomorphicProxies.Top.FirstBandAnalytic
import Hilbert16.PacketCalculus.LiftedDerivatives
import Hilbert16.PacketCalculus.CurrentMonomial
/-!
# Packet core of a real-directional derivative

The central function and every raw label keep their representatives and
domains. Their values are the real-directional derivatives of the original
functions. Each terminal germ is that derivative of the old terminal germ.
A derivative in a free direction is zero, because a terminal value depends
only on the ordinary projection. Backgrounds, logarithms, the primitive
lift, cutoffs, and the real scale stay with the original core. The real
value is the real jet of the original real value.
Source: `04-calculus.tex:351–403`.
-/

noncomputable section

namespace Hilbert16.PacketDesign

open Hilbert16.Blueprint Hilbert16.Blueprint.ComplexOrdinaryGerm
open Hilbert16.PacketCalculus Set Filter ContinuousLinearMap
open scoped Topology

variable {Tag : Type} {m k n : ℕ} {F : FlagSignature m k} {b : Space n}

theorem complexIndependentJet_zero {d : ℕ} (word : List (ComplexDerivativeSlot d)) :
    complexIndependentJet word (0 : ComplexSpace d → ℂ) = 0 := by
  induction word with
  | nil => rfl
  | cons slot rest ih =>
      funext x
      rw [complexIndependentJet, ih]
      simp

theorem complexIndependentJet_eventuallyEq {d : ℕ} {f g : ComplexSpace d → ℂ}
    {x : ComplexSpace d} (h : f =ᶠ[𝓝 x] g) (word : List (ComplexDerivativeSlot d)) :
    complexIndependentJet word f =ᶠ[𝓝 x] complexIndependentJet word g := by
  induction word with
  | nil => exact h
  | cons slot rest ih =>
      filter_upwards [ih.fderiv (𝕜 := ℝ)] with y hy
      simp only [complexIndependentJet, hy]

theorem complexIndependentJet_eqOn {d : ℕ} {f g : ComplexSpace d → ℂ}
    {U : Set (ComplexSpace d)} (hU : IsOpen U) (hfg : EqOn f g U)
    (word : List (ComplexDerivativeSlot d)) {x : ComplexSpace d} (hx : x ∈ U) :
    complexIndependentJet word f x = complexIndependentJet word g x :=
  (complexIndependentJet_eventuallyEq (by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact hfg hy) word).self_of_nhds

/-- A jet that ignores discarded free coordinates still ignores them. -/
theorem complexIndependentJet_invariant {n k : ℕ} {f : ComplexSpace (n + k) → ℂ}
    {U : Set (ComplexSpace (n + k))} (hU : IsOpen U) (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U)
    (node : Fin k → ℕ) (depth : ℕ)
    (hbase : ∀ x y, x ∈ U → y ∈ U →
      (∀ j : Fin n, x (Fin.castAdd k j) = y (Fin.castAdd k j)) →
      (∀ j : Fin k, depth ≤ node j → x (Fin.natAdd n j) = y (Fin.natAdd n j)) →
      f x = f y)
    (word : List (ComplexDerivativeSlot (n + k))) :
    ∀ x y, x ∈ U → y ∈ U →
      (∀ j : Fin n, x (Fin.castAdd k j) = y (Fin.castAdd k j)) →
      (∀ j : Fin k, depth ≤ node j → x (Fin.natAdd n j) = y (Fin.natAdd n j)) →
      complexIndependentJet word f x = complexIndependentJet word f y := by
  induction word with
  | nil => simpa [complexIndependentJet] using hbase
  | cons slot rest ih =>
      intro x y hx hy hordinary hfree
      obtain ⟨εx, hεx, hbx⟩ := Metric.isOpen_iff.mp hU x hx
      obtain ⟨εy, hεy, hby⟩ := Metric.isOpen_iff.mp hU y hy
      have hδ : 0 < min εx εy := lt_min hεx hεy
      let g := complexIndependentJet rest f
      have hsmooth : ContDiffOn ℝ (⊤ : ℕ∞) g U := independentJet_smooth hU hf rest
      have hEq : g =ᶠ[𝓝 x] (g ∘ fun z => z + (y - x)) := by
        filter_upwards [Metric.ball_mem_nhds x hδ] with z hz
        have hzU : z ∈ U := hbx (Metric.ball_subset_ball (min_le_left εx εy) hz)
        have hzball : z + (y - x) ∈ Metric.ball y (min εx εy) := by
          rw [Metric.mem_ball] at hz ⊢
          have hsub : z + (y - x) - y = z - x := by abel
          rw [dist_eq_norm, hsub, ← dist_eq_norm]
          exact hz
        have hzU' : z + (y - x) ∈ U :=
          hby (Metric.ball_subset_ball (min_le_right εx εy) hzball)
        have hkeep : ∀ j : Fin n,
            z (Fin.castAdd k j) = (z + (y - x)) (Fin.castAdd k j) := by
          intro j
          simp [Pi.add_apply, Pi.sub_apply, hordinary j]
        have hkeepf : ∀ j : Fin k, depth ≤ node j →
            z (Fin.natAdd n j) = (z + (y - x)) (Fin.natAdd n j) := by
          intro j hj
          simp [Pi.add_apply, Pi.sub_apply, hfree j hj]
        exact ih z (z + (y - x)) hzU hzU' hkeep hkeepf
      have hdx : DifferentiableAt ℝ g y :=
        ((hsmooth.contDiffAt (hU.mem_nhds hy)).differentiableAt (by decide))
      have hpoint : x + (y - x) = y := by abel
      have hT : HasFDerivAt (fun z => z + (y - x))
          (ContinuousLinearMap.id ℝ (ComplexSpace (n + k))) x := by
        simpa using (hasFDerivAt_id (𝕜 := ℝ) x).add
          (hasFDerivAt_const (𝕜 := ℝ) (y - x) x)
      have hgy : HasFDerivAt g (fderiv ℝ g (x + (y - x))) (x + (y - x)) :=
        hpoint.symm ▸ hdx.hasFDerivAt
      have hcomp := (hgy.comp x hT).fderiv
      have hder : fderiv ℝ g x = fderiv ℝ g y := by
        rw [hEq.fderiv_eq, hcomp, ContinuousLinearMap.comp_id, hpoint]
      simp only [complexIndependentJet]
      exact congrArg (fun L : ComplexSpace (n + k) →L[ℝ] ℂ =>
        L (Pi.single slot.1 (if slot.2 then Complex.I else 1))) hder

end Hilbert16.PacketDesign
