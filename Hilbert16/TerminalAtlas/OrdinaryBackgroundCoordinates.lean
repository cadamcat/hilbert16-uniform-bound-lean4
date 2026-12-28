import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.TerminalAtlas.OrdinaryBackgroundScale
import Hilbert16.TerminalAtlas.Pending.OrdinaryCoordinates.Analytic
import Hilbert16.TerminalAtlas.Pending.OrdinaryCoordinates.Equations
import Hilbert16.TerminalAtlas.Pending.OrdinaryCoordinates.Recovery
/-!
# Real coordinates supplied by ordinary analytic backgrounds

A positive saturated flag with bounded ordinary analytic backgrounds has
a real independent chart. The selected scales are recovered by the same
triangular equations; all positive free inputs are independent variables.
Source: 02-flags.tex:25–49.
-/

noncomputable section

namespace Hilbert16.TerminalAtlas

open Set Filter Hilbert16.Blueprint
open scoped Topology

/-- Construct the real chart from actual ordinary background functions,
retaining the prescribed flag and its whole ordinary and free anchor tuple.
Source: 02-flags.tex:25–49; 04-calculus.tex:1107–1135. -/
def ordinaryBackgroundCoordinates {m k n : ℕ} {F : FlagSignature m k} {b : Space n}
    (A : FlagSequence F) (hsaturated : Saturated A)
    (ordinary : ℕ → Space n) (hlimit : Tendsto ordinary atTop (𝓝 b))
    (U : Set (Space n)) (hU : IsOpen U) (hb : b ∈ U)
    (hordinary : ∀ q, ordinary q ∈ U)
    (background : Space n → Space m) (hanalytic : AnalyticOnNhd ℝ background U)
    (bound : ℝ) (hbound : 0 < bound) (hbounded : ∀ t ∈ U, ‖background t‖ ≤ bound)
    (hbackground : ∀ q, A.background q = background (ordinary q)) :
    RealFlagCoordinates F n b where
  ordinaryDomain := U
  ordinary_open := hU
  ordinary_contains := hb
  freeDomain := {s | ∀ l, 0 < s l}
  free_open := by
    have hopen : ∀ l : Fin k, IsOpen {s : Space k | (0 : ℝ) < s l} :=
      fun l => isOpen_lt continuous_const (continuous_apply l)
    convert isOpen_iInter_of_finite hopen using 1
    ext s
    simp only [Set.mem_setOf_eq, Set.mem_iInter]
  scale := fun x => realFlagScales F (background (fun j => x (Fin.castAdd k j)))
    (fun l => x (Fin.natAdd n l))
  scale_analytic := by
    intro x hx
    have hordinaryMap : AnalyticAt ℝ
        (fun y : Space (n + k) => fun j : Fin n => y (Fin.castAdd k j)) x :=
      (ContinuousLinearMap.pi fun j =>
        (ContinuousLinearMap.proj (Fin.castAdd k j) : Space (n + k) →L[ℝ] ℝ)).analyticAt x
    have hB := (hanalytic _ hx.1).comp hordinaryMap
    have hfreeLog : AnalyticAt ℝ
        (fun y : Space (n + k) => fun l : Fin k => Real.log (y (Fin.natAdd n l))) x := by
      apply analyticAt_pi_iff.mpr
      intro l
      exact AnalyticAt.comp (f := fun y : Space (n + k) => y (Fin.natAdd n l))
        (g := Real.log) (x := x) (analyticAt_log (hx.2 l))
        ((ContinuousLinearMap.proj (Fin.natAdd n l) :
          Space (n + k) →L[ℝ] ℝ).analyticAt x)
    have hlog := realFlagLogVector_analyticAt F hB hfreeLog
    apply analyticAt_pi_iff.mpr
    intro i
    exact ((analyticAt_pi_iff.mp hlog) i).rexp'
  background := background
  background_analytic := hanalytic
  backgroundBound := bound
  backgroundBound_positive := hbound
  background_bounded := hbounded
  positive := fun _ _ _ _ _ => Real.exp_pos _
  free_identity := by
    intro t _ s hs l
    simp only [Fin.append_left, Fin.append_right]
    change Real.exp (realFlagLogVector F (background t) (fun j => Real.log (s j))
      (F.freeNode l)) = s l
    rw [(realFlagLogVector_equations F (background t) (fun j => Real.log (s j))).2.1 l]
    exact Real.exp_log (hs l)
  dependency := by
    intro t _ s _ i hi
    simp only [Fin.append_left, Fin.append_right, realFlagScales, Real.log_exp]
    exact (realFlagLogVector_equations F (background t) (fun j => Real.log (s j))).2.2 i hi
  reference := fun q => Fin.append (ordinary q) (fun l => A.scale q (F.freeNode l))
  reference_ordinary := by
    intro q
    simpa only [Fin.append_left] using hordinary q
  reference_free := by
    intro q l
    simpa only [Fin.append_right] using A.positive q (F.freeNode l)
  ordinary_limit := by
    simpa only [Fin.append_left] using hlimit
  flag := A
  flag_saturated := hsaturated
  reference_scale := by
    intro q
    have hdep : ∀ i, i ∉ Set.range F.freeNode → Real.log (A.scale q i) =
        ∑ j, F.coefficient i j * A.scale q j + background (ordinary q) i := by
      intro i hi
      rw [← hbackground q]
      exact A.exact_dependency q i hi
    have hrec := realFlagLogVector_recovery F (background (ordinary q)) (A.scale q)
      (A.positive q) hdep
    ext i
    change A.scale q i = Real.exp (realFlagLogVector F
      (background (fun j => Fin.append (ordinary q) (fun l => A.scale q (F.freeNode l))
        (Fin.castAdd k j)))
      (fun l => Real.log (Fin.append (ordinary q) (fun l => A.scale q (F.freeNode l))
        (Fin.natAdd n l))) i)
    simp only [Fin.append_left, Fin.append_right]
    rw [hrec]
    exact (Real.exp_log (A.positive q i)).symm
  reference_background := by
    intro q
    simpa only [Fin.append_left] using hbackground q

end Hilbert16.TerminalAtlas
