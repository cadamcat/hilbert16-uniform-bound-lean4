import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Hilbert16.Retest.ChartCalculus
import Hilbert16.Retest.FiniteJet
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Retest.TaylorExtraction
/-!
# Ambient jets as iterated Frechet derivatives

A coordinate word specifies a tuple of fixed ambient basis vectors. Its
ordinary germ jet is the actual iterated Frechet derivative evaluated on
that tuple, with the first vector giving the outer derivative. This also
identifies every finite Taylor slot sum with actual multilinear derivatives
of an analytic representative near the selected ordinary point.
-/

noncomputable section

open Filter
open scoped Topology BigOperators

namespace Hilbert16.Retest

universe u v

namespace OrdinaryGerm

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {x : E} {f : E → ℝ}

/-- Every actual iterated derivative of a scalar analytic representative
is analytic at the same ordinary point. -/
theorem analyticAt_iteratedFDeriv (hf : AnalyticAt ℝ f x) (k : ℕ) :
    AnalyticAt ℝ (iteratedFDeriv ℝ k f) x :=
  (show AnalyticOnNhd ℝ f {z | AnalyticAt ℝ f z} from fun _ hz => hz).iteratedFDeriv k x hf

/-- Evaluation on any fixed finite tuple preserves analyticity of the
actual multilinear derivative. -/
theorem analyticAt_iteratedFDeriv_apply (hf : AnalyticAt ℝ f x) (k : ℕ)
    (directions : Fin k → E) :
    AnalyticAt ℝ (fun z => iteratedFDeriv ℝ k f z directions) x :=
  ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => E) ℝ directions).analyticAt _).comp
    (analyticAt_iteratedFDeriv hf k)

end OrdinaryGerm

namespace ChartGerm

variable {Context : Type v} {c : OrdinaryChart Context}

/-- The ordered ambient basis tuple attached to a coordinate word. -/
def coordinateWordVectors (word : List (Fin c.dimension)) :
    Fin word.length → (Fin c.dimension → ℝ) :=
  fun i => Pi.single (word.get i) 1

/-- A leading coordinate supplies precisely the first vector in the
left recurrence for the iterated Frechet derivative. -/
theorem coordinateWordVectors_cons (i : Fin c.dimension) (word : List (Fin c.dimension)) :
    coordinateWordVectors (i :: word) =
      Fin.cons (Pi.single i 1) (coordinateWordVectors word) := by
  funext k
  refine Fin.cases ?_ (fun j => ?_) k <;> rfl

/-- The existing ambient coordinate-word jet is the germ of the actual
iterated Frechet derivative of every analytic representative. -/
theorem iteratedJet_ofFun (word : List (Fin c.dimension))
    (f : (Fin c.dimension → ℝ) → ℝ) (hf : AnalyticAt ℝ f c.point) :
    iteratedJet word (ofFun f hf) =
      ofFun (fun z => iteratedFDeriv ℝ word.length f z (coordinateWordVectors word))
        (OrdinaryGerm.analyticAt_iteratedFDeriv_apply hf _ _) := by
  induction word with
  | nil => rfl
  | cons i word ih =>
      change coordinateDerivative i (iteratedJet word (ofFun f hf)) = _
      rw [ih]
      apply germHom_injective c
      change ((fun z => fderiv ℝ
        (fun y => iteratedFDeriv ℝ word.length f y (coordinateWordVectors word)) z
          (Pi.single i 1)) : Germ (𝓝 c.point) ℝ) =
        ((fun z => iteratedFDeriv ℝ (i :: word).length f z
          (coordinateWordVectors (i :: word))) : Germ (𝓝 c.point) ℝ)
      apply Germ.coe_eq.mpr
      filter_upwards [hf.eventually_analyticAt] with z hz
      simp only [List.length_cons, coordinateWordVectors_cons]
      rw [iteratedFDeriv_succ_apply_left]
      simpa only [Fin.cons_zero, Fin.tail_cons] using
        (fderiv_continuousMultilinear_apply_const_apply
          (OrdinaryGerm.analyticAt_iteratedFDeriv hz word.length).differentiableAt
          (coordinateWordVectors word) (Pi.single i 1))

/-- In the finite slot-assignment form, the basis tuple has exactly the
original assignment's length and values. -/
theorem iteratedJet_ofFn_ofFun {k : ℕ} (assignment : Fin k → Fin c.dimension)
    (f : (Fin c.dimension → ℝ) → ℝ) (hf : AnalyticAt ℝ f c.point) :
    iteratedJet (List.ofFn assignment) (ofFun f hf) =
      ofFun (fun z => iteratedFDeriv ℝ k f z (fun j => Pi.single (assignment j) 1))
        (OrdinaryGerm.analyticAt_iteratedFDeriv_apply hf _ _) := by
  rw [iteratedJet_ofFun]
  apply germHom_injective c
  change ((fun z => iteratedFDeriv ℝ (List.ofFn assignment).length f z
    (coordinateWordVectors (List.ofFn assignment))) : Germ (𝓝 c.point) ℝ) =
    ((fun z => iteratedFDeriv ℝ k f z (fun j => Pi.single (assignment j) 1)) :
      Germ (𝓝 c.point) ℝ)
  apply Germ.coe_eq.mpr
  filter_upwards [] with z
  have hlen : (List.ofFn assignment).length = k := List.length_ofFn
  have hcast (m : ℕ) (h : m = k) :
      iteratedFDeriv ℝ m f z (fun j => Pi.single (assignment (Fin.cast h j)) 1) =
        iteratedFDeriv ℝ k f z (fun j => Pi.single (assignment j) 1) := by
    subst m
    rfl
  calc
    _ = iteratedFDeriv ℝ (List.ofFn assignment).length f z
        (fun j => Pi.single (assignment (Fin.cast hlen j)) 1) := by
      apply congrArg (iteratedFDeriv ℝ (List.ofFn assignment).length f z)
      funext j
      exact congrArg (fun i => Pi.single i (1 : ℝ)) (List.get_ofFn assignment j)
    _ = _ := hcast _ hlen

end ChartGerm

namespace OrdinaryChartMap

variable {Context : Type v} {c d : OrdinaryChart Context} {n : ℕ}

/-- The normalized finite slot sum uses the actual multilinear derivatives
at the ordinary pulled-back argument. Equality holds as neighborhood germs,
so only the finitely requested coefficient representatives are involved. -/
theorem taylorJet_ofFun (φ : OrdinaryChartMap c d)
    (Δ : PositiveChartIncrements n c d) (word : List (FlagExponent n))
    (f : (Fin d.dimension → ℝ) → ℝ) (hf : AnalyticAt ℝ f d.point) :
    ChartGerm.germHom c (φ.taylorJet Δ word (ChartGerm.ofFun f hf)) =
      ∑ assignment : Fin word.length → Fin d.dimension,
        ChartGerm.germHom c (Δ.slotWeight word assignment) *
          ((fun z => iteratedFDeriv ℝ word.length f (φ.toFun z)
            (fun j => Pi.single (assignment j) 1)) : Germ (𝓝 c.point) ℝ) := by
  change ChartGerm.germHom c
    (∑ assignment : Fin word.length → Fin d.dimension,
      Δ.slotWeight word assignment *
        φ.pullback (ChartGerm.iteratedJet (List.ofFn assignment) (ChartGerm.ofFun f hf))) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro assignment _
  rw [map_mul, ChartGerm.iteratedJet_ofFn_ofFun]
  rfl

end OrdinaryChartMap

#print axioms OrdinaryGerm.analyticAt_iteratedFDeriv
#print axioms OrdinaryGerm.analyticAt_iteratedFDeriv_apply
#print axioms ChartGerm.coordinateWordVectors_cons
#print axioms ChartGerm.iteratedJet_ofFun
#print axioms ChartGerm.iteratedJet_ofFn_ofFun
#print axioms OrdinaryChartMap.taylorJet_ofFun

end Hilbert16.Retest
