import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Hilbert16.AdditiveA.LateralParts
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveAFieldValue
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveAStateSlope
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralPoint
import Hilbert16.Blueprint.PrimitiveModels
/-!
# Data of the fiber recursion around the lateral graph

Around an actual graph `v₀` the fiber coefficients `t_m` of the coordinate change
`v = v₀ + Σ_m t_m u ^ m` solve the triangular recursion
`t_m' + (m - 1) 𝔞 t_m = F_m`, where `𝔞` is the linearized slope at the graph and
`F_m = Σ_{k=2}^{m} c_k [P_{m-1} ^ k]_m`, with `c_k` the Taylor coefficients in the
state of the quadratic remainder `R (y) = (g (v₀ + y) - g (v₀) - g' (v₀) y) / w` and
`P_{m-1} = u + Σ_{2 ≤ j < m} t_j u ^ j`. The majorant sequence solves the same
recursion with nonnegative constants. Source: `06-additive.tex:236–245,356–364`.
-/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Polynomial
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-- A sequence defined by strong recursion: the `n`-th term is a function of the
earlier terms (the later ones are replaced by a default value). -/
def strongSeq {α : Type*} (d : α) (step : ℕ → (ℕ → α) → α) (n : ℕ) : α :=
  Nat.strongRec (motive := fun _ => α)
    (fun n ih => step n (fun j => if h : j < n then ih j h else d)) n

theorem strongSeq_eq {α : Type*} (d : α) (step : ℕ → (ℕ → α) → α) (n : ℕ) :
    strongSeq d step n = step n (fun j => if j < n then strongSeq d step j else d) := by
  unfold strongSeq
  rw [Nat.strongRec_eq]
  congr 1


/-- The quadratic remainder of the field around the graph, divided by the
lateral variable. -/
def fiberRemainder (S : AdditiveASpec) (G : AdditiveLateralGeometry) (upper : Bool)
    (q R : ℝ) (graph : AdditiveLateralPoint S → ℂ) (x : AdditiveLateralPoint S) (y : ℂ) : ℂ :=
  (additiveAFieldValue G S upper q R x (graph x + y) - additiveAFieldValue G S upper q R x (graph x) -
    additiveAStateSlope G S upper q R x (graph x) * y) / x.2.1

/-- The state Taylor coefficients of the quadratic remainder. -/
def fiberTaylor (S : AdditiveASpec) (G : AdditiveLateralGeometry) (upper : Bool)
    (q R : ℝ) (graph : AdditiveLateralPoint S → ℂ) (k : ℕ) (x : AdditiveLateralPoint S) : ℂ :=
  iteratedDeriv k (fiberRemainder S G upper q R graph x) 0 / (k.factorial : ℂ)

/-- The truncated fiber polynomial `u + Σ_{2 ≤ j < m} t_j u ^ j`. -/
def fiberPoly {X : Type*} (t : ℕ → X → ℂ) (m : ℕ) (x : X) : ℂ[X] :=
  Polynomial.X + ∑ j ∈ Finset.Ico 2 m, Polynomial.C (t j x) * Polynomial.X ^ j

/-- The forcing of the `m`-th fiber coefficient. -/
def fiberForcing {X : Type*} (c : ℕ → X → ℂ) (t : ℕ → X → ℂ) (m : ℕ) (x : X) : ℂ :=
  ∑ k ∈ Finset.Icc 2 m, c k x * ((fiberPoly t m x) ^ k).coeff m

/-- The real majorant polynomial `u + Σ_{2 ≤ j < m} μ_j u ^ j`. -/
def majorantPoly (μ : ℕ → ℝ) (m : ℕ) : ℝ[X] :=
  Polynomial.X + ∑ j ∈ Finset.Ico 2 m, Polynomial.C (μ j) * Polynomial.X ^ j

/-- The majorant sequence: `μ_1 = 1` and `μ_m = K Σ_{k=2}^m C θ ^ k [μ̃_{m-1} ^ k]_m`. -/
def fiberMajorant (K C θ : ℝ) : ℕ → ℝ :=
  strongSeq 0 (fun m μ => if m = 0 then 0 else if m = 1 then 1 else
    K * ∑ k ∈ Finset.Icc 2 m, C * θ ^ k * ((majorantPoly μ m) ^ k).coeff m)

end Hilbert16.AdditiveA
