import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.MvPowerSeries.Derivative
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Terminal.Expressions
/-!
# Fast coefficient arrays as formal power series

A coefficient array in the fast variables is a multivariate formal power
series; an array depending on the state variable is a power series in the state
with such coefficients. Substituting a fast series without constant term for
the state is a finite operation at each coefficient. A weight that is additive
in the fast index gives a diagonal derivation, the layer derivation `Δ`.
Identities in a charge quotient are coefficient identities on a lower set of
fast indices.
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Hilbert16.Blueprint.Elimination

/-- Formal power series in `n` fast variables. -/
abbrev FastSeries (n : ℕ) := MvPowerSeries (Fin n) ℂ

/-- Formal power series in the state variable with fast-series coefficients. -/
abbrev StateSeries (n : ℕ) := PowerSeries (FastSeries n)

variable {n : ℕ}

/-- The coefficient of a fast series at a fast index. -/
def cf (s : FastSeries n) (μ : Fin n → ℕ) : ℂ :=
  MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm μ) s

/-- The fast series of a coefficient array. -/
def ser (a : (Fin n → ℕ) → ℂ) : FastSeries n := fun d => a d

/-- The state series of a joint fast/state coefficient array. -/
def jser (a : (Fin (n + 1) → ℕ) → ℂ) : StateSeries n :=
  PowerSeries.mk fun m => ser fun κ => a (Fin.append κ (fun _ : Fin 1 => m))

/-- State Taylor series at zero of a family of state functions. -/
def taylorSeries (F : (Fin n → ℕ) → ℂ → ℂ) : StateSeries n :=
  PowerSeries.mk fun j => ser fun κ => iteratedDeriv j (F κ) 0 / (j.factorial : ℂ)

/-- Substitute a fast series for the state. With zero constant term only the
state degrees up to the fast degree of a coefficient contribute to it. -/
def vcomp (f : StateSeries n) (φ : FastSeries n) : FastSeries n := fun d =>
  ∑ m ∈ Finset.range (additiveFastDegree (⇑d) + 1),
    MvPowerSeries.coeff d (PowerSeries.coeff m f * φ ^ m)

/-- A scalar power series applied to a fast series. -/
def scomp (c : ℕ → ℂ) (ψ : FastSeries n) : FastSeries n :=
  vcomp (PowerSeries.mk fun j => MvPowerSeries.C (c j)) ψ

/-- The diagonal derivation of a weight. -/
def wderiv (w : (Fin n → ℕ) → ℂ) (s : FastSeries n) : FastSeries n := fun d =>
  w d * MvPowerSeries.coeff d s

/-- The diagonal derivation applied to every state coefficient. -/
def vwderiv (w : (Fin n → ℕ) → ℂ) (f : StateSeries n) : StateSeries n :=
  PowerSeries.mk fun m => wderiv w (PowerSeries.coeff m f)

/-- A joint fast/state series as a state series with fast-series coefficients. -/
def toState (s : FastSeries (n + 1)) : StateSeries n := jser fun ν => cf s ν

/-- The fast part of a weight on joint indices. -/
def frontWeight (w : (Fin n → ℕ) → ℂ) : (Fin (n + 1) → ℕ) → ℂ :=
  fun ν => w (fun i => ν (Fin.castAdd 1 i))

/-- The exponential coefficients. -/
def expCoeff : ℕ → ℂ := fun j => 1 / (j.factorial : ℂ)

/-- An additive weight on fast indices. -/
def IsAddWeight (w : (Fin n → ℕ) → ℂ) : Prop := ∀ μ ν, w (μ + ν) = w μ + w ν

/-- Coefficient agreement of two fast series on a set of fast indices. -/
def AgreeOn (J : Set (Fin n → ℕ)) (s t : FastSeries n) : Prop := ∀ μ ∈ J, cf s μ = cf t μ

theorem cf_ser (a : (Fin n → ℕ) → ℂ) (μ : Fin n → ℕ) : cf (ser a) μ = a μ := by
  simp [cf, ser, MvPowerSeries.coeff_apply]

theorem cf_wderiv (w : (Fin n → ℕ) → ℂ) (s : FastSeries n) (μ : Fin n → ℕ) :
    cf (wderiv w s) μ = w μ * cf s μ := by
  simp [cf, wderiv, MvPowerSeries.coeff_apply]

theorem AgreeOn.refl (J : Set (Fin n → ℕ)) (s : FastSeries n) : AgreeOn J s s :=
  fun _ _ => rfl

theorem AgreeOn.symm {J : Set (Fin n → ℕ)} {s t : FastSeries n} (h : AgreeOn J s t) :
    AgreeOn J t s := fun μ hμ => (h μ hμ).symm

theorem AgreeOn.trans {J : Set (Fin n → ℕ)} {s t u : FastSeries n} (h : AgreeOn J s t)
    (h' : AgreeOn J t u) : AgreeOn J s u := fun μ hμ => (h μ hμ).trans (h' μ hμ)

theorem AgreeOn.add {J : Set (Fin n → ℕ)} {s s' t t' : FastSeries n} (hs : AgreeOn J s s')
    (ht : AgreeOn J t t') : AgreeOn J (s + t) (s' + t') := by
  intro μ hμ
  have h1 := hs μ hμ
  have h2 := ht μ hμ
  simp only [cf, map_add] at *
  rw [h1, h2]

theorem AgreeOn.sub {J : Set (Fin n → ℕ)} {s s' t t' : FastSeries n} (hs : AgreeOn J s s')
    (ht : AgreeOn J t t') : AgreeOn J (s - t) (s' - t') := by
  intro μ hμ
  have h1 := hs μ hμ
  have h2 := ht μ hμ
  simp only [cf, map_sub] at *
  rw [h1, h2]

theorem AgreeOn.mono {J J' : Set (Fin n → ℕ)} {s t : FastSeries n} (h : AgreeOn J' s t)
    (hJ : J ⊆ J') : AgreeOn J s t := fun μ hμ => h μ (hJ hμ)

theorem AgreeOn.wderiv {J : Set (Fin n → ℕ)} {s t : FastSeries n} (w : (Fin n → ℕ) → ℂ)
    (h : AgreeOn J s t) : AgreeOn J (wderiv w s) (wderiv w t) := by
  intro μ hμ
  rw [cf_wderiv, cf_wderiv, h μ hμ]

theorem AgreeOn.of_eq {J : Set (Fin n → ℕ)} {s t : FastSeries n} (h : s = t) : AgreeOn J s t :=
  h ▸ AgreeOn.refl J s

end Hilbert16.MixedLayers
