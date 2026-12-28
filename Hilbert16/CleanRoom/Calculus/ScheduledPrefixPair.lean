import Hilbert16.Blueprint.FlagCalculus.ImplicitFormal
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ArrayInverse
import Hilbert16.CleanRoom.Calculus.ArrayPairs
import Hilbert16.CleanRoom.Calculus.ArrayRules
import Hilbert16.CleanRoom.Calculus.ScheduledPrefixBudget
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Retest.SupportAlgebra
/-! # The same earlier inventories for two coefficient calculations

Run the two arrays over the product ring. Their common input support
still has finite projections. Both coefficient projections commute
with the ordinary recursion, including inversion of the nonnegative
linear parts.
Source: `04-calculus.tex:210–220,968–977,1010–1075`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Filter Set Hilbert16.Blueprint
open Hilbert16.Retest (CoefficientArray FlagExponent PrefixLeftFinite)

variable {m q : ℕ} {R R' : Type*} [CommRing R] [CommRing R']

def pairedCoefficients (X : CoefficientArray m R) (Y : CoefficientArray m R') :
    CoefficientArray m (R × R') where
  coeff ν := (X.coeff ν, Y.coeff ν)
  prefixLeftFinite := (X.prefixLeftFinite.union Y.prefixLeftFinite).mono fun ν h => by
    by_cases zero : X.coeff ν = 0
    · exact Or.inr fun e => h (Prod.ext zero e)
    · exact Or.inl zero

theorem pairedCoefficients_support {M : AddSubmonoid (FlagExponent m)}
    {X : CoefficientArray m R} {Y : CoefficientArray m R'}
    (hX : X ∈ supportSubring R M) (hY : Y ∈ supportSubring R' M) :
    pairedCoefficients X Y ∈ supportSubring (R × R') M := by
  intro ν h
  by_cases zero : X.coeff ν = 0
  · exact hY ν fun e => h (Prod.ext zero e)
  · exact hX ν zero

def ArrayRules.paired (ρ : ArrayRules m q R) (σ : ArrayRules m q R') : ArrayRules m q (R × R') where
  scalar := ρ.scalar.prod σ.scalar
  deriv j x := (ρ.deriv j x.1, σ.deriv j x.2)
  deriv_zero j := Prod.ext (ρ.deriv_zero j) (σ.deriv_zero j)
  symbol j r := pairedCoefficients (ρ.symbol j r) (σ.symbol j r)
  equation r := pairedCoefficients (ρ.equation r) (σ.equation r)
  inverse _ _ _ := 0
  seeds := ρ.seeds

def projectionGraph {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) : Subring (A × B) where
  carrier := {z | f z.1 = z.2}
  zero_mem' := map_zero f
  one_mem' := map_one f
  add_mem' {x y} hx hy := (map_add f x.1 y.1).trans (congrArg₂ (· + ·) hx hy)
  mul_mem' {x y} hx hy := (map_mul f x.1 y.1).trans (congrArg₂ (· * ·) hx hy)
  neg_mem' {x} hx := (map_neg f x.1).trans (congrArg Neg.neg hx)

theorem ArrayRules.paired_run (ρ : ArrayRules m q R) (σ : ArrayRules m q R')
    (seeds : ρ.seeds = σ.seeds)
    (first : ∀ j r, ρ.symbol j r ∈ supportSubring R (firstExponents j))
    (first' : ∀ j r, σ.symbol j r ∈ supportSubring R' (firstExponents j))
    (pos : ∀ r, Nonneg (ρ.equation r)) (pos' : ∀ r, Nonneg (σ.equation r))
    (v : R) (v' : R') (X : CoefficientArray m R) (Y : CoefficientArray m R')
    (ν : Space m) (d : ℕ) (μ : FlagExponent m) :
    (((ρ.paired σ).solve (v, v')).run ν 0 d (pairedCoefficients X Y)).coeff μ =
      (((ρ.solve v).run ν 0 d X).coeff μ, ((σ.solve v').run ν 0 d Y).coeff μ) := by
  have pairFirst (j : Fin m) (r : Fin q) : (ρ.paired σ).symbol j r ∈
      supportSubring (R × R') (firstExponents j) :=
    pairedCoefficients_support (first j r) (first' j r)
  have pairPos (r : Fin q) : Nonneg ((ρ.paired σ).equation r) :=
    pairedCoefficients_support (pos r) (pos' r)
  have left := kept_coefficients (ρ := ρ.paired σ) (ρ' := ρ)
    (projectionGraph (RingHom.fst R R')) rfl (fun _ => rfl) (fun i x y e => by
      change x.1 = y at e
      exact congrArg (ρ.deriv i) e)
    (fun _ _ _ => rfl) (fun _ _ => rfl) pairFirst first pairPos pos
    (v := (v, v')) (v' := v) rfl d
  have right := kept_coefficients (ρ := ρ.paired σ) (ρ' := σ)
    (projectionGraph (RingHom.snd R R')) seeds (fun _ => rfl) (fun i x y e => by
      change x.2 = y at e
      exact congrArg (σ.deriv i) e)
    (fun _ _ _ => rfl) (fun _ _ => rfl) pairFirst first' pairPos pos'
    (v := (v, v')) (v' := v') rfl d
  exact Prod.ext (left.run ν 0 d (by simp) (X := pairedCoefficients X Y) (X' := X) (fun _ => rfl) μ)
    (right.run ν 0 d (by simp) (X := pairedCoefficients X Y) (X' := Y) (fun _ => rfl) μ)

#print axioms pairedCoefficients_support
#print axioms ArrayRules.paired_run

end Hilbert16.CleanRoom.Series
