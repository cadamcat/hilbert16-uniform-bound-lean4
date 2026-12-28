import Hilbert16.Blueprint.ComplexFiniteJet
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TaylorRetest
import Hilbert16.MixedLayers.Pending.MixedClockPrimary
import Hilbert16.MixedLayers.Pending.RetestMixedMonomial
import Hilbert16.MixedLayers.Pending.RetestMixedRegime
import Hilbert16.MixedLayers.TerminalRecipe
import Hilbert16.OneRateLayers.FlagExtraction
import Hilbert16.OneRateLayers.FlagSum
import Hilbert16.OneRateLayers.Pending.RetestApply
import Hilbert16.OneRateLayers.Pending.RetestBoundedArguments
import Hilbert16.OneRateLayers.Pending.RetestFlagSum
import Hilbert16.OneRateLayers.Pending.RetestMul
import Hilbert16.OneRateLayers.Pending.RetestPrimaryClock
import Hilbert16.OneRateLayers.RetestGerm
import Hilbert16.OneRateLayers.RetestTransport
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.ChartCalculus
import Hilbert16.Retest.FlagInsertion
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-!
# Coefficient descent of mixed terminal recipes along retests

A retest keeps the exact affine clock formulas, the bounded kernel arguments,
the ordinary clock parts and the ratio data of the substitution. Hence the
finite Taylor transport fixes every analytic term function, carries every
formal mixed monomial to the same monomial of the new substitution, and
commutes with the summable sum of the terms: the old terminal array is carried
to the new one, on both lateral sides. Retired cutoffs and optimal orders do
not enter a recipe, so no numerical free input survives in it.

Source: `08-mixed.tex:1381–1423`.
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {a m n k m' n' k' : ℕ} {K : ScalarKernel a} {F : FlagSignature m k}
  {F' : FlagSignature m' k'} {b : Space n} {b' : Space n'} {D : RealFlagCoordinates F n b}
  {D' : RealFlagCoordinates F' n' b'} {model : PrimitiveCertificate K}

/-- The ordinary part of a primary clock agrees along a retest. -/
theorem retest_clockOrdinary {A : PrimitiveFlagMap model D} {A' : PrimitiveFlagMap model D'}
    (R : PrimitiveRetest A A') (j : Fin 2) (h : ∃ r, A.clockExpression j = .primary r)
    (h' : ∃ r, A'.clockExpression j = .primary r) (x : Space (n' + k')) (hx : x ∈ R.domain) :
    clockOrdinary (A.clockExpression j) (fun l => R.oldCoordinates x (Fin.castAdd k l)) =
      clockOrdinary (A'.clockExpression j) (fun l => x (Fin.castAdd k' l)) := by
  obtain ⟨r, hr⟩ := h
  obtain ⟨r', hr'⟩ := h'
  have hc := (retest_primary_clock R j hr hr').2 x hx
  rw [hr, hr']
  exact hc

/-- A retest carries one term of a recipe to the same term of the new substitution. -/
theorem retestTransport_mixedTerm (ρ : MixedTerminalRecipe a) {A : PrimitiveFlagMap model D}
    {A' : PrimitiveFlagMap model D'} (R : PrimitiveRetest A A') (sign : Bool) (p : ℕ)
    (h : ∀ j, ∃ r, A.clockExpression j = .primary r)
    (h' : ∀ j, ∃ r, A'.clockExpression j = .primary r)
    (hA : MixedRecipeAdmissible ρ A) (hA' : MixedRecipeAdmissible ρ A') :
    retestTransport R.toRetestCoordinates sign (mixedTerm ρ A sign p) = mixedTerm ρ A' sign p := by
  unfold mixedTerm
  rw [retestTransport_mul, retestTransport_flagConstant R.toRetestCoordinates sign
      (hA.analytic sign p) (hA'.analytic sign p) ?_,
    retestTransport_mixedMonomial R sign _ h h' (hA.detuning_unit sign p)]
  intro x hx
  simp only [mixedTermFunction]
  rw [retest_boundedArguments R x hx, retest_clockOrdinary R 0 (h 0) (h' 0) x hx,
    retest_clockOrdinary R 1 (h 1) (h' 1) x hx]

/-- Coefficient descent of a mixed terminal recipe: the finite Taylor transport of
the old terminal array is the new terminal array, on both lateral sides.
Source: `08-mixed.tex:1381–1423`. -/
theorem mixedTerminal_retest (ρ : MixedRegime → MixedTerminalRecipe a)
    {A : PrimitiveFlagMap model D} {A' : PrimitiveFlagMap model D'} (R : PrimitiveRetest A A')
    (h : ∀ j, ∃ r, A.clockExpression j = .primary r)
    (h' : ∀ j, ∃ r, A'.clockExpression j = .primary r)
    (hA : MixedRecipeAdmissible (ρ (mixedRegime A)) A)
    (hA' : MixedRecipeAdmissible (ρ (mixedRegime A')) A') (sign : Bool) :
    retestTransport R.toRetestCoordinates sign (mixedTerminalArray ρ A sign) =
      mixedTerminalArray ρ A' sign := by
  have hreg := retest_mixedRegime R h h'
  rw [hreg] at hA'
  change retestTransport R.toRetestCoordinates sign (flagSum (mixedTerm (ρ (mixedRegime A)) A sign)) =
    flagSum (mixedTerm (ρ (mixedRegime A')) A' sign)
  rw [hreg]
  have hfun : (fun p => retestTransport R.toRetestCoordinates sign
      (mixedTerm (ρ (mixedRegime A)) A sign p)) = mixedTerm (ρ (mixedRegime A)) A' sign :=
    funext fun p => retestTransport_mixedTerm _ R sign p h h' hA hA'
  rw [retestTransport_flagSum _ sign _ (hA.summable sign) (by rw [hfun]; exact hA'.summable sign),
    hfun]

/-- Retests transport canonical mixed terminal arrays by finite Taylor
extraction of the already extracted source germs.
Source: `08-mixed.tex:1381–1423`. -/
theorem mixed_terminal_descent {S : MixedSpec} {C : MixedCertificate K S}
    (ρ : MixedRegime → MixedTerminalRecipe a) {A : PrimitiveFlagMap (.mixed S C) D}
    {A' : PrimitiveFlagMap (.mixed S C) D'} (R : PrimitiveRetest A A') (word : List (Fin a))
    (P : PrimitivePacketConstruction A word) (P' : PrimitivePacketConstruction A' word)
    (hA : MixedRecipeAdmissible (ρ (mixedRegime A)) A)
    (hA' : MixedRecipeAdmissible (ρ (mixedRegime A')) A')
    (hP : P.core.tree.array = mixedTerminalArray ρ A)
    (hP' : P'.core.tree.array = mixedTerminalArray ρ A') :
    Nonempty (PrimitiveRetestDiagram R P P') :=
  ⟨{ Context := Unit
     sourceContext := ()
     targetContext := ()
     extraction := retestTaylor R.toRetestCoordinates P.core.tree.array
     insertion_identity := rfl
     ordinary_identity := rfl
     increments_identity := fun _ _ _ => rfl
     coefficient_identity := fun sign ν => by
       rw [retestTaylor_apply_germ, hP, hP',
         mixedTerminal_retest ρ R (mixed_clock_primary A) (mixed_clock_primary A') hA hA' sign] }⟩

end Hilbert16.MixedLayers
