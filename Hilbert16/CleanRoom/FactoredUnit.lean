import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.NearJets
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.Series
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Calculus.RetestPositive
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.DifferentiatedFormulas
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaResult
import Hilbert16.CleanRoom.FormulaState
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.Operations
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.RawFormation
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.ScalarReadback
import Hilbert16.CleanRoom.Shift
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.WidthEquation
import Hilbert16.CleanRoom.WidthFormation
import Hilbert16.CleanRoom.WidthSlots
import Hilbert16.EliminationCharts.PacketRestrictionComposition
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # A regular unit from a bounded rescaled difference

If a strict monomial divides the difference from one with bounded
quotient, form the product with that quotient before adjoining
the constant. This expression has exactly the original value.
Its arrays on both determinations have constant coefficient one.
Source: `04-calculus.tex:197–209,245–264,607–615`,
`05-elimination.tex:264–281,295–306`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PacketFormula

open Filter Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.EliminationCharts

variable {T : Type} {m n k d : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}

def scaledDifference (f : PacketFormula d n m k) (δ : Space m) : PacketFormula d n m k :=
  .mul (.add f (.const (-1))) (.monomial (-δ))

def factoredUnit (f : PacketFormula d n m k) (δ : Space m) : PacketFormula d n m k :=
  .add (.monomial 0) (.mul (f.scaledDifference δ) (.monomial δ))

theorem eval_scaledDifference (f : PacketFormula d n m k) (δ : Space m)
    (base : Fin d → Space (n + k) → ℝ) (scale : Space (n + k) → Space m) (x : Space (n + k)) :
    (f.scaledDifference δ).eval base scale x =
      (f.eval base scale x - 1) / Real.exp (-(∑ j, δ j * scale x j)) := by
  simp only [scaledDifference, eval, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib,
    sub_eq_add_neg, div_eq_mul_inv, Real.exp_neg, inv_inv]

theorem eval_factoredUnit (f : PacketFormula d n m k) (δ : Space m)
    (base : Fin d → Space (n + k) → ℝ) (scale : Space (n + k) → Space m) (x : Space (n + k)) :
    (f.factoredUnit δ).eval base scale x = f.eval base scale x := by
  change Real.exp (-(∑ j, (0 : Space m) j * scale x j)) +
    (f.scaledDifference δ).eval base scale x * Real.exp (-(∑ j, δ j * scale x j)) = _
  rw [eval_scaledDifference, div_mul_cancel₀ _ (Real.exp_ne_zero _)]
  simp

theorem factored_admissible {a : ℕ → Space (n + k)} {base : Fin d → Space (n + k) → ℝ}
    {scale : Space (n + k) → Space m} {f : PacketFormula d n m k}
    (adm : Admissible a b base scale f) (δ : Space m) :
    Admissible a b base scale (f.factoredUnit δ) := ⟨trivial, ⟨⟨adm, trivial⟩, trivial⟩, trivial⟩

open private order_of_monomial_on from Hilbert16.CleanRoom.Shift

theorem factored_coefficients (Y : Fin (d + 1) → RealPacketField T F n b)
    (B : PacketRegimeWitness (Y 0).core) {f : PacketFormula (d + 1) n m k}
    {δ : Space m} (strict : 0 < exponentOfCoordinates m δ)
    {Q W : RealPacketField T F n b}
    (test : interpret Y B (f.scaledDifference δ) = some W) (positive : W.Positive)
    (ok : interpret Y B (f.factoredUnit δ) = some Q) :
    Q.Positive ∧ ∀ sign, (Q.core.tree.array sign).coeff 0 = 1 := by
  let S := CurrentState.initial Y B
  obtain ⟨tested, hTest, testRead⟩ := Option.map_eq_some_iff.mp test
  obtain ⟨before, _, testedCore, done, _, selected, actual⟩ :=
    interpretOn_completed Y (f.scaledDifference δ) (fun _ impossible => by cases impossible) hTest
  have paid : done.field.Positive := (testRead.symm.trans selected) ▸ positive
  have bounded := boundedNear_of_restriction (A := B)
    (packetRestriction_comp before.context done.1) actual done.complex paid
  obtain ⟨out, computed, rfl⟩ := Option.map_eq_some_iff.mp ok
  obtain ⟨X, Z, hX, hZ, formal⟩ := add_read Y computed
  obtain ⟨V, D, hV, hD, product⟩ := mul_read Y hZ
  have positiveV : (V.result X.change.next).Positive :=
    positive_of_bound_on Y (fun _ impossible => by cases impossible) X.change hV bounded
  have one (sign) := order_of_monomial_on Y 0 hX sign
  simp only [exponentOfCoordinates_zero] at one
  have strictD : StrictArray (D.result V.change.next) := fun side _ le =>
    (order_of_monomial_on Y δ hD side).1 _ (le.trans_lt strict)
  have strictZ := strict_of_mul_right product positiveV strictD
  refine ⟨positive_of_add formal (fun side => (one side).1) strictZ.positive, fun side => ?_⟩
  have added := formal side
  change ((out.result S).core.tree.array side).toHahnSeries =
    ((X.result S).core.tree.array side).toHahnSeries +
      ((Z.result X.change.next).core.tree.array side).toHahnSeries at added
  change ((out.result S).core.tree.array side).toHahnSeries.coeff 0 = _
  rw [added, HahnSeries.coeff_add]
  change ((X.result S).core.tree.array side).coeff 0 + ((Z.result X.change.next).core.tree.array side).coeff 0 = _
  rw [strictZ side 0 le_rfl, add_zero, (one side).2]

theorem factored_correction {Z : Endpoint source}
    (calculus : Packages.FormulaPacketClosure source)
    {f : PacketFormula (Z.d + 1) Z.n Z.m Z.k} {δ : Space Z.m}
    (strict : 0 < exponentOfCoordinates Z.m δ)
    (adm : Stage.wellFormed Z.slots Z.anchors f)
    (bounded : BoundedNear Z.anchors.point Z.b (Z.history.value (f.scaledDifference δ))) :
    Correction Z (some (f.factoredUnit δ)) := by
  obtain ⟨test, result, _⟩ := (calculus.1 Z).1 (f.scaledDifference δ)
    ⟨⟨adm, trivial⟩, trivial⟩
  have good : Stage.wellFormed Z.slots Z.anchors (f.factoredUnit δ) := factored_admissible adm δ
  obtain ⟨ok, _, _⟩ := (calculus.1 Z).1 _ good
  exact ⟨_, HEq.rfl, good, ok, factored_coefficients Z.slots Z.anchors (f := f) strict
    (Option.some_get test).symm (result.2.2.2 bounded) (Option.some_get ok).symm⟩

#print axioms eval_scaledDifference
#print axioms eval_factoredUnit
#print axioms factored_coefficients
#print axioms factored_correction

end Hilbert16.CleanRoom.PacketFormula
