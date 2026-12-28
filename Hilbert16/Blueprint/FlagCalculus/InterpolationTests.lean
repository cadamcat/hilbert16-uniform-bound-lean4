import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationPoint
import Hilbert16.Blueprint.FlagCalculus.Interpolation.LowerJetInterpolant
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationDatum
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationRequest
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationScheme
import Hilbert16.Blueprint.FlagCalculus.InterpolationFamily.ControlledOrdinaryInterpolants
import Hilbert16.Blueprint.FlagCalculus.InterpolationFamily.OrdinaryInterpolationFamilyInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
/-!
# Lower-jet interpolation and sheet comparison inputs

The constructed ordinary test supplies exactly the ordinary target and
real-jet equalities used by intrinsic sheet coherence. Keeping the free
path then supplies the full packet-test equivalence.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

variable {n : ℕ} {b : Space n}

/-- The ordinary part of finite-jet sheet identification, without any
angular-geometry assumption. Source: 04-calculus.tex:663–671,927–939. -/
def OrdinaryTestsJetEquivalentAt {N M : ℕ} (r : ℕ) (T : OrdinaryTest n b N)
    (U : OrdinaryTest n b M) (z : ℂ) : Prop :=
  T.value z = U.value z ∧ ∀ a, a ≤ r → ∀ j,
    realJet a (fun u => (T.real_reference u j : ℂ)) z.re =
      realJet a (fun u => (U.real_reference u j : ℂ)) z.re

/-- Matching the prescribed old lower jets and the actual old target gives
the precise ordinary comparison needed by the previous chart stack. -/
theorem LowerJetInterpolant.ordinary_equivalent
    {Q : OrdinaryInterpolationRequest n b} {D : OrdinaryInterpolationDatum Q}
    {c c₀ C : ℝ} (I : LowerJetInterpolant Q D c c₀ C) {N : ℕ}
    (T : OrdinaryTest n b N)
    (htarget : D.target = T.value (interpolationPoint D))
    (hjets : ∀ a, a ≤ Q.lowerOrder → ∀ j, (D.jet a j : ℂ) =
      realJet a (fun u => (T.real_reference u j : ℂ)) D.anchor) :
    OrdinaryTestsJetEquivalentAt Q.lowerOrder I.test T (interpolationPoint D) := by
  refine ⟨I.target.trans htarget, ?_⟩
  intro a ha j
  simpa [interpolationPoint] using (I.lower_jets a ha j).trans (hjets a ha j)

/-- The unchanged free path and the interpolation's ordinary equalities
are exactly the frozen packet-test comparison inputs. This adapter makes
no assertion that an angular geometry can be constructed. -/
theorem packet_tests_equivalent_of_ordinary {m k : ℕ} {F : FlagSignature m k}
    {R R' : PacketRequest m n k b} {r : ℕ}
    {T : PacketTest F n b R} {U : PacketTest F n b R'} {z : ℂ}
    (hpath : T.path.freeLog = U.path.freeLog)
    (hordinary : OrdinaryTestsJetEquivalentAt r T.ordinary U.ordinary z) :
    TestsJetEquivalent r T U z := by
  exact ⟨hpath, hordinary.1, hordinary.2⟩

/-- Every member of the controlled interpolation family retains its exact
trial target and lower jets; no new choice of witnesses is required. -/
theorem ControlledOrdinaryInterpolants.target_and_jets
    {Q : OrdinaryInterpolationRequest n b} {S : OrdinaryInterpolationScheme Q}
    {ι : Type} {I : OrdinaryInterpolationFamilyInput S ι} (U : ControlledOrdinaryInterpolants I) :
    ∀ i, (U.family.test i).value (interpolationPoint (I.datum i)) = (I.datum i).target ∧
      ∀ a, a ≤ Q.lowerOrder → ∀ j,
        realJet a (fun u => ((U.family.test i).real_reference u j : ℂ)) (I.datum i).anchor =
          ((I.datum i).jet a j : ℂ) := by
  intro i
  rw [U.actual_test i]
  exact ⟨(U.selected i).target, (U.selected i).lower_jets⟩

#print axioms LowerJetInterpolant.ordinary_equivalent
#print axioms packet_tests_equivalent_of_ordinary
#print axioms ControlledOrdinaryInterpolants.target_and_jets

end Hilbert16.Blueprint
