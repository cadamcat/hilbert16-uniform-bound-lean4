import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RealLiftDataCopies
import Hilbert16.Blueprint.RealLiftReselection
import Hilbert16.Blueprint.RealLiftSourceCopies
import Hilbert16.Blueprint.RealLiftSupportedSources
import Hilbert16.Blueprint.Systems
/-! # Actual finite source identities under real-lift reselection -/

noncomputable section

namespace Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Inspect the atom constructor. Its actual lifted evaluation and domain
are copied literally, so the old exact finite sum and domain inclusion apply
to the same atom index read in the reselected core.
Source: 03-separation.tex:174–205; 04-calculus.tex:101–127. -/
theorem sourceDecomposition_reselect_certificates (C : PacketCore Tag F n b)
    (L : Space (n + k) → Tag) (hL : Set.EqOn L C.realLift C.realDomain)
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    {E : PacketEvaluation C T} {sign : Bool} {j : Fin m}
    (a : PacketAtom (C.reselectRealLift L hL))
    {word : List (ComplexDerivativeSlot (n + k))} {direction : DefectDirection (n + k)}
    {H : RateThreshold m}
    (S : SourceDecomposition E sign j (a.toOriginalRealLift C L hL) word direction H) :
    T.sourceRegion H sign j a ⊆ a.domain (E.reselectRealLift C L hL) ∧
      ∀ z ∈ T.sourceRegion H sign j a,
        liftedDefect (a.evaluation (E.reselectRealLift C L hL)) word direction z =
          ∑ q, (S.source q).value z := by
  -- The reselected atom is the same constructor, and reselection copies the
  -- actual domain and the lifted evaluation used by the defect.
  have hdomain : a.domain (E.reselectRealLift C L hL) =
      (a.toOriginalRealLift C L hL).domain E := by
    cases a <;> rfl
  have hdefect :
      liftedDefect (a.evaluation (E.reselectRealLift C L hL)) word direction =
        liftedDefect ((a.toOriginalRealLift C L hL).evaluation E) word direction := by
    cases a <;> rfl
  have hregion : T.sourceRegion H sign j a =
      T.sourceRegion H sign j (a.toOriginalRealLift C L hL) := by
    cases a <;> rfl
  refine ⟨?_, ?_⟩
  · rw [hdomain, hregion]
    exact S.atom_domain
  · intro z hz
    rw [hdefect]
    rw [hregion] at hz
    exact S.exact_sum z hz

end Hilbert16.Blueprint
