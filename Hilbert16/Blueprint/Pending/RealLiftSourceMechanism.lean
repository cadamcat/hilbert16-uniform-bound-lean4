import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RealLiftDataCopies
import Hilbert16.Blueprint.RealLiftReselection
import Hilbert16.Blueprint.RealLiftSourceCopies
import Hilbert16.Blueprint.Systems
/-! # Source regions and baseline costs under real-lift reselection -/

noncomputable section

namespace Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Inspect the cutoff or join constructor. Its selected rule, complex
cutoff evaluation, collar and baseline are unchanged; both equalities are
pointwise physical identities, with no change of numerical constants.
Source: 03-separation.tex:174–205; 04-calculus.tex:101–109. -/
theorem sourceMechanism_reselect_region_baseline (C : PacketCore Tag F n b)
    (L : Space (n + k) → Tag) (hL : Set.EqOn L C.realLift C.realDomain)
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (E : PacketEvaluation C T) (sign : Bool) {j : Fin m} (s : SourceMechanism C j) :
    (s.reselectRealLift C L hL).region (E.reselectRealLift C L hL) sign = s.region E sign ∧
      (s.reselectRealLift C L hL).baseline sign T = s.baseline sign T := by
  cases s with
  | cutoff _ _ _ _ _ cosine _ =>
    cases cosine with
    | none => exact ⟨rfl, rfl⟩
    | some _ => exact ⟨rfl, rfl⟩
  | join _ _ => exact ⟨rfl, rfl⟩

end Hilbert16.Blueprint
