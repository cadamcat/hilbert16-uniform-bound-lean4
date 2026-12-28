import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RetestAncestorClock
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.InstructionPrefix
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentStages
import Hilbert16.CleanRoom.StageMaps
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.RestrictionAncestor
/-! # The initial chart and clocks of paired earlier stages -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {U X V I : Endpoint source}

theorem Endpoint.first_eq_atStep (X : Endpoint source) : X.first = X.atStep 0 := by
  cases h : X.path <;> simp [Endpoint.first, Endpoint.atStep, h]

theorem Endpoint.Earlier.first_eq_RestrictionAncestorFields (h : U.Earlier X) : U.first = X.first := by
  rw [U.first_eq_atStep, X.first_eq_atStep, h.atStep_le (Nat.zero_le _)]

namespace Retention

/-- The selected prefix clocks can be recovered independently of the
comparison of the composed ordinary coordinate maps. -/
theorem SameStage.ancestor_clock {p : Retention U V} {q : Retention X I}
    {s t : ℕ → ℕ} (before : p.SameStage s) (after : q.SameStage t)
    (old : U.Earlier X) (new : V.Earlier I) :
    ∀ᶠ a in atTop, s (V.indexAt I new a) = U.indexAt X old (t a) := by
  obtain ⟨mono, clock⟩ := Endpoint.ancestor_clock new
  filter_upwards [after.2.2.1, mono.tendsto_atTop.eventually before.2.2.1] with a ha hb
  apply U.history.strict.injective
  calc U.index (s (V.indexAt I new a)) = V.index (V.indexAt I new a) := hb.symm
    _ = I.index a := congrFun clock a
    _ = X.index (t a) := ha
    _ = U.index (U.indexAt X old (t a)) := (congrFun (Endpoint.ancestor_clock old).2 (t a)).symm

/-- The primitive receipt of the enlarged history is still the primitive
receipt of a pair of earlier stages. The remaining requirement for Starts
is the chronological comparison on the earlier stages themselves. -/
theorem Starts.of_ancestor {Y J : Endpoint source} {p : Retention Y J}
    {q : Retention X I} {t : ℕ → ℕ} (ret : p.sameInsertion q) (old : X.Earlier Y) (new : I.Earlier J)
    (chron : q.chronological t) (primitive :
      ∃ (g : Retention Y.first J.first) (u : ℕ → ℕ),
        g.Primitive u ∧ p.sameInsertion g) : q.Starts t := by
  obtain ⟨g,u,pg,sg⟩ := primitive
  have pi : q.sameInsertion g :=
    ⟨sg.1.trans ret.1.symm, sg.2.1.trans ret.2.1.symm, sg.2.2.1,
      sg.2.2.2.trans ret.2.2.2.symm⟩
  have orig : X.first = Y.first := old.first_eq_RestrictionAncestorFields
  have lifted : I.first = J.first := new.first_eq_RestrictionAncestorFields
  refine Or.inr ⟨chron.general,chron.1.formulas,chron.1.leading,?_⟩
  apply Retention.firstCompared_of_primitive
  rw [orig,lifted]
  exact ⟨g,u,pg,pi⟩

end Retention

#print axioms Retention.SameStage.ancestor_clock
#print axioms Retention.Starts.of_ancestor

end Hilbert16.CleanRoom
