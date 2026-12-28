import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.ExactInputs
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Identity
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.MoveSteps
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SegmentStages
import Hilbert16.CleanRoom.SegmentTail
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Through
import Hilbert16.CleanRoom.Tools.RecursionCases
import Hilbert16.CleanRoom.Tools.RestrictionSection
import Hilbert16.CleanRoom.Tools.RestrictionThrough
import Hilbert16.Retest.PrefixSupport
/-! # Exact restriction and concatenation of the resulting segments -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}

namespace Change

/-- The admission conditions that only use the stage of the change. -/
def localTest {M K : ℕ} (U : Endpoint source) : Change M K → Prop
  | .thickness _ _ t =>
      ∃ w : StageWidth U, HEq w t.width ∧ w.Regular U
  | .scaling (n := l) d _ _ ν strict e _ v =>
      let raw : Width d (l + 1) M K := ⟨ν, strict, .const 1⟩
      Correction U v ∧ ∃ w : StageWidth U, HEq w (raw.corrected v) ∧
        w.Regular U ∧ CenterScale U w.exponent e
  | .promotion .. => False
  | _ => True

theorem localTest_cast {M K M' K' : ℕ} (U : Endpoint source)
    (hm : M = M') (hk : K = K') (c : Change M K) :
    (c.cast hm hk).localTest U ↔ c.localTest U := by
  subst M'
  subst K'
  rfl

end Change

namespace Segment

variable {X I Y E : Endpoint source}

theorem valid_of_localTest (C : Segment X I E) (j : ℕ) (c : Change I.m I.k)
    (h : c.localTest (C.stage j)) : C.validChange j c := by
  cases c <;> first | exact h | exact False.elim h

theorem Plain.localTest {S : Segment Y Y E} (plain : S.Plain) (j : ℕ)
    (c : Change Y.m Y.k) (h : S.validChange j c) : c.localTest (S.stage j) := by
  cases c with
  | promotion d b p v =>
    obtain ⟨_, w, ξ, z, _, _, _, _, _, l, outside, _⟩ := h
    apply outside
    rw [plain.1]
    exact ⟨l, Retention.identity_position Y l⟩
  | _ => exact h

/-- A continuation on the same chart uses no added residuals, so its
admission tests can be read at the corresponding stage of the concatenation. -/
theorem extend_valid_plain (V : Segment X I Y) (S : Segment Y Y E)
    (plain : S.Plain)
    (first : ∀ j c, V.changes[j]? = some c → V.validChange j c)
    (second : ∀ j c, S.changes[j]? = some c → S.validChange j c) :
    ∀ j c, (V.extend S).changes[j]? = some c → (V.extend S).validChange j c := by
  intro j c hc
  by_cases lt : j < V.changes.length
  · exact V.extend_valid_prefix S first j lt c hc
  obtain ⟨i, rfl⟩ : ∃ i, j = V.changes.length + i := ⟨j - V.changes.length, by omega⟩
  rw [V.extend_getElem?_tail S i] at hc
  obtain ⟨c', hc', rfl⟩ := Option.map_eq_some_iff.mp hc
  apply valid_of_localTest
  rw [V.extend_stage_tail S i, Change.localTest_cast]
  exact plain.localTest i c' (second i c' hc')

/-- Exact elimination on the restricted chart is also exact elimination
of its retained scalar on the preceding chart, when the lower calculation
starts on the restricted chart itself. -/
theorem exact_prepend_plain (V : Segment X X Y) (S : Segment Y Y E)
    (pv : V.Plain) (ps : S.Plain) (hv : V.Hits) (hs : S.Hits)
    (first : ∀ j c, V.changes[j]? = some c → V.validChange j c)
    (second : ∀ j c, S.changes[j]? = some c → S.validChange j c)
    (dim : Y.n ≤ X.n) (dim' : E.n ≤ Y.n) (i : Fin (X.d + 1))
    (zero : (E.slots (S.outputSlot (V.outputSlot i hv.slots) hs.slots)).core.tree.array.IsZero) :
    ExactOutput X i := by
  apply X.reached
  apply E.reached
  let hit := hv.extend hs ps
  refine ⟨V.extend S, hit, V.extend_valid_plain S ps first second, dim'.trans dim, ?_, ?_, ?_⟩
  · have eq : (V.extend S).outputSlot i hit.slots =
        S.outputSlot (V.outputSlot i hv.slots) hs.slots := by
      apply Fin.ext
      change (V.retention.slot i).val = (S.retention.slot (V.outputSlot i hv.slots)).val
      rw [ps.1]
      rfl
    rwa [eq]
  · have plain : (V.extend S).Plain := pv
    apply (V.extend S).earlier.through_of_hit
    intro a
    have eq := hit.exact_hit a
    rwa [plain.input, plain.index] at eq

  · exact Or.inl ⟨rfl, heq_of_eq pv.1, pv.2⟩

end Segment

#print axioms Segment.extend_valid_plain
#print axioms Segment.exact_prepend_plain

end Hilbert16.CleanRoom
