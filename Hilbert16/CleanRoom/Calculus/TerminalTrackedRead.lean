import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.FirstLeafData
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.Terminal
import Hilbert16.Blueprint.FlagCalculus.TerminalComparison
import Hilbert16.Blueprint.FlagCalculus.ZeroTrees
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PositiveCappedTerminalFamily
import Hilbert16.CleanRoom.Calculus.PositiveTerminalAlong
import Hilbert16.Separation.SuccessorFamilies
import Hilbert16.Separation.UniformFamilies
/-! # Terminal reading on a tail of the marked tests -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Separation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b}
  {D : PacketData C} {ell : Space m}

open private isolation_samePacketPath' isolation_lift' isolation_window' room_domain_of_heq
  from Hilbert16.CleanRoom.Calculus.PositiveTerminalAlong

/-- The terminal family on the prescribed tail keeps the paths and the
marks of the reading points. Its next rooms are inside the old rooms. -/
def TerminalReadsOn (S : ControlledHistoryFamily D R)
    (ell : Space m) (anchor : ℕ → ℝ) (cap : Fin m → ℝ) (L : ℝ) : Prop :=
  ∃ (N : ℕ) (T : ControlledTerminalFamily D.pathSupply (packetLastBand C) ell
      (ell (packetLastBand C)) (packetLastBand_last C)),
    (∀ q, T.anchor q = anchor (q + N)) ∧
    (∀ q, SamePacketPath (S.family.test (q + N)) (T.isolated q).next.test) ∧
    (∀ q, ((T.isolated q).next.evaluation ()).lift = (S.evaluation (q + N)).lift) ∧
    (∀ q sign z, z ∈ terminalCoupledDomain (T.isolated q).narrowing.geometry sign (packetLastBand C) →
      (T.isolated q).next.test.InWindow (T.isolated q).next.coupled.bounds.threshold z.re) ∧
    (∀ q sign j, (((T.isolated q).next.test).geometry.room sign j).domain ⊆
      ((S.family.test (q + N)).geometry.room sign j).domain) ∧
    (∀ l, T.epsilon l ≤ cap l) ∧ T.backstep ≤ L ∧
    ∀ q sign (j : Fin m), j ≤ packetLastBand C →
      (sign, (⟨j.castSucc, prefixCoefficients ell j⟩ : PacketLabel m)) ∈ (T.isolated q).next.request.labels

private theorem epsilon_eq_of_test_heq {R R' : PacketRequest m n k b} {T : PacketTest F n b R}
    {U : PacketTest F n b R'} (req : R = R') (test : HEq T U) (l : Fin m) :
    T.geometry.epsilon l = U.geometry.epsilon l := by
  cases req
  cases test
  rfl

/-- The earlier angles come from the old actual rooms, and the last comes
from the chosen terminal reply. -/
theorem terminalReadsOn_of_selected_family (P : UniformPrefixFamily D (packetLastBand C) ell)
    (zero : ∀ q, EarlierTerminalZero (P.member q) (ell (packetLastBand C)))
    (K : Set (ComplexSpace n)) (anchor : ℕ → ℝ) (cap : Fin m → ℝ)
    {L : ℝ} (width : 3 ≤ L)
    (oldAngles : ∀ j, j < packetLastBand C → (P.source.family.test 0).geometry.epsilon j ≤ cap j)
    (terminal : CappedTerminalFamilyOn P zero K (cap (packetLastBand C)) anchor) :
    TerminalReadsOn P.source ell anchor cap L := by
  obtain ⟨N, isolation, T, selected, matched, anchors, _, paths, lifts, _, _, window, _, lastCap,
    ⟨R', S', _, _, _, _, inside, next⟩, labels, backstep⟩ := terminal
  refine ⟨N, T, anchors, fun q => isolation_samePacketPath' (selected q) (matched q) (paths q),
    fun q => (isolation_lift' (selected q) (matched q)).trans (lifts q),
    fun q => isolation_window' (selected q) (matched q) (window q),
    fun q sign j => ?_, fun l => ?_, backstep.trans_le width, labels⟩
  · rw [room_domain_of_heq (next q).1 (next q).2 sign j]
    exact inside (q + N) sign j
  · by_cases eq : l = packetLastBand C
    · simpa only [eq] using lastCap
    · have hlt : l < packetLastBand C := lt_of_le_of_ne (by
        change l.val ≤ m - 1
        have := l.isLt
        omega) eq
      rw [← T.epsilon_fixed 0 l, (T.isolated 0).narrowing.inner_epsilon l hlt,
        ((T.isolated 0).joins true l hlt).1, selected 0]
      rw [epsilon_eq_of_test_heq (P.coupling.selection.request _) (P.coupling.selection.tests _) l,
        P.source.controls.epsilon_fixed _ l, ← P.source.controls.epsilon_fixed 0 l]
      exact oldAngles l hlt

#print axioms terminalReadsOn_of_selected_family

end Hilbert16.CleanRoom
