import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.CleanedTransitionIdentity
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.TerminalWordSupports
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.TerminalZeroJets
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.MonomialEstimates
import Hilbert16.PacketCalculus.OutputEstimates
import Hilbert16.PacketCalculus.RawPrefixFibers
import Hilbert16.Retest.FormalArray
/-! # Actual terminal child jets below unreachable raw parents -/

noncomputable section

namespace Hilbert16.AnalyticOperations

open Hilbert16.Blueprint Hilbert16.PacketCalculus Set Metric
open scoped BigOperators

/-- An unreachable terminal parent forces every one of its terminal
child coefficient germs to vanish, even when the child itself is retained. -/
theorem coefficient_zero_of_unreachable_terminal_parent {d n : ℕ} {b : Space n}
    (T : PacketTree (d + 1) n b) (sign : Bool) (α : Space d) (a : ℝ)
    (hα : ¬ reachableRawPrefix T sign (Nat.le_succ d) α) :
    (T.array sign).coeff (exponentOfCoordinates (d + 1) (Fin.snoc α a)) = 0 := by
  apply coefficient_zero_of_not_reachable T sign _
  rw [exponentCoordinates_ofCoordinates]
  intro hfull
  exact hα (by simpa only [Fin.init_snoc] using reachableRawPrefix_init T sign hfull)

/-- The actual finite ordinary leaves of a last-band child request. -/
def lastChildLeaves {d s : ℕ} (sign : Bool) (α : Space d)
    (children : Fin s → Finset ℝ) : Finset (Bool × Space (d + 1)) := by
  classical
  exact Finset.univ.biUnion fun i => (children i).image fun a => (sign, Fin.snoc α a)

theorem mem_lastChildLeaves {d s : ℕ} (sign : Bool) (α : Space d)
    (children : Fin s → Finset ℝ) (i : Fin s) {a : ℝ} (ha : a ∈ children i) :
    (sign, Fin.snoc α a) ∈ lastChildLeaves sign α children := by
  classical
  exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_image.mpr ⟨a, ha, rfl⟩⟩

/-- If all original child jets vanish, their finite Leibniz convolutions
with the original transition weight vanish as well. -/
theorem weightedRawChildJet_eq_zero_of_child_jets
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {Q : PacketRequest m n k b} {T : PacketTest F n b Q}
    (E : PacketEvaluation C T) (sign : Bool) (j : Fin m) (α : Space j.val) (a : ℝ) (z : ℂ)
    (hzero : ∀ word, (E.raw sign (PacketLabel.child j α a)).jet word z = 0)
    (word : List (ComplexDerivativeSlot (n + k))) :
    weightedRawChildJet E sign j α a word z = 0 := by
  simp [weightedRawChildJet, hzero]

/-- One finite ordinary ball makes all requested child jets below
unreachable terminal parents zero on their ORIGINAL evaluation domains.
The ball precedes every test, representative and derivative word. -/
theorem exists_unreachable_terminal_child_jet_ball
    {Tag : Type} {d n k s : ℕ} {F : FlagSignature (d + 1) k} {b : Space n}
    {C : PacketCore Tag F n b} (A : PacketTuple C s) (sign : Bool) (α : Space d)
    (children : Fin s → Finset ℝ) :
    ∃ radius : ℝ, 0 < radius ∧ ∀ i,
      ¬ reachableRawPrefix (A.core i).tree sign (Nat.le_succ d) α →
      ∀ a ∈ children i, ∀ {Q : PacketRequest (d + 1) n k b} {T : PacketTest F n b Q}
        (E : PacketEvaluation (A.core i) T) (z : ℂ),
        z ∈ E.domain sign (PacketLabel.child (Fin.last d) α a) →
        T.ordinary.value z ∈ closedBall (fun j => (b j : ℂ)) radius →
        ∀ word, (E.raw sign (PacketLabel.child (Fin.last d) α a)).jet word z = 0 := by
  obtain ⟨radius, hradius, hzero⟩ := exists_finite_terminal_zero_evaluation_ball
    A.core (lastChildLeaves sign α children)
  refine ⟨radius, hradius, ?_⟩
  intro i hi a ha Q T E z hz ho word
  exact hzero i sign (Fin.snoc α a) (mem_lastChildLeaves sign α children i ha)
    (coefficient_zero_of_unreachable_terminal_parent (A.core i).tree sign α a hi)
    E z hz ho word

/-- The SAME finite ball kills both original raw and weighted child jets
for every unreachable terminal parent in the tuple. -/
theorem exists_unreachable_terminal_weighted_child_jet_ball
    {Tag : Type} {d n k s : ℕ} {F : FlagSignature (d + 1) k} {b : Space n}
    {C : PacketCore Tag F n b} (A : PacketTuple C s) (sign : Bool) (α : Space d)
    (children : Fin s → Finset ℝ) :
    ∃ radius : ℝ, 0 < radius ∧ ∀ i,
      ¬ reachableRawPrefix (A.core i).tree sign (Nat.le_succ d) α →
      ∀ a ∈ children i, ∀ {Q : PacketRequest (d + 1) n k b} {T : PacketTest F n b Q}
        (E : PacketEvaluation (A.core i) T) (z : ℂ),
        z ∈ E.domain sign (PacketLabel.child (Fin.last d) α a) →
        T.ordinary.value z ∈ closedBall (fun j => (b j : ℂ)) radius →
        ∀ word,
          (E.raw sign (PacketLabel.child (Fin.last d) α a)).jet word z = 0 ∧
          weightedRawChildJet E sign (Fin.last d) α a word z = 0 := by
  obtain ⟨radius, hradius, hzero⟩ := exists_unreachable_terminal_child_jet_ball A sign α children
  refine ⟨radius, hradius, ?_⟩
  intro i hi a ha Q T E z hz ho word
  have hj := hzero i hi a ha E z hz ho
  exact ⟨hj word, weightedRawChildJet_eq_zero_of_child_jets E sign (Fin.last d) α a z hj word⟩

end Hilbert16.AnalyticOperations
