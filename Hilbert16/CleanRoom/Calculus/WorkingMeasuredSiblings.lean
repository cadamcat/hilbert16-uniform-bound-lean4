import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.TerminalUpgradeAtWorkingCut
import Hilbert16.CleanRoom.Calculus.TerminalWorkingPrefix
import Hilbert16.CleanRoom.Calculus.TerminalWorkingTail
import Hilbert16.CleanRoom.Calculus.ZeroLeafEarlierFold
import Hilbert16.CleanRoom.Calculus.ZeroLeafEarlierNumbers
import Hilbert16.CleanRoom.Calculus.ZeroLeafWorkingEarlierNumbers
import Hilbert16.CleanRoom.FormulaSelect
import Hilbert16.Separation.ClockValue
/-! # The earlier children selected on a working family -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Cleanup

open Set Hilbert16.Blueprint Hilbert16.Separation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m} {ell : Space m}

/-- Select the earlier children in order on one working family.
A chosen donor uses the earlier comparisons on its own parent.
A further tail transports the previous comparisons and keeps their
numerical bounds.
Source: `03-separation.tex:91–112,1065–1115,1236–1264,1335–1427`. -/
theorem TerminalWorkingPrefix.exists_measured_earlierUpgrades
    (P : TerminalWorkingPrefix D p ell) (a : ℝ)
    (ready : TerminalWorkingPrefix D p ell → Prop) (hP : ready P)
    (select : ∀ c ∈ earlierChildSet C p ell a, ∀ Q : TerminalWorkingPrefix D p ell, ready Q →
      WorkingEarlierUpgrades Q c →
      ∃ (M : ℕ) (T : TerminalWorkingPrefix D p ell) (_ : WorkingChildUpgrade T c),
        WorkingPrefixTail Q T M ∧ ready T) :
    ∃ (N : ℕ) (Q : TerminalWorkingPrefix D p ell) (_ : WorkingEarlierUpgrades Q a),
      WorkingPrefixTail P Q N ∧ ready Q := by
  classical
  let all := (earlierChildSet_finite C p ell a).toFinset
  have mem (c : ℝ) : c ∈ all ↔ c ∈ earlierChildSet C p ell a := Set.Finite.mem_toFinset _
  let recipe (done : Finset ℝ) : Prop :=
    ∃ (N : ℕ) (Q : TerminalWorkingPrefix D p ell) (_ : ∀ c ∈ done, WorkingChildUpgrade Q c),
      WorkingPrefixTail P Q N ∧ ready Q
  have built : recipe all := by
    refine finiteEarlierChoices all recipe ?_ ?_
    · exact ⟨0, P, fun c hc => (Finset.notMem_empty c hc).elim, WorkingPrefixTail.refl P, hP⟩
    · intro c done hc _ _ below before
      obtain ⟨N, Q, U, tail, hQ⟩ := before
      have prior (t : ℝ) (ht : t ∈ earlierChildSet C p ell c) : t ∈ done :=
        below t
          ((mem t).mpr ⟨ht.1, Set.mem_Iio.mpr ((Set.mem_Iio.mp ht.2).trans (Set.mem_Iio.mp ((mem c).mp hc).2))⟩)
          (Set.mem_Iio.mp ht.2)
      obtain ⟨M, T, V, moved, hT⟩ := select c ((mem c).mp hc) Q hQ (fun t ht => U t (prior t ht))
      choose kept _ using fun t ht => moved.upgrade (U t ht)
      let upgrades (t : ℝ) (ht : t ∈ insert c done) : WorkingChildUpgrade T t :=
        if eq : t = c then eq.symm ▸ V else kept t ((Finset.mem_insert.mp ht).resolve_left eq)
      exact ⟨M + N, T, upgrades, tail.trans moved, hT⟩
  obtain ⟨N, Q, U, tail, hQ⟩ := built
  exact ⟨N, Q, fun c hc => U c ((mem c).mpr hc), tail, hQ⟩

/-- The measured siblings determine the angle and rate of the next
child and the advance required for their estimates. -/
theorem WorkingEarlierUpgrades.exists_measured_child_controls
    {P : TerminalWorkingPrefix D p ell} {a : ℝ} (U : WorkingEarlierUpgrades P a) :
    ∃ ε κ lead : ℝ, 0 < ε ∧ 0 < κ ∧ 0 ≤ lead ∧
      (∀ c (hc : c ∈ earlierChildSet C p ell a),
        2 * ε ≤ (U c hc).epsilon ∧ 4 * (a - c) * ε ≤ (U c hc).precision) ∧
      (∀ c (hc : c ∈ earlierChildSet C p ell a), κ ≤ (5 / 8) * (U c hc).precision) ∧
      (∀ c (hc : c ∈ earlierChildSet C p ell a), max (clockValue (U c hc).far) (U c hc).lead ≤ lead) := by
  let numbers (c : ℝ) (hc : c ∈ earlierChildSet C p ell a) : EarlierUpgradeNumbers :=
    ⟨(U c hc).precision, (U c hc).epsilon, max (clockValue (U c hc).far) (U c hc).lead,
      (U c hc).precision_positive, (U c hc).epsilon_positive⟩
  obtain ⟨ε, κ, lead, ε0, κ0, lead0, use⟩ := exists_working_child_controls_before (D := D) a numbers
  exact ⟨ε, κ, lead, ε0, κ0, lead0, use U (fun _ _ => ⟨le_rfl, le_rfl, le_rfl⟩)⟩

#print axioms WorkingEarlierUpgrades.exists_measured_child_controls
#print axioms TerminalWorkingPrefix.exists_measured_earlierUpgrades

end Hilbert16.CleanRoom.Cleanup
