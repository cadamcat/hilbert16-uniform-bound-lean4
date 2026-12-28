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
import Hilbert16.CleanRoom.Calculus.ZeroLeafChildNumbers
import Hilbert16.CleanRoom.Calculus.ZeroLeafEarlierFold
import Hilbert16.CleanRoom.Calculus.ZeroLeafEarlierNumbers
import Hilbert16.Separation.ClockValue
/-! # The finite earlier-child choices at working cuts

The common angles, decay rates and leads are fixed for the ordered
earlier children before their actual histories are selected.
Source: `03-separation.tex:91–112,1236–1264,1336–1354`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Cleanup

open Set Hilbert16.Blueprint Hilbert16.Separation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m} {ell : Space m}

/-- The chosen earlier child pays the fixed rate, angle and working lead. -/
def EarlierUpgradeNumbers.PaysWorking (N : EarlierUpgradeNumbers)
    {P : TerminalWorkingPrefix D p ell} {c : ℝ} (U : WorkingChildUpgrade P c) : Prop :=
  N.precision ≤ U.precision ∧ N.angle ≤ U.epsilon ∧ max (clockValue U.far) U.lead ≤ N.clock

/-- Select the numerical data from the earlier children before asking
for any of their cofinal families. -/
theorem exists_working_earlierUpgrades_with_numbers (a : ℝ)
    (ready : TerminalWorkingPrefix D p ell → Prop)
    (step : ∀ c ∈ earlierChildSet C p ell a,
      ∀ prior : ∀ t ∈ earlierChildSet C p ell c, EarlierUpgradeNumbers,
        ∃ N : EarlierUpgradeNumbers, ∀ P : TerminalWorkingPrefix D p ell, ready P →
          ∀ U : WorkingEarlierUpgrades P c,
          (∀ t (ht : t ∈ earlierChildSet C p ell c), (prior t ht).PaysWorking (U t ht)) →
          ∃ (M : ℕ) (Q : TerminalWorkingPrefix D p ell) (V : WorkingChildUpgrade Q c),
            WorkingPrefixTail P Q M ∧ ready Q ∧ N.PaysWorking V) :
    ∃ number : ∀ c ∈ earlierChildSet C p ell a, EarlierUpgradeNumbers,
      ∀ P : TerminalWorkingPrefix D p ell, ready P →
        ∃ (N : ℕ) (Q : TerminalWorkingPrefix D p ell) (U : WorkingEarlierUpgrades Q a),
          WorkingPrefixTail P Q N ∧ ready Q ∧
          ∀ c (hc : c ∈ earlierChildSet C p ell a), (number c hc).PaysWorking (U c hc) := by
  classical
  let all := (earlierChildSet_finite C p ell a).toFinset
  have mem (c : ℝ) : c ∈ all ↔ c ∈ earlierChildSet C p ell a := Set.Finite.mem_toFinset _
  let recipe (done : Finset ℝ) : Prop :=
    ∃ numbers : ∀ c ∈ done, EarlierUpgradeNumbers,
      ∀ P : TerminalWorkingPrefix D p ell, ready P →
      ∃ (N : ℕ) (Q : TerminalWorkingPrefix D p ell) (U : ∀ c ∈ done, WorkingChildUpgrade Q c),
        WorkingPrefixTail P Q N ∧ ready Q ∧ ∀ c (hc : c ∈ done), (numbers c hc).PaysWorking (U c hc)
  have built : recipe all := by
    refine finiteEarlierChoices all recipe ?_ ?_
    · refine ⟨fun c hc => (Finset.notMem_empty c hc).elim, ?_⟩
      intro P hP
      exact ⟨0, P, fun c hc => (Finset.notMem_empty c hc).elim, WorkingPrefixTail.refl P, hP,
        fun c hc => (Finset.notMem_empty c hc).elim⟩
    · intro c done hc _ _ below before
      obtain ⟨numbers, build⟩ := before
      have prior (t : ℝ) (ht : t ∈ earlierChildSet C p ell c) : t ∈ done :=
        below t
          ((mem t).mpr ⟨ht.1, Set.mem_Iio.mpr ((Set.mem_Iio.mp ht.2).trans (Set.mem_Iio.mp ((mem c).mp hc).2))⟩)
          (Set.mem_Iio.mp ht.2)
      obtain ⟨number, chooseStep⟩ := step c ((mem c).mp hc) (fun t ht => numbers t (prior t ht))
      let new (t : ℝ) (ht : t ∈ insert c done) : EarlierUpgradeNumbers :=
        if eq : t = c then number else numbers t ((Finset.mem_insert.mp ht).resolve_left eq)
      refine ⟨new, ?_⟩
      intro P hP
      obtain ⟨N, Q, U, tail, hQ, hU⟩ := build P hP
      obtain ⟨M, T, V, moved, hT, hV⟩ := chooseStep Q hQ
        (fun t ht => U t (prior t ht)) (fun t ht => hU t (prior t ht))
      choose kept rate angle clock lead using fun t ht => moved.upgrade (U t ht)
      let upgrades (t : ℝ) (ht : t ∈ insert c done) : WorkingChildUpgrade T t :=
        if eq : t = c then eq.symm ▸ V else kept t ((Finset.mem_insert.mp ht).resolve_left eq)
      refine ⟨M + N, T, upgrades, tail.trans moved, hT, ?_⟩
      intro t ht
      by_cases eq : t = c
      · subst t
        simpa [new, upgrades] using hV
      · have member := (Finset.mem_insert.mp ht).resolve_left eq
        simpa [new, upgrades, eq, EarlierUpgradeNumbers.PaysWorking, rate t member, angle t member, clock t member, lead t member]
          using hU t member
  obtain ⟨numbers, build⟩ := built
  refine ⟨fun c hc => numbers c ((mem c).mpr hc), ?_⟩
  intro P hP
  obtain ⟨N, Q, U, tail, hQ, hU⟩ := build P hP
  exact ⟨N, Q, fun c hc => U c ((mem c).mpr hc), tail, hQ, fun c hc => hU c ((mem c).mpr hc)⟩

/-- The selected earlier children pay the next cap, precision and
working lead using numbers chosen before the family. -/
theorem exists_working_child_controls_before (a : ℝ)
    (numbers : ∀ c ∈ earlierChildSet C p ell a, EarlierUpgradeNumbers) :
    ∃ ε κ clock : ℝ, 0 < ε ∧ 0 < κ ∧ 0 ≤ clock ∧
      ∀ {P : TerminalWorkingPrefix D p ell} (U : WorkingEarlierUpgrades P a),
        (∀ c (hc : c ∈ earlierChildSet C p ell a), (numbers c hc).PaysWorking (U c hc)) →
        (∀ c (hc : c ∈ earlierChildSet C p ell a),
          2 * ε ≤ (U c hc).epsilon ∧ 4 * (a - c) * ε ≤ (U c hc).precision) ∧
        (∀ c (hc : c ∈ earlierChildSet C p ell a), κ ≤ (5 / 8) * (U c hc).precision) ∧
        (∀ c (hc : c ∈ earlierChildSet C p ell a), max (clockValue (U c hc).far) (U c hc).lead ≤ clock) := by
  obtain ⟨ε, κ, clock, eps0, κ0, clock0, prepare⟩ := exists_child_preparation_of_earlier_numbers a numbers
  refine ⟨ε, κ, clock, eps0, κ0, clock0, fun {P} U paid => ⟨?_, ?_, ?_⟩⟩
  · intro c hc
    obtain ⟨angle, precision, _, _⟩ := prepare c hc
    exact ⟨angle.trans (paid c hc).2.1, precision.trans (paid c hc).1⟩
  · intro c hc
    exact (prepare c hc).2.2.1.trans (mul_le_mul_of_nonneg_left (paid c hc).1 (by norm_num))
  · intro c hc
    exact (paid c hc).2.2.trans (prepare c hc).2.2.2

#print axioms exists_working_earlierUpgrades_with_numbers
#print axioms exists_working_child_controls_before

end Hilbert16.CleanRoom.Cleanup
