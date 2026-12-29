import Hilbert16.CleanRoom.Calculus.TerminalWorkingPrefix
import Hilbert16.CleanRoom.Calculus.ZeroLeafChildNumbers
import Hilbert16.CleanRoom.Calculus.TerminalWorkingTail
/-! # The finite earlier-child choices at working cuts

The common angles, decay rates and leads are fixed for the ordered
earlier children before their actual histories are selected.
Source: `03-separation.tex:91–112,1236–1264,1336–1354`.
-/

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

end Hilbert16.CleanRoom.Cleanup
