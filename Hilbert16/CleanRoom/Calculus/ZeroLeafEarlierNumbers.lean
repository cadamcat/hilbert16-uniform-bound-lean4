import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.TerminalEarlierFold
import Hilbert16.CleanRoom.Calculus.ZeroLeafEarlierFold
import Hilbert16.Separation.ClockValue
import Hilbert16.Separation.UniformFamilies
/-! # The common numbers for a finite sequence of earlier children

The common angles, decay rates and clock bounds are fixed as the
children are ordered. Each actual selected family can pass to a tail
when its next upgrade is proved.
Source: `03-separation.tex:91–112,1236–1264,1336–1354`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Cleanup

open Set Hilbert16.Blueprint Hilbert16.Separation Hilbert16.CleanRoom

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m} {ell : Space m}

/-- The numbers of the chosen upgrade of one earlier child. -/
structure EarlierUpgradeNumbers where
  precision : ℝ
  angle : ℝ
  clock : ℝ
  positive_precision : 0 < precision
  positive_angle : 0 < angle

def EarlierUpgradeNumbers.Pays (N : EarlierUpgradeNumbers)
    {P : UniformPrefixFamily D p ell} {c : ℝ} (U : UniformChildUpgrade P c) : Prop :=
  N.precision ≤ U.precision ∧ N.angle ≤ U.epsilon ∧ clockValue U.far ≤ N.clock

/-- Select the numerical data from the earlier children before asking
for any of their cofinal families. -/
theorem exists_earlierUpgrades_with_numbers (a : ℝ)
    (ready : UniformPrefixFamily D p ell → Prop)
    (step : ∀ c ∈ earlierChildSet C p ell a,
      ∀ prior : ∀ t ∈ earlierChildSet C p ell c, EarlierUpgradeNumbers,
        ∃ N : EarlierUpgradeNumbers, ∀ P : UniformPrefixFamily D p ell, ready P →
          ∀ U : UniformEarlierUpgrades P c,
          (∀ t (ht : t ∈ earlierChildSet C p ell c), (prior t ht).Pays (U t ht)) →
          ∃ (M : ℕ) (Q : UniformPrefixFamily D p ell) (V : UniformChildUpgrade Q c),
            UniformPrefixTail P Q M ∧ ready Q ∧ N.Pays V) :
    ∃ number : ∀ c ∈ earlierChildSet C p ell a, EarlierUpgradeNumbers,
      ∀ P : UniformPrefixFamily D p ell, ready P →
        ∃ (N : ℕ) (Q : UniformPrefixFamily D p ell) (U : UniformEarlierUpgrades Q a),
          UniformPrefixTail P Q N ∧ ready Q ∧
          ∀ c (hc : c ∈ earlierChildSet C p ell a), (number c hc).Pays (U c hc) := by
  classical
  let all := (earlierChildSet_finite C p ell a).toFinset
  have mem (c : ℝ) : c ∈ all ↔ c ∈ earlierChildSet C p ell a := Set.Finite.mem_toFinset _
  let recipe (done : Finset ℝ) : Prop :=
    ∃ numbers : ∀ c ∈ done, EarlierUpgradeNumbers,
      ∀ P : UniformPrefixFamily D p ell, ready P →
      ∃ (N : ℕ) (Q : UniformPrefixFamily D p ell) (U : ∀ c ∈ done, UniformChildUpgrade Q c),
        UniformPrefixTail P Q N ∧ ready Q ∧ ∀ c (hc : c ∈ done), (numbers c hc).Pays (U c hc)
  have built : recipe all := by
    refine finiteEarlierChoices all recipe ?_ ?_
    · refine ⟨fun c hc => (Finset.notMem_empty c hc).elim, ?_⟩
      intro P hP
      exact ⟨0, P, fun c hc => (Finset.notMem_empty c hc).elim, UniformPrefixTail.refl P, hP,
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
      choose kept rate angle clock using fun t ht => moved.upgrade (U t ht)
      let upgrades (t : ℝ) (ht : t ∈ insert c done) : UniformChildUpgrade T t :=
        if eq : t = c then eq.symm ▸ V else kept t ((Finset.mem_insert.mp ht).resolve_left eq)
      refine ⟨M + N, T, upgrades, tail.trans moved, hT, ?_⟩
      intro t ht
      by_cases eq : t = c
      · subst t
        simpa [new, upgrades] using hV
      · have member := (Finset.mem_insert.mp ht).resolve_left eq
        simpa [new, upgrades, eq, EarlierUpgradeNumbers.Pays, rate t member, angle t member, clock t member]
          using hU t member
  obtain ⟨numbers, build⟩ := built
  refine ⟨fun c hc => numbers c ((mem c).mpr hc), ?_⟩
  intro P hP
  obtain ⟨N, Q, U, tail, hQ, hU⟩ := build P hP
  exact ⟨N, Q, fun c hc => U c ((mem c).mpr hc), tail, hQ, fun c hc => hU c ((mem c).mpr hc)⟩

end Hilbert16.CleanRoom.Cleanup

#print axioms Hilbert16.CleanRoom.Cleanup.exists_earlierUpgrades_with_numbers
