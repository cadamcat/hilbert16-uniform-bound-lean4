import Hilbert16.Blueprint.FlagGeometry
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
import Hilbert16.Separation.ClockValue
/-! # The finite schedule of selected earlier children

One cofinal family keeps all selected earlier-child upgrades. Those
children are processed in increasing order and keep the bounds of
their prescribed schedule. Source: 03-separation.tex:1053–1102,1335–1427;
04-calculus.tex:504–534.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Cleanup

open Hilbert16.Blueprint Hilbert16.Separation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m} {ell : Space m}

/-- Carry just the earlier children selected by the schedule. A child
which decays at an earlier band can be handled by its own bound. -/
theorem selected_workingEarlierUpgrades_on_tail (keys : Finset ℝ)
    (numbers : ℝ → EarlierUpgradeNumbers)
    (ready : TerminalWorkingPrefix D p ell → Prop)
    (step : ∀ a ∈ keys, ∀ P : TerminalWorkingPrefix D p ell, ready P →
      ∀ U : ∀ c ∈ keys, c < a → WorkingChildUpgrade P c,
        (∀ c (hc : c ∈ keys) (before : c < a), (numbers c).PaysWorking (U c hc before)) →
        ∃ (M : ℕ) (Q : TerminalWorkingPrefix D p ell) (up : WorkingChildUpgrade Q a),
          WorkingPrefixTail P Q M ∧ ready Q ∧ (numbers a).PaysWorking up)
    (P : TerminalWorkingPrefix D p ell) (hP : ready P) :
    ∃ (N : ℕ) (Q : TerminalWorkingPrefix D p ell) (U : ∀ c ∈ keys, WorkingChildUpgrade Q c),
      WorkingPrefixTail P Q N ∧ ready Q ∧ ∀ c (hc : c ∈ keys), (numbers c).PaysWorking (U c hc) := by
  classical
  let recipe (done : Finset ℝ) : Prop :=
    ∃ (N : ℕ) (Q : TerminalWorkingPrefix D p ell) (U : ∀ c ∈ done, WorkingChildUpgrade Q c),
      WorkingPrefixTail P Q N ∧ ready Q ∧ ∀ c (hc : c ∈ done), (numbers c).PaysWorking (U c hc)
  change recipe keys
  refine finiteEarlierChoices keys recipe ?_ ?_
  · exact ⟨0, P, fun c hc => (Finset.notMem_empty c hc).elim, WorkingPrefixTail.refl P, hP,
      fun c hc => (Finset.notMem_empty c hc).elim⟩
  · intro a done ha _ _ below former
    obtain ⟨N, Q, U, tail, hQ, hU⟩ := former
    obtain ⟨M, T, up, moved, hT, hUp⟩ := step a ha Q hQ
      (fun c hc before => U c (below c hc before)) (fun c hc before => hU c (below c hc before))
    choose kept rate angle clock lead using fun c hc => moved.upgrade (U c hc)
    let next (c : ℝ) (hc : c ∈ insert a done) : WorkingChildUpgrade T c :=
      if eq : c = a then eq.symm ▸ up else kept c ((Finset.mem_insert.mp hc).resolve_left eq)
    refine ⟨M + N, T, next, tail.trans moved, hT, ?_⟩
    intro c hc
    by_cases eq : c = a
    · subst c
      simpa only [next, dif_pos rfl] using hUp
    · have hdone := (Finset.mem_insert.mp hc).resolve_left eq
      simpa only [next, dif_neg eq, EarlierUpgradeNumbers.PaysWorking, rate c hdone, angle c hdone,
        clock c hdone, lead c hdone] using hU c hdone

/-- At fixed angles and rates, select each working clock from the
previously chosen clocks before reading any families. -/
theorem exists_selected_workingEarlierUpgrades_with_prescribed_rates (keys : Finset ℝ)
    (rate angle : ℝ → ℝ) (rate0 : ∀ c ∈ keys, 0 < rate c) (angle0 : ∀ c ∈ keys, 0 < angle c)
    (ready : TerminalWorkingPrefix D p ell → Prop)
    (step : ∀ a (ha : a ∈ keys), ∀ clock : ∀ c ∈ keys, c < a → ℝ,
      ∃ bound : ℝ, ∀ P : TerminalWorkingPrefix D p ell, ready P →
        ∀ U : ∀ c ∈ keys, c < a → WorkingChildUpgrade P c,
          (∀ c (hc : c ∈ keys) (before : c < a),
            (EarlierUpgradeNumbers.mk (rate c) (angle c) (clock c hc before) (rate0 c hc) (angle0 c hc)).PaysWorking
              (U c hc before)) →
          ∃ (M : ℕ) (Q : TerminalWorkingPrefix D p ell) (up : WorkingChildUpgrade Q a),
            WorkingPrefixTail P Q M ∧ ready Q ∧
            (EarlierUpgradeNumbers.mk (rate a) (angle a) bound (rate0 a ha) (angle0 a ha)).PaysWorking up) :
    ∃ clock : ℝ → ℝ,
      ∀ P : TerminalWorkingPrefix D p ell, ready P →
        ∃ (N : ℕ) (Q : TerminalWorkingPrefix D p ell) (U : ∀ c ∈ keys, WorkingChildUpgrade Q c),
          WorkingPrefixTail P Q N ∧ ready Q ∧ ∀ c (hc : c ∈ keys),
            (EarlierUpgradeNumbers.mk (rate c) (angle c) (clock c) (rate0 c hc) (angle0 c hc)).PaysWorking (U c hc) := by
  classical
  let recipe (done : Finset ℝ) : Prop := ∀ kept : done ⊆ keys, ∃ clock : ℝ → ℝ,
    ∀ P : TerminalWorkingPrefix D p ell, ready P →
      ∃ (N : ℕ) (Q : TerminalWorkingPrefix D p ell) (U : ∀ c ∈ done, WorkingChildUpgrade Q c),
        WorkingPrefixTail P Q N ∧ ready Q ∧ ∀ c (hc : c ∈ done),
          (EarlierUpgradeNumbers.mk (rate c) (angle c) (clock c) (rate0 c (kept hc)) (angle0 c (kept hc))).PaysWorking (U c hc)
  have all : recipe keys := by
    refine finiteEarlierChoices keys recipe ?_ ?_
    · intro _
      exact ⟨fun _ => 0, fun P hP => ⟨0, P, fun c hc => (Finset.notMem_empty c hc).elim,
        WorkingPrefixTail.refl P, hP, fun c hc => (Finset.notMem_empty c hc).elim⟩⟩
    · intro a done ha kept _ before former _
      obtain ⟨clocks, run⟩ := former kept
      obtain ⟨bound, nextStep⟩ := step a ha (fun c _ _ => clocks c)
      refine ⟨Function.update clocks a bound, ?_⟩
      intro P hP
      obtain ⟨N, Q, U, tail, hQ, hU⟩ := run P hP
      obtain ⟨M, T, up, moved, hT, hUp⟩ := nextStep Q hQ
        (fun c hc earlier => U c (before c hc earlier)) (fun c hc earlier => hU c (before c hc earlier))
      choose formerUp precision epsilon far lead using fun c hc => moved.upgrade (U c hc)
      let next (c : ℝ) (hc : c ∈ insert a done) : WorkingChildUpgrade T c :=
        if eq : c = a then eq.symm ▸ up else formerUp c ((Finset.mem_insert.mp hc).resolve_left eq)
      refine ⟨M + N, T, next, tail.trans moved, hT, ?_⟩
      intro c hc
      by_cases eq : c = a
      · subst c
        simpa only [next, dite_eq_left rfl, Function.update_self] using hUp
      · have member := (Finset.mem_insert.mp hc).resolve_left eq
        simpa only [next, dite_eq_right eq, Function.update_of_ne eq, EarlierUpgradeNumbers.PaysWorking,
          precision c member, epsilon c member, far c member, lead c member] using hU c member
  exact all Finset.Subset.rfl

/-- Choose the numerical data for an ordered finite schedule. The datum
at a key is chosen from the already selected data at its earlier keys. -/
theorem exists_selectedDonorNumbers {α : Type*} (keys : Finset ℝ) (default : α)
    (paid : ∀ a ∈ keys, (∀ c ∈ keys, c < a → α) → α → Prop)
    (step : ∀ a (ha : a ∈ keys) (earlier : ∀ c ∈ keys, c < a → α),
      ∃ value, paid a ha earlier value) :
    ∃ number : ℝ → α, ∀ a (ha : a ∈ keys), paid a ha (fun c _ _ => number c) (number a) := by
  classical
  let recipe (done : Finset ℝ) : Prop :=
    ∃ number : ℝ → α, ∀ a (ha : a ∈ done) (inKeys : a ∈ keys),
      paid a inKeys (fun c _ _ => number c) (number a)
  have all : recipe keys := by
    refine finiteEarlierChoices keys recipe ⟨fun _ => default, by simp⟩ ?_
    intro a done ha _ smaller _ previous
    obtain ⟨number, keep⟩ := previous
    obtain ⟨value, paidValue⟩ := step a ha (fun c _ _ => number c)
    refine ⟨Function.update number a value, ?_⟩
    intro c hc inKeys
    rcases Finset.mem_insert.mp hc with eq | old
    · subst c
      have same : (fun t (_ : t ∈ keys) (_ : t < a) => Function.update number a value t) =
          fun t _ _ => number t := by
        funext t _ ht
        exact Function.update_of_ne ht.ne _ _
      rw [same, Function.update_self]
      exact paidValue
    · have ca := smaller c old
      have same : (fun t (_ : t ∈ keys) (_ : t < c) => Function.update number a value t) =
          fun t _ _ => number t := by
        funext t _ ht
        exact Function.update_of_ne (ht.trans ca).ne _ _
      rw [same, Function.update_of_ne ca.ne]
      exact keep c old inKeys
  obtain ⟨number, keep⟩ := all
  exact ⟨number, fun a ha => keep a ha ha⟩

#print axioms selected_workingEarlierUpgrades_on_tail
#print axioms exists_selected_workingEarlierUpgrades_with_prescribed_rates
#print axioms exists_selectedDonorNumbers

end Hilbert16.CleanRoom.Cleanup
