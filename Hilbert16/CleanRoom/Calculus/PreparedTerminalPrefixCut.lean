import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ClockValues
import Hilbert16.CleanRoom.Calculus.PreparedTerminalSuccessors
import Hilbert16.CleanRoom.Calculus.TerminalUpgradeAtWorkingCut
import Hilbert16.CleanRoom.Calculus.TerminalWorkingPrefix
import Hilbert16.CleanRoom.Calculus.TerminalWorkingTail
import Hilbert16.CleanRoom.Tools.JointLawSelectedCofinalFamily
import Hilbert16.Separation.ClockValue
import Hilbert16.Separation.SuccessorFamilies
import Hilbert16.Separation.UniformFamilies
/-! # The earlier-child fold on a common prepared tail

Source: `03-separation.tex:1065–1116,1211–1287,1335–1427`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.PreparedTerminalSuccessors

open Filter Set Hilbert16.Blueprint Hilbert16.Separation
open scoped Topology BigOperators

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} (P : PreparedTerminalSuccessors D)

variable {p : Fin m} {ell : Space m}

/-- The state used by the next tracked reply. Its fixed room contains the
compact set of the ordinary strips. -/
structure WorkingPrefixAt (answer : P.Answer) (clock : ℝ)
    (Q : TerminalWorkingPrefix D p ell) : Prop where
  request : Q.request = P.request answer
  exact : Q.source.Exact
  listed : ∃ t ∈ Q.source.family.threshold.comparisons, t.1 = RateExpression.sinceAnchor
  control_clock : ClockValuesAtMost Q.coupling.control.far.threshold clock
  packet_clock : ClockValuesAtMost Q.coupling.coupled.bounds.threshold clock
  family_clock : ClockValuesAtMost Q.source.family.threshold 0
  admitted : ∀ h : Q.request = P.request answer, P.admits answer (h ▸ Q.source)

/-- Changing the retained index window transports the tracked data and all
its numerical allowances to the new exact coupling. -/
theorem WorkingPrefixAt.on_tail {answer : P.Answer} {clock : ℝ}
    {S Q : TerminalWorkingPrefix D p ell} (state : P.WorkingPrefixAt answer clock S)
    {N : ℕ} (tail : WorkingPrefixTail S Q N) : P.WorkingPrefixAt answer clock Q := by
  rcases S with ⟨W, S, coupling, window, cert⟩
  rcases Q with ⟨W', S', coupling', window', cert'⟩
  have req := tail.request
  dsimp only at req
  subst W'
  have source := eq_of_heq tail.source
  dsimp only at source
  subst S'
  refine ⟨state.request, S.reindexCofinal_exact _ (tendsto_add_atTop_nat N) state.exact, state.listed,
    tail.control_threshold.symm ▸ state.control_clock, tail.bounds_threshold.symm ▸ state.packet_clock,
    state.family_clock, fun h => ?_⟩
  have request := state.request
  dsimp only at request
  subst W
  exact P.tail answer _ (state.admitted rfl) N

/-- An upgrade may use any clock budget for the already completed smaller children. -/
def EarlierAtWorkingCut (answer : P.Answer) (p : Fin m) (ell : Space m) (clock c earlier bound : ℝ) : Prop :=
  ∀ S : TerminalWorkingPrefix D p ell, P.WorkingPrefixAt answer clock S →
    ∀ U : WorkingEarlierUpgrades S c,
    (∀ t (ht : t ∈ earlierChildSet C p ell c), max (clockValue (U t ht).far) (U t ht).lead ≤ earlier) →
    ∃ (N : ℕ) (Q : TerminalWorkingPrefix D p ell) (W : WorkingChildUpgrade Q c),
      WorkingPrefixTail S Q N ∧ max (clockValue W.far) W.lead ≤ bound

/-- Complete the earlier siblings of a selected prefix in increasing order.
The admission condition need only persist under an exact cofinal tail. -/
theorem earlierFoldOn (ready : TerminalWorkingPrefix D p ell → Prop)
    (onTail : ∀ {S Q : TerminalWorkingPrefix D p ell} {N}, ready S → WorkingPrefixTail S Q N → ready Q)
    (a : ℝ)
    (step : ∀ c ∈ earlierChildSet C p ell a, ∀ earlier : ℝ, 0 ≤ earlier →
      ∃ bound : ℝ, ∀ S : TerminalWorkingPrefix D p ell, ready S →
        ∀ U : WorkingEarlierUpgrades S c,
        (∀ t (ht : t ∈ earlierChildSet C p ell c), max (clockValue (U t ht).far) (U t ht).lead ≤ earlier) →
        ∃ (N : ℕ) (Q : TerminalWorkingPrefix D p ell) (W : WorkingChildUpgrade Q c),
          WorkingPrefixTail S Q N ∧ max (clockValue W.far) W.lead ≤ bound) :
    ∃ bound : ℝ, 0 ≤ bound ∧
      ∀ S : TerminalWorkingPrefix D p ell, ready S →
      ∃ (N : ℕ) (Q : TerminalWorkingPrefix D p ell) (U : WorkingEarlierUpgrades Q a),
        WorkingPrefixTail S Q N ∧ ready Q ∧
        ∀ c (hc : c ∈ earlierChildSet C p ell a), max (clockValue (U c hc).far) (U c hc).lead ≤ bound := by
  classical
  let keys := (earlierChildSet_finite C p ell a).toFinset
  have key_iff c : c ∈ keys ↔ c ∈ earlierChildSet C p ell a := Set.Finite.mem_toFinset _
  let done (s : Finset ℝ) := ∃ bound : ℝ, 0 ≤ bound ∧
    ∀ S : TerminalWorkingPrefix D p ell, ready S →
      ∃ (N : ℕ) (Q : TerminalWorkingPrefix D p ell) (U : ∀ c ∈ s, WorkingChildUpgrade Q c),
        WorkingPrefixTail S Q N ∧ ∀ c (hc : c ∈ s), max (clockValue (U c hc).far) (U c hc).lead ≤ bound
  let closed (s : Finset ℝ) := ∀ c ∈ s, ∀ t ∈ keys, t < c → t ∈ s
  have fold : ∀ s : Finset ℝ, s ⊆ keys → closed s → done s := by
    intro s
    induction s using Finset.induction_on_max with
    | empty =>
      exact fun _ _ => ⟨0, le_rfl, fun S _ =>
        ⟨0, S, fun c hc => (Finset.notMem_empty c hc).elim, WorkingPrefixTail.refl S,
          fun c hc => (Finset.notMem_empty c hc).elim⟩⟩
    | insert c s before ih =>
      intro subset down
      have hc : c ∈ keys := subset (Finset.mem_insert_self _ _)
      have smallSubset : s ⊆ keys := fun _ h => subset (Finset.mem_insert_of_mem h)
      have smallDown : closed s := by
        intro x hx t ht htx
        have mem := down x (Finset.mem_insert_of_mem hx) t ht htx
        rcases Finset.mem_insert.mp mem with rfl | inOld
        · exact ((before x hx).asymm htx).elim
        · exact inOld
      obtain ⟨old, old0, serveOld⟩ := ih smallSubset smallDown
      obtain ⟨later, serveNew⟩ := step c ((key_iff c).mp hc) old old0
      refine ⟨max old later, old0.trans (le_max_left _ _), ?_⟩
      intro S state
      obtain ⟨N, Q, U, tail, bounds⟩ := serveOld S state
      have needed (t : ℝ) (ht : t ∈ earlierChildSet C p ell c) : t ∈ s := by
        have tKey : t ∈ keys := (key_iff t).mpr ⟨ht.1,
          Set.mem_Iio.mpr (lt_trans (Set.mem_Iio.mp ht.2) (Set.mem_Iio.mp ((key_iff c).mp hc).2))⟩
        exact (Finset.mem_insert.mp (down c (Finset.mem_insert_self _ _) t tKey ht.2)).resolve_left (ne_of_lt ht.2)
      obtain ⟨M, T, W, next, bound⟩ := serveNew Q (onTail state tail) (fun t ht => U t (needed t ht))
        (fun t ht => bounds t (needed t ht))
      have restricted (t : ℝ) (ht : t ∈ s) : ∃ W' : WorkingChildUpgrade T t, W'.far = (U t ht).far ∧ W'.lead = (U t ht).lead := by
        obtain ⟨W', _, _, far, lead⟩ := next.upgrade (U t ht)
        exact ⟨W', far, lead⟩
      choose former same lead using restricted
      let all (t : ℝ) (ht : t ∈ insert c s) : WorkingChildUpgrade T t := by
        by_cases eq : t = c
        · exact eq.symm ▸ W
        · exact former t ((Finset.mem_insert.mp ht).resolve_left eq)
      refine ⟨M + N, T, all, tail.trans next, ?_⟩
      intro t ht
      dsimp [all]
      split_ifs with h
      · subst t
        exact bound.trans (le_max_right _ _)
      · rw [same, lead]
        exact (bounds _ _).trans (le_max_left _ _)
  obtain ⟨bound, bound0, serve⟩ := fold keys (fun _ h => h) (fun _ _ _ h _ => h)
  refine ⟨bound, bound0, fun S state => ?_⟩
  obtain ⟨N, Q, U, tail, clocks⟩ := serve S state
  exact ⟨N, Q, fun c hc => U c ((key_iff c).mpr hc), tail, onTail state tail,
    fun c hc => clocks c ((key_iff c).mpr hc)⟩

/-- Convert the clock of the successive planned donor replies into a single
allowance chosen before the family. Each donor reads only the smaller
children already established on the current tail. -/
theorem earlierFoldAtWorkingCut (answer : P.Answer) (clock a : ℝ)
    (step : ∀ c ∈ earlierChildSet C p ell a, ∀ earlier : ℝ, 0 ≤ earlier →
      ∃ bound : ℝ, P.EarlierAtWorkingCut answer p ell clock c earlier bound) :
    ∃ bound : ℝ, 0 ≤ bound ∧
      ∀ S : TerminalWorkingPrefix D p ell, P.WorkingPrefixAt answer clock S →
      ∃ (N : ℕ) (Q : TerminalWorkingPrefix D p ell) (U : WorkingEarlierUpgrades Q a),
        WorkingPrefixTail S Q N ∧ P.WorkingPrefixAt answer clock Q ∧
        ∀ c (hc : c ∈ earlierChildSet C p ell a), max (clockValue (U c hc).far) (U c hc).lead ≤ bound := by
  exact earlierFoldOn (P.WorkingPrefixAt answer clock) (fun state tail => WorkingPrefixAt.on_tail P state tail) a step

#print axioms earlierFoldOn
#print axioms WorkingPrefixAt.on_tail
#print axioms earlierFoldAtWorkingCut

end Hilbert16.CleanRoom.JointGrowth.PreparedTerminalSuccessors
