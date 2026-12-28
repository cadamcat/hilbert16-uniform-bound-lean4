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
import Hilbert16.CleanRoom.Calculus.PreparedTerminalEarlier
import Hilbert16.CleanRoom.Calculus.PreparedTerminalSuccessors
import Hilbert16.CleanRoom.Calculus.TerminalDonorOnTail
import Hilbert16.CleanRoom.Calculus.TerminalEarlierFold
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
structure PrefixAt (answer : P.Answer) (offset clock : ℝ)
    (Q : UniformPrefixFamily D p ell) : Prop where
  request : Q.request = P.request answer
  exact : Q.source.Exact
  anchor : ∀ i, (Q.source.family.test i).workingAnchor ≤ (Q.source.family.test i).path.anchor + offset
  control_clock : ClockValuesAtMost Q.coupling.control.far.threshold clock
  packet_clock : ClockValuesAtMost Q.coupling.coupled.bounds.threshold clock
  family_clock : ClockValuesAtMost Q.source.family.threshold 0
  admitted : ∀ h : Q.request = P.request answer, P.admits answer (h ▸ Q.source)

/-- Changing the retained index window transports the tracked data and all
its numerical allowances to the new exact coupling. -/
theorem PrefixAt.on_tail {answer : P.Answer} {offset clock : ℝ}
    {S Q : UniformPrefixFamily D p ell} (state : P.PrefixAt answer offset clock S)
    {N : ℕ} (tail : UniformPrefixTail S Q N) : P.PrefixAt answer offset clock Q := by
  have offsetQ i : (Q.source.family.test i).workingAnchor ≤ (Q.source.family.test i).path.anchor + offset := by
    rw [tail.testField (fun t => t.workingAnchor), tail.testField (fun t => t.path)]
    exact state.anchor (i + N)
  rcases S with ⟨W, S, coupling, window, listed, bound, cert⟩
  rcases Q with ⟨W', S', coupling', window', listed', bound', cert'⟩
  have req := tail.request
  dsimp only at req
  subst W'
  have source := eq_of_heq tail.source
  dsimp only at source
  subst S'
  refine ⟨state.request, S.reindexCofinal_exact _ (tendsto_add_atTop_nat N) state.exact, offsetQ,
    tail.control_threshold.symm ▸ state.control_clock, tail.bounds_threshold.symm ▸ state.packet_clock,
    state.family_clock, fun h => ?_⟩
  have request := state.request
  dsimp only at request
  subst W
  exact P.tail answer _ (state.admitted rfl) N

/-- An upgrade may use any clock budget for the already completed smaller children. -/
def EarlierAt (answer : P.Answer) (p : Fin m) (ell : Space m) (offset clock c earlier bound : ℝ) : Prop :=
  ∀ S : UniformPrefixFamily D p ell, P.PrefixAt answer offset clock S →
    ∀ U : UniformEarlierUpgrades S c,
    (∀ t (ht : t ∈ earlierChildSet C p ell c), clockValue (U t ht).far ≤ earlier) →
    ∃ (N : ℕ) (Q : UniformPrefixFamily D p ell) (W : UniformChildUpgrade Q c),
      UniformPrefixTail S Q N ∧ clockValue W.far ≤ bound

/-- Convert the clock of the successive planned donor replies into a single
allowance chosen before the family. Each donor reads only the smaller
children already established on the current tail. -/
theorem earlierFold (answer : P.Answer) (offset clock a : ℝ)
    (step : ∀ c ∈ earlierChildSet C p ell a, ∀ earlier : ℝ,
      ∃ bound : ℝ, P.EarlierAt answer p ell offset clock c earlier bound) :
    ∃ bound : ℝ, 0 ≤ bound ∧
      ∀ S : UniformPrefixFamily D p ell, P.PrefixAt answer offset clock S →
      ∃ (N : ℕ) (Q : UniformPrefixFamily D p ell) (U : UniformEarlierUpgrades Q a),
        UniformPrefixTail S Q N ∧ P.PrefixAt answer offset clock Q ∧
        ∀ c (hc : c ∈ earlierChildSet C p ell a), clockValue (U c hc).far ≤ bound := by
  classical
  let keys := (earlierChildSet_finite C p ell a).toFinset
  have key_iff c : c ∈ keys ↔ c ∈ earlierChildSet C p ell a := Set.Finite.mem_toFinset _
  let done (s : Finset ℝ) := ∃ bound : ℝ, 0 ≤ bound ∧
    ∀ S : UniformPrefixFamily D p ell, P.PrefixAt answer offset clock S →
      ∃ (N : ℕ) (Q : UniformPrefixFamily D p ell) (U : ∀ c ∈ s, UniformChildUpgrade Q c),
        UniformPrefixTail S Q N ∧ ∀ c (hc : c ∈ s), clockValue (U c hc).far ≤ bound
  let closed (s : Finset ℝ) := ∀ c ∈ s, ∀ t ∈ keys, t < c → t ∈ s
  have fold : ∀ s : Finset ℝ, s ⊆ keys → closed s → done s := by
    intro s
    induction s using Finset.induction_on_max with
    | empty =>
      exact fun _ _ => ⟨0, le_rfl, fun S _ =>
        ⟨0, S, fun c hc => (Finset.notMem_empty c hc).elim, UniformPrefixTail.refl S,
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
      obtain ⟨later, serveNew⟩ := step c ((key_iff c).mp hc) old
      refine ⟨max old later, old0.trans (le_max_left _ _), ?_⟩
      intro S state
      obtain ⟨N, Q, U, tail, bounds⟩ := serveOld S state
      have needed (t : ℝ) (ht : t ∈ earlierChildSet C p ell c) : t ∈ s := by
        have tKey : t ∈ keys := (key_iff t).mpr ⟨ht.1,
          Set.mem_Iio.mpr (lt_trans (Set.mem_Iio.mp ht.2) (Set.mem_Iio.mp ((key_iff c).mp hc).2))⟩
        exact (Finset.mem_insert.mp (down c (Finset.mem_insert_self _ _) t tKey ht.2)).resolve_left (ne_of_lt ht.2)
      obtain ⟨M, T, W, next, bound⟩ := serveNew Q (PrefixAt.on_tail P state tail) (fun t ht => U t (needed t ht))
        (fun t ht => bounds t (needed t ht))
      have restricted (t : ℝ) (ht : t ∈ s) : ∃ W' : UniformChildUpgrade T t, W'.far = (U t ht).far := by
        obtain ⟨W', _, _, h⟩ := next.upgrade (U t ht)
        exact ⟨W', h⟩
      choose former same using restricted
      let all (t : ℝ) (ht : t ∈ insert c s) : UniformChildUpgrade T t := by
        by_cases eq : t = c
        · exact eq.symm ▸ W
        · exact former t ((Finset.mem_insert.mp ht).resolve_left eq)
      refine ⟨M + N, T, all, tail.trans next, ?_⟩
      intro t ht
      dsimp [all]
      split_ifs with h
      · subst t
        exact bound.trans (le_max_right _ _)
      · rw [same]
        exact (bounds _ _).trans (le_max_left _ _)
  obtain ⟨bound, bound0, serve⟩ := fold keys (fun _ h => h) (fun _ _ _ h _ => h)
  refine ⟨bound, bound0, fun S state => ?_⟩
  obtain ⟨N, Q, U, tail, clocks⟩ := serve S state
  exact ⟨N, Q, fun c hc => U c ((key_iff c).mpr hc), tail, PrefixAt.on_tail P state tail,
    fun c hc => clocks c ((key_iff c).mpr hc)⟩

#print axioms PrefixAt.on_tail
#print axioms earlierFold

end Hilbert16.CleanRoom.JointGrowth.PreparedTerminalSuccessors
