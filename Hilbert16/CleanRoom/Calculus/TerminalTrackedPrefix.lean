import Hilbert16.Blueprint.Controls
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
import Hilbert16.CleanRoom.Calculus.TerminalDonorOnTail
import Hilbert16.CleanRoom.Calculus.TerminalEarlierFold
import Hilbert16.CleanRoom.Calculus.TerminalTrackedEarlier
import Hilbert16.CleanRoom.Calculus.TrackedHistories
import Hilbert16.CleanRoom.Calculus.TrackedTests
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawSelectedCofinalFamily
import Hilbert16.Separation.ClockValue
import Hilbert16.Separation.SuccessorFamilies
import Hilbert16.Separation.UniformFamilies
/-! # The tracked prefix data preserved by cofinal restriction

The next answer reads the ordinary strips, marks, and numerical clocks
of the exact selected history. A cofinal restriction keeps all these
inputs. Source: `03-separation.tex:91–112,142–172,1211–1287,1335–1427`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Separation Filter Set
open JointGrowth
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {near : Set (ComplexSpace n)}
  {growth : PacketRequest m n k b → ℝ} {D : PacketData C} {p : Fin m} {ell : Space m}

/-- The state used by the next tracked reply. Its fixed room contains the
compact set of the ordinary strips. -/
structure TrackedPrefixAt (V : ServedChart C) (near : Set (ComplexSpace n))
    (growth : PacketRequest m n k b → ℝ) (O : OrdinaryRoom n b) (R : PacketRequest m n k b)
    (offset clock : ℝ) (P : UniformPrefixFamily D p ell) : Prop where
  request : P.request = R
  exact : P.source.Exact
  anchor : ∀ i, (P.source.family.test i).workingAnchor ≤ (P.source.family.test i).path.anchor + offset
  control_clock : ClockValuesAtMost P.coupling.control.far.threshold clock
  packet_clock : ClockValuesAtMost P.coupling.coupled.bounds.threshold clock
  family_clock : ClockValuesAtMost P.source.family.threshold 0
  marked : TrackedFamily V near growth P.source.family P.source.evaluation
  strips : ∃ (strip : StripTests n b ℕ) (box : Set (ComplexSpace n)),
    Tracked V near P.source.family strip box ∧ box ⊆ O.larger

/-- Changing the retained index window transports the tracked data and all
its numerical allowances to the new exact coupling. -/
theorem TrackedPrefixAt.on_tail {O : OrdinaryRoom n b} {R : PacketRequest m n k b} {offset clock : ℝ}
    {P Q : UniformPrefixFamily D p ell} (state : TrackedPrefixAt V near growth O R offset clock P)
    {N : ℕ} (tail : UniformPrefixTail P Q N) : TrackedPrefixAt V near growth O R offset clock Q := by
  have offsetQ i : (Q.source.family.test i).workingAnchor ≤ (Q.source.family.test i).path.anchor + offset := by
    rw [tail.testField (fun t => t.workingAnchor), tail.testField (fun t => t.path)]
    exact state.anchor (i + N)
  rcases P with ⟨W, S, coupling, window, listed, bound, cert⟩
  rcases Q with ⟨W', S', coupling', window', listed', bound', cert'⟩
  have req := tail.request
  dsimp only at req
  subst W'
  have source := eq_of_heq tail.source
  dsimp only at source
  subst S'
  obtain ⟨strip, box, tracked, contain⟩ := state.strips
  exact ⟨state.request, S.reindexCofinal_exact _ (tendsto_add_atTop_nat N) state.exact, offsetQ,
    tail.control_threshold.symm ▸ state.control_clock, tail.bounds_threshold.symm ▸ state.packet_clock,
    state.family_clock, state.marked.reindex _, ⟨strip.reindex _, box, tracked.reindex _, contain⟩⟩

/-- An upgrade may use any clock budget for the already completed smaller children. -/
def PreparedEarlierUpgrade (V : ServedChart C) (near : Set (ComplexSpace n))
    (growth : PacketRequest m n k b → ℝ) (O : OrdinaryRoom n b) (R : PacketRequest m n k b)
    (D : PacketData C) (p : Fin m) (ell : Space m) (offset clock c earlier bound : ℝ) : Prop :=
  ∀ P : UniformPrefixFamily D p ell, TrackedPrefixAt V near growth O R offset clock P →
    ∀ U : UniformEarlierUpgrades P c,
    (∀ t (ht : t ∈ earlierChildSet C p ell c), clockValue (U t ht).far ≤ earlier) →
    ∃ (N : ℕ) (Q : UniformPrefixFamily D p ell) (W : UniformChildUpgrade Q c),
      UniformPrefixTail P Q N ∧ clockValue W.far ≤ bound

/-- Convert the clock of the successive planned donor replies into a single
allowance chosen before the family. Each donor reads only the smaller
children already established on the current tail. -/
theorem prepareEarlierUpgrades (O : OrdinaryRoom n b) (R : PacketRequest m n k b) (offset clock a : ℝ)
    (step : ∀ c ∈ earlierChildSet C p ell a, ∀ earlier : ℝ,
      ∃ bound : ℝ, PreparedEarlierUpgrade V near growth O R D p ell offset clock c earlier bound) :
    ∃ bound : ℝ, 0 ≤ bound ∧
      ∀ P : UniformPrefixFamily D p ell, TrackedPrefixAt V near growth O R offset clock P →
      ∃ (N : ℕ) (Q : UniformPrefixFamily D p ell) (U : UniformEarlierUpgrades Q a),
        UniformPrefixTail P Q N ∧ TrackedPrefixAt V near growth O R offset clock Q ∧
        ∀ c (hc : c ∈ earlierChildSet C p ell a), clockValue (U c hc).far ≤ bound := by
  classical
  let keys := (earlierChildSet_finite C p ell a).toFinset
  have key_iff c : c ∈ keys ↔ c ∈ earlierChildSet C p ell a := Set.Finite.mem_toFinset _
  let done (s : Finset ℝ) := ∃ bound : ℝ, 0 ≤ bound ∧
    ∀ P : UniformPrefixFamily D p ell, TrackedPrefixAt V near growth O R offset clock P →
      ∃ (N : ℕ) (Q : UniformPrefixFamily D p ell) (U : ∀ c ∈ s, UniformChildUpgrade Q c),
        UniformPrefixTail P Q N ∧ ∀ c (hc : c ∈ s), clockValue (U c hc).far ≤ bound
  let closed (s : Finset ℝ) := ∀ c ∈ s, ∀ t ∈ keys, t < c → t ∈ s
  have fold : ∀ s : Finset ℝ, s ⊆ keys → closed s → done s := by
    intro s
    induction s using Finset.induction_on_max with
    | empty =>
      exact fun _ _ => ⟨0, le_rfl, fun P _ =>
        ⟨0, P, fun c hc => (Finset.notMem_empty c hc).elim, UniformPrefixTail.refl P,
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
      intro P state
      obtain ⟨N, Q, U, tail, bounds⟩ := serveOld P state
      have needed (t : ℝ) (ht : t ∈ earlierChildSet C p ell c) : t ∈ s := by
        have tKey : t ∈ keys := (key_iff t).mpr ⟨ht.1,
          Set.mem_Iio.mpr (lt_trans (Set.mem_Iio.mp ht.2) (Set.mem_Iio.mp ((key_iff c).mp hc).2))⟩
        exact (Finset.mem_insert.mp (down c (Finset.mem_insert_self _ _) t tKey ht.2)).resolve_left (ne_of_lt ht.2)
      obtain ⟨M, T, W, next, bound⟩ := serveNew Q (state.on_tail tail) (fun t ht => U t (needed t ht))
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
  refine ⟨bound, bound0, fun P state => ?_⟩
  obtain ⟨N, Q, U, tail, clocks⟩ := serve P state
  exact ⟨N, Q, fun c hc => U c ((key_iff c).mpr hc), tail, state.on_tail tail,
    fun c hc => clocks c ((key_iff c).mpr hc)⟩

#print axioms TrackedPrefixAt.on_tail
#print axioms prepareEarlierUpgrades

end Hilbert16.CleanRoom
