import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Matching.UnboundedRecords.DivergentTerminalGraph
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPacketCovers.AtomicCompiler
import Hilbert16.RawPackets.TerminalGraphAnchors
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
/-! # Recovery through the local zero germs of an enlarged graph -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.RawPackets

open Set Filter Hilbert16.Blueprint Hilbert16.RawPacketCovers
open scoped Topology

variable {a n m extra s k r : ℕ} {S : OpenSystem a n m}
  {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
  {T : DivergentTerminalGraph G sequence} (A : TerminalAtomicPresentation T)
  {F : FlagSignature s k} {b : Space r} (C : RealFlagCoordinates F r b)
  (map : Space (r + k) → Space ((a + n + extra) + T.added))

/-- The independent real chart is an open product. -/
theorem realFlagCoordinates_domain_open : IsOpen C.domain := by
  exact (C.ordinary_open.preimage (continuous_pi fun _ => continuous_apply _)).inter
    (C.free_open.preimage (continuous_pi fun _ => continuous_apply _))

/-- Pulling back the strict terminal domain selects open neighborhoods of all
admitted reference anchors. No common neighborhood radius is required.
Source: 11-counting.tex:670–702,911–923. -/
theorem terminalGraph_selected_neighborhoods
    (hmap : ContinuousOn map C.domain) (φ : ℕ → ℕ)
    (hhit : ∀ q, map (C.reference q) = terminalGraphSequence T (φ q))
    (hzero : ∀ q, sequence q ∈ G.zeros) :
    IsOpen (C.domain ∩ map ⁻¹' T.domain) ∧
      ∀ q, C.reference q ∈ C.domain ∩ map ⁻¹' T.domain := by
  refine ⟨hmap.isOpen_inter_preimage (realFlagCoordinates_domain_open C) T.domain_open,
    fun q => ⟨⟨C.reference_ordinary q, C.reference_free q⟩, ?_⟩⟩
  change map (C.reference q) ∈ T.domain
  rw [hhit]
  exact Hilbert16.RawPackets.DivergentTerminalGraph.anchor_mem_domain_of_zero_sequence
    T hzero _

/-- A local inverse of the enlarged chart descends to the original tuple on
the residual zero set. The exact zero germ at each anchor supplies the graph
identity there, so the inverse can be evaluated on the original tuple and
its selected branch.
Source: 11-counting.tex:670–702,911–923. -/
theorem terminalGraph_local_free_recovery
    (hmap : ContinuousOn map C.domain) (φ : ℕ → ℕ)
    (hhit : ∀ q, map (C.reference q) = terminalGraphSequence T (φ q))
    (retained : Fin k)
    (inverse : ℕ → Space ((a + n + extra) + T.added) → ℝ)
    (hinverse : ∀ q, ∀ᶠ x in 𝓝 (C.reference q), x ∈ C.domain →
      inverse q (map x) = x (Fin.natAdd r retained)) :
    ∀ q, ∀ᶠ x in 𝓝 (C.reference q), x ∈ C.domain → map x ∈ T.domain →
      (∀ j, (A.polynomial j).eval (fun i => (A.atom i).eval (map x)) = 0) →
        inverse q (Fin.append (fun j => map x (Fin.castAdd T.added j))
          (T.graph.branch (fun j => map x (Fin.castAdd T.added j)))) =
            x (Fin.natAdd r retained) := by
  intro q
  obtain ⟨U, hopen, hanchor, hgerm⟩ := T.zero_germ (φ q)
  have hreference : C.reference q ∈ C.domain :=
    ⟨C.reference_ordinary q, C.reference_free q⟩
  have hcontinuous : ContinuousAt map (C.reference q) :=
    (hmap _ hreference).continuousAt
      ((realFlagCoordinates_domain_open C).mem_nhds hreference)
  have hU : ∀ᶠ x in 𝓝 (C.reference q), map x ∈ U :=
    hcontinuous (hopen.mem_nhds (by rwa [hhit]))
  filter_upwards [hU, hinverse q] with x hx hinv hdomain htarget hzero
  have hequations : ∀ j, (T.equation j).eval (map x) = 0 := by
    intro j
    rw [A.equation j, RealPacketPolynomial.terminal_eval]
    exact hzero j
  obtain ⟨u, _, hu⟩ := (hgerm _ hx).mp ⟨htarget, hequations⟩
  change Fin.append u (T.graph.branch u) = map x at hu
  have hold : (fun j => map x (Fin.castAdd T.added j)) = u := by
    funext j
    rw [← hu]
    exact Fin.append_left _ _ _
  rw [hold, hu]
  exact hinv hdomain

/-- Local injectivity of the real coordinate changes supplies the recovery
functions on original tuples. The inverse choices and neighborhoods are made
separately for each anchor.
Source: 02-flags.tex:109–133; 11-counting.tex:670–702,911–923. -/
theorem terminalGraph_recovery_of_local_injective
    (hmap : ContinuousOn map C.domain) (φ : ℕ → ℕ)
    (hhit : ∀ q, map (C.reference q) = terminalGraphSequence T (φ q))
    (retained : Fin k)
    (hlocal : ∀ q, ∃ V : Set (Space (r + k)), V ∈ 𝓝 (C.reference q) ∧ InjOn map V) :
    ∃ recover : ℕ → Space (a + n + extra) → ℝ,
      ∀ q, ∀ᶠ x in 𝓝 (C.reference q), x ∈ C.domain → map x ∈ T.domain →
        (∀ j, (A.polynomial j).eval (fun i => (A.atom i).eval (map x)) = 0) →
          recover q (fun j => map x (Fin.castAdd T.added j)) =
            x (Fin.natAdd r retained) := by
  classical
  choose V hV hinj using hlocal
  let inverse : ℕ → Space ((a + n + extra) + T.added) → ℝ :=
    fun q z => Function.invFunOn map (V q) z (Fin.natAdd r retained)
  refine ⟨fun q u => inverse q (Fin.append u (T.graph.branch u)),
    terminalGraph_local_free_recovery A C map hmap φ hhit retained inverse ?_⟩
  intro q
  filter_upwards [hV q] with x hx _
  exact congrArg (fun y => y (Fin.natAdd r retained))
    ((hinj q).leftInvOn_invFunOn hx)

end Hilbert16.RawPackets
