import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.Matching.UnboundedRecords.DivergentTerminalGraph
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.Graphs.FiniteJetGraphs
import Hilbert16.RawPacketCovers.AtomicCompiler
import Hilbert16.RawPackets.MixedForwardCohortSources
import Hilbert16.RawPackets.Pending.TerminalAtomicAssembly.AtomicNormalization.Atoms
import Hilbert16.RawPackets.Pending.TerminalAtomicAssembly.DivergentGraphSuppliers
import Hilbert16.RawPackets.Pending.TerminalAtomicAssembly.ExpressionGraphDefs
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.CallRegimeSubsequence
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExtendedCallCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExtendedCallRegimes
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.FiniteBlockLinearMaps
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.GeneralGraphFlattening
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.GraphExtensionCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ImplicitGraphCalls
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ImplicitGraphCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ImplicitGraphPullback
import Hilbert16.RawPackets.PrimitiveLibraryChartCohortSources
import Hilbert16.RawPackets.PrimitiveLibraryConcretePlanSources
import Hilbert16.RawPackets.PrimitiveLibraryForwardPlanSources
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
import Hilbert16.TerminalRecords.TerminalFiniteKernelRegimes
/-! # Atomic normalization of an actual divergent terminal graph -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint Hilbert16.RawPacketCovers
open scoped Topology

/- Compile the actual finite residual family on its original open domain.
Use the original zero sequence and local zero germs to place its anchors in the domain.
Select strict ordinary-atom limits, compose the two regular graphs, and
retain their actual call slots, sources, regimes and old zero germs. -/
private theorem terminal_atomic_normalization_with_librarySources
    (source : ∀ {arity : ℕ} {K : ScalarKernel arity} {model : PrimitiveCertificate K},
      RetestablePrimitiveLibrary model → Prop)
    {a n m extra : ℕ} {S : OpenSystem a n m}
    (G : OpenSystem.Generated S extra) (sequence : ℕ → Space (a+n+extra))
    (hzero : ∀ q, sequence q ∈ G.zeros) (T : DivergentTerminalGraph G sequence)
    (regimes : ∀ j, Nonempty (TerminalCallSequenceRegime (T.call j) (terminalGraphSequence T)))
    (charts : ∀ j, PrimitiveLibraryChartCohortSources (T.call j).primitive.library)
    (sources : ∀ j, source (T.call j).primitive.library) :
    ∃ N : NormalizedTerminalAtomicGraph G sequence,
      ∀ j, source (N.graph.call j).primitive.library := by
  classical
  obtain ⟨r, σ, hσ, B, admitted, limits, _⟩ :=
    TerminalAtomicAssembly.divergent_graph_selected_polynomial_supplier T hzero
  let d := a + n + extra
  let C := terminalImplicitGraphPullback T.graph B.graph (ContinuousLinearMap.id ℝ (Space (d + T.added)))
  let old := terminalExtensionOldProjection d T.added r
  let new := terminalExtensionNewProjection d T.added r
  let flat := terminalFlattenCoordinates d T.added r
  let call := fun j => terminalFlattenCall (TerminalAtomicAssembly.prefixCall r (T.call j))
  let atom := fun i => TerminalAtomicAssembly.mapAtom (terminalFlattenEmbedding d T.added r) (B.atom i)
  let polynomial := Fin.append B.value B.equation
  let equation := fun j => (polynomial j).terminal atom
  let domain := flat ⁻¹' B.graph.ambient ∩ old ⁻¹' B.graph.base
  have domain_open : IsOpen domain :=
    (B.graph.ambient_open.preimage flat.continuous).inter
      (B.graph.base_open.preimage old.continuous)
  have old_lift (x : Space d) : old (Fin.append x (C.branch x)) =
      Fin.append x (T.graph.branch x) :=
    terminalImplicitGraphPullback_old T.graph B.graph _ x
  have flat_lift (x : Space d) : flat (Fin.append x (C.branch x)) =
      Fin.append (Fin.append x (T.graph.branch x))
        (B.graph.branch (Fin.append x (T.graph.branch x))) := by
    change terminalFlattenCoordinates d T.added r
      (Fin.append x (Fin.append (T.graph.branch x) _)) = _
    rw [terminalFlattenCoordinates_append]
    rfl
  have flat_injective : Function.Injective flat := by
    intro z w h
    ext j
    have h' := congrFun h (Fin.cast (Nat.add_assoc d T.added r).symm j)
    rw [terminalFlattenCoordinates_eq_embedding, terminalFlattenCoordinates_eq_embedding] at h'
    change z (Fin.cast (Nat.add_assoc d T.added r)
      (Fin.cast (Nat.add_assoc d T.added r).symm j)) =
      w (Fin.cast (Nat.add_assoc d T.added r)
        (Fin.cast (Nat.add_assoc d T.added r).symm j)) at h'
    simpa using h'
  have atom_eval (z : Space (d + (T.added + r))) (i : Fin B.atomCount) :
      (atom i).eval z = (B.atom i).eval (flat z) := by
    rw [TerminalAtomicAssembly.mapAtom_eval]
    rw [← terminalFlattenCoordinates_eq_embedding]
  have atom_regular (z : Space (d + (T.added + r))) (hz : z ∈ domain) (i : Fin B.atomCount) :
      (atom i).RegularAt z := by
    apply (TerminalAtomicAssembly.mapAtom_regular _ _ _).mpr
    rw [← terminalFlattenCoordinates_eq_embedding]
    exact B.atom_regular _ hz.1 i
  have equation_eval (z : Space (d + (T.added + r))) (j : Fin (T.equationCount + r)) :
      (equation j).eval z = (polynomial j).eval (fun i => (B.atom i).eval (flat z)) := by
    rw [RealPacketPolynomial.terminal_eval]
    simp_rw [atom_eval]
  have flat_split (z : Space (d + (T.added + r))) :
      flat z = Fin.append (old z) (new z) := by
    simp only [flat, terminalFlattenCoordinates, terminalAppendCLM_apply]
    rfl
  have zero_iff (z : Space (d + (T.added + r))) (hz : z ∈ domain) :
      (∀ j, (equation j).eval z = 0) ↔
        (∀ j, (T.equation j).eval (old z) = 0) ∧ new z = B.graph.branch (old z) := by
    constructor
    · intro h
      have heq : B.graph.equation (flat z) = 0 := by
        ext i
        change B.graph.equation (flat z) i = 0
        rw [← B.equation_identity _ hz.1 i]
        have hi := h (i.natAdd T.equationCount)
        simpa only [equation_eval, polynomial, Fin.append_right] using hi
      have htie := B.graph.unique (old z) hz.2 (new z)
        (by rw [← flat_split]; exact hz.1) (by rw [← flat_split]; exact heq)
      refine ⟨?_, htie⟩
      intro i
      have hi := h (i.castAdd r)
      rw [equation_eval] at hi
      simp only [polynomial, Fin.append_left] at hi
      rw [flat_split, htie, B.value_identity _ hz.2 i] at hi
      exact hi
    · rintro ⟨h, htie⟩ j
      rw [equation_eval, flat_split, htie]
      refine Fin.addCases (fun i => ?_) (fun i => ?_) j
      · simpa only [polynomial, Fin.append_left, B.value_identity _ hz.2] using h i
      · rw [show polynomial (i.natAdd T.equationCount) = B.equation i from Fin.append_right _ _ i]
        rw [B.equation_identity _ (B.graph.tied _ hz.2).1 i, (B.graph.tied _ hz.2).2]
        rfl
  have base_admitted (q : ℕ) : sequence (T.subsequence (σ q)) ∈ C.base :=
    ⟨T.admissible (σ q), admitted q⟩
  have anchor_domain (q : ℕ) :
      Fin.append (sequence (T.subsequence (σ q)))
        (C.branch (sequence (T.subsequence (σ q)))) ∈ domain := by
    constructor
    · change flat _ ∈ B.graph.ambient
      rw [flat_lift]
      exact (B.graph.tied _ (admitted q)).1
    · change old _ ∈ B.graph.base
      rw [old_lift]
      exact admitted q
  have zero_germ (q : ℕ) : ∃ U : Set (Space (d + (T.added + r))),
      IsOpen U ∧ Fin.append (sequence (T.subsequence (σ q)))
        (C.branch (sequence (T.subsequence (σ q)))) ∈ U ∧
      ∀ z ∈ U, (z ∈ domain ∧ ∀ j, (equation j).eval z = 0) ↔
        z ∈ (fun x => Fin.append x (C.branch x)) '' (G.zeros ∩ C.base) := by
    obtain ⟨V, hV, anchorV, hVzero⟩ := T.zero_germ (σ q)
    refine ⟨domain ∩ old ⁻¹' V, domain_open.inter (hV.preimage old.continuous),
      ⟨anchor_domain q, ?_⟩, ?_⟩
    · change old _ ∈ V
      rw [old_lift]
      exact anchorV
    · intro z hz
      constructor
      · rintro ⟨hd, he⟩
        obtain ⟨hres, htie⟩ := (zero_iff z hd).mp he
        obtain ⟨x, ⟨hx, hbase⟩, hxlift⟩ := (hVzero _ hz.2).mp
          ⟨B.base_subset hd.2, hres⟩
        change Fin.append x (T.graph.branch x) = old z at hxlift
        have hcbase : x ∈ C.base := ⟨hbase, by
          change Fin.append x (T.graph.branch x) ∈ B.graph.base
          rw [hxlift]
          exact hd.2⟩
        refine ⟨x, ⟨hx, hcbase⟩, ?_⟩
        apply flat_injective
        rw [flat_lift, hxlift, flat_split, htie]
      · rintro ⟨x, ⟨hx, hbase⟩, rfl⟩
        refine ⟨hz.1, (zero_iff _ hz.1).mpr ⟨?_, ?_⟩⟩
        · have hold := (hVzero _ hz.2).mpr ⟨x, ⟨hx, hbase.1⟩, old_lift x |>.symm⟩
          exact hold.2
        · have hh := flat_lift x
          rw [flat_split, old_lift] at hh
          rw [old_lift]
          simpa only [terminal_lastBlock_append] using
            congrArg (Hilbert16.Graphs.lastBlockCLM (d + T.added) r) hh
  let U : DivergentTerminalGraph G sequence := {
    added := T.added + r
    graph := C
    subsequence := T.subsequence ∘ σ
    strictMono := T.strictMono.comp hσ
    admissible := base_admitted
    callCount := T.callCount
    call := call
    equationCount := T.equationCount + r
    equation := equation
    domain := domain
    domain_open := domain_open
    regular := fun z hz j => TerminalAtomicAssembly.polynomial_regular atom (polynomial j) z
      (atom_regular z hz)
    retains := by
      intro z hz
      have h := T.retains (old z) (B.base_subset hz.2)
      convert h using 1
      ext j
      simp [old, terminalExtensionOldProjection, Hilbert16.Graphs.firstBlockCLM]
    zero_germ := zero_germ
    coordinate := terminalExtensionOldEmbedding d T.added r T.coordinate
    diverges := by
      have h := T.diverges.comp hσ.tendsto_atTop
      convert h using 1
      funext q
      change |Fin.append (sequence (T.subsequence (σ q)))
        (C.branch (sequence (T.subsequence (σ q))))
          (terminalExtensionOldEmbedding d T.added r T.coordinate)| = _
      have hp := terminalExtensionOldEmbedding_projection
        (Fin.append (sequence (T.subsequence (σ q)))
          (C.branch (sequence (T.subsequence (σ q)))))
      exact congrArg abs (congrFun (hp.trans (old_lift _)) T.coordinate) }
  let A : Hilbert16.RawPacketCovers.TerminalAtomicPresentation U := {
    count := B.atomCount
    atom := atom
    polynomial := polynomial
    equation := fun _ => rfl
    regular := fun i z hz => atom_regular z hz i }
  refine ⟨{
    graph := U
    presentation := A
    calls := ?_
    sources := charts
    ordinary_limits := ?_ }, ?_⟩
  · intro j
    let room := Classical.choice (regimes j)
    have selected := terminalCallRegime_subsequence (T.call j) (terminalGraphSequence T)
      σ hσ.tendsto_atTop room
    exact terminalExtendedCallRegime r (T.call j) (terminalGraphSequence T ∘ σ)
      (terminalGraphSequence U) (fun q => old_lift _) selected
  · intro i
    have hlim := limits i
    dsimp only [A, atom]
    cases hi : B.atom i with
    | coordinate j => trivial
    | primitive j word => trivial
    | affineExponential c coefficient => trivial
    | ordinaryAnalytic arity op slot =>
      rw [hi] at hlim
      obtain ⟨limit, inside, converges⟩ := hlim
      refine ⟨limit, inside, ?_⟩
      convert converges using 1
      funext q j
      have h := congrFun (flat_lift (sequence (T.subsequence (σ q)))) (slot j)
      rw [terminalFlattenCoordinates_eq_embedding] at h
      exact h

  · exact sources

/-- A produced divergent graph has an atomic normalization with strict
ordinary limits. The original zero sequence pays anchor admission.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:704–789,838–879. -/
theorem terminal_atomic_normalization_of_concrete_source_graph
    {a n m extra : ℕ} {S : OpenSystem a n m}
    (G : OpenSystem.Generated S extra) (sequence : ℕ → Space (a+n+extra))
    (hzero : ∀ q, sequence q ∈ G.zeros) (T : DivergentTerminalGraph G sequence)
    (regimes : ∀ j, Nonempty (TerminalCallSequenceRegime (T.call j) (terminalGraphSequence T)))
    (sources : ∀ j, PrimitiveLibraryConcretePlanSources (T.call j).primitive.library) :
    ∃ N : NormalizedTerminalAtomicGraph G sequence,
      ∀ j, PrimitiveLibraryConcretePlanSources (N.graph.call j).primitive.library :=
  terminal_atomic_normalization_with_librarySources (fun L => PrimitiveLibraryConcretePlanSources L)
    G sequence hzero T regimes (fun j => (sources j).cohortSources) sources

/-- Normalizing the enlarged graph retains both forward and concrete plans on
the libraries of its actual flattened calls.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:838–879. -/
theorem terminal_atomic_normalization_of_forward_plan_graph
    {a n m extra : ℕ} {S : OpenSystem a n m}
    (G : OpenSystem.Generated S extra) (sequence : ℕ → Space (a+n+extra))
    (hzero : ∀ q, sequence q ∈ G.zeros) (T : DivergentTerminalGraph G sequence)
    (regimes : ∀ j, Nonempty (TerminalCallSequenceRegime (T.call j) (terminalGraphSequence T)))
    (sources : ∀ j, PrimitiveLibraryForwardPlanSources (T.call j).primitive.library) :
    ∃ N : NormalizedTerminalAtomicGraph G sequence,
      ∀ j, PrimitiveLibraryForwardPlanSources (N.graph.call j).primitive.library :=
  terminal_atomic_normalization_with_librarySources (fun L => PrimitiveLibraryForwardPlanSources L)
    G sequence hzero T regimes (fun j => (sources j).forwardCohorts.cohortSources) sources

#print axioms terminal_atomic_normalization_of_forward_plan_graph

end Hilbert16.RawPackets
