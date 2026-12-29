import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.BoundedKernelReduction
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerGraphRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedConcreteSourceReduction.ConcreteMixedIntegerSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerBoundaryReduction
/-! # Bounded-second-clock mixed reduction with a concrete plan

The full composition keeps the integer source. Its graph call uses that
source library, so the concrete plan is the plan of every rewriting call.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:724–778,838–871;
04-calculus.tex:95–158.
-/

noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Metric Hilbert16.Blueprint Hilbert16.TerminalAnnuli
open scoped Topology

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} {C : MixedCertificate K S}
  {N : MixedChargeNormalization S} {sequence : ℕ → Space a}
  {ξ : Space (mixedBoundedWParameterCount S)}

private theorem mixed_integer_actual_boundary_reduction_with_librarySources
    (source : ∀ {d : ℕ} {J : ScalarKernel d} {M : PrimitiveCertificate J},
      RetestablePrimitiveLibrary M → Prop)
    (V : MixedIntegerActualCall C N sequence ξ)
    (hQ : source V.source.library)
    (full : V.FullComposition) (words : Finset (List (Fin a))) :
    ∃ R : KernelBoundaryReduction K words sequence,
      (∀ j, source (R.rewriting.call j).primitive.library) ∧
      ∀ j, Nonempty (TerminalCallSequenceRegime (R.rewriting.call j)
        (kernelBoundaryGraphSequence R)) := by
  obtain ⟨σ, hσ, op, _, _, _, _, ⟨room⟩, _, _, _, _, _, _, htail, hid, _⟩ := full
  let identity := fun x (hx : x ∈ mixedIntegerCompositeDomain C N V.fieldRoom V.source V.cut op) =>
    (hid x hx).2.2.2.2
  let rewriting := mixedIntegerKernelRewriting C N V.fieldRoom V.source V.cut op identity words
  have hproduct := (mixed_integer_actual_cut_clock_product_tendsto V).comp hσ.tendsto_atTop
  have hsmall : ∀ᶠ n in atTop,
      |(V.cut / N.clock (C.layout (sequence (σ n))).1) * (C.layout (sequence (σ n))).2.1| < 1 :=
    hproduct.abs.eventually (gt_mem_nhds (by norm_num : |(0 : ℝ)| < 1))
  have hfinite : ∀ᶠ n in atTop,
      sequence (σ n) ∈ mixedIntegerFiniteDomain C N V.fieldRoom V.source V.cut op := by
    filter_upwards [htail, hsmall] with n hn hs
    have hL := ((C.admitted _).mp hn.1.1.1.1).1
    exact ⟨hn, terminalSmallExp_regular _ _ _
      (mixedCutClockProductExpression_regular C N V.cut _ (N.clock_positive hL).ne')
      (by rwa [mixedCutClockProductExpression_eval])⟩
  obtain ⟨M, hM⟩ := eventually_atTop.mp hfinite
  have hbase (n : ℕ) : sequence (σ (n + M)) ∈
      mixedIntegerFiniteDomain C N V.fieldRoom V.source V.cut op :=
    hM (n + M) (by omega)
  let z : ℕ → Space (a + rewriting.extra) := fun n =>
    Fin.append (sequence (σ (n + M))) (rewriting.graph.branch (sequence (σ (n + M))))
  have harg (n : ℕ) : (mixedIntegerGraphCall (a := a) V.source).arguments (z n) =
      mixedIntegerCompositeArguments C N V.fieldRoom V.cut (op true) (sequence (σ (n + M))) := by
    change (mixedIntegerGraphCall V.source).arguments (Fin.append (sequence (σ (n + M)))
      (terminalExplicitBranch (mixedIntegerSourceExpressions C N V.center V.cut (op true))
        (sequence (σ (n + M))))) = _
    rw [mixedIntegerGraphCall_arguments]
    exact mixedIntegerSourceExpressions_eval C N V.fieldRoom V.cut (op true) _
      (((C.admitted _).mp (hbase n).1.1.1.1.1).1.ne')
  have hclock : Tendsto (fun n => mixedIntegerCompositeArguments C N V.fieldRoom V.cut (op true)
      (sequence (σ n)) (0 : Fin (MixedIntegerArity S))) atTop atTop := room.regime
  let k : Fin (a + rewriting.extra) := (0 : Fin (MixedIntegerArity S)).natAdd a
  have hcoord (n : ℕ) : z n k = mixedIntegerCompositeArguments C N V.fieldRoom V.cut (op true)
      (sequence (σ (n + M))) 0 := by
    change (mixedIntegerGraphCall V.source).arguments (z n) (0 : Fin (MixedIntegerArity S)) = _
    exact congrFun (harg n) (0 : Fin (MixedIntegerArity S))
  have hdiv : Tendsto (fun n => |z n k|) atTop atTop :=
    (tendsto_abs_atTop_atTop.comp (hclock.comp (tendsto_add_atTop_nat M))).congr'
      (Eventually.of_forall fun n => congrArg abs (hcoord n).symm)
  let reduction : KernelBoundaryReduction K words sequence := {
    subsequence := fun n => σ (n + M)
    strictMono := fun i j hij => hσ (Nat.add_lt_add_right hij M)
    rewriting := rewriting
    admissible := hbase
    alternative := Or.inr ⟨{ coordinate := k, diverges := hdiv }⟩ }
  let graphRoom := mixedIntegerGraphCallRoom V.source z
    (fun n => mixedIntegerCompositeArguments C N V.fieldRoom V.cut (op true) (sequence (σ n)))
    room (fun n => n + M) (tendsto_add_atTop_nat M) harg
  refine ⟨reduction, ?_, ?_⟩
  · intro j
    exact hQ
  · intro j
    change Nonempty (TerminalCallSequenceRegime (mixedIntegerGraphCall V.source) z)
    exact ⟨.large graphRoom⟩

theorem mixed_finite_second_clock_forward_reduction
    (working : (PrimitiveCertificate.mixed S C).WorkingRoom)
    (admitted : ∀ n, sequence n ∈ K.domain) (ordinaryLimit : Space a)
    (ordinaryConverges : Tendsto (fun n => (PrimitiveCertificate.mixed S C).withoutClocks
      (sequence n)) atTop (𝓝 ordinaryLimit))
    (large : Tendsto (fun n => (C.layout (sequence n)).1) atTop atTop)
    (W : ℝ) (finite : Tendsto (fun n => (C.layout (sequence n)).2.1) atTop (𝓝 W))
    (words : Finset (List (Fin a))) :
    ∃ R : KernelBoundaryReduction K words sequence,
      (∀ j, PrimitiveLibraryForwardPlanSources (R.rewriting.call j).primitive.library) ∧
      ∀ j, Nonempty (TerminalCallSequenceRegime (R.rewriting.call j)
        (kernelBoundaryGraphSequence R)) := by
  obtain ⟨rates, _, hparams, _, _⟩ := mixed_bounded_W_original_field_room C sequence admitted
    ordinaryLimit ordinaryConverges large W finite
  obtain ⟨N⟩ := mixed_charge_normalization_exists S
  have fast := mixed_bounded_W_fast_centered_field C N working sequence admitted ordinaryLimit
    ordinaryConverges large W finite
  obtain ⟨V, hQ⟩ := mixed_bounded_W_actual_source_call_forwardPlan C N sequence admitted ordinaryLimit
    ordinaryConverges large W hparams fast
  have whole := mixed_integer_actual_whole_middle V admitted rates
  have endpoints := mixed_integer_actual_endpoint_operations V working admitted large W finite whole
  exact mixed_integer_actual_boundary_reduction_with_librarySources
    (fun L => PrimitiveLibraryForwardPlanSources L) V hQ
    (mixed_integer_actual_full_composition V whole endpoints) words

end Hilbert16.RawPackets
