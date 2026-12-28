import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.Matching.JetLifts.UsedCalls2
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.RatioLimitSelection
import Hilbert16.RawPackets.TerminalMixedRatioRegimes
import Hilbert16.TerminalRecords.TerminalFiniteKernelRegimes
/-! # Ratio regimes from original independent terminal calls -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint
open scoped Topology

/-- The original independent admission gives a positive first clock and
a nonnegative second clock in all five terminal models.
Source: 06-additive.tex:81–103; 07-regular.tex:24–45; 08-mixed.tex:8–39. -/
theorem primitive_admitted_clock_bounds {a : ℕ} {K : ScalarKernel a}
    (model : PrimitiveCertificate K) (x : Space a) (admitted : x ∈ K.domain) :
    0 < model.clock 0 x ∧ 0 ≤ model.clock 1 x := by
  cases model with
  | additiveA S C =>
    change 0 < (C.layout x).1 ∧ 0 ≤ (C.layout x).2.1
    have h := (C.admitted x).mp admitted
    have hq : C.threshold < (C.layout x).1 := h.1
    have hQ : 4 * (C.layout x).1 < (C.layout x).2.1 := h.2.1
    constructor <;> linarith [C.threshold_large]
  | additiveB S C =>
    change 0 < (C.layout x).1 ∧ 0 ≤ (C.layout x).2.1
    have h := (C.admitted x).mp admitted
    have hq : C.threshold < (C.layout x).1 := h.1
    have hQ : 4 * (C.layout x).1 < (C.layout x).2.1 := h.2.1
    constructor <;> linarith [C.threshold_large]
  | layer S C =>
    change 0 < (C.layout x).1 ∧ 0 ≤ (0 : ℝ)
    exact ⟨C.threshold_positive.trans ((C.admitted x).mp admitted).1, le_rfl⟩
  | stable S C =>
    change 0 < (C.layout x).1 ∧ 0 ≤ (0 : ℝ)
    exact ⟨C.threshold_positive.trans ((C.admitted x).mp admitted).1, le_rfl⟩
  | mixed S C =>
    change 0 < (C.layout x).1 ∧ 0 ≤ (C.layout x).2.1
    have h := (C.admitted x).mp admitted
    exact ⟨h.1, h.2.1.le⟩

/-- A finite family of actual admitted independent calls selects all its
clock-ratio limits together. Unused calls require no admission hypothesis.
The same construction also applies to the calls of an enlarged regular graph.
Source: 11-counting.tex:724–750,838–854. -/
theorem terminal_calls_ratio_limits {D count : ℕ}
    (P : Fin count → PrimitiveCall D) (used : Finset (Fin count)) (z : ℕ → Space D)
    (admitted : ∀ j ∈ used, ∀ q, (P j).arguments (z q) ∈ (P j).primitive.kernel.domain) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ j ∈ used,
      ((∃ r : ℝ, 0 ≤ r ∧ Tendsto
          (fun q => (P j).primitive.model.clock 1 ((P j).arguments (z (σ q))) /
            (P j).primitive.model.clock 0 ((P j).arguments (z (σ q)))) atTop (𝓝 r)) ∨
        Tendsto (fun q => (P j).primitive.model.clock 1 ((P j).arguments (z (σ q))) /
          (P j).primitive.model.clock 0 ((P j).arguments (z (σ q)))) atTop atTop) := by
  classical
  let f : Fin count → ℕ → ℝ := fun j q => if j ∈ used then
    (P j).primitive.model.clock 1 ((P j).arguments (z q)) /
      (P j).primitive.model.clock 0 ((P j).arguments (z q)) else 0
  have hnonnegative (j : Fin count) (q : ℕ) : 0 ≤ f j q := by
    dsimp only [f]
    split_ifs with hj
    · have hb := primitive_admitted_clock_bounds (P j).primitive.model _ (admitted j hj q)
      exact div_nonneg hb.2 hb.1.le
    · exact le_rfl
  obtain ⟨σ, hσ, hlimit⟩ := nonnegative_ratios_common_limits f hnonnegative
  exact ⟨σ, hσ, fun j hj => by simpa only [f, if_pos hj, Function.comp_def] using hlimit j⟩

/-- The original total-zero sequence supplies admission for every used
call and hence one common ratio selection, including all mixed calls. No
ratio-limit or normalized-call service is supplied by the caller.
Source: 11-counting.tex:704–750. -/
theorem terminal_original_call_ratio_limits {a n m extra : ℕ} {S : OpenSystem a n m}
    (E : TerminalSystem S) (G : OpenSystem.Generated S extra)
    (sequence : ℕ → Space (a + n + extra)) (hzero : ∀ q, sequence q ∈ G.zeros) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ j ∈ E.usedCalls,
      ((∃ r : ℝ, 0 ≤ r ∧ Tendsto
          (fun q => (E.call j).primitive.model.clock 1
              ((E.call j).arguments (S.original extra (sequence (σ q)))) /
            (E.call j).primitive.model.clock 0
              ((E.call j).arguments (S.original extra (sequence (σ q))))) atTop (𝓝 r)) ∨
        Tendsto (fun q => (E.call j).primitive.model.clock 1
            ((E.call j).arguments (S.original extra (sequence (σ q)))) /
          (E.call j).primitive.model.clock 0
            ((E.call j).arguments (S.original extra (sequence (σ q))))) atTop atTop) :=
  terminal_calls_ratio_limits E.call E.usedCalls (fun q => S.original extra (sequence q))
    (fun j hj => Hilbert16.TerminalRecords.kernelArgumentRegular_proof E G sequence hzero j hj)

end Hilbert16.RawPackets
