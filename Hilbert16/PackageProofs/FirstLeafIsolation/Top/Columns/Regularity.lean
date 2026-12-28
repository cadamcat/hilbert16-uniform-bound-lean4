import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.Root
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.WeightedMaximum.NonnegativeScale
import Hilbert16.PackageProofs.WeightedMaximum.ProxyCoercivity
/-!
# Analytic regularity of the proxy barrier on far cuts

Source: 03-separation.tex:270–294,799–817.
-/

noncomputable section

namespace Hilbert16.PackageProofs.FirstLeafIsolation.LeftColumns

open Set Filter Hilbert16.Blueprint
open Hilbert16.PackageProofs.WeightedMaximum
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- Positive real part of the proxy logarithm gives barrier differentiability
even at points of the full-domain closure, since `scale`/`logarithm` are
analytic on the closure and `0 < Re w` is slit-plane admission. This
generalizes `differentiableAt_proxy_barrier_of_log_re_pos` (which asks for
domain membership) to exactly the hypothesis `DiffContOnCl` needs. -/
theorem differentiableAt_proxy_barrier_of_log_re_pos_of_mem_closure
    (B : CoupledProxyFamily G) {i : ι} {z : ℂ}
    (hz : z ∈ closure (B.domain i)) (hpos : 0 < (B.logarithm i p z).re) :
    DifferentiableAt ℂ (B.barrier i) z := by
  have hscale (l : Fin m) (hl : p ≤ l) :=
    (B.scale_holomorphic i l hl z hz).differentiableAt
  have hlog := (B.logarithm_holomorphic i p (Or.inl le_rfl) z hz).differentiableAt
  have hslit : B.logarithm i p z ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inl hpos)
  have hden := ((hlog.clog hslit).const_mul
    ((B.narrowing i).geometry.sidePower : ℂ)).cexp
  have hsum : DifferentiableAt ℂ
      (fun w => ∑ l ∈ Finset.univ.filter (p < ·), B.scale i l w) z :=
    DifferentiableAt.fun_sum (fun l hl => hscale l (Finset.mem_filter.mp hl).2.le)
  exact ((hscale p le_rfl).sub
    (hsum.const_mul ((B.narrowing i).geometry.sideWeight : ℂ))).sub
      ((hscale p le_rfl).div hden (Complex.exp_ne_zero _))

/-- Positive real parts of the proxy logarithm on a cut closure supply both
analytic barrier obligations on that cut, including continuity on its
actual frontier. -/
theorem diffContOnCl_proxy_barrier_cut_of_log_re_pos (B : CoupledProxyFamily G)
    (i : ι) (left : ℝ)
    (hpos : ∀ z ∈ closure (B.domain i ∩ {w : ℂ | left < w.re}),
      0 < (B.logarithm i p z).re) :
    DiffContOnCl ℂ (B.barrier i) (B.domain i ∩ {w : ℂ | left < w.re}) := by
  have hdiff (z : ℂ) (hz : z ∈ closure (B.domain i ∩ {w : ℂ | left < w.re})) :=
    differentiableAt_proxy_barrier_of_log_re_pos_of_mem_closure B
      (closure_mono inter_subset_left hz) (hpos z hz)
  exact ⟨fun z hz => (hdiff z (subset_closure hz)).differentiableWithinAt,
    fun z hz => (hdiff z hz).continuousAt.continuousWithinAt⟩

/-- Coercivity puts the proxy logarithm in the right half-plane on every
sufficiently far cut, including its closure. -/
theorem eventually_proxy_barrier_regular (B : CoupledProxyFamily G) (i : ι) :
    ∃ T : ℝ, ∀ left, T ≤ left →
      DiffContOnCl ℂ (B.barrier i) (B.domain i ∩ {w : ℂ | left < w.re}) := by
  obtain ⟨T, hT⟩ := proxy_logarithm_coercive_on_closure B i p le_rfl 1
  refine ⟨T, ?_⟩
  intro left hleft
  apply diffContOnCl_proxy_barrier_cut_of_log_re_pos B i left
  intro z hz
  apply zero_lt_one.trans_le
  exact hT z (closure_mono inter_subset_left hz)
    (hleft.trans ((left_le_re_of_mem_proxy_cut_closure B hz).trans (Complex.re_le_norm z)))

end Hilbert16.PackageProofs.FirstLeafIsolation.LeftColumns
