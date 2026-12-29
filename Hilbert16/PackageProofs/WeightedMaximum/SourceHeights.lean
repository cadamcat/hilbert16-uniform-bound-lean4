import Mathlib.Topology.Order.Compact
import Hilbert16.Blueprint.FlagCalculus.SourceRatios.Part1
/-!
# Weighted source heights on a fixed cut

For each member and each fixed weight, source escape bounds the forward
part of the source heights. The original reference scale controls the
remaining compact real interval. The finite height then pays for half
the cost of each actual source while retaining the other half as decay.
Source: 03-separation.tex:833–853,1396–1407.
-/

noncomputable section

namespace Hilbert16.PackageProofs.WeightedMaximum

open Set Filter Hilbert16.Blueprint
open scoped Topology BigOperators

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- Every permitted finite threshold is eventually ready on each member. -/
theorem eventually_ready_coupledFarThreshold (far : CoupledFarThreshold G) (i : ι) :
    ∀ᶠ u in atTop, far.threshold.Ready (A.test i).path u := by
  change ∀ᶠ u in atTop, ∀ e ∈ far.threshold.comparisons, e.2 ≤ e.1.eval (A.test i).path u
  apply (eventually_all_finite (List.finite_toSet far.threshold.comparisons)).mpr
  intro e he
  obtain ⟨t, ht, hexpr⟩ := far.expressions e he
  have hb := (A.comparisons_diverge i t ht).eventually (eventually_ge_atTop e.2)
  rw [← hexpr] at hb
  exact hb

end Hilbert16.PackageProofs.WeightedMaximum
