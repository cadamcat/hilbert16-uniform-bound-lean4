import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.Analytic.JoinEnvelope
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.OldJoins.RateDifferences
/-!
# Eventual lower bounds for the finite family of join costs

A join cost dominates a half-exponential of its reference logarithm.
The finitely many reference logarithms diverge on the selected path.
Source: 03-separation.tex:289–294,379–411.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.OldJoins
open Set Filter Hilbert16.Blueprint Hilbert16.Separation
open Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.Analytic
open scoped Topology
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {V : PacketPathSupply C D}
  {p : Fin m} {ell : Space m}

theorem eventually_joinCost_ge (G : SelectedCoupledPrefix V p ell) (M : ℝ) :
    ∀ᶠ u in atTop, ∀ j : Fin m, M ≤ G.test.path.joinCost j u := by
  obtain ⟨far, _, hcost⟩ := exists_joinCost_reference_threshold G.coupled G.control zero_lt_one
  have hlogs (j : Fin m) : Tendsto (G.test.path.referenceLog j) atTop atTop := by
    obtain ⟨e, he, hexpr⟩ := G.family.logarithm_comparisons j
    have h := G.family.comparisons_diverge () e he
    simpa only [hexpr, RateExpression.eval] using h
  have hhalf (j : Fin m) : Tendsto (fun u => G.test.path.referenceLog j u / 2) atTop atTop :=
    (hlogs j).atTop_div_const zero_lt_two
  have hexp (j : Fin m) : ∀ᶠ u in atTop, M ≤ Real.exp (G.test.path.referenceLog j u / 2) :=
    (Real.tendsto_exp_atTop.comp (hhalf j)).eventually (eventually_ge_atTop M)
  have hall : ∀ᶠ u in atTop, ∀ j : Fin m, M ≤ Real.exp (G.test.path.referenceLog j u / 2) :=
    eventually_all.mpr hexp
  filter_upwards [hall, eventually_ready_coupledFarThreshold far (),
    eventually_gt_atTop G.test.geometry.commonStart] with u hu hr hs j
  exact (hu j).trans (by simpa using hcost () j u hr hs)

theorem abs_re_le_add_norm_sub (U W : ℂ) : |W.re| ≤ |U.re| + ‖U - W‖ := by
  have h := abs_add_le U.re (W.re - U.re)
  have h' : |W.re| ≤ |U.re| + |(W - U).re| := by simpa using h
  exact h'.trans (add_le_add_right (by simpa only [norm_sub_rev] using Complex.abs_re_le_norm (W - U)) _)

end Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.OldJoins
