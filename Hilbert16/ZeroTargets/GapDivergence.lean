import Mathlib.Analysis.SpecialFunctions.Exp
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
/-
Zero subtrees: reference-log gaps diverge along test paths.

Mathematical names only. The finite-request gap comparisons name the
difference of two reference logarithms as a threshold expression, and
every threshold comparison diverges on each family member. Hence earlier
minus later reference logs tend to infinity: later scales are little-o of
earlier ones, absorbing fixed multiples in the growth transfer. Source:
03-separation.tex:1335–1407; gap use in 1236–1264.
-/
namespace Hilbert16.ZeroTargets

open Set Filter
open scoped Topology
open Hilbert16.Blueprint

/-- Later path scales are little-o of earlier ones on a single geometry path. -/
theorem geomPathScale_ratio_tendsto_zero {m k : ℕ} {F : FlagSignature m k}
    {P : FreePath F} (G : AngularGeometry P) {j l : Fin m} (h : j < l) :
    Tendsto (fun u => P.scale l u / P.scale j u) atTop (𝓝 0) := by
  have hgap := G.gap_diverges j l h
  have hexp : ∀ u, P.scale l u / P.scale j u
      = Real.exp (-(P.referenceLog j u - P.referenceLog l u)) := by
    intro u
    show Real.exp (P.referenceLog l u) / Real.exp (P.referenceLog j u) = _
    rw [div_eq_mul_inv, ← Real.exp_neg, ← Real.exp_add]
    congr 1
    ring
  have heq : (fun u => P.scale l u / P.scale j u)
      = Real.exp ∘ (fun u => -(P.referenceLog j u - P.referenceLog l u)) :=
    funext hexp
  rw [heq]
  apply Real.tendsto_exp_atBot.comp
  rw [← tendsto_neg_atTop_iff]
  simpa using hgap

/-- Later geometry-path scales are small multiples of earlier ones. -/
theorem geomPathScale_multiplied_littleo {m k : ℕ} {F : FlagSignature m k}
    {P : FreePath F} (G : AngularGeometry P)
    {j l : Fin m} (h : j < l) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ u in atTop, P.scale l u ≤ δ * P.scale j u := by
  have hratio := geomPathScale_ratio_tendsto_zero G h
  have hev : ∀ᶠ u in atTop, P.scale l u / P.scale j u < δ :=
    hratio.eventually (eventually_lt_nhds hδ)
  filter_upwards [hev] with u hlt
  have hpos : 0 < P.scale j u := by
    show 0 < Real.exp _
    exact Real.exp_pos _
  exact le_of_lt ((div_lt_iff₀ hpos).mp hlt)

end Hilbert16.ZeroTargets
