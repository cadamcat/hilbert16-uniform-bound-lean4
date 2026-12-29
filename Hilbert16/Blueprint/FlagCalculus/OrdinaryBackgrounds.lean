import Hilbert16.Blueprint.FlagCalculus.Sequences
/-! # Analytic ordinary backgrounds on a saturated extension -/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

/-- Each new dependent background is an analytic function of the ordinary coordinates near
 their limit.
 Source: 02-flags.tex:25–49,115–130,180–182; 04-calculus.tex:1107–1135. -/
def FlagSaturation.OrdinaryAddedBackgrounds {m k n : ℕ} {F : FlagSignature m k}
    {O : OrdinaryFlag F n} (S : FlagSaturation O) : Prop :=
  ∃ (U : Set (Space S.ordinaryCount)),
    IsOpen U ∧ S.flag.ordinaryLimit ∈ U ∧
    ∀ i, i ∉ Set.range S.oldNode → i ∉ Set.range S.signature.freeNode →
      ∃ f : Space S.ordinaryCount → ℝ, AnalyticOnNhd ℝ f U ∧
        ∀ y ∈ S.flag.chart, (fun j => y (Fin.castAdd S.scaleCount j)) ∈ U →
          S.flag.backgroundValue i y = f (fun j => y (Fin.castAdd S.scaleCount j))

end Hilbert16.Blueprint
