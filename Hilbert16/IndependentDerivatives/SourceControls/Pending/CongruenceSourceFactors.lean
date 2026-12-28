import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.IndependentDerivatives.SourceControls.TailFactors
import Hilbert16.OwningSymbols.Pending.TailCongr
import Hilbert16.OwningSymbols.Tails
/-! # Source certificates for congruent tails on the supplied bounds

Source: 04-calculus.tex:101–127,356–402,407–452.
-/

noncomputable section

namespace Hilbert16.IndependentDerivatives

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.OwningSymbols

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/- The given full transformer copies constant, threshold, source precision,
reserve, and each source's count and term. Rebuild the four fields of hTB
on these identical projections; source indices, mechanisms, costs and activity
are unchanged. Its congrTransition copies the input truncation literally,
so the final equality is reflexive. No canonicality premise is needed.
-/
/-- The congruent bounds preserve both relative source factors and every
transition truncation of the same supplied full bounds.
Source: 04-calculus.tex:101–127,356–402,407–452. -/
theorem congrTailBoundsFromInput_source_controls
    {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m}
    {π : Space p.val} {g g' : Bool → LiftedFunction Tag (n + k)}
    (T : PacketTailCore C D p π g) (hp : 0 < p.val)
    (hg : ∀ sign, LiftedGermEquiv (g sign) (g' sign))
    (hind : ∀ sign, (g' sign).IndependentBefore (fun l => (F.freeNode l).val) p.val)
    (hform : ∀ sign, ∃ f : PacketFormula C, LocalPacketFormula C (g' sign) f)
    {R : PacketRequest m n k b} (hR : PrefixTailRequest p π R)
    {W : PacketRequest m n k b} (hW : (T.demand R hR).Refines W)
    {ι : Type} (A : ControlledPacketTests F b W ι)
    (E : ∀ i, PacketEvaluation C (A.test i)) (B : DifferentiatedPacketBounds A E)
    (TB : Hilbert16.OwningSymbols.TailBoundsOn (tailRequested p π R) T.atlas A E B
      (fun i => T.evaluate R hR W hW (A.test i) (E i)))
    (theta : ℝ) (hTB : TailSourceFactorOutput B TB.toTailLabelBoundsOn theta) :
    TailSourceFactorOutput B
      (congrTailBoundsFromInput T hp hg hind hform hR hW A E B TB).toTailLabelBoundsOn
      theta ∧
      ∀ t ht, ((congrTailBoundsFromInput T hp hg hind hform hR hW A E B TB).transition
        t ht).truncation = (TB.transition t ht).truncation := by
  refine ⟨⟨hTB.factor_nonnegative, hTB.common_precision, hTB.reserve_dominates, ?_⟩, fun _ _ => rfl⟩
  intro i sign j α ha word hw direction q
  exact hTB.sources_retained i sign j α ha word hw direction q

end Hilbert16.IndependentDerivatives
