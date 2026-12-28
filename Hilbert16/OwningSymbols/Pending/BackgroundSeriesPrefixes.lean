import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.IndependentDerivatives.SourceControls.BackgroundReachable
import Hilbert16.OwningSymbols.BackgroundSeries
import Hilbert16.OwningSymbols.Pending.ArithmeticDemandUnderPrefix
import Hilbert16.OwningSymbols.Pending.BackgroundRequestUnderPrefix
import Hilbert16.OwningSymbols.Pending.CoefficientTailPrefixes
import Hilbert16.OwningSymbols.Pending.RequestUnderPrefix
import Hilbert16.OwningSymbols.Pending.SeriesRequestPrefixes
import Hilbert16.OwningSymbols.PrefixLabels
import Hilbert16.OwningSymbols.TailAlgebra
import Hilbert16.OwningSymbols.TailSeries
import Hilbert16.OwningSymbols.Tails
/-! # Common zero prefixes of the actual background coefficients

Source: 03-separation.tex:62–76 and 04-calculus.tex:141–158,280–304.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint Hilbert16.IndependentDerivatives

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {i j : Fin m} {hi : i.val + 1 < m}

theorem backgroundReachableTailCoreOf_preservesRequestPrefix (node p : Fin m)
    {π : Space p.val} {μ : Space j.val}
    (root : UnderPrefix j μ (⟨p.castSucc, π⟩ : PacketLabel m)) :
    (backgroundReachableTailCoreOf C D node p π).PreservesRequestPrefix j μ := by
  intro R _ input
  obtain ⟨labels, uses, transitions⟩ := backgroundDemand_underPrefix node input root
  exact ⟨labels, uses, transitions⟩

theorem backgroundSeries_preservesZeroRequestPrefix (earlier : j ≤ i) (node : Fin m) :
    (backgroundSeries C D i hi node).PreservesZeroRequestPrefix j := by
  classical
  intro a
  simp only [backgroundSeries]
  have root := TailSeries.childRoot_underZeroPrefix (hi := hi) earlier a
  by_cases supported :
      a ∈ (C.backgroundAtlas node).tree.children true i 0 ∪ (C.backgroundAtlas node).tree.children false i 0
  · rw [ite_eq_left supported]
    exact backgroundReachableTailCoreOf_preservesRequestPrefix node (nextBand i hi) root
  · rw [ite_eq_right supported]
    exact coefTailZero_preservesRequestPrefix root

#print axioms backgroundSeries_preservesZeroRequestPrefix

end Hilbert16.OwningSymbols
