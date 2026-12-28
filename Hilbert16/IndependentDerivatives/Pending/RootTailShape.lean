import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FixedZeroItems
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.IndependentDerivatives.EvalSpec
import Hilbert16.IndependentDerivatives.RootPreparation
import Hilbert16.IndependentDerivatives.RootRequest
import Hilbert16.OwningSymbols.FiniteRequestUnion
import Hilbert16.OwningSymbols.Tails
/-! # The derivative's growth transport and preparation read only the shape -/

noncomputable section

namespace Hilbert16.IndependentDerivatives

open Hilbert16.Blueprint Hilbert16.OwningSymbols

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Requests of one shape have guarded parts of one shape: the guarded part filters the domain uses
by a predicate on each use alone, adds the fixed zero labels, and keeps the other fields. -/
private theorem rootTail_guardedPart_sameShape {L L' : PacketRequest m n k b}
    (h : L.SameGrowthShape L') : (guardedPart L).SameGrowthShape (guardedPart L') := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  unfold PacketRequest.SameGrowthShape guardedPart
  simp only [h1, h2, h3, h4, and_self]

/-- A union of two pairs of requests of the given shapes has the union shape. -/
private theorem rootTail_unionReq_sameShape {X X' Y Y' : PacketRequest m n k b}
    (hX : X.SameGrowthShape X') (hY : Y.SameGrowthShape Y') :
    (unionReq X Y).SameGrowthShape (unionReq X' Y') := by
  obtain ⟨a1, a2, a3, a4⟩ := hX
  obtain ⟨c1, c2, c3, c4⟩ := hY
  unfold PacketRequest.SameGrowthShape unionReq
  simp only [a1, a2, a3, a4, c1, c2, c3, c4, and_self]

/-- The growth transport and the preparation of the derivative read only the shape of the request.
Source: 03-separation.tex:93–103; 04-calculus.tex:101–127,245–313,356–402. -/
theorem rootTail_shape {C : PacketCore Tag F n b} {D : PacketData C} (hm : 0 < m)
    {g : Bool → LiftedFunction Tag (n + k)} (T : PacketTailCore C D ⟨0, hm⟩ 0 g)
    (L L' : PacketRequest m n k b) (h : L.SameGrowthShape L') :
    (∀ K, derivGrowthConst hm T L K = derivGrowthConst hm T L' K) ∧
      (rootPrepare hm T L).SameGrowthShape (rootPrepare hm T L') := by
  refine ⟨fun K => ?_, ?_⟩
  · unfold derivGrowthConst
    rw [T.growth_sameShape _ _ (rootTail_guardedPart_sameShape h) K]
  · unfold rootPrepare
    exact rootTail_unionReq_sameShape h
      (T.demand_sameShape _ _ _ _ (rootTail_guardedPart_sameShape h))

end Hilbert16.IndependentDerivatives
