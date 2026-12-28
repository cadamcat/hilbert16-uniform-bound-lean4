import Hilbert16.Blueprint.FlagCalculus.TailBoundsData
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagCalculus.UnitSourceBounds
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
/-! # Estimates on a simultaneous safe column

Source: 03-separation.tex:91–112,149–172,1380–1392 and 04-calculus.tex:46–77,101–104.
-/

noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {W : PacketRequest m n k b} {C : PacketCore Tag F n b} {T : PacketTest F n b W}

/-- The chosen column and the part of its preceding collar that must be
estimated with it. The length constant is that of the packet family.
Source: 03-separation.tex:149–172 and 04-calculus.tex:46–77. -/
def ColumnPoint (T : PacketTest F n b W) (u : ℝ) (sign : Bool) (j : Fin m) (z : ℂ) : Prop :=
  z.re = u ∨ ∃ _hj : 0 < j.val,
    T.path.scale j u / Real.rpow (T.path.referenceLog j u) (T.geometry.sidePower + 3) <
      T.path.enteringExceptional j ∧
    z ∈ (T.geometry.room sign ⟨j.val - 1, by omega⟩).collar ∧
    |T.path.referenceLog ⟨j.val - 1, by omega⟩ z.re -
      T.path.referenceLog ⟨j.val - 1, by omega⟩ u| ≤
        W.collarWindowConstant * Real.log (2 + T.path.enteringExceptional j)

/-- Read the main factor on its actual occurrence on the given column.
Source: 03-separation.tex:149–172 and 04-calculus.tex:95–109. -/
theorem columnPoint_raw {E : PacketEvaluation C T} {H : RateThreshold m} {K u : ℝ}
    (col : SafeColumn E H K u) (sign : Bool) (j : Fin m) (α : Space j.val)
    (word : List (ComplexDerivativeSlot (n+k))) (hw : word ∈ W.derivatives)
    {z : ℂ} (hz : z ∈ (T.geometry.room sign j).belowSide)
    (time : T.InWindow H z.re) (used : T.MainDemandAt W sign ⟨j.castSucc, α⟩ z)
    (point : ColumnPoint T u sign j z) :
    logPlusNorm ((E.raw sign ⟨j.castSucc, α⟩).jet word z) ≤
      K * ((T.geometry.determination sign j).scale j z).re := by
  rcases point with eq | ⟨hj, exc, collar, win⟩
  · exact col.growth sign j α word hw z hz eq time used
  · exact col.entering sign j hj α exc word hw z collar hz.1 time used win

/-- The selected background occurrence has the same column and collar window.
Source: 03-separation.tex:149–172 and 04-calculus.tex:95–109,141–158. -/
theorem columnPoint_background {E : PacketEvaluation C T} {H : RateThreshold m} {K u : ℝ}
    (col : SafeColumn E H K u) (sign : Bool) (j : Fin m) (α : Space j.val) (l : Fin m)
    (listed : RequestedBackgroundLabel W sign j α l)
    (word : List (ComplexDerivativeSlot (n+k))) (hw : word ∈ W.derivatives)
    {z : ℂ} (hz : z ∈ (T.geometry.room sign j).belowSide)
    (time : T.InWindow H z.re) (used : T.BackgroundDemandAt W l sign ⟨j.castSucc, α⟩ z)
    (point : ColumnPoint T u sign j z) :
    logPlusNorm ((E.backgroundRaw l sign ⟨j.castSucc, α⟩).jet word z) ≤
      K * ((T.geometry.determination sign j).scale j z).re := by
  rcases point with eq | ⟨hj, exc, collar, win⟩
  · exact col.background_growth sign j α l listed word hw z hz eq time used
  · exact col.background_entering sign j hj α l listed exc word hw z collar hz.1 time used win

/-- The column estimate of a tail on its own request window. Only points
where the factor occurs are tested. Source: 03-separation.tex:149–172,1380–1392
and 04-calculus.tex:46–77,95–109,245–313. -/
def TailColumnBound {S : PacketRequest m n k b} {V : PacketAtlas Tag F n b}
    {E : PacketEvaluation C T} (L : TailEvalOn S V E) (H : RateThreshold m) (K u : ℝ) : Prop :=
  ∀ sign (j : Fin m) α, ∀ word ∈ S.derivatives,
    ∀ z ∈ (T.onTail S L.room).mainRegion S H sign j α, ColumnPoint T u sign j z →
      logPlusNorm ((L.raw sign ⟨j.castSucc, α⟩).jet word z) ≤
        K * ((T.geometry.determination sign j).scale j z).re

/-- A more restrictive comparison threshold and a larger constant retain
the same estimate. Source: 03-separation.tex:91–112,149–172. -/
theorem TailColumnBound.mono {S : PacketRequest m n k b} {V : PacketAtlas Tag F n b}
    {E : PacketEvaluation C T} {L : TailEvalOn S V E}
    {H H' : RateThreshold m} {K K' u : ℝ} (h : TailColumnBound L H K u)
    (ready : ∀ t, H'.Ready T.path t → H.Ready T.path t) (le : K ≤ K') :
    TailColumnBound L H' K' u := by
  intro sign j α word hw z hz point
  exact (h sign j α word hw z ⟨⟨hz.1.1, hz.1.2.1, ready _ hz.1.2.2⟩, hz.2⟩ point).trans
    (mul_le_mul_of_nonneg_right le ((T.onTail S L.room).geometry.scale_re_positive le_rfl hz.1.1.1).le)

end Hilbert16.OwningSymbols
