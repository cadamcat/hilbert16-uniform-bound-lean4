import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RetestSeries
import Hilbert16.CleanRoom.Calculus.RetestStoredRight
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.Tools.RetestBackgroundSeries
import Hilbert16.CleanRoom.Tools.RetestFormulaInduction
import Hilbert16.CleanRoom.Tools.RetestFormulaLeaves
import Hilbert16.CleanRoom.Tools.RetestMonomialFull
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The retained formula after a quiet named store

Source: `04-calculus.tex:223–285,1107–1137`, `05-elimination.tex:870–909`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Retention

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {E D : Endpoint source} {p : Retention E D} {sub : ℕ → ℕ}
  {f : PacketFormula (D.d+1) D.n D.m D.k}
  (adm : Stage.wellFormed D.slots D.anchors f)
  (ok : (D.history.packet f).isSome) (pos : ((D.history.packet f).get ok).Positive)
  (can : Stage.canStore D.slots D.anchors f ok)

/-- An additional positive formula narrows the product of the retained
operands and keeps all their actual dependent background arrays. -/
theorem storeRight_backgroundSeries (bg : p.BackgroundSeries) :
    (p.storeRight f adm ok pos can).BackgroundSeries := by
  intro i dep sign
  have restriction := (Stage.store_restriction D.slots D.anchors f ok D.history.ready can).backgroundAtlas
  change (((Stage.store D.slots D.anchors f ok can 0).core.backgroundAtlas (p.node i)).tree.array sign).toHahnSeries =
    p.reindexSeries ((E.field.core.backgroundAtlas i).tree.array sign).toHahnSeries
  rw [restriction]
  exact bg i dep sign

/-- The dependent backgrounds and actual stage comparison determine
the signed arrays of every successful retained formula. -/
theorem formula_series_on_stage_of_background (same : p.SameStage sub) (background : p.BackgroundSeries)
    (g : PacketFormula (E.d+1) E.n E.m E.k) (old : (E.history.packet g).isSome)
    (new : (D.history.packet (p.raise g)).isSome) :
    ∀ sign, (((D.history.packet (p.raise g)).get new).core.tree.array sign).toHahnSeries =
      p.reindexSeries (((E.history.packet g).get old).core.tree.array sign).toHahnSeries := by
  have laws := p.formulaSeriesLeaves_of_background_monomial background (by
    intro C C' oldCut newCut γ sign
    apply p.taylorTree_retained γ _ sign
    intro i dep s
    rw [oldCut.backgroundAtlas,newCut.backgroundAtlas]
    exact background i dep s)
  exact p.formula_series_on_stage same laws g old new

/-- An earlier quiet store does not change either signed array of a
subsequent retained calculation, even when the common product shrinks. -/
theorem formula_series_after_quiet_store (same : p.SameStage sub) (background : p.BackgroundSeries)
    (g : PacketFormula (E.d+1) E.n E.m E.k) (old : (E.history.packet g).isSome) :
    let Y := rightStored f adm ok pos can
    let q := p.storeRight f adm ok pos can
    ∀ (new : (Y.history.packet (q.raise g)).isSome) sign,
      (((Y.history.packet (q.raise g)).get new).core.tree.array sign).toHahnSeries =
        q.reindexSeries (((E.history.packet g).get old).core.tree.array sign).toHahnSeries := by
  intro Y q new
  have shared := p.storeRight_sameStage f adm ok pos can same
  have bg := storeRight_backgroundSeries adm ok pos can background
  exact formula_series_on_stage_of_background shared bg g old new

#print axioms storeRight_backgroundSeries
#print axioms formula_series_on_stage_of_background
#print axioms formula_series_after_quiet_store

end Hilbert16.CleanRoom.Retention
