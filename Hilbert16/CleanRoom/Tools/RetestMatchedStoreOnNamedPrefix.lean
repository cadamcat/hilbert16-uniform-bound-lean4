import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RetestEmbeddedStore
import Hilbert16.CleanRoom.Calculus.RetestPositive
import Hilbert16.CleanRoom.Calculus.RetestSeries
import Hilbert16.CleanRoom.Calculus.RetestStoredSeries
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.Tools.RetestBackgroundSeries
import Hilbert16.CleanRoom.Tools.RetestFormulaAfterQuietStore
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # A matched store after the extra quiet names

Source: `04-calculus.tex:223–285,1107–1137`, `05-elimination.tex:870–909`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Retention

open Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open private Hilbert16.CleanRoom.Retention.storeBoth from Hilbert16.CleanRoom.Calculus.RetestStoredSeries
open private Hilbert16.CleanRoom.Retention.newOnset from Hilbert16.CleanRoom.Calculus.RetestStoredSeries

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {E D : Endpoint source} {p : Retention E D} {sub : ℕ → ℕ}

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The actual next store advances the ordered map and preserves the
background comparison needed by the next formula. -/
theorem storeBoth_general_of_background (chron : p.Chronological sub) (bg : p.BackgroundSeries)
    (f : PacketFormula (E.d+1) E.n E.m E.k) (adm : Stage.wellFormed E.slots E.anchors f)
    (old : (E.history.packet f).isSome) (pos : ((E.history.packet f).get old).Positive)
    (can : Stage.canStore E.slots E.anchors f old) (new : (D.history.packet (p.raise f)).isSome)
    {t : ℕ → ℕ} (strict : StrictMono t)
    (clock : ∀ᶠ a in atTop, sub (a+p.newOnset chron.1 f old pos new) =
      t a + (Stage.store_tail E.slots E.anchors f old E.history.ready can).choose) :
    let q := p.storeBoth chron.1 f adm old pos can new
    q.Chronological t ∧ q.BackgroundSeries := by
  intro q
  refine ⟨p.storeBoth_general f adm old pos can new chron
    (formula_series_on_stage_of_background chron.1 bg f old new) strict clock,?_⟩
  intro i dep sign
  have oldBackgrounds := (Stage.store_restriction E.slots E.anchors f old E.history.ready can).backgroundAtlas
  let built := chron.1.retested_positive f old pos new
  have newBackgrounds :=
    (Stage.store_restriction D.slots D.anchors (p.raise f) new D.history.ready built.2.1).backgroundAtlas
  change (((Stage.store D.slots D.anchors (p.raise f) new built.2.1 0).core.backgroundAtlas (p.node i)).tree.array sign).toHahnSeries =
    p.reindexSeries (((Stage.store E.slots E.anchors f old can 0).core.backgroundAtlas i).tree.array sign).toHahnSeries
  rw [oldBackgrounds,newBackgrounds]
  exact bg i dep sign

#print axioms storeBoth_general_of_background

end Hilbert16.CleanRoom.Retention
