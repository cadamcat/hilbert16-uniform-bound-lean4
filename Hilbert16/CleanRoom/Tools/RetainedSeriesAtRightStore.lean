import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RetestSeries
import Hilbert16.CleanRoom.Calculus.RetestStoredRight
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.Operations
import Hilbert16.CleanRoom.RetainedOrder
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.Tools.RetainedMonomialAfterStore
import Hilbert16.FlagSequences.ExponentTransport
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The formal arrays after appending a scalar name

Appending a name on the same coordinate chart changes the slot order
embedding while keeping the flags and the ordinary coefficient germs.
Source: `04-calculus.tex:1121–1133`, `05-elimination.tex:870–909`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Retention

open Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.FlagSequences
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {B : PacketRegimeWitness P.core}
  {source : RootCertificate P B} {E D : Endpoint source}

private theorem reflexive_scale (γ : Space E.m) :
    extendScaleCoefficient (Retention.identity E).node γ = γ := by
  funext j
  have keeps : (Retention.identity E).node j = j := rfl
  simpa only [keeps] using extendScaleCoefficient_old (Retention.identity E).node γ j

private theorem reflexive_exponent (x : Retest.FlagExponent E.m) :
    raiseExponent (Retention.identity E).node x = x := by
  rw [raiseExponent, reflexive_scale, exponentOfCoordinates_coordinates]

private theorem reflexive_coefficient (z : ComplexOrdinaryGerm E.b) :
    (Retention.identity E).coefficientPullback z = z := by
  apply Subtype.ext
  rw [coefficientPullback_val]
  change ((Quotient.out z.val : Space E.n → ℂ) : Germ (𝓝 E.b) ℂ) = z.val
  exact Quotient.out_eq z.val

/-- The unchanged coordinate chart keeps each Hahn coefficient. -/
theorem reindexSeries_identity
    (x : HahnSeries (Retest.FlagExponent E.m) (ComplexOrdinaryGerm E.b)) :
    (Retention.identity E).reindexSeries x = x := by
  apply HahnSeries.ext
  funext ν
  have h := (Retention.identity E).reindexSeries_retained x ν
  simpa only [reflexive_exponent, reflexive_coefficient] using h

/-- A new stored name retains the two coordinate embeddings that act
on the signed Taylor arrays. -/
theorem reindexSeries_storeRight (p : Retention E D)
    (f : PacketFormula (D.d+1) D.n D.m D.k)
    (admitted : Stage.wellFormed D.slots D.anchors f)
    (ok : (D.history.packet f).isSome) (pos : ((D.history.packet f).get ok).Positive)
    (can : Stage.canStore D.slots D.anchors f ok)
    (x : HahnSeries (Retest.FlagExponent E.m) (ComplexOrdinaryGerm E.b)) :
    (p.storeRight f admitted ok pos can).reindexSeries x = p.reindexSeries x := rfl

/-- Storing a name at the start keeps the underlying formal series at
every retained operand. -/
theorem reindexSeries_after_local_store
    (f : PacketFormula (E.d+1) E.n E.m E.k)
    (admitted : Stage.wellFormed E.slots E.anchors f)
    (ok : (E.history.packet f).isSome) (pos : ((E.history.packet f).get ok).Positive)
    (can : Stage.canStore E.slots E.anchors f ok)
    (x : HahnSeries (Retest.FlagExponent E.m) (ComplexOrdinaryGerm E.b)) :
    ((Retention.identity E).storeRight f admitted ok pos can).reindexSeries x = x :=
  (reindexSeries_storeRight _ f admitted ok pos can x).trans (reindexSeries_identity x)

/-- Exponentials on the actual rooms before and after the store have
identical series at the retained coordinates. -/
theorem exponential_after_local_store
    (f : PacketFormula (E.d+1) E.n E.m E.k)
    (admitted : Stage.wellFormed E.slots E.anchors f)
    (ok : (E.history.packet f).isSome) (pos : ((E.history.packet f).get ok).Positive)
    (can : Stage.canStore E.slots E.anchors f ok)
    {C C' U U' : PacketCore E.Tag E.F E.n E.b}
    (oldRoom : PacketRestriction E.field.core C)
    (newRoom : PacketRestriction (rightStored f admitted ok pos can).field.core C')
    (γ : Space E.m) (old : Calculation.exponential C γ U)
    (new : Calculation.exponential C'
      (extendScaleCoefficient ((Retention.identity E).storeRight f admitted ok pos can).node γ) U')
    (sign : Bool) :
    (U'.tree.array sign).toHahnSeries =
      ((Retention.identity E).storeRight f admitted ok pos can).reindexSeries
        (U.tree.array sign).toHahnSeries := by
  have restricted : PacketRestriction E.field.core (rightStored f admitted ok pos can).field.core :=
    Stage.store_restriction E.slots E.anchors f ok E.history.ready can
  have new' : Calculation.exponential C' γ U' := by
    change Calculation.exponential C' (extendScaleCoefficient (Retention.identity E).node γ) U' at new
    rwa [reflexive_scale] at new
  rw [reindexSeries_after_local_store]
  have background := oldRoom.backgroundAtlas.trans
    (restricted.backgroundAtlas.symm.trans newRoom.backgroundAtlas.symm)
  rw [Calculation.exponential_same_background background γ old new']

#print axioms reindexSeries_identity
#print axioms reindexSeries_storeRight
#print axioms reindexSeries_after_local_store
#print axioms exponential_after_local_store

end Hilbert16.CleanRoom.Retention
