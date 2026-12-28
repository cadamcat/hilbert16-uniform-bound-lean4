import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.IdentityBoundsTransport
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Tools.RetestCanonicalCoefficientAlgebra
import Hilbert16.IndependentDerivatives.Pending.PacketTail
import Hilbert16.IndependentDerivatives.SourceControls.MonomialSubtreeCore
import Hilbert16.OwningSymbols.Pending.OpenTailRequestedFloor
import Hilbert16.OwningSymbols.Pending.PreparedSubtreeTail
import Hilbert16.OwningSymbols.Pending.RestrictedAtlas
import Hilbert16.OwningSymbols.Pending.TailRequestedItemFits
import Hilbert16.OwningSymbols.PrefixLabels
import Hilbert16.OwningSymbols.TailDemandWords
import Hilbert16.OwningSymbols.Tails
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # Canonical operational tails of the original raw children -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.OwningSymbols
open Set Filter Classical Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.IndependentDerivatives
open private packetRaw_local_formula from Hilbert16.IndependentDerivatives.Pending.PacketTail
open private restrictedArray_coeff from Hilbert16.OwningSymbols.Pending.RestrictedAtlas

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  (C : PacketCore Tag F n b) (D : PacketData C)

/-- The actual literal subtree of the original packet at a proper
prefix. All preparation uses the identity packet map. -/
def originalSubtreeCore (p : Fin m) (hp : 0 < p.val) (π : Space p.val) :
    PacketTailCore C D p π (fun sign => C.raw sign ⟨p.castSucc,π⟩) :=
  preparedSubtreeTailCoreOf C D (PreparedPacketEvaluationMap.identity C)
    (identityDomainsStable C) p hp π (fun _ x => x)
    (fun sign α _ _ => ⟨.atom (.raw sign α),packetRaw_local_formula C sign α⟩) rfl
    (PreparedBoundsTransport.identity C) (fun _ _ h => h)
    ⟨ItemDomainLists.empty,fun _ _ h => tailRequested_itemFits C p π h⟩
    (tailRequested_open_floor C C.labelDomains_open p π) (fun _ => rfl)

/-- The identity preparation of an original subtree keeps the asked words. -/
theorem originalSubtreeCore_readsWords (p : Fin m) (hp : 0 < p.val) (π : Space p.val) :
    TailDemandReadsWords (originalSubtreeCore C D p hp π) :=
  fun _ _ subset => subset

/-- The literal subtree retains the original full signed coefficients
exactly at its prescribed prefix. -/
theorem originalSubtreeCore_coeff (p : Fin m) (hp : 0 < p.val) (π : Space p.val)
    (sign : Bool) (ν : Hilbert16.Retest.FlagExponent m) :
    ((originalSubtreeCore C D p hp π).atlas.tree.array sign).coeff ν =
      if ∀ (j : Fin m) (hj : j.val < p.val), exponentCoordinates m ν j = π ⟨j.val,hj⟩ then
        (C.tree.array sign).coeff ν else 0 := by
  exact restrictedArray_coeff C.toPacketAtlas p π sign ν

/-- Both independent derivative orders are retained in the preparation. -/
theorem originalSubtreeCore_keeps (p : Fin m) (hp : 0 < p.val) (π : Space p.val) :
    (originalSubtreeCore C D p hp π).KeepsOrders := fun _ _ => ⟨rfl,rfl⟩

#print axioms originalSubtreeCore
#print axioms originalSubtreeCore_coeff

end Hilbert16.OwningSymbols
