import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagCalculus.FrameGrowthControl
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagCalculus.PreparedWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.FrameMaps.FiniteMapDomainPreparation
import Hilbert16.FrameMaps.LiteralLibraryPreparation
import Hilbert16.FramePolynomial.PreparationDomainPullbacks
import Hilbert16.FramePolynomial.PreparationDomainPullbacksDef
import Hilbert16.OwningSymbols.FiniteRequestUnion
import Hilbert16.RawPackets.Pending.AtomicResidualScalarNormalization.RoomTransport
import Hilbert16.RawPackets.Pending.AtomicResidualScalarNormalization.RoomTransportAlgebra
import Hilbert16.RawPackets.Pending.AtomicResidualScalarNormalization.RoomTransportDef
/-! # Room transport through finite map libraries

Source: 03-separation.tex:91–112; 04-calculus.tex:95–127,245–354.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.ResidualNormalization
open Set Hilbert16.Blueprint Hilbert16.FramePolynomial Hilbert16.FrameMaps
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/-- Side weights change neither ordinary boxes nor domain requirements. -/
theorem roomTransport_raiseSideWeight
    (f : PacketRequest m n k b → PacketRequest m n k b)
    (w : PacketRequest m n k b → ℝ) (hf : RoomTransport C f) :
    RoomTransport C (fun R => (f R).raiseSideWeight (w R)) := by
  obtain ⟨Y, hf⟩ := hf
  refine ⟨Y, ?_⟩
  intro K L O hold hroom hreq hpay
  exact hf K L O ((PacketRequest.growthExtension_raiseSideWeight _ _).refines.trans hold)
    hroom hreq hpay

/-- The raised source request uses the same map preparation throughout. -/
theorem roomTransport_raised_map {P Q : PacketCore Tag F n b}
    (M : PreparedPacketEvaluationMap P Q) (G : PacketRequest m n k b → ℝ)
    (hp : PreparationDomainPullbacks C M.prepare) :
    RoomTransport C (fun R => M.prepare (M.raised G R)) := by
  have h := roomTransport_raiseSideWeight M.prepare
    (fun R => M.sideNeed R (G (M.prepare R))) (roomTransport_map C P Q M hp)
  simpa only [PreparedPacketEvaluationMap.raised, M.prepare_raiseSideWeight] using h

/-- The whole old preparation and both new source branches retain the
same later room, with all intermediate ordinary requirements paid. -/
theorem roomTransport_mapExtension {P Q : PacketCore Tag F n b}
    (M : PreparedPacketEvaluationMap P Q) (G : PacketRequest m n k b → ℝ)
    (f : PacketRequest m n k b → PacketRequest m n k b)
    (refines : ∀ R : PacketRequest m n k b, R.Refines (f R))
    (hf : RoomTransport C f) (hp : PreparationDomainPullbacks C M.prepare) :
    RoomTransport C (frameMapLibraryPreparation M G f) := by
  let g := fun R => M.prepare (M.raised G R)
  have hg : RoomTransport C g := roomTransport_raised_map M G hp
  have hpg : PreparationDomainPullbacks C g := hp.raiseInput _
  have hrg : ∀ R : PacketRequest m n k b, R.Refines (g R) := fun R =>
    (PacketRequest.growthExtension_raiseSideWeight _ _).refines.trans (M.refines _)
  exact RoomTransport.union _ _ (RoomTransport.union f g hf hg)
    (RoomTransport.comp f g refines hrg hf hg hpg)

/-- Every step of the literal finite map preparation preserves complete
room transport on the original context. -/
theorem finiteMaps_extends (r : ℕ) :
    ∀ (f : PacketRequest m n k b → PacketRequest m n k b)
      (P Q : Fin r → PacketCore Tag F n b)
      (M : ∀ j, PreparedPacketEvaluationMap (P j) (Q j))
      (G : Fin r → PacketRequest m n k b → ℝ) (R : PacketRequest m n k b),
      (f R).Refines (frameFiniteMapLibraryPreparation r f P Q M G R) := by
  induction r with
  | zero => intros; exact PacketRequest.refines_refl _
  | succ r ih =>
    intro f P Q M G R
    exact (ih f _ _ _ _ R).trans
      ((OwningSymbols.unionReq_refines_left _ _).trans
        (OwningSymbols.unionReq_refines_left _ _))

theorem roomTransport_finiteMaps (r : ℕ) :
    ∀ (f : PacketRequest m n k b → PacketRequest m n k b)
      (refines : ∀ R : PacketRequest m n k b, R.Refines (f R))
      (P Q : Fin r → PacketCore Tag F n b)
      (M : ∀ j, PreparedPacketEvaluationMap (P j) (Q j))
      (G : Fin r → PacketRequest m n k b → ℝ),
      RoomTransport C f → PreparationDomainPullbacks C f →
      (∀ j, PreparationDomainPullbacks C (M j).prepare) →
      RoomTransport C (frameFiniteMapLibraryPreparation r f P Q M G) := by
  induction r with
  | zero => intros; assumption
  | succ r ih =>
    intro f refines P Q M G hf hp hM
    let preparedPrefix := frameFiniteMapLibraryPreparation r f
      (fun j => P j.castSucc) (fun j => Q j.castSucc)
      (fun j => M j.castSucc) (fun j => G j.castSucc)
    have hprefix : RoomTransport C preparedPrefix := ih f refines
      (fun j => P j.castSucc) (fun j => Q j.castSucc)
      (fun j => M j.castSucc) (fun j => G j.castSucc)
      hf hp (fun j => hM j.castSucc)
    have href : ∀ R : PacketRequest m n k b, R.Refines (preparedPrefix R) := by
      intro R
      exact (refines R).trans (finiteMaps_extends r f
        (fun j => P j.castSucc) (fun j => Q j.castSucc)
        (fun j => M j.castSucc) (fun j => G j.castSucc) R)
    exact roomTransport_mapExtension (M (Fin.last r)) (G (Fin.last r)) preparedPrefix href
      hprefix (hM (Fin.last r))

end Hilbert16.RawPackets.ResidualNormalization
