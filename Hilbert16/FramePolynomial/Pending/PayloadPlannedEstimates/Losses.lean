import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.FramePolynomial.CutoffCore
import Hilbert16.FramePolynomial.GuardedCore
import Hilbert16.FramePolynomial.ItemGuardCopy
import Hilbert16.FramePolynomial.PayloadCore
import Hilbert16.FramePolynomial.Pending.PayloadPlannedEstimates.Atoms
import Hilbert16.FramePolynomial.Pending.PayloadPlannedEstimates.Bounds
/-! # Payload numerical source-loss estimates

Source: 03-separation.tex:91–112,174–205;
04-calculus.tex:46–77,95–127,245–313,407–452.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.FramePolynomial.PayloadPlannedEstimates
open Hilbert16.Blueprint Hilbert16.PacketCalculus
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {s : ℕ}

theorem numerical_copy_cost_large {C : PacketCore Tag F n b} (A : PacketTuple C s) (p : PacketPolynomial s) (Z : ItemDomainLists m n b)
    {R : PacketRequest m n k b} {ι : Type} {T : ControlledPacketTests F b R ι}
    {E : ∀ i, PacketEvaluation (framePolyCore A p) (T.test i)}
    {U : UniformPacketBounds T E} {D : FixedSourceLossData T E U}
    {epsilon K : ℝ} {H : RateThreshold m}
    (B : NumericalSourceLossBounds T E U D epsilon K H) :
    ∀ (s : PacketSourceIndex (payloadUniformBounds A p Z U)) z, z ∈ s.active →
    H.Ready (T.test s.member).path z.re → 1 ≤ epsilon * s.term.cost z :=
  ItemGuard.numerical_copy_cost_large (framePolyGuardedCore A p) (framePolyPayloadLists A p Z) (ItemGuard.numericalLoss (framePolyCore A p) (framePolyInitialSourceDomains A p) B)

theorem numerical_copy_cutoff_raw_loss {C : PacketCore Tag F n b} (A : PacketTuple C s) (p : PacketPolynomial s) (Z : ItemDomainLists m n b)
    {R : PacketRequest m n k b} {ι : Type} {T : ControlledPacketTests F b R ι}
    {E : ∀ i, PacketEvaluation (framePolyCore A p) (T.test i)}
    {U : UniformPacketBounds T E} {D : FixedSourceLossData T E U}
    {epsilon K : ℝ} {H : RateThreshold m}
    (B : NumericalSourceLossBounds T E U D epsilon K H) :
    ∀ (s : PacketSourceIndex (payloadUniformBounds A p Z U)),
    s.term.mechanism.joinIndex = none → ∀ sign α,
    ∀ word ∈ R.derivatives, ∀ z ∈ s.active, H.Ready (T.test s.member).path z.re →
    (T.test s.member).MainLossDemandAt R sign α z → z ∈ ((fun i => payloadEvaluation A p Z (E i)) s.member).lossDomain sign α →
      logPlusNorm ((((fun i => payloadEvaluation A p Z (E i)) s.member).raw sign α).jet word z) ≤
        epsilon * s.term.cost z + K :=
  ItemGuard.numerical_copy_cutoff_raw_loss (framePolyGuardedCore A p) (framePolyPayloadLists A p Z) (ItemGuard.numericalLoss (framePolyCore A p) (framePolyInitialSourceDomains A p) B)

theorem numerical_copy_cutoff_background_raw_loss {C : PacketCore Tag F n b} (A : PacketTuple C s) (p : PacketPolynomial s) (Z : ItemDomainLists m n b)
    {R : PacketRequest m n k b} {ι : Type} {T : ControlledPacketTests F b R ι}
    {E : ∀ i, PacketEvaluation (framePolyCore A p) (T.test i)}
    {U : UniformPacketBounds T E} {D : FixedSourceLossData T E U}
    {epsilon K : ℝ} {H : RateThreshold m}
    (B : NumericalSourceLossBounds T E U D epsilon K H) :
    ∀ (s : PacketSourceIndex (payloadUniformBounds A p Z U)),
    s.term.mechanism.joinIndex = none → ∀ sign (j : Fin m) (α : Space j.val) l,
    RequestedBackgroundLabel R sign j α l → ∀ word ∈ R.derivatives, ∀ z ∈ s.active, H.Ready (T.test s.member).path z.re →
    (T.test s.member).BackgroundDemandAt R l sign ⟨j.castSucc, α⟩ z →
    z ∈ ((fun i => payloadEvaluation A p Z (E i)) s.member).backgroundRawDomain l sign ⟨j.castSucc, α⟩ →
      logPlusNorm ((((fun i => payloadEvaluation A p Z (E i)) s.member).backgroundRaw l sign ⟨j.castSucc, α⟩).jet word z) ≤
        epsilon * s.term.cost z + K :=
  ItemGuard.numerical_copy_cutoff_background_raw_loss (framePolyGuardedCore A p) (framePolyPayloadLists A p Z) (ItemGuard.numericalLoss (framePolyCore A p) (framePolyInitialSourceDomains A p) B)

theorem numerical_copy_cutoff_background_loss {C : PacketCore Tag F n b} (A : PacketTuple C s) (p : PacketPolynomial s) (Z : ItemDomainLists m n b)
    {R : PacketRequest m n k b} {ι : Type} {T : ControlledPacketTests F b R ι}
    {E : ∀ i, PacketEvaluation (framePolyCore A p) (T.test i)}
    {U : UniformPacketBounds T E} {D : FixedSourceLossData T E U}
    {epsilon K : ℝ} {H : RateThreshold m}
    (B : NumericalSourceLossBounds T E U D epsilon K H) :
    ∀ (s : PacketSourceIndex (payloadUniformBounds A p Z U)),
    s.term.mechanism.joinIndex = none → ∀ l word, word ∈ R.derivatives →
    ∀ z ∈ s.active, H.Ready (T.test s.member).path z.re →
      logPlusNorm ((((fun i => payloadEvaluation A p Z (E i)) s.member).background s.sign s.band l).jet word z) ≤
        epsilon * s.term.cost z + K :=
  ItemGuard.numerical_copy_cutoff_background_loss (framePolyGuardedCore A p) (framePolyPayloadLists A p Z) (ItemGuard.numericalLoss (framePolyCore A p) (framePolyInitialSourceDomains A p) B)

theorem numerical_copy_cutoff_rule_loss {C : PacketCore Tag F n b} (A : PacketTuple C s) (p : PacketPolynomial s) (Z : ItemDomainLists m n b)
    {R : PacketRequest m n k b} {ι : Type} {T : ControlledPacketTests F b R ι}
    {E : ∀ i, PacketEvaluation (framePolyCore A p) (T.test i)}
    {U : UniformPacketBounds T E} {D : FixedSourceLossData T E U}
    {epsilon K : ℝ} {H : RateThreshold m}
    (B : NumericalSourceLossBounds T E U D epsilon K H) :
    ∀ (s : PacketSourceIndex (payloadUniformBounds A p Z U)),
    ∀ c r hr hd hl cos hc,
      s.term.mechanism = SourceMechanism.cutoff c r hr hd hl cos hc →
      ∀ word ∈ R.derivatives, ∀ z ∈ s.active, H.Ready (T.test s.member).path z.re →
        logPlusNorm ((((fun i => payloadEvaluation A p Z (E i)) s.member).cutoff c).jet word z) ≤
          epsilon * s.term.cost z + K :=
  ItemGuard.numerical_copy_cutoff_rule_loss (framePolyGuardedCore A p) (framePolyPayloadLists A p Z) (ItemGuard.numericalLoss (framePolyCore A p) (framePolyInitialSourceDomains A p) B)

theorem numerical_copy_cutoff_normalization_loss {C : PacketCore Tag F n b} (A : PacketTuple C s) (p : PacketPolynomial s) (Z : ItemDomainLists m n b)
    {R : PacketRequest m n k b} {ι : Type} {T : ControlledPacketTests F b R ι}
    {E : ∀ i, PacketEvaluation (framePolyCore A p) (T.test i)}
    {U : UniformPacketBounds T E} {D : FixedSourceLossData T E U}
    {epsilon K : ℝ} {H : RateThreshold m}
    (B : NumericalSourceLossBounds T E U D epsilon K H) :
    ∀ (s : PacketSourceIndex (payloadUniformBounds A p Z U)),
    s.term.mechanism.joinIndex = none → ∀ r (hr : r ∈ R.normalizations), r.band = s.band →
    ∀ word ∈ R.derivatives, ∀ z ∈ s.active, H.Ready (T.test s.member).path z.re →
      logPlusNorm (((payloadFixedLossData A p Z D).normalization s.member s.sign r hr).jet word z) ≤
        epsilon * s.term.cost z + K :=
  ItemGuard.numerical_copy_cutoff_normalization_loss (framePolyGuardedCore A p) (framePolyPayloadLists A p Z) (ItemGuard.numericalLoss (framePolyCore A p) (framePolyInitialSourceDomains A p) B)

theorem numerical_copy_cutoff_scale_loss {C : PacketCore Tag F n b} (A : PacketTuple C s) (p : PacketPolynomial s) (Z : ItemDomainLists m n b)
    {R : PacketRequest m n k b} {ι : Type} {T : ControlledPacketTests F b R ι}
    {E : ∀ i, PacketEvaluation (framePolyCore A p) (T.test i)}
    {U : UniformPacketBounds T E} {D : FixedSourceLossData T E U}
    {epsilon K : ℝ} {H : RateThreshold m}
    (B : NumericalSourceLossBounds T E U D epsilon K H) :
    ∀ (s : PacketSourceIndex (payloadUniformBounds A p Z U)),
    s.term.mechanism.joinIndex = none → ∀ sign (j l : Fin m), j ≤ l → ∀ z ∈ s.active, H.Ready (T.test s.member).path z.re →
    z ∈ ((T.test s.member).geometry.room sign j).domain →
      |(((T.test s.member).geometry.determination sign j).scale l z).re| +
          logPlusNorm (((T.test s.member).geometry.determination sign j).scale l z) ≤
        epsilon * s.term.cost z + K :=
  ItemGuard.numerical_copy_cutoff_scale_loss (framePolyGuardedCore A p) (framePolyPayloadLists A p Z) (ItemGuard.numericalLoss (framePolyCore A p) (framePolyInitialSourceDomains A p) B)

theorem numerical_copy_join_normalization_loss {C : PacketCore Tag F n b} (A : PacketTuple C s) (p : PacketPolynomial s) (Z : ItemDomainLists m n b)
    {R : PacketRequest m n k b} {ι : Type} {T : ControlledPacketTests F b R ι}
    {E : ∀ i, PacketEvaluation (framePolyCore A p) (T.test i)}
    {U : UniformPacketBounds T E} {D : FixedSourceLossData T E U}
    {epsilon K : ℝ} {H : RateThreshold m}
    (B : NumericalSourceLossBounds T E U D epsilon K H) :
    ∀ (s : PacketSourceIndex (payloadUniformBounds A p Z U)) j,
    s.term.mechanism.joinIndex = some j → ∀ r (hr : r ∈ R.normalizations), r.band = j →
    ∀ word ∈ R.derivatives, ∀ z ∈ s.active, H.Ready (T.test s.member).path z.re →
      z ∈ ((T.test s.member).geometry.room s.sign j).collar →
      logPlusNorm (((payloadFixedLossData A p Z D).normalization s.member s.sign r hr).jet word z) ≤
        (payloadFixedLossData A p Z D).joinWeight * (((T.test s.member).geometry.determination s.sign j).scale j z).re +
          epsilon * (T.test s.member).path.joinCost j z.re + K :=
  ItemGuard.numerical_copy_join_normalization_loss (framePolyGuardedCore A p) (framePolyPayloadLists A p Z) (ItemGuard.numericalLoss (framePolyCore A p) (framePolyInitialSourceDomains A p) B)

theorem numerical_copy_later_join_normalization_loss {C : PacketCore Tag F n b} (A : PacketTuple C s) (p : PacketPolynomial s) (Z : ItemDomainLists m n b)
    {R : PacketRequest m n k b} {ι : Type} {T : ControlledPacketTests F b R ι}
    {E : ∀ i, PacketEvaluation (framePolyCore A p) (T.test i)}
    {U : UniformPacketBounds T E} {D : FixedSourceLossData T E U}
    {epsilon K : ℝ} {H : RateThreshold m}
    (B : NumericalSourceLossBounds T E U D epsilon K H) :
    ∀ (s : PacketSourceIndex (payloadUniformBounds A p Z U)) j,
    s.term.mechanism.joinIndex = some j → ∀ r (hr : r ∈ R.normalizations), j < r.band →
    ∀ word ∈ R.derivatives, ∀ z ∈ s.active, H.Ready (T.test s.member).path z.re →
      z ∈ ((T.test s.member).geometry.room s.sign r.band).domain →
      logPlusNorm (((payloadFixedLossData A p Z D).normalization s.member s.sign r hr).jet word z) ≤
        epsilon * (T.test s.member).path.joinCost j z.re + K :=
  ItemGuard.numerical_copy_later_join_normalization_loss (framePolyGuardedCore A p) (framePolyPayloadLists A p Z) (ItemGuard.numericalLoss (framePolyCore A p) (framePolyInitialSourceDomains A p) B)

theorem numerical_copy_join_factor_loss {C : PacketCore Tag F n b} (A : PacketTuple C s) (p : PacketPolynomial s) (Z : ItemDomainLists m n b)
    {R : PacketRequest m n k b} {ι : Type} {T : ControlledPacketTests F b R ι}
    {E : ∀ i, PacketEvaluation (framePolyCore A p) (T.test i)}
    {U : UniformPacketBounds T E} {D : FixedSourceLossData T E U}
    {epsilon K : ℝ} {H : RateThreshold m}
    (B : NumericalSourceLossBounds T E U D epsilon K H) :
    ∀ (s : PacketSourceIndex (payloadUniformBounds A p Z U)) j,
    s.term.mechanism.joinIndex = some j → ∀ z ∈ s.active, H.Ready (T.test s.member).path z.re →
      JoinFactorsBoundedAt T (fun i => payloadEvaluation A p Z (E i)) s.member j z
        (epsilon * (T.test s.member).path.joinCost j z.re + K) :=
  ItemGuard.numerical_copy_join_factor_loss (framePolyGuardedCore A p) (framePolyPayloadLists A p Z) (ItemGuard.numericalLoss (framePolyCore A p) (framePolyInitialSourceDomains A p) B)

theorem payloadNumericalLoss {C : PacketCore Tag F n b} (A : PacketTuple C s) (p : PacketPolynomial s) (Z : ItemDomainLists m n b)
    {R : PacketRequest m n k b} {ι : Type} {T : ControlledPacketTests F b R ι}
    {E : ∀ i, PacketEvaluation (framePolyCore A p) (T.test i)}
    {U : UniformPacketBounds T E} {D : FixedSourceLossData T E U}
    {epsilon K : ℝ} {H : RateThreshold m}
    (B : NumericalSourceLossBounds T E U D epsilon K H) :
    NumericalSourceLossBounds T (fun i => payloadEvaluation A p Z (E i))
      (payloadUniformBounds A p Z U) (payloadFixedLossData A p Z D) epsilon K H :=
  ItemGuard.numericalLoss (framePolyGuardedCore A p) (framePolyPayloadLists A p Z) (ItemGuard.numericalLoss (framePolyCore A p) (framePolyInitialSourceDomains A p) B)

theorem payloadLossEvent {C : PacketCore Tag F n b} (A : PacketTuple C s) (p : PacketPolynomial s) (Z : ItemDomainLists m n b)
    {R : PacketRequest m n k b} {ι : Type} {T : ControlledPacketTests F b R ι}
    {E : ∀ i, PacketEvaluation (framePolyCore A p) (T.test i)}
    {U : UniformPacketBounds T E} {D : FixedSourceLossData T E U}
    (h : FixedSourceLossEvent T E U D) :
    FixedSourceLossEvent T (fun i => payloadEvaluation A p Z (E i))
      (payloadUniformBounds A p Z U) (payloadFixedLossData A p Z D) :=
  ItemGuard.lossEvent (framePolyGuardedCore A p) (framePolyPayloadLists A p Z) (ItemGuard.lossEvent (framePolyCore A p) (framePolyInitialSourceDomains A p) h)


end Hilbert16.FramePolynomial.PayloadPlannedEstimates
