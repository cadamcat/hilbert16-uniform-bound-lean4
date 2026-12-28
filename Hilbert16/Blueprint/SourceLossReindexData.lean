import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
/-! # Reindexing fixed source data and numerical source estimates -/

noncomputable section

namespace Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι κ : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {U : UniformPacketBounds A E}

/-- Select the same normalizations and retain the same join weight and reserve.
Source: 03-separation.tex:91–112,187–204; 04-calculus.tex:407–429. -/
def FixedSourceLossData.reindex (D : FixedSourceLossData A E U) (index : κ → ι) :
    FixedSourceLossData (A.reindex index) (fun i => E (index i)) (U.reindex index) where
  normalization := fun i sign r hr => D.normalization (index i) sign r hr
  joinWeight := D.joinWeight
  joinWeight_nonnegative := D.joinWeight_nonnegative
  joinReserve := D.joinReserve
  joinReserve_positive := D.joinReserve_positive
  joinReserve_lt_one := D.joinReserve_lt_one
  join_precision_room := fun s j hjoin => D.join_precision_room (s.unindex index) j hjoin

/-- Every selected source retains its numerical estimates at the same level,
constant and additional threshold. Source: 04-calculus.tex:407–489. -/
def NumericalSourceLossBounds.reindex {D : FixedSourceLossData A E U}
    {epsilon K : ℝ} {H : RateThreshold m}
    (B : NumericalSourceLossBounds A E U D epsilon K H) (index : κ → ι) :
    NumericalSourceLossBounds (A.reindex index) (fun i => E (index i))
      (U.reindex index) (D.reindex index) epsilon K H where
  cost_large := fun s z hz hready => B.cost_large (s.unindex index) z hz hready
  cutoff_raw_loss := fun s hjoin sign α hα word hw z hz hready hdom =>
    B.cutoff_raw_loss (s.unindex index) hjoin sign α hα word hw z hz hready hdom
  cutoff_background_raw_loss := fun s hjoin sign j α l hl word hw z hz hready hdom =>
    B.cutoff_background_raw_loss (s.unindex index) hjoin sign j α l hl word hw z hz hready hdom
  cutoff_background_loss := fun s hjoin l word hw z hz hready =>
    B.cutoff_background_loss (s.unindex index) hjoin l word hw z hz hready
  cutoff_rule_loss := fun s c r hr hd hl cos hc hmech word hw z hz hready =>
    B.cutoff_rule_loss (s.unindex index) c r hr hd hl cos hc hmech word hw z hz hready
  cutoff_normalization_loss := fun s hjoin r hr hband word hw z hz hready =>
    B.cutoff_normalization_loss (s.unindex index) hjoin r hr hband word hw z hz hready
  cutoff_scale_loss := fun s hjoin sign j l hjl z hz hready hroom =>
    B.cutoff_scale_loss (s.unindex index) hjoin sign j l hjl z hz hready hroom
  join_normalization_loss := fun s j hjoin r hr hband word hw z hz hready hcol =>
    B.join_normalization_loss (s.unindex index) j hjoin r hr hband word hw z hz hready hcol
  later_join_normalization_loss := fun s j hjoin r hr hlt word hw z hz hready hdom =>
    B.later_join_normalization_loss (s.unindex index) j hjoin r hr hlt word hw z hz hready hdom
  join_factor_loss := fun s j hjoin z hz hready =>
    B.join_factor_loss (s.unindex index) j hjoin z hz hready

end Hilbert16.Blueprint
