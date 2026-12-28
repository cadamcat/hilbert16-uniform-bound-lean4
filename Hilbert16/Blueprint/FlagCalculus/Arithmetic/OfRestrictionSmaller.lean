import Hilbert16.Blueprint.ComplexGermAdapter
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.Cast
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.OfRestriction
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems

/-!
# `PacketTargets.ofRestrictionSmaller`

One declaration of `Hilbert16.Blueprint.FlagCalculus.Arithmetic`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Transport real anchor targets along a packet restriction and an inclusion of
the smaller ordinary rooms `W.ordinary.smaller ⊆ O.ordinary.smaller`. Since
`PacketTargets` depends on the request only through `ordinary.smaller`, this
applies whenever `W` and `O` share the same ordinary room (such as
`W = S.overlay O`) even when `W.Refines O`. -/
def PacketTargets.ofRestrictionSmaller {C D : PacketCore Tag F n b}
    {W O : PacketRequest m n k b} (P : PacketRestriction C D)
    (hsmall : W.ordinary.smaller ⊆ O.ordinary.smaller)
    (T : PacketTargets D W) : PacketTargets C O where
  firstBand := T.firstBand
  firstBand_zero := T.firstBand_zero
  point := T.point
  point_admissible := fun q => P.real_subset (T.point_admissible q)
  lift := T.lift
  lift_real := fun q => (T.lift_real q).trans (congrFun P.lift (T.point q))
  central := fun q => by
    simpa only [(T.lift_real q).trans (congrFun P.lift (T.point q))] using
      C.realCentral (T.point q) (P.real_subset (T.point_admissible q))
  logarithm := fun q i =>
    (T.logarithm q i).cast (congrArg (fun L => L true T.firstBand i) P.logarithm)
  background := fun q i =>
    (T.background q i).cast (congrArg (fun B => B true T.firstBand i) P.background)
  logarithm_real := fun q i => by
    simpa only [RepresentativeAt.cast_value] using T.logarithm_real q i
  background_real := fun q i => by
    simpa only [RepresentativeAt.cast_value] using T.background_real q i
  ordinary_range := fun q => hsmall (T.ordinary_range q)
  flag := T.flag
  flag_saturated := T.flag_saturated
  flag_scale := fun q i => by
    simpa only [RepresentativeAt.cast_value] using T.flag_scale q i
  flag_background := fun q i => by
    simpa only [RepresentativeAt.cast_value] using T.flag_background q i
