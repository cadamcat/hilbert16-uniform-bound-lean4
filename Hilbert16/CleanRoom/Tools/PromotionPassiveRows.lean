import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FloorClock
import Hilbert16.CleanRoom.FloorEligibility
import Hilbert16.CleanRoom.RealizationPlan
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RowGerm
import Hilbert16.CleanRoom.Tools.AddedRows
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
/-! # The prescribed passive row germ on a selected realization

Any packet realization of the same numerical floor has the same
added ordinary row germs. Equality on the open numerical flag
chart identifies those germs, and the regime comparison gives
exact row values at the actual selected anchors.
Source: `02-flags.tex:120–158`, `04-calculus.tex:1107–1137`,
`05-elimination.tex:593–605,838–845`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.FloorPlan
open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T U : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {I : Endpoint source} {R : FloorPlan I}
  {K : PacketCore U R.extension.signature R.extension.ordinaryCount R.extension.flag.ordinaryLimit}

/-- The actual added row on any regime of a realization is the
same prescribed germ on its passive independent ordinary inputs. -/
theorem rowAlong_of_addedRows (added : R.addedRows K) (i : Fin R.extension.scaleCount)
    (fresh : i ∉ range R.extension.oldNode) (dep : i ∉ range R.extension.signature.freeNode)
    (f : Space (R.extension.ordinaryCount-I.n) → ℝ) (an : AnalyticAt ℝ f 0)
    (values : ∀ᶠ u in 𝓝 R.extension.flag.ordinaryLimit, ∀ z, Fin.append u z ∈ R.extension.flag.chart →
      R.extension.flag.backgroundValue i (Fin.append u z) = f (additions R.extension u)) :
    ∀ W : PacketRegimeWitness K, ∀ᶠ a in atTop,
      K.realBackgroundFunction (W.point a) i = f (additions R.extension (packetOrdinaryInput (W.point a))) := by
  obtain ⟨g,hg,D,op,base,eq,actual⟩ := added i fresh dep
  have analytical : AnalyticAt ℝ (f ∘ additions R.extension) R.extension.flag.ordinaryLimit :=
    (show AnalyticAt ℝ f (additions R.extension R.extension.flag.ordinaryLimit) by
      rw [R.additions_zero]; exact an).comp ((additions R.extension).analyticAt _)
  have germ : g =ᶠ[𝓝 R.extension.flag.ordinaryLimit] f ∘ additions R.extension := by
    apply germ_of_flag R.extension.flag hg analytical
    filter_upwards [values,op.mem_nhds base] with u hu hd z inside
    have proj : packetOrdinaryInput (n := R.extension.ordinaryCount)
        (k := R.extension.scaleCount) (Fin.append u z) = u := funext fun l => Fin.append_left u z l
    have e := eq _ inside (proj.symm ▸ hd)
    rw [proj] at e
    exact e.symm.trans (hu z inside)
  intro W
  filter_upwards [actual W,W.ordinary_converges.eventually germ] with a ha hb
  exact ha.trans hb

#print axioms rowAlong_of_addedRows

end Hilbert16.CleanRoom.FloorPlan
