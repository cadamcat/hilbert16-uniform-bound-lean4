import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.ChartData.ControlledResponse.FamilyCertificate
/-! # Collars and fringes of narrowed chart rooms -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.InversePackets.DatumEstimates.ControlledResponse

open Set Hilbert16.Blueprint

/-- Retaining the good contour and its collar width retains every old collar
point past the new start. The ordering guards place the collar strictly
inside both outer boundaries, even when those boundaries move.
Source: 03-separation.tex:132–147,197–204; 04-calculus.tex:46–77. -/
theorem collar_mem_of_retained_contour {sign : Bool} (T U : BandRoom sign)
    (hgood : U.good = T.good) (hwidth : U.collarWidth = T.collarWidth)
    {z : ℂ} (hstart : U.start < z.re) (hz : z ∈ T.collar) : z ∈ U.collar := by
  have hclose : |signedHeight sign z - U.good z.re| < U.collarWidth z.re := by
    simpa only [hgood, hwidth] using hz.2
  obtain ⟨hl, hu⟩ := abs_lt.mp hclose
  have horder := U.ordered z.re hstart
  have hside := U.side_positive z.re hstart
  refine ⟨⟨hstart, ?_, ?_⟩, hclose⟩
  · linarith [horder.1]
  · linarith [horder.2.1, horder.2.2]

/-- Retaining the good contour, collar width and side retains every old
fringe point past the new start, regardless of the outer boundary cut.
Source: 03-separation.tex:132–147; 04-calculus.tex:46–77. -/
theorem fringe_mem_of_retained_contours {sign : Bool} (T U : BandRoom sign)
    (hgood : U.good = T.good) (hwidth : U.collarWidth = T.collarWidth)
    (hside : U.side = T.side) {z : ℂ} (hstart : U.start < z.re)
    (hz : z ∈ T.fringe) : z ∈ U.fringe := by
  have hbetween : U.good z.re - U.collarWidth z.re < signedHeight sign z ∧
      signedHeight sign z ≤ U.side z.re := by
    simpa only [hgood, hwidth, hside] using hz.2
  have horder := U.ordered z.re hstart
  have hwidth' := U.side_positive z.re hstart
  refine ⟨⟨hstart, ?_, ?_⟩, hbetween⟩
  · exact horder.1.trans hbetween.1
  · linarith [hbetween.2, horder.2.2]

/-- Only a later start cuts a collar when its good contour and width are
retained. Source: 03-separation.tex:197–204; 04-calculus.tex:46–77. -/
theorem collar_eq_after_start {sign : Bool} (T U : BandRoom sign)
    (hstart : T.start ≤ U.start) (hgood : U.good = T.good)
    (hwidth : U.collarWidth = T.collarWidth) :
    U.collar = T.collar ∩ {z : ℂ | U.start < z.re} := by
  ext z
  constructor
  · intro hz
    exact ⟨collar_mem_of_retained_contour U T hgood.symm hwidth.symm
      (hstart.trans_lt hz.1.1) hz, hz.1.1⟩
  · rintro ⟨hz, hnew⟩
    exact collar_mem_of_retained_contour T U hgood hwidth hnew hz

/-- Only a later start cuts a fringe when its good contour, width and side
are retained. Source: 03-separation.tex:132–147; 04-calculus.tex:46–77. -/
theorem fringe_eq_after_start {sign : Bool} (T U : BandRoom sign)
    (hstart : T.start ≤ U.start) (hgood : U.good = T.good)
    (hwidth : U.collarWidth = T.collarWidth) (hside : U.side = T.side) :
    U.fringe = T.fringe ∩ {z : ℂ | U.start < z.re} := by
  ext z
  constructor
  · intro hz
    exact ⟨fringe_mem_of_retained_contours U T hgood.symm hwidth.symm hside.symm
      (hstart.trans_lt hz.1.1) hz, hz.1.1⟩
  · rintro ⟨hz, hnew⟩
    exact fringe_mem_of_retained_contours T U hgood hwidth hside hnew hz

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {B : ControlledPacketTests F b R ι} {seed : ∀ i, PacketFlagEvaluation C (B.test i)}
  {rs : FlagPacketResponse B seed}

/-- The native chart narrowing retains each old collar beyond its new common
start. Source: 03-separation.tex:197–204; 04-calculus.tex:46–77. -/
theorem NarrowedResponse.collars_eq (W : NarrowedResponse rs) (i : ι)
    (sign : Bool) (j : Fin m) :
    ((W.family.test i).geometry.room sign j).collar =
      ((rs.family.test i).geometry.room sign j).collar ∩
        {z : ℂ | (W.family.test i).geometry.commonStart < z.re} := by
  have hstart : ((rs.family.test i).geometry.room sign j).start ≤
      ((W.family.test i).geometry.room sign j).start := by
    rw [(rs.family.test i).geometry.common_start,
      (W.family.test i).geometry.common_start, W.start i]
    exact le_max_left _ _
  simpa only [(W.family.test i).geometry.common_start] using
    collar_eq_after_start _ _ hstart (W.good i sign j) (W.collarWidth i sign j)

/-- The native chart narrowing retains each old fringe beyond its new common
start. Source: 03-separation.tex:132–147; 04-calculus.tex:46–77. -/
theorem NarrowedResponse.fringes_eq (W : NarrowedResponse rs) (i : ι)
    (sign : Bool) (j : Fin m) :
    ((W.family.test i).geometry.room sign j).fringe =
      ((rs.family.test i).geometry.room sign j).fringe ∩
        {z : ℂ | (W.family.test i).geometry.commonStart < z.re} := by
  have hstart : ((rs.family.test i).geometry.room sign j).start ≤
      ((W.family.test i).geometry.room sign j).start := by
    rw [(rs.family.test i).geometry.common_start,
      (W.family.test i).geometry.common_start, W.start i]
    exact le_max_left _ _
  simpa only [(W.family.test i).geometry.common_start] using
    fringe_eq_after_start _ _ hstart (W.good i sign j) (W.collarWidth i sign j)
      (W.side i sign j)

end Hilbert16.InversePackets.DatumEstimates.ControlledResponse
