import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.ChartData.ControlledResponse.FamilyCertificate
/-! # Collars and fringes of narrowed chart rooms -/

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

end Hilbert16.InversePackets.DatumEstimates.ControlledResponse
