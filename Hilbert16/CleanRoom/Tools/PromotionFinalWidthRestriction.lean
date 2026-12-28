import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.PassiveSizes
import Hilbert16.CleanRoom.RealizationPlan
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Tools.PromotionPhysicalLowerPlan
import Hilbert16.CleanRoom.Tools.PromotionPhysicalSectionWidth
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
import Hilbert16.Retest.PrefixSupport
/-! # Exact restriction of the final calibrated ambient width

The chosen lower numerical plan has exactly the ambient exponent
and the affine remainder with its last coefficient deleted.
Their actual realizations therefore have the same current width
on the entire admitted zero section. Source:
`05-elimination.tex:120–135,233–252,838–845`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.FloorPlan
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X I V G : Endpoint source} {B : Segment X I V} {δ : NumericalWidth} {v : ℕ → ℕ}
  (S : PhysicalLowerPlan (G := G) B δ v) {H J : Endpoint source}

private theorem width_eq {d n m k : ℕ} {w v : Width d n m k}
    (exp : w.exponent = v.exponent) (unit : w.unit = v.unit) : w = v := by
  cases w
  cases v
  cases exp
  cases unit
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The selected lower width and the actual ambient width have the
exact restriction identity required by the promotion lift. -/
theorem final_width_restriction (sec : SectionOf H J)
    (hm : H.m = S.physical.extension.scaleCount) (hk : H.k = S.physical.extension.freeCount)
    (hn : H.n = S.physical.extension.ordinaryCount) (hd : H.d = G.d)
    (jm : J.m = S.lower.extension.scaleCount) (jk : J.k = S.lower.extension.freeCount)
    (jn : J.n = S.lower.extension.ordinaryCount) (jd : J.d = I.d)
    (w : StageWidth H) (lower : StageWidth J)
    (physical : HEq w S.physical.width) (selected : HEq lower S.lower.width) :
    ∀ x ∈ J.field.core.realDomain, lower.current J x = w.current H (H.inputAt J sec.2.2.2.1 x) := by
  rcases H with ⟨TH,MH,KH,NH,dH,FH,bH,YH,BH,HH⟩
  rcases J with ⟨TJ,MJ,KJ,NJ,dJ,FJ,bJ,YJ,BJ,HJ⟩
  change MH = S.physical.extension.scaleCount at hm
  change KH = S.physical.extension.freeCount at hk
  change NH = S.physical.extension.ordinaryCount at hn
  change dH = G.d at hd
  change MJ = S.lower.extension.scaleCount at jm
  change KJ = S.lower.extension.freeCount at jk
  change NJ = S.lower.extension.ordinaryCount at jn
  change dJ = I.d at jd
  subst MH KH NH dH MJ KJ NJ dJ
  have eqw : w = S.physical.width := eq_of_heq physical
  have eql : lower = S.lower.width := eq_of_heq selected
  subst w lower
  obtain ⟨w,exp,_,_,_,unit,read⟩ := sec.mapped_log_width_on_section S.physical.width S.physical.remainder
    (by cases e : S.physical.remainder <;> simp [FloorPlan.width,e])
  have exp' : w.exponent = S.lower.exponent := eq_of_heq (exp.trans S.exponent.symm)
  have rem : S.lower.remainder = S.physical.remainder.map fun cv =>
      (cv.1,fun j : Fin S.lower.extension.ordinaryCount => cv.2 (Fin.cast S.ordinaryCount j.castSucc)) := eq_of_heq S.remainder
  have unit' : w.unit = S.lower.width.unit := by
    unfold FloorPlan.width
    dsimp only
    rw [rem]
    cases e : S.physical.remainder with
    | none => simpa only [e,Option.map_none] using unit
    | some cv =>
      have same : (fun j : Fin S.lower.extension.ordinaryCount => cv.2 (Fin.cast sec.1.symm j.castSucc)) =
          (fun j : Fin S.lower.extension.ordinaryCount => cv.2 (Fin.cast S.ordinaryCount j.castSucc)) := by
        funext j
        rfl
      simpa only [e,Option.map_some,same] using unit
  have eq : w = S.lower.width := width_eq exp' unit'
  intro x hx
  rw [← eq]
  exact read x hx

#print axioms final_width_restriction

end Hilbert16.CleanRoom.FloorPlan
