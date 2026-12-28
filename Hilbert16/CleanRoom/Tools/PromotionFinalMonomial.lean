import Hilbert16.Blueprint.Elimination.Normalization.SamePacketFlag
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HitLogPullback
import Hilbert16.CleanRoom.HitPureWidth
import Hilbert16.CleanRoom.Identity
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.PromotionResponse
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.RetainedCoordinates
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SectionEmbedding
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.ThicknessResponse
import Hilbert16.CleanRoom.WidthScale
/-! # The transverse monomial at the corrected physical hits

At each exact physical hit the actual promoted equation expresses
the transverse coordinate by the regularly normalized monomial. The
positive unit of this width has its own nonzero limit on the same
completed chart. Source: `05-elimination.tex:103–135,836–868`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X I Y J D E : Endpoint source} {C : Segment Y J D} {L : Layout C e r}
  (R : LiftRequest X I L) (V : Segment X I E)

/-- The actual final transverse monomial has a nonzero signed ratio
to the original physical transverse coordinate on the exact hits.
Only the regular width unit remains in the limiting ratio. -/
theorem final_monomial_ratio (calculus : Packages.FormulaPacketClosure source)
    {d l : ℕ} {b' : Space l} {p : Promotion l I.m I.k} {ξ : Fin e}
    (mode : R.mode = .promotion d b' p ξ)
    (equation : R.PromotionEquation V.earlier p.sign) (retain : V.retention = R.retention)
    (hits : V.Hits) :
    ∃ c : ℝ, c ≠ 0 ∧ Tendsto (fun a =>
      monomialValue E.field (R.width.exponent ∘ Fin.cast V.sameFlag.symm) (E.anchors.point a) /
      X.anchors.point (V.index a) R.center.transverseIndex) atTop (𝓝 c) := by
  obtain ⟨c,hc,unit⟩ := V.earlier.unit_limit calculus R.regular
  let ν := R.width.exponent ∘ Fin.cast V.sameFlag.symm
  let u := I.history.value R.width.unit ∘ I.inputAt E V.earlier ∘ E.anchors.point
  let a := fun q => monomialValue E.field ν (E.anchors.point q)
  have mono (q : ℕ) : monomialValue I.field R.width.exponent (V.atStart (E.anchors.point q)) = a q := by
    have read := V.earlier.read_monomial V.sameFlag.symm ν (E.anchors.point q) (E.anchors.admissible q)
    have exp : ν ∘ Fin.cast V.sameFlag = R.width.exponent := by
      funext j
      simp [ν,Function.comp_def]
    rw [exp] at read
    exact read
  have coordinate (q : ℕ) : V.atStart (E.anchors.point q) R.augmented.transverseIndex =
      X.anchors.point (V.index q) R.center.transverseIndex := by
    rw [← hits.exact_hit,Segment.input,retain,R.retention.project_eq,coordinateSelector_apply,R.position_transverse]
  have value (q : ℕ) : X.anchors.point (V.index q) R.center.transverseIndex = u q * a q * lateralSign p.sign := by
    rw [← coordinate q]
    have h := equation (E.anchors.point q) (E.anchors.admissible q)
    change V.atStart (E.anchors.point q) R.augmented.transverseIndex =
      R.width.current I (V.atStart (E.anchors.point q)) ^ R.mode.power * lateralSign p.sign at h
    rw [mode,Transverse.power,pow_one,Width.current_product,RealPacketField.monomial,exponentCoordinates_ofCoordinates] at h
    change V.atStart (E.anchors.point q) R.augmented.transverseIndex =
      u q * monomialValue I.field R.width.exponent (V.atStart (E.anchors.point q)) * lateralSign p.sign at h
    rwa [mono] at h
  have signNZ : lateralSign p.sign ≠ 0 := by cases p.sign <;> norm_num [lateralSign]
  have unitLim : Tendsto u atTop (𝓝 c) := unit
  have ratio := (unitLim.mul_const (lateralSign p.sign)).inv₀ (mul_ne_zero hc.ne' signNZ)
  refine ⟨_,inv_ne_zero (mul_ne_zero hc.ne' signNZ),ratio.congr' ?_⟩
  filter_upwards [unitLim.eventually_ne hc.ne'] with q hq
  change (u q * lateralSign p.sign)⁻¹ = a q / X.anchors.point (V.index q) R.center.transverseIndex
  rw [value]
  have an : a q ≠ 0 := Real.exp_ne_zero _
  field_simp [hq,an,signNZ]
  <;> ring

#print axioms final_monomial_ratio

end Hilbert16.CleanRoom.LiftRequest
