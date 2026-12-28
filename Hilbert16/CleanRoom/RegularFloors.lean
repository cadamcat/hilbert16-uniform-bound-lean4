import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.AnalyticBox
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.OrdinaryBox
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.UnitModeration
import Hilbert16.CleanRoom.WidthScale
import Hilbert16.Retest.FormalArray
/-! # Changing the regular unit of a realized floor -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Width.Regular

open Set Filter Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X : Endpoint source}
  {w v : StageWidth X}

/-- A fixed power absorbs the ratio of two regular multipliers
on the same strict monomial. Source: `05-elimination.tex:593–605,
636–649,875–899`. -/
theorem square_le (h : w.Regular X) (h' : v.Regular X) (eq : w.exponent = v.exponent) :
    ∀ᶠ a in atTop, w.current X (X.anchors.point a) ^ 2 ≤ v.current X (X.anchors.point a) := by
  obtain ⟨c,_,left⟩ := h.2.2
  obtain ⟨d,pos,right⟩ := h'.2.2
  have prod := (left.pow 2).mul (strict_monomial_decay X.field X.anchors w.strict)
  rw [mul_zero] at prod
  filter_upwards [prod.eventually (gt_mem_nhds (half_pos pos)),
    right.eventually (lt_mem_nhds (half_lt_self pos))] with a h₁ h₂
  have ha := lt_trans h₁ h₂
  rw [current_product,current_product,← eq,mul_pow,pow_two
    (X.field.monomial _ _),← mul_assoc]
  exact mul_le_mul_of_nonneg_right ha.le (Real.exp_pos _).le

theorem comparable (h : w.Regular X) (h' : v.Regular X) (eq : w.exponent = v.exponent) :
    ∀ᶠ a in atTop,
      let u := |Real.log (w.current X (X.anchors.point a))|
      let t := |Real.log (v.current X (X.anchors.point a))|
      u / 2 ≤ t ∧ t ≤ 2 * u := by
  obtain ⟨pos,lim⟩ := h.vanishes
  obtain ⟨pos',lim'⟩ := h'.vanishes
  filter_upwards [h.square_le h' eq,h'.square_le h eq.symm,pos,pos',
    lim.eventually (gt_mem_nhds zero_lt_one),lim'.eventually (gt_mem_nhds zero_lt_one)]
    with a lower upper hw hv sw sv
  have one := Real.log_le_log (pow_pos hw 2) lower
  have two := Real.log_le_log (pow_pos hv 2) upper
  rw [Real.log_pow] at one two
  dsimp only
  rw [abs_of_nonpos (Real.log_nonpos hw.le sw.le),
    abs_of_nonpos (Real.log_nonpos hv.le sv.le)]
  norm_num at one two
  constructor <;> linarith

/-- On the actual ordinary room the logarithm of the computed
unit is bounded. This follows from its positive limiting value
and the ordinary limit of its calculated packet, even when the
room of definition depends on the unit itself.
Source: `04-calculus.tex:197–209,561–586,607–615`,
`05-elimination.tex:593–605,896–899`. -/
theorem logarithm_bounded (h : w.Regular X) (ok : (X.history.packet w.unit).isSome) :
    PacketFormula.BoundedNear X.anchors.point X.b (Real.log ∘ X.history.value w.unit) := by
  obtain ⟨c,pos,lim⟩ := h.2.2
  have value := X.history.tendsto_on_regime w.unit ok h.2.1 X.anchors true
  have same := tendsto_nhds_unique value
    (Complex.continuous_ofReal.continuousAt.tendsto.comp lim)
  let K := |Real.log c| + 1
  have pay (W : PacketRegimeWitness X.field.core) :
      ∀ᶠ a in atTop, |Real.log (X.history.value w.unit (W.point a))| ≤ K := by
    have hz := X.history.tendsto_on_regime w.unit ok h.2.1 W true
    rw [same] at hz
    have conv : Tendsto (fun a => X.history.value w.unit (W.point a)) atTop (𝓝 c) :=
      Complex.continuous_re.continuousAt.tendsto.comp hz
    exact ((conv.log pos.ne').abs.eventually (gt_mem_nhds (lt_add_one _))).mono
      fun _ h => le_of_lt h
  obtain ⟨r,hr,bounds⟩ := ordinary_box X.anchors
    (fun x => |Real.log (X.history.value w.unit x)| ≤ K) pay
  exact ⟨r,K,hr,by unfold K; positivity,bounds⟩

#print axioms comparable
#print axioms logarithm_bounded

end Hilbert16.CleanRoom.Width.Regular
