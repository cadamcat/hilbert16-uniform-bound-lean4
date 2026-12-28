import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.ChargeRows
import Hilbert16.CleanRoom.ChargeScan
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.ExponentBound
import Hilbert16.CleanRoom.FactorPositions
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.FlagModerate
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.OrdinaryCharge
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Tools.DirectChargeNumerics
import Hilbert16.CleanRoom.Tools.DirectChargeSyntax
import Hilbert16.CleanRoom.Tools.DirectFactorInventory
import Hilbert16.CleanRoom.Tools.DirectPromotionCharges
import Hilbert16.CleanRoom.Tools.NegligibleThicknessHits
import Hilbert16.CleanRoom.Tools.SingleThicknessCharges
import Hilbert16.CleanRoom.WidthLowerOrder
import Hilbert16.CleanRoom.WidthScale
import Hilbert16.Retest.PrefixSupport
/-! # Charges of the single stored-width thickness

The new thickness stores a positive strict monomial times the
already named regular multiplier. Its equation uses only that
stored width and the new ordinary coordinate. The strict exponent
and its triangular derivative rows are paid on the same width
clock. Source: `05-elimination.tex:264–281,636–685,710–729`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

namespace PacketFormula

variable {d n m k : ℕ}

theorem pow_base_literal (j : Fin d) (p : ℕ) : ((PacketFormula.base j : PacketFormula d n m k).pow p).literalExponents = [] := by
  induction p with
  | zero => rfl
  | succ p ih => simp [pow,literalExponents,ih]

end PacketFormula

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

namespace Segment

variable {U E : Endpoint source}

/-- Pure reading cuts have no charged monomial. -/
theorem reading_cut_charges (S : Segment U U E) (O : Set (Space U.n)) (V : Set (Space U.k))
    (steps : S.changes = [.select,.narrow O V]) (ρ : ℕ → ℝ) : S.chargesAtHits ρ := by
  intro γ h
  rw [steps] at h
  simp [Factors.inventory,Factors.change,Factors.widthCosts,Factors.scan,Factors.charge,Change.instructions] at h

end Segment

namespace StageHistory

variable {Tag Tag' : Type} {M K l d d' : ℕ} {G : FlagSignature M K} {c : Space l}
  {Y : Fin (d+1) → RealPacketField Tag G (l+1) (Fin.append c (0 : Space 1))}
  {Y' : Fin (d'+1) → RealPacketField Tag' G (l+1) (Fin.append c (0 : Space 1))}
  {B : PacketRegimeWitness (Y 0).core} {B' : PacketRegimeWitness (Y' 0).core}

set_option backward.isDefEq.respectTransparency false in
/-- The selected thickness made with a single stored unit pays its
complete actual inventory, including the structural width itself. -/
theorem stored_thickness_charges (H : StageHistory source Y B) (H' : StageHistory source Y' B')
    (S : Segment H.endpoint H.endpoint H'.endpoint) (plain : S.Plain) (hits : S.Hits)
    (w : StageWidth H.endpoint) (regular : w.Regular H.endpoint) (j : Fin (d+1)) (named : w.unit = .base j)
    (power : ℕ) (hp : 0 < power) (steps : S.changes = [.thickness c 0 ⟨w,power,hp⟩,.select])
    (ρ : ℕ → ℝ) (same : ∀ᶠ a in atTop, ρ a = w.current H.endpoint (B.point a)) : S.chargesAtHits ρ := by
  let U := H.endpoint
  let scale := fun a => U.field.scale (S.atStart (H'.endpoint.anchors.point a))
  let r := S.hitScale ρ
  let u := fun a => H.value w.unit (B.point (S.index a))
  have width : ∀ᶠ a in atTop, r a = u a * Factors.exponential w.exponent (scale a) := by
    filter_upwards [hits.strict.tendsto_atTop.eventually same] with a ha
    change ρ (U.indexAt H'.endpoint S.earlier a) = _
    rw [← plain.index,ha,Width.current_product]
    simp only [RealPacketField.monomial,exponentCoordinates_ofCoordinates]
    change u a * Factors.exponential w.exponent (U.field.scale (B.point (S.index a))) = _
    rw [show scale a = U.field.scale (B.point (S.index a)) from congrArg U.field.scale ((congrFun plain.input.symm _).trans (hits.exact_hit a))]
  have rEq : r =ᶠ[atTop] (w.current U ∘ B.point) ∘ S.index := by
    filter_upwards [hits.strict.tendsto_atTop.eventually same] with a ha
    change ρ (U.indexAt H'.endpoint S.earlier a) = _
    rw [← plain.index]
    exact ha
  have lim : Tendsto r atTop (𝓝 0) := (regular.vanishes.2.comp hits.strict.tendsto_atTop).congr' rEq.symm
  have unit : ∀ᶠ a in atTop, 0 < r a ∧ r a ≤ 1 := by
    filter_upwards [rEq,hits.strict.tendsto_atTop.eventually regular.vanishes.1,lim.eventually (gt_mem_nhds zero_lt_one)] with a he hp hl
    exact ⟨he ▸ hp,hl.le⟩
  obtain ⟨b,hb,hlim⟩ := regular.2.2
  have uLim : Tendsto u atTop (𝓝 b) := hlim.comp hits.strict.tendsto_atTop
  obtain ⟨eq,read⟩ := S.earlier.scale_positions
  have mono := Factors.exponential_le_one_at B'.flag eq read w.strict.le
  have upper : ∀ᶠ a in atTop, u a ≤ b+1 ∧ Factors.exponential w.exponent (scale a) ≤ 1 ∧ Factors.exponential (0 : Space M) (scale a) ≤ 1 := by
    filter_upwards [uLim.eventually (gt_mem_nhds (lt_add_one b)),mono] with a hu hm
    exact ⟨hu.le,hm,by simp [Factors.exponential]⟩
  have fact : ∀ᶠ a in atTop, r a ≤ u a * Factors.exponential w.exponent (scale a) * Factors.exponential (0 : Space M) (scale a) := by
    filter_upwards [width] with a ha
    rw [ha]
    simp [Factors.exponential]
  obtain ⟨paid,_⟩ := Factors.moderate_product_factors u (by linarith : 0 < b+1) lim unit upper fact
  apply S.charges_from_literals ρ unit
  · intro γ mem
    have literals : S.literalFactors = [w.exponent] := by
      rw [Segment.literalFactors,steps]
      simp [Change.instructions,Replacement.thickness,Replacement.withFresh,Width.formula,Replacement.widthEquation,
        PacketFormula.diff,named,PacketFormula.literalExponents,PacketFormula.pow_base_literal,Instruction.literalExponents]
    rw [literals] at mem
    obtain rfl := List.mem_singleton.mp mem
    exact paid.upper_bound
  · intro c mem γ charge
    rw [steps] at mem
    rcases List.mem_cons.mp mem with rfl | rest
    · change γ ∈ Factors.width G w.exponent at charge
      rcases List.mem_cons.mp charge with rfl | row
      · exact paid
      · exact paid.rows B'.flag eq read row
    · obtain rfl := List.mem_singleton.mp rest
      exact False.elim (List.not_mem_nil charge)

#print axioms stored_thickness_charges

end StageHistory

#print axioms PacketFormula.pow_base_literal
#print axioms Segment.reading_cut_charges

end Hilbert16.CleanRoom
