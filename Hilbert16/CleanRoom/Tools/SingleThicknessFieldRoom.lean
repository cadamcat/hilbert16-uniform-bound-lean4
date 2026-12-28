import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Calculus.RetestSeries
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Division
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.NormalizationSizes
import Hilbert16.CleanRoom.RetainedOrder
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Tools.DirectPromotionUnit
import Hilbert16.CleanRoom.Tools.MatchedProductRoom
import Hilbert16.CleanRoom.Tools.PromotedUnitRead
import Hilbert16.CleanRoom.Tools.TransverseUnit
import Hilbert16.CleanRoom.Tools.UnboundedAxisRead
import Hilbert16.CleanRoom.UnitModeration
import Hilbert16.CleanRoom.WidthScale
import Hilbert16.FlagSequences.ExponentTransport
import Hilbert16.Retest.PrefixSupport
/-! # The uniform field bound after one thickness

The normalized first scalar is an ordinary transverse coordinate.
Its thickness of power larger than the requested field tolerance
makes the scalar power-small on every output regime. The original
leading monomial has nonnegative order on the retained flag. The
common product cut imposes the bound throughout the real domain
and preserves the available power room on the old-free slices.
Source: `05-elimination.tex:636–685,710–729`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.FlagSequences
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X J E : Endpoint source}

/-- The actual width composed with a finite coordinate suffix has
positive eventual values and tends to zero on every output regime. -/
theorem Width.Regular.vanishes_on_suffix {w : StageWidth J} (reg : w.Regular J)
    (calculus : Packages.FormulaPacketClosure source) (h : J.Earlier E)
    (W : PacketRegimeWitness E.field.core) :
    let r := w.current J ∘ J.inputAt E h ∘ W.point
    (∀ᶠ a in atTop, 0 < r a) ∧ Tendsto r atTop (𝓝 0) := by
  obtain ⟨c,hc,units⟩ := reg.unit_every_regime w calculus
  have unit := h.common_limit_pullback (J.history.value w.unit) c units W
  have mono := h.common_limit_pullback (J.field.monomial (exponentOfCoordinates J.m w.exponent)) 0
    (fun V => strict_monomial_decay J.field V w.strict) W
  constructor
  · filter_upwards [unit.eventually (lt_mem_nhds hc)] with a ha
    change 0 < w.current J (J.inputAt E h (W.point a))
    rw [Width.current_product]
    exact mul_pos ha (Real.exp_pos _)
  · have product := unit.mul mono
    rw [mul_zero] at product
    refine product.congr fun a => ?_
    exact (Width.current_product J w _).symm

namespace Segment

set_option backward.isDefEq.respectTransparency false in
/-- The normalized thickness identity pays the requested field power
throughout every sufficiently late regime of the output chart. -/
theorem single_thickness_field_on_regimes (Q : Segment X J E) (hits : Q.Hits)
    (calculus : Packages.FormulaPacketClosure source) (i : Fin (X.d+1))
    (nz : ¬ (X.slots i).core.tree.array.IsZero) (w : StageWidth J) (reg : w.Regular J)
    (j : Fin E.n) (base : E.b j = 0) (power M : ℕ) (large : M ≤ power)
    (normalized : ∀ x ∈ E.field.core.realDomain,
      X.history.value (X.division i nz) (Q.input x) = w.current J (Q.atStart x) ^ power * x (Fin.castAdd E.k j))
    (W : PacketRegimeWitness E.field.core) :
    ∀ᶠ a in atTop,
      let x := W.point a
      let r := w.current J (Q.atStart x)
      0 < r ∧ |(E.slots (Q.outputSlot i hits.slots)).value x| ≤ r ^ M := by
  let ν := X.firstExponent i nz
  let α := raiseExponent Q.oldNodeEmbedding ν
  have zero : raiseExponent Q.oldNodeEmbedding 0 = 0 := (raiseExponentAdd Q.oldNodeEmbedding).map_zero
  have nonneg : 0 ≤ α := by
    rw [← zero]
    exact (raiseExponent_strictMono _).monotone (X.first_nonnegative i nz)
  obtain ⟨pos,lim⟩ := reg.vanishes_on_suffix calculus Q.earlier W
  have small := tendsto_pi_nhds.mp W.ordinary_converges j
  rw [base] at small
  have smallAbs : Tendsto (fun a => |W.point a (Fin.castAdd E.k j)|) atTop (𝓝 0) := by simpa using small.abs
  filter_upwards [pos,lim.eventually (gt_mem_nhds zero_lt_one),
    smallAbs.eventually (gt_mem_nhds zero_lt_one),monomial_eventually_le E.field W nonneg]
    with a positive widthSmall coordinateSmall leadingSmall
  let x := W.point a
  let r := w.current J (Q.atStart x)
  have rp : 0 < r := positive
  have rs : r ≤ 1 := widthSmall.le
  have cs : |x (Fin.castAdd E.k j)| ≤ 1 := coordinateSmall.le
  have equal := Q.monomial_at_hits hits (exponentCoordinates X.m ν) x (W.admissible a)
  change E.field.monomial α x = X.field.monomial (exponentOfCoordinates X.m (exponentCoordinates X.m ν)) (Q.input x) at equal
  rw [exponentOfCoordinates_coordinates] at equal
  have read := normalized x (W.admissible a)
  rw [X.division_value] at read
  have product := (div_eq_iff (Real.exp_ne_zero _)).mp read
  change (X.slots i).value (Q.input x) = (r ^ power * x (Fin.castAdd E.k j)) * X.field.monomial ν (Q.input x) at product
  refine ⟨rp,?_⟩
  rw [hits.values i x (W.admissible a),product,← equal,abs_mul,abs_mul,abs_of_nonneg (pow_nonneg rp.le _)]
  calc
    r ^ power * |x (Fin.castAdd E.k j)| * |E.field.monomial α x| ≤
        r ^ power * |x (Fin.castAdd E.k j)| := mul_le_of_le_one_right (by positivity) leadingSmall
    _ ≤ r ^ power := mul_le_of_le_one_right (pow_nonneg rp.le _) cs
    _ ≤ r ^ M := pow_le_pow_of_le_one rp.le rs large

set_option backward.isDefEq.respectTransparency false in
/-- Choose a product room on which the thickness estimate holds,
with the supplied power rooms retained at its selected anchors. -/
theorem single_thickness_field_room (Q : Segment X J E) (hits : Q.Hits)
    (calculus : Packages.FormulaPacketClosure source) (i : Fin (X.d+1))
    (nz : ¬ (X.slots i).core.tree.array.IsZero) (w : StageWidth J) (reg : w.Regular J)
    (j : Fin E.n) (base : E.b j = 0) (power M : ℕ) (large : M ≤ power)
    (normalized : ∀ x ∈ E.field.core.realDomain,
      X.history.value (X.division i nz) (Q.input x) = w.current J (Q.atStart x) ^ power * x (Fin.castAdd E.k j)) :
    ∃ (N : ℕ) (U : Set (Space E.n)) (V : Set (Space E.k)) (cut : Stage.cuttable E.slots U V),
      (∀ a, E.anchors.point (a+N) ∈ productSet U V) ∧
      (∀ x ∈ productSet U V, let r := w.current J (Q.atStart x)
        0 < r ∧ |(E.slots (Q.outputSlot i hits.slots)).value x| ≤ r ^ M) ∧
      ∀ {k' : ℕ} (f : Fin k' → Fin E.k) (ρ : ℕ → ℝ) (pw : ℕ),
        (∀ᶠ a in atTop, 0 ≤ ρ a ∧ ρ a ≤ 1) →
        RoomIn E.anchors.point ρ pw (frozenSlice f E.anchors.point) E.field.core.realDomain →
        RoomIn E.anchors.point ρ pw (frozenSlice f E.anchors.point) (productSet U V) := by
  let test (x : Space (E.n+E.k)) : Prop := let r := w.current J (Q.atStart x)
    0 < r ∧ |(E.slots (Q.outputSlot i hits.slots)).value x| ≤ r ^ M
  obtain ⟨N,U,V,cut,points,all,room⟩ := E.matched_product_room test univ isOpen_univ
    (Eventually.of_forall fun _ => mem_univ _) fun W =>
      (Q.single_thickness_field_on_regimes hits calculus i nz w reg j base power M large normalized W).mono fun _ h _ => h
  exact ⟨N,U,V,cut,points,all,fun f ρ pw unit before =>
    room f ρ pw unit (Eventually.of_forall fun _ _ _ => mem_univ _) before⟩

#print axioms Width.Regular.vanishes_on_suffix
#print axioms Segment.single_thickness_field_on_regimes
#print axioms Segment.single_thickness_field_room

end Segment
end Hilbert16.CleanRoom
