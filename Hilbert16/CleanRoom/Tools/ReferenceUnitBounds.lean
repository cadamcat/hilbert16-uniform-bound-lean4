import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.RealizationPlan
import Hilbert16.CleanRoom.Root
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
/-! # The affine reference unit and its strict monomial

On the selected numerical extension the affine remainder tends to a
finite value. Its exponential is bounded away from zero and infinity,
so the numerical reference width and its pure monomial control powers
of each other. Source: `05-elimination.tex:593–605,636–649`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.FloorPlan

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X : Endpoint source}

/-- The selected strict monomial before multiplying by its finite remainder. -/
def pureValue (R : FloorPlan X) (a : ℕ) : ℝ :=
  Real.exp (-(∑ i, R.exponent i * R.extension.flag.sequence.scale a i))

theorem value_eq_unit_mul_pureValue (R : FloorPlan X) (a : ℕ) : R.value a = R.unit a * R.pureValue a := rfl

theorem unit_tendsto_positive (R : FloorPlan X) :
    ∃ c : ℝ, 0 < c ∧ Tendsto R.unit atTop (𝓝 c) := by
  cases h : R.remainder with
  | none =>
    refine ⟨1,one_pos,?_⟩
    exact tendsto_const_nhds.congr fun a => by simp [unit,h]
  | some cv =>
    let g (x : Space R.extension.ordinaryCount) := Real.exp (-(cv.1 + ∑ j, cv.2 j * x j))
    have cont : Continuous g := by unfold g; fun_prop
    refine ⟨g R.extension.flag.ordinaryLimit,Real.exp_pos _,?_⟩
    refine ((cont.tendsto _).comp R.extension.flag.ordinary_converges).congr fun a => ?_
    rcases cv with ⟨c,v⟩
    simp [g,unit,h]

/-- A fixed power absorbs the bounded reference multiplier in both
numerical directions. -/
theorem pureValue_comparable (R : FloorPlan X) (lim : Tendsto R.value atTop (𝓝 0)) :
    Tendsto R.pureValue atTop (𝓝 0) ∧
      ∀ᶠ a in atTop, R.value a ^ 2 ≤ R.pureValue a ∧ R.pureValue a ^ 2 ≤ R.value a := by
  obtain ⟨c,hc,unitLim⟩ := R.unit_tendsto_positive
  have unitPos (a : ℕ) : 0 < R.unit a := by
    unfold unit
    split
    · exact one_pos
    · exact Real.exp_pos _
  have pureLim : Tendsto R.pureValue atTop (𝓝 0) := by
    have div := lim.div unitLim hc.ne'
    rw [zero_div] at div
    refine div.congr fun a => ?_
    change R.value a / R.unit a = _
    rw [value_eq_unit_mul_pureValue,mul_comm,mul_div_cancel_right₀ _ (unitPos a).ne']
  have prod := lim.mul unitLim
  rw [zero_mul] at prod
  refine ⟨pureLim,?_⟩
  filter_upwards [prod.eventually (gt_mem_nhds zero_lt_one),
    ((pureLim.sub unitLim).eventually (gt_mem_nhds (by simpa using neg_neg_of_pos hc : 0-c < 0)))] with a upper lower
  have purePos : 0 < R.pureValue a := Real.exp_pos _
  -- The smaller pure monomial is bounded by the positive unit.
  constructor
  · have h := mul_le_mul_of_nonneg_right upper.le purePos.le
    rw [mul_assoc, ← value_eq_unit_mul_pureValue, one_mul, ← pow_two] at h
    exact h
  · have h : R.pureValue a ≤ R.unit a := sub_nonpos.mp lower.le
    rw [value_eq_unit_mul_pureValue,pow_two]
    exact mul_le_mul_of_nonneg_right h purePos.le

#print axioms unit_tendsto_positive
#print axioms pureValue_comparable

end Hilbert16.CleanRoom.FloorPlan
