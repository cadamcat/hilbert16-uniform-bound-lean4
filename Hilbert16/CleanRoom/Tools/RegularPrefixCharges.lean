import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.BoundedDomain
import Hilbert16.CleanRoom.ChargeRows
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Division
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.KnownOrder
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.NormalizationSizes
import Hilbert16.CleanRoom.Operand
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoredChart
import Hilbert16.CleanRoom.StoredFactors
import Hilbert16.CleanRoom.StoredHistory
import Hilbert16.CleanRoom.Tools.BoundedPhysicalCosts
import Hilbert16.CleanRoom.Tools.ChosenNormalization
import Hilbert16.CleanRoom.Tools.RecursionOrder
import Hilbert16.CleanRoom.Tools.UnboundedAxisRead
import Hilbert16.CleanRoom.TrackGrowth
import Hilbert16.CleanRoom.TrackingPartials
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The normalization charge of a positive-order physical scalar -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.InductionCases
open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X : Endpoint source}
  {i : Fin (X.d+1)} {p : ℕ}

/-- An original nonunit scalar cannot be an earlier named pure
monomial. Such a name would give the quotient identically one. -/
theorem not_named_of_nonunit (calculus : Packages.FormulaPacketClosure source)
    (nz : ¬ (X.slots i).core.tree.array.IsZero) (nonunit : ¬ X.UnitAt i) :
    Factors.named X.m X.instructions i.val = none := by
  cases h : Factors.named X.m X.instructions i.val with
  | none => rfl
  | some γ =>
    exfalso
    let f : X.Expression := .mul (.base i) (.monomial (-γ))
    have value (x : Space (X.n+X.k)) (hx : x ∈ X.field.core.realDomain) :
        X.history.value f x = 1 := by
      have read := X.history.chain.describes x hx i γ h
      simp only [f,StageHistory.value,PacketFormula.value,PacketFormula.eval,read,
        Pi.neg_apply,neg_mul,Finset.sum_neg_distrib,neg_neg,← Real.exp_add,neg_add_cancel,Real.exp_zero]
    have one : PacketFormula.BoundedNear X.anchors.point X.b (fun _ => 1) :=
      ⟨1,1,one_pos,one_pos,Eventually.of_forall fun _ _ _ => by norm_num⟩
    have bound := one.of_domain_eq (P := X.field) (fun x hx => (value x hx).symm)
    have lim : Tendsto (X.history.value f ∘ X.anchors.point) atTop (𝓝 1) :=
      tendsto_const_nhds.congr fun a => (value _ (X.anchors.admissible a)).symm
    exact nonunit (X.unit_of_chosen_normalization calculus i nz γ f rfl bound one_ne_zero lim).2

/-- At positive leading order the leading monomial dominates the
vanishing scalar, so both signs of its normalization factor are
moderate at the scalar size itself. -/
theorem leadingOrder.moderate_normalization (order : leadingOrder X i p)
    (hp : 0 < p) (calculus : Packages.FormulaPacketClosure source)
    (nz : ¬ (X.slots i).core.tree.array.IsZero) :
    Factors.moderate (exponentCoordinates X.m (X.firstExponent i nz))
      (X.field.scale ∘ X.anchors.point) (fun a => min 1 |X.samples i a|) := by
  obtain ⟨nz',g,an,coeff,lower,_⟩ := order
  obtain ⟨ok,pos,_,_,formal,_⟩ := X.leading_normalization calculus i nz
  have zero : g X.b=0 := by
    simpa only [iteratedFDeriv_zero_apply] using lower 0 hp 0
  have normLim := X.history.tendsto_coefficient_tracking (X.division i nz) ok pos an
    ((formal true).trans (coeff true))
    (Tracks.self tendsto_id X.anchors.ordinary_converges) (Eventually.of_forall X.anchors.admissible)
  rw [zero] at normLim
  have small := normLim.abs.eventually (gt_mem_nhds (show |(0:ℝ)| < 1 by norm_num))
  have bound := monomial_eventually_le X.field X.anchors (X.first_nonnegative i nz)
  refine ⟨1,?_⟩
  filter_upwards [small,bound] with a hs hb
  have read := X.division_value i nz (X.anchors.point a)
  have positive : 0 < X.leadingSize i nz a := Real.exp_pos _
  have g : X.samples i a = X.leadingSize i nz a * X.history.value (X.division i nz) (X.anchors.point a) := by
    rw [read]
    change X.samples i a = X.leadingSize i nz a * (X.samples i a / X.leadingSize i nz a)
    rw [mul_div_cancel₀ _ positive.ne']
  change min 1 |X.samples i a| ^ 1 ≤ X.leadingSize i nz a ∧
    (min 1 |X.samples i a|)^1 ≤ (X.leadingSize i nz a)⁻¹
  rw [pow_one]
  refine ⟨(min_le_right _ _).trans ?_,(min_le_left _ _).trans ?_⟩
  · rw [g,abs_mul,abs_of_pos positive]
    exact mul_le_of_le_one_right positive.le hs.le
  · exact (one_le_inv₀ positive).mpr ((le_abs_self _).trans hb)

#print axioms not_named_of_nonunit
#print axioms leadingOrder.moderate_normalization

end Hilbert16.CleanRoom.InductionCases
