import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.TaylorAtoms.AmbientJet
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteBoundedExit
import Hilbert16.CleanRoom.Calculus.PreparedRouteBoundedJetReader
import Hilbert16.CleanRoom.Calculus.PreparedRouteBounds
import Hilbert16.CleanRoom.Calculus.PreparedRouteChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteFormulaReads
import Hilbert16.CleanRoom.Calculus.PreparedRouteFormulaState
import Hilbert16.CleanRoom.Calculus.PreparedRouteFrozenLimit
import Hilbert16.CleanRoom.Calculus.PreparedRouteHistory
import Hilbert16.CleanRoom.Calculus.PreparedRoutePrescribedNormalization
import Hilbert16.CleanRoom.Calculus.PreparedRouteRawLibrary
import Hilbert16.CleanRoom.Direction
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Multiplicity
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.ReverseTaylor
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
import Hilbert16.EliminationCharts.SegmentTaylor
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The prescribed Taylor quotient at the prepared calibrated hit -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Filter Polynomial Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.PacketFormula Hilbert16.EliminationCharts
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {later : LaterWordsFamily}

/-- The fixed physical normalization pays the genuine leading
exponent if it is bounded and its finite Taylor jets have the
selected polynomial limits.
Source: `05-elimination.tex:763–796`. -/
theorem PreparedBoundedTaylorReading.of_prescribed_jet_limits (E : PreparedEndpoint later source)
    (formation : PreparedFormulaFormation (@later E.m E.n E.k E.b) E.slots E.anchors)
    (nonzero : ¬ (E.slots 0).core.tree.array.IsZero) (η : Space E.m)
    (bounded : BoundedNear E.anchors.point E.b (value E.slots (.mul (.base 0) (.monomial (-η)))))
    (p : ℕ) (high : 1 < p) (z : Fin E.n) (top : ℝ) (top_nonzero : top ≠ 0)
    (γ : ℕ → ℝ) (survives : ∃ q < p-1, γ q ≠ 0) (u : ℝ)
    (limits : ∀ q < p, Tendsto (fun a =>
      ambientJet (List.replicate q (Fin.castAdd E.k z))
        (value E.slots (.mul (.base 0) (.monomial (-η)))) (E.anchors.point a)) atTop
      (𝓝 (((Polynomial.derivative^[q]) (VisibleCenter.polynomial p top top⁻¹ γ)).eval u))) :
    (first_paired_exponent (E.slots 0).core nonzero).choose = exponentOfCoordinates E.m η ∧
      Nonempty (PreparedBoundedTaylorReading E p) := by
  let ν := (first_paired_exponent (E.slots 0).core nonzero).choose
  let f : PacketFormula (E.d + 1) E.n E.m E.k := .mul (.base 0) (.monomial (-η))
  have valid : Stage.wellFormed E.slots E.anchors f := ⟨trivial, trivial⟩
  have first : FirstPairedExponent (E.slots 0).core ν := (first_paired_exponent _ nonzero).choose_spec
  obtain ⟨read, lower, coefficient⟩ := formation.prescribed_shift E.chain.ready.1 0 ν first η
  have positive := read.positive_of_bound bounded
  obtain ⟨L⟩ := read.ordinary_limit positive
  have deriv (q : ℕ) (hq : q < p) :
      iteratedFDeriv ℝ q L.value E.b (fun _ => Pi.single z 1) =
        ((Polynomial.derivative^[q]) (VisibleCenter.polynomial p top top⁻¹ γ)).eval u := by
    obtain ⟨D, pos, rule⟩ := formation.derivative_formula_power_read E.chain.ready.1 f valid z read
      positive L.analytic_at L.zero_coefficient q
    obtain ⟨J⟩ := D.ordinary_limit pos
    have predicted := D.tendsto_frozen J E.anchors.point id strictMono_id
      E.anchors.ordinary_converges (fun _ => rfl)
    rw [D.limit_value_of_coefficient J (analyticAt_ambientJet L.analytic_at _) (rule true),
      repeated_jet L.analytic_at z q] at predicted
    have actual := predicted.congr fun a => congrFun
      (eval_iterate_deriv f z (fun e => (E.slots e).value) (E.slots 0).scale q) (E.anchors.point a)
    exact tendsto_nhds_unique actual (limits q hq)
  let poly := VisibleCenter.polynomial p top top⁻¹ γ
  have polyNZ : poly ≠ 0 := by
    intro impossible
    have highest := congrArg (fun q : ℝ[X] => q.coeff p) impossible
    change (VisibleCenter.polynomial p top top⁻¹ γ).coeff p = 0 at highest
    rw [VisibleCenter.coefficient, if_neg (by omega), if_pos rfl, zero_add] at highest
    exact (div_ne_zero (mul_ne_zero top_nonzero (pow_ne_zero _ (inv_ne_zero top_nonzero)))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))) highest
  let q := poly.rootMultiplicity u
  have small : q < p := VisibleCenter.smaller_order p high top top_nonzero γ survives u
  have survivesJet : ((Polynomial.derivative^[q]) poly).eval u ≠ 0 := by
    rw [eval_iterate_derivative_rootMultiplicity, nsmul_eq_mul]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
      (eval_divByMonic_pow_rootMultiplicity_ne_zero _ polyNZ)
  have survivesGerm : realCoefficientGerm L.value L.analytic_at ≠ 0 := by
    intro zero
    have asGerm := congrArg Subtype.val zero
    change ((fun x => (L.value x : ℂ)) : Germ (𝓝 E.b) ℂ) =
      ((fun _ : Space E.n => (0 : ℂ)) : Germ (𝓝 E.b) ℂ) at asGerm
    have eqReal : L.value =ᶠ[𝓝 E.b] (fun _ => (0 : ℝ)) :=
      (Germ.coe_eq.mp asGerm).mono fun _ eq => Complex.ofReal_eq_zero.mp eq
    have jets := eqReal.iteratedFDeriv ℝ q
    have valueZero := congrArg
      (fun (B : ContinuousMultilinearMap ℝ (fun _ : Fin q => Space E.n) ℝ) => B (fun _ => Pi.single z 1))
      jets.eq_of_nhds
    simp only [iteratedFDeriv_fun_zero, Pi.zero_apply, ContinuousMultilinearMap.zero_apply] at valueZero
    exact survivesJet ((deriv q small).symm.trans valueZero)
  have shift : ν = exponentOfCoordinates E.m η := first_of_prescribed_shift 0 first η positive lower coefficient
    ⟨true, fun h => survivesGerm ((L.zero_coefficient true).symm.trans h)⟩
  have exponent : exponentCoordinates E.m ν = η := by rw [shift, exponentCoordinates_ofCoordinates]
  exact ⟨shift, PreparedBoundedTaylorReading.of_jet_limits E formation nonzero p z top top_nonzero γ survives u
    (by simpa only [ν, exponent] using limits)⟩

#print axioms PreparedBoundedTaylorReading.of_prescribed_jet_limits

end Hilbert16.CleanRoom.Route
