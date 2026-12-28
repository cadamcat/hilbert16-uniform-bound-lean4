import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.NearJets
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.TaylorAtoms.AmbientJet
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.LeadingTargets
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaResult
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.Multiplicity
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.RawFormation
import Hilbert16.CleanRoom.RealLeading
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.ReverseTaylor
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Tools.BoundedExit
import Hilbert16.CleanRoom.Tools.BoundedGermRead
import Hilbert16.CleanRoom.Tools.ChosenNormalization
import Hilbert16.CleanRoom.TrackGrowth
import Hilbert16.EliminationCharts.SegmentTaylor
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.LocalElimination.TestLaws
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The prescribed normalized quotient in the bounded branch -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.InductionCases
open Filter Set Polynomial Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.EliminationCharts
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {E : Endpoint source}

/-- Differentiated limits of a uniformly bounded prescribed quotient
identify the actual leading germ even at a zero of the polynomial.
The surviving polynomial derivative also proves the prescribed
normalizing exponent is the actual first one. -/
theorem BoundedTaylorReading.of_chosen_jet_limits
    (calculus : Packages.FormulaPacketClosure source) (i : Fin (E.d+1))
    (nz : ¬ (E.slots i).core.tree.array.IsZero) (ν : Space E.m)
    (f : PacketFormula (E.d+1) E.n E.m E.k)
    (eq : f = .mul (.base i) (.monomial (-ν)))
    (bounded : PacketFormula.BoundedNear E.anchors.point E.b (E.history.value f))
    (p : ℕ) (high : 1 < p) (z : Fin E.n) (top : ℝ) (top_nonzero : top ≠ 0)
    (γ : ℕ → ℝ) (survives : ∃ q < p-1, γ q ≠ 0) (u : ℝ)
    (limits : ∀ q < p, Tendsto (fun a =>
      ambientJet (List.replicate q (Fin.castAdd E.k z))
        (E.history.value f) (E.anchors.point a))
        atTop (𝓝 (((Polynomial.derivative^[q]) (VisibleCenter.polynomial p top top⁻¹ γ)).eval u))) :
    E.firstExponent i nz = exponentOfCoordinates E.m ν ∧
      Nonempty (BoundedTaylorReading E i p) := by
  have adm : Stage.wellFormed E.slots E.anchors f := by
    subst f
    exact ⟨trivial,trivial⟩
  obtain ⟨ok,result,pay⟩ := (calculus.1 E).1 f adm
  have pos := result.2.2.2 bounded
  let R := (E.history.packet f).get ok
  have law := (E.history.packet_result _ (Option.some_get ok).symm).complex
  obtain ⟨g,an,coeff⟩ := real_zero_coefficient R law.choose.regime pos (realLeadingSeparation law.choose)
  have read (q : ℕ) (hq : q < p) :
      iteratedFDeriv ℝ q g E.b (fun _ => Pi.single z 1) =
        ((Polynomial.derivative^[q]) (VisibleCenter.polynomial p top top⁻¹ γ)).eval u := by
    have lim := E.history.derivative_formula_tracking f z g an ok pos coeff q
      (Tracks.self tendsto_id E.anchors.ordinary_converges) (Eventually.of_forall E.anchors.admissible)
    rw [ambientJet_replicate an] at lim
    have known : Tendsto (fun a => ambientJet (List.replicate q (Fin.castAdd E.k z))
        (E.history.value f) (E.anchors.point a)) atTop
        (𝓝 (iteratedFDeriv ℝ q g E.b (fun _ => Pi.single z 1))) := lim.congr fun a => by
      simp only [StageHistory.value,PacketFormula.value,PacketFormula.eval_iterate_deriv,Function.comp_apply,id_eq]
    exact tendsto_nhds_unique known (limits q hq)
  let poly := VisibleCenter.polynomial p top top⁻¹ γ
  have polyNZ : poly ≠ 0 := by
    intro impossible
    have highest := congrArg (fun q : ℝ[X] => q.coeff p) impossible
    change (VisibleCenter.polynomial p top top⁻¹ γ).coeff p = 0 at highest
    rw [VisibleCenter.coefficient,if_neg (by omega),if_pos rfl,zero_add] at highest
    exact (div_ne_zero (mul_ne_zero top_nonzero (pow_ne_zero _ (inv_ne_zero top_nonzero)))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))) highest
  let q := poly.rootMultiplicity u
  have small : q < p := VisibleCenter.smaller_order p high top top_nonzero γ survives u
  have deriv : ((Polynomial.derivative^[q]) poly).eval u ≠ 0 := by
    rw [eval_iterate_derivative_rootMultiplicity,nsmul_eq_mul]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
      (eval_divByMonic_pow_rootMultiplicity_ne_zero _ polyNZ)
  have germNZ : realCoefficientGerm g an ≠ 0 := by
    intro zero
    have asGerm := congrArg Subtype.val zero
    change ((fun x => (g x : ℂ)) : Germ (𝓝 E.b) ℂ) = ((fun _ : Space E.n => (0 : ℂ)) : Germ (𝓝 E.b) ℂ) at asGerm
    have eqReal : g =ᶠ[𝓝 E.b] (fun _ => (0 : ℝ)) := by
      filter_upwards [Germ.coe_eq.mp asGerm] with x hx
      exact Complex.ofReal_eq_zero.mp hx
    have jets := eqReal.iteratedFDeriv ℝ q
    have value := congrArg (fun (L : ContinuousMultilinearMap ℝ (fun _ : Fin q => Space E.n) ℝ) =>
      L (fun _ => Pi.single z 1)) jets.self_of_nhds
    simp only [iteratedFDeriv_fun_zero, Pi.zero_apply, ContinuousMultilinearMap.zero_apply] at value
    exact deriv ((read q small).symm.trans value)
  have first := E.first_of_chosen_normalization i nz ν f eq ok pos
    ⟨true,fun h => germNZ ((coeff true).symm.trans h)⟩
  have formal := PacketFormula.chosen_shift E.slots E.anchors i (E.firstExponent i nz)
    (first_paired_exponent _ nz).choose_spec ν (by
      have chosen := (Option.some_get ok).symm
      change f.interpret E.slots E.anchors = some R at chosen
      rwa [eq] at chosen)
  rw [first,sub_self] at formal
  exact ⟨first,⟨⟨nz,g,an,fun sign => by rw [first]; exact (formal.2 sign).symm.trans (coeff sign),
    z,top,top_nonzero,γ,survives,u,read⟩⟩⟩

#print axioms BoundedTaylorReading.of_chosen_jet_limits

end Hilbert16.CleanRoom.InductionCases
