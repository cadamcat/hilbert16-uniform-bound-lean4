import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.Normalization.Nonempty
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.TaylorAtoms.AmbientJet
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.LeadingTargets
import Hilbert16.CleanRoom.Calculus.RealOrdinaryDerivative
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.DerivativeLaw
import Hilbert16.CleanRoom.DerivativeRule
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaResult
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.Multiplicity
import Hilbert16.CleanRoom.Operations
import Hilbert16.CleanRoom.OrdinaryLimit
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.RealLeading
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.ReverseTaylor
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Tools.BoundedExit
import Hilbert16.CleanRoom.Tools.RestrictionDerivative
import Hilbert16.CleanRoom.TrackGrowth
import Hilbert16.CleanRoom.TrackedRegime
import Hilbert16.CleanRoom.Unit
import Hilbert16.EliminationCharts.PacketReferenceTargets
import Hilbert16.EliminationCharts.PacketRestrictionComposition
import Hilbert16.EliminationCharts.SegmentTaylor
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.LocalElimination.TestLaws
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The rescaled Taylor derivatives identify the actual leading germ -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom
open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.EliminationCharts
open Hilbert16.LocalElimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}

namespace StageHistory

variable {Tag : Type} {M N K d : ℕ} {G : FlagSignature M K} {c : Space N}
  {Y : Fin (d+1) → RealPacketField Tag G N c}
  {B : PacketRegimeWitness (Y 0).core}

/-- Differentiation of a computed positive operand, including a
normalizing quotient, differentiates its actual exponent-zero germ. -/
theorem derivative_formula_coefficient (H : StageHistory source Y B)
    (f : PacketFormula (d+1) N M K) (z : Fin N) (g : Space N → ℝ)
    (an : AnalyticAt ℝ g c) (ok : (H.packet f).isSome)
    (pos : ((H.packet f).get ok).Positive)
    (coeff : ∀ sign, (((H.packet f).get ok).core.tree.array sign).coeff 0 = realCoefficientGerm g an)
    (p : ℕ) :
    ∃ Q : RealPacketField Tag G N c, ComplexDatumLaw Q.core ∧ Q.Positive ∧
      PacketRestriction (Y 0).core Q.core ∧
      EqOn Q.value (H.value ((PacketFormula.deriv z)^[p] f)) Q.core.realDomain ∧
      ∀ sign, (Q.core.tree.array sign).coeff 0 =
        realCoefficientGerm (ambientJet (List.replicate p z) g)
          (analyticAt_ambientJet an (List.replicate p z)) := by
  induction p with
  | zero =>
    have result := H.packet_result _ (Option.some_get ok).symm
    exact ⟨_,result.complex,pos,result.1,result.2.2.1,coeff⟩
  | succ p ih =>
    obtain ⟨Q,law,positive,cut,value,hCoeff⟩ := ih
    rw [Function.iterate_succ_apply']
    let J := Calculation.selectedDerivative Q.core law (Fin.castAdd K z)
    let D := Calculation.derivative_law Q.core law (Fin.castAdd K z)
    have actual (x) (hx : x ∈ J.core.realDomain) :
        J.core.realFunction x =
          (fderiv ℝ (H.value ((PacketFormula.deriv z)^[p] f)) x
            (Pi.single (Fin.castAdd K z) 1) : ℂ) :=
      Calculation.derivative_real_identity law (Fin.castAdd K z) value x hx
    let Z := realize J.core D (fun x hx => by rw [actual x hx, Complex.ofReal_im])
    refine ⟨Z,D,J.positive positive,packetRestriction_comp cut J.restriction,?_,?_⟩
    · intro x hx
      exact (congrArg Complex.re (actual x hx)).trans (Complex.ofReal_re _)
    · intro sign
      exact derivativeRealField_zero_coefficient Q z J positive (ambientJet (List.replicate p z) g)
        (analyticAt_ambientJet an _) sign (hCoeff sign)

/-- The selected positive derivative reads the ordinary limit of its
own real field at any tracked sequence. -/
theorem derivative_formula_tracking (H : StageHistory source Y B)
    (f : PacketFormula (d+1) N M K) (z : Fin N) (g : Space N → ℝ)
    (an : AnalyticAt ℝ g c) (ok : (H.packet f).isSome)
    (pos : ((H.packet f).get ok).Positive)
    (coeff : ∀ sign, (((H.packet f).get ok).core.tree.array sign).coeff 0 = realCoefficientGerm g an)
    (p : ℕ) {x : ℕ → Space (N+K)} {s : ℕ → ℕ}
    (track : Tracks B.point c x s) (inside : ∀ᶠ a in atTop, x a ∈ (Y 0).core.realDomain) :
    Tendsto (fun a => H.value ((PacketFormula.deriv z)^[p] f) (x a)) atTop
      (𝓝 (ambientJet (List.replicate p z) g c)) := by
  obtain ⟨Q,law,positive,cut,value,read⟩ := H.derivative_formula_coefficient f z g an ok pos coeff p
  obtain ⟨limit⟩ := limit_of_positive Q law positive
  let v := H.value ((PacketFormula.deriv z)^[p] f)
  have every (W : PacketRegimeWitness (Y 0).core) :
      Tendsto (fun a => v (W.point a)) atTop (𝓝 (ambientJet (List.replicate p z) g c)) := by
    have bound := limit_at_anchors (P := Y 0) (A := W) cut limit true
    rw [read true] at bound
    change Tendsto _ _ (𝓝 (ambientJet (List.replicate p z) g c : ℂ)) at bound
    refine ((Complex.continuous_re.tendsto _).comp bound).congr' ?_
    filter_upwards [packetRestriction_eventually_mem_regime cut W
      (PacketRequest.nonempty M N K c).some] with a ha
    exact value ha
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  exact track.test inside (fun y => dist (v y) (ambientJet (List.replicate p z) g c) < ε)
    fun W => Metric.tendsto_nhds.mp (every W) ε hε

end StageHistory

namespace InductionCases

variable {E : Endpoint source}

/-- If the finite normalized jets at the actual lifted anchors have
the Taylor-polynomial limits, the ordinary leading coefficient itself
has those derivatives. No additional choice of its germ is needed. -/
theorem BoundedTaylorReading.of_normalized_jet_limits
    (calculus : Packages.FormulaPacketClosure source) (i : Fin (E.d+1))
    (nz : ¬ (E.slots i).core.tree.array.IsZero)
    (p : ℕ) (z : Fin E.n) (top : ℝ) (top_nonzero : top ≠ 0)
    (γ : ℕ → ℝ) (survives : ∃ q < p-1, γ q ≠ 0) (u : ℝ)
    (limits : ∀ q < p, Tendsto (fun a =>
      ambientJet (List.replicate q (Fin.castAdd E.k z))
        (E.history.value (E.division i nz)) (E.anchors.point a))
        atTop (𝓝 (((Polynomial.derivative^[q]) (VisibleCenter.polynomial p top top⁻¹ γ)).eval u))) :
    Nonempty (BoundedTaylorReading E i p) := by
  obtain ⟨ok,pos,_,_,formal,_⟩ := E.leading_normalization calculus i nz
  let R := (E.history.packet (E.division i nz)).get ok
  have law := (E.history.packet_result _ (Option.some_get ok).symm).complex
  obtain ⟨g,an,coeff⟩ := real_zero_coefficient R law.choose.regime pos (realLeadingSeparation law.choose)
  refine ⟨⟨nz,g,an,fun sign => (formal sign).symm.trans (coeff sign),
    z,top,top_nonzero,γ,survives,u,?_⟩⟩
  intro q hq
  have lim := E.history.derivative_formula_tracking (E.division i nz) z g an ok pos coeff q
    (Tracks.self tendsto_id E.anchors.ordinary_converges) (Eventually.of_forall E.anchors.admissible)
  rw [ambientJet_replicate an] at lim
  have known : Tendsto (fun a => ambientJet (List.replicate q (Fin.castAdd E.k z))
      (E.history.value (E.division i nz)) (E.anchors.point a)) atTop
      (𝓝 (iteratedFDeriv ℝ q g E.b (fun _ => Pi.single z 1))) := lim.congr fun a => by
    simp only [StageHistory.value,PacketFormula.value,PacketFormula.eval_iterate_deriv,Function.comp_apply,id_eq]
  exact tendsto_nhds_unique known (limits q hq)

#print axioms StageHistory.derivative_formula_coefficient
#print axioms StageHistory.derivative_formula_tracking
#print axioms BoundedTaylorReading.of_normalized_jet_limits

end InductionCases
end Hilbert16.CleanRoom
