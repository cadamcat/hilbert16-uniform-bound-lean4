import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.ComplexPathLifts
import Hilbert16.Blueprint.FlagCalculus.ImplicitCoefficientTailsData
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.LooseSourceTuples
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.RawCoefficientFamily
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OverlayRefinesRight
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.MonomialEstimates
import Hilbert16.ExponentialMonomial.Raw
import Hilbert16.ExponentialMonomial.SeriesTail
import Hilbert16.PacketCalculus.Arithmetic
import Hilbert16.PacketCalculus.ArithmeticCore
import Hilbert16.PacketCalculus.LiftedEvaluation
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
import Hilbert16.PacketCalculus.OutputEstimates
import Hilbert16.PacketCalculus.Pending.PolySourceAlgebra
import Hilbert16.PacketCalculus.PolyItems
import Hilbert16.PacketCalculus.PreparedEvaluation
import Hilbert16.PacketCalculus.PreparedPolynomialEvaluations
import Hilbert16.PacketCalculus.SourceRequirements
import Hilbert16.Retest.FormalArray
/-! # Terminal input remainders at a retained child set with known domains -/

noncomputable section

namespace Hilbert16.PacketCalculus.SourceAlgebra

open Hilbert16.Blueprint Hilbert16.ExponentialMonomial

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

private theorem packetLabel_eq_leaf' {m : ℕ} (α : PacketLabel m)
    (h : α.1.val = m) :
    α = PacketLabel.leaf m (castLeaf α h) := by
  rcases α with ⟨d, c⟩
  have hd : d = Fin.last m := Fin.ext h
  subst hd
  rfl

private theorem liftedEvaluation_jet_of_label_eq {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C' : PacketCore Tag F n b}
    {R' : PacketRequest m n k b} {T' : PacketTest F n b R'}
    (E : PacketEvaluation C' T') (sign : Bool) {α β : PacketLabel m} (h : α = β)
    {z : ℂ} (hz : z ∈ E.domain sign β)
    (r : RepresentativeAt (C'.raw sign β) (E.raw sign β).lift (T'.input z))
    (word : List (ComplexDerivativeSlot (n + k))) :
    (E.raw sign α).jet word z =
      complexIndependentJet word ((C'.raw sign β).value r.representative) (T'.input z) := by
  subst h
  exact evaluation_jet_at_representative (E.raw sign α) hz r word

/-- At an input, the terminal remainder over any retained child set whose leaf
and coefficient domains are known is the prepared input's remainder.
Source: 04-calculus.tex:46–49,291–309. -/
theorem polySubTerminalTransitionRemainderJet_input_terms_eq (A : PacketTuple C s)
    (evalMap : ∀ i, LooseEvaluationMap C (A.core i))
    (p : PacketPolynomial s)
    (W Q_base : PacketRequest m n k b)
    (hMO : ((polyOrdinaryEvaluationMap { A with evaluationMap := evalMap } p).prepare
      W).Refines Q_base)
    {T_base : PacketTest F n b Q_base}
    (E_base : PacketEvaluation C T_base)
    (t : TransitionRequest m) (hlast : t.band.val + 1 = m)
    (e : Fin s) (terms : Finset ℝ)
    (hterms : ∀ c ∈ terms, c ∈ (A.core e).tree.children t.sign t.band t.prefixValues)
    (hparent : ∀ β ∈ polyRawSourcePrefixes A t.sign (.input e) t.band.castSucc t.prefixValues,
      (t.sign, ⟨t.band.castSucc, β⟩) ∈
        (polyOrdinarySourceRequest A p (polyTransitionClosure A p W)).labels)
    (word : List (ComplexDerivativeSlot (n + k)))
    {z : ℂ} (hz : z ∈ (T_base.geometry.room t.sign t.band).domain)
    (hchildD : ∀ c ∈ terms,
      z ∈ ((evalMap e).evaluateOverlay
        (((commonSourcePreparation { A with evaluationMap := evalMap }
          (polyOrdinarySourceRequest A p (polyTransitionClosure A p W))).source e).trans hMO)
        E_base).domain t.sign (PacketLabel.child t.band t.prefixValues c))
    (hdom : ∀ c ∈ terms,
      T_base.ordinary.value z ∈
        ((A.core e).coefficient t.sign
          (castLeaf (PacketLabel.child t.band t.prefixValues c) hlast)).domain) :
    polySubTerminalTransitionRemainderJet A evalMap p W Q_base hMO E_base t hlast
      (.input e) terms hparent word z =
      transitionRemainderJet
        ((evalMap e).evaluateOverlay
          (((commonSourcePreparation { A with evaluationMap := evalMap }
            (polyOrdinarySourceRequest A p (polyTransitionClosure A p W))).source e).trans hMO)
          E_base)
        t terms word z := by
  let E_e := (evalMap e).evaluateOverlay
    (((commonSourcePreparation { A with evaluationMap := evalMap }
      (polyOrdinarySourceRequest A p (polyTransitionClosure A p W))).source e).trans hMO)
    E_base
  unfold polySubTerminalTransitionRemainderJet transitionRemainderJet
  rw [polySubBandScopedEval_input_jet_eq A evalMap p W Q_base hMO E_base
    t.sign t.band e t.prefixValues hparent word z]
  change _ - ∑ c ∈ terms, _ = _
  congr 1
  apply Finset.sum_congr rfl
  intro c hc
  apply list_sum_congr
  intro qp _
  rw [← transitionWeightJet_evaluateWeaken_eq (evalMap e) (A.logarithm e)
    (((commonSourcePreparation { A with evaluationMap := evalMap }
      (polyOrdinarySourceRequest A p (polyTransitionClosure A p W))).source e).trans hMO)
    E_base t.sign t.band c qp.1 hz]
  congr 1
  have hmem : c ∈ (A.core e).tree.children t.sign t.band t.prefixValues := hterms c hc
  let ν := castLeaf (PacketLabel.child t.band t.prefixValues c) hlast
  have hval_eq : (fun y : ComplexSpace (n + k) =>
      (polyTerminalCoefficient A (.input e) t.sign ν).value (ordinaryProjection y)) =
      (fun y : ComplexSpace (n + k) =>
        ((A.core e).coefficient t.sign ν).value (ordinaryProjection y)) := by
    funext y
    exact congrFun (polyTerminalCoefficient_input_value_of_mem_children A e t.sign t.band hlast
      t.prefixValues c hmem) (ordinaryProjection y)
  have hleaf : PacketLabel.child t.band t.prefixValues c = PacketLabel.leaf m ν :=
    packetLabel_eq_leaf' (PacketLabel.child t.band t.prefixValues c) hlast
  have hchild_leaf : z ∈ E_e.domain t.sign (PacketLabel.leaf m ν) :=
    hleaf ▸ hchildD c hc
  obtain ⟨r⟩ := (E_e.raw t.sign (PacketLabel.leaf m ν)).sample_representative hchild_leaf
  have hjet_r : (E_e.raw t.sign (PacketLabel.child t.band t.prefixValues c)).jet qp.2 z =
      complexIndependentJet qp.2
        (((A.core e).raw t.sign (PacketLabel.leaf m ν)).value r.representative)
        (T_base.input z) :=
    liftedEvaluation_jet_of_label_eq E_e t.sign hleaf hchild_leaf r qp.2
  have hord : ordinaryProjection (T_base.input z) ∈
      ((A.core e).coefficient t.sign ν).domain := by
    rw [ordinaryProjection_test_input T_base z]
    exact hdom c hc
  have hev : (fun y => ((A.core e).coefficient t.sign ν).value (ordinaryProjection y)) =ᶠ[
      nhds (T_base.input z)]
      ((A.core e).raw t.sign (PacketLabel.leaf m ν)).value r.representative := by
    filter_upwards [
      (((A.core e).raw t.sign (PacketLabel.leaf m ν)).domain_open r.representative).mem_nhds r.contains,
      (((ordinaryLifted Unit k ((A.core e).coefficient t.sign ν)).domain_open ()).mem_nhds hord)]
      with y hyr hyc
    exact ((A.core e).terminal_identity t.sign ν r.representative y hyr hyc).symm
  exact (congrArg (fun f => complexIndependentJet qp.2 f (T_base.input z)) hval_eq).trans
    (((Hilbert16.Blueprint.complexIndependentJet_eventuallyEq hev qp.2).self_of_nhds).trans
      hjet_r.symm)

end Hilbert16.PacketCalculus.SourceAlgebra
