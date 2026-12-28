import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.ComplexPathLifts
import Hilbert16.Blueprint.FlagCalculus.ImplicitCoefficientTailsData
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.RawCoefficientFamily
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FrameOverlay
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.MonomialEstimates
import Hilbert16.ExponentialMonomial.Raw
import Hilbert16.ExponentialMonomial.SeriesTail
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.RawEvaluation
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.TransitionEvaluations
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.TransitionRemainders
import Hilbert16.PacketCalculus.Arithmetic
import Hilbert16.PacketCalculus.ArithmeticCore
import Hilbert16.PacketCalculus.LiftedEvaluation
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
import Hilbert16.PacketCalculus.OutputEstimates
import Hilbert16.PacketCalculus.PolyItems
import Hilbert16.PacketCalculus.SourceRequirements
import Hilbert16.Retest.FormalArray
/-!
# Actual terminal input remainders on a retained child set

Source: 04-calculus.tex:245–313.
-/

noncomputable section

namespace Hilbert16.FramePolynomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.ExponentialMonomial
open scoped BigOperators

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {s : ℕ}

variable (A : PacketTuple C s) (X O : PacketRequest m n k b) (hXO : X.Refines O)
  {ι : Type} (T : ControlledPacketTests F b O ι)
  (context : ∀ i, PacketEvaluation C
    ((T.test i).weaken (PacketRequest.frameOverlay_refines_right hXO)))
  (source : ∀ e i, PacketEvaluation (A.core e)
    ((T.test i).weaken (PacketRequest.frameOverlay_refines_right hXO)))
  (bands : ∀ e i, (source e i).lift = (context i).lift)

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

/-- On retained children with known domains, the terminal input remainder is the actual input remainder. -/
theorem frameSubTerminalRemainderJet_input_terms (i : ι)
    (t : TransitionRequest m) (hlast : t.band.val + 1 = m)
    (e : Fin s) (terms : Finset ℝ)
    (hterms : ∀ c ∈ terms, c ∈ (A.core e).tree.children t.sign t.band t.prefixValues)
    (hparent : ∀ β ∈ polyRawSourcePrefixes A t.sign (.input e) t.band.castSucc t.prefixValues,
      (t.sign, ⟨t.band.castSucc, β⟩) ∈
        X.labels)
    (word : List (ComplexDerivativeSlot (n + k)))
    {z : ℂ} (hz : z ∈ ((T.test i).geometry.room t.sign t.band).domain)
    (hchildD : ∀ c ∈ terms,
      z ∈ (source e i).domain t.sign (PacketLabel.child t.band t.prefixValues c))
    (hdom : ∀ c ∈ terms,
      (T.test i).ordinary.value z ∈
        ((A.core e).coefficient t.sign
          (castLeaf (PacketLabel.child t.band t.prefixValues c) hlast)).domain) :
    frameSubTerminalRemainderJet A X O hXO T context source bands i t hlast
      (.input e) terms hparent word z =
      transitionRemainderJet
        (source e i)
        t terms word z := by
  let E_e := source e i
  unfold frameSubTerminalRemainderJet transitionRemainderJet
  rw [frameSubBandEvaluation_input_jet A X O hXO T context source bands i
    t.sign t.band e t.prefixValues hparent word z]
  change _ - ∑ c ∈ terms, _ = _
  congr 1
  apply Finset.sum_congr rfl
  intro c hc
  apply list_sum_congr
  intro qp _
  rw [← frameInput_transitionWeightJet A X O hXO T context source bands e i
    t.sign t.band c qp.1 hz]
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
        ((T.test i).input z) :=
    liftedEvaluation_jet_of_label_eq E_e t.sign hleaf hchild_leaf r qp.2
  have hord : ordinaryProjection ((T.test i).input z) ∈
      ((A.core e).coefficient t.sign ν).domain := by
    rw [ordinaryProjection_test_input (T.test i) z]
    exact hdom c hc
  have hev : (fun y => ((A.core e).coefficient t.sign ν).value (ordinaryProjection y)) =ᶠ[
      nhds ((T.test i).input z)]
      ((A.core e).raw t.sign (PacketLabel.leaf m ν)).value r.representative := by
    filter_upwards [
      (((A.core e).raw t.sign (PacketLabel.leaf m ν)).domain_open r.representative).mem_nhds r.contains,
      (((ordinaryLifted Unit k ((A.core e).coefficient t.sign ν)).domain_open ()).mem_nhds hord)]
      with y hyr hyc
    exact ((A.core e).terminal_identity t.sign ν r.representative y hyr hyc).symm
  exact (congrArg (fun f => complexIndependentJet qp.2 f ((T.test i).input z)) hval_eq).trans
    (((Hilbert16.Blueprint.complexIndependentJet_eventuallyEq hev qp.2).self_of_nhds).trans
      hjet_r.symm)

end Hilbert16.FramePolynomial
