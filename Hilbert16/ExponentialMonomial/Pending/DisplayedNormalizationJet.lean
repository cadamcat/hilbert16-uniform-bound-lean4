import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.ImplicitCoefficientTailsData
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.DisplayedCore
import Hilbert16.ExponentialMonomial.DisplayedPlanData
import Hilbert16.ExponentialMonomial.MonomialAnchorTests
import Hilbert16.ExponentialMonomial.MonomialEstimates
import Hilbert16.ExponentialMonomial.Pending.DisplayedMergeRefinesRight
import Hilbert16.PacketCalculus.ExponentialTranslation
import Hilbert16.PacketCalculus.FormalRateTranslation
import Hilbert16.PacketCalculus.MonomialFormula
/-!
# Normalization jets of the displayed monomial

The displayed core and its base share their logarithms, and the displayed
evaluation keeps the base logarithm evaluations. Every evaluation of the
normalization formula therefore has the same independent jets on its band.
-/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The displayed normalization has the jets of any base evaluation of the same
normalization formula.
Sketch: at `z` take the two local formulas (`FormulaEvaluation.local_formula`)
on open sets `W`, `W'` around `T.input z`. Both evaluate
`exp (∑ i, ν i * exp (log_i))` with logarithm representatives whose tags are the
same band lift (`logarithm_lift`), so the two atom valuations agree on
`W ∩ W'` by `LiftedFunction.overlap`. Hence the two formula values agree on a
neighbourhood of `T.input z`, and their independent jets at `T.input z` agree
(jets depend only on the germ). -/
theorem displayedNormalization_jet_eq_base (F : FlagSignature m k)
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {R Q : PacketRequest m n k b}
    (h_src : (displayedSourceRequest F C γ scaleCoeff scaleRep R).Refines Q)
    {ι : Type} (A_base : ControlledPacketTests F b Q ι)
    (E_base : ∀ i, PacketEvaluation C (A_base.test i))
    (i : ι) (sign : Bool) (r : NormalizationRequest m)
    (hr : r ∈ (displayedMergeRequest F C γ scaleCoeff scaleRep R Q).normalizations)
    (N : FormulaEvaluation (E_base i) (PacketFormula.normalization sign r.band r.exponent)
      ((A_base.test i).geometry.room sign r.band).domain)
    (word : List (ComplexDerivativeSlot (n + k))) {z : ℂ}
    (hz : z ∈ ((A_base.test i).geometry.room sign r.band).domain) :
    (displayedNormalization F C γ scaleCoeff scaleRep R ι
      (A_base.weaken (displayedMergeRequest_refines_right F C γ scaleCoeff scaleRep R Q h_src) rfl)
      (fun i => displayedEvaluationOfBase F C γ scaleCoeff scaleRep h_src (E_base i))
      i sign r hr).jet word z = N.jet word z := by
  let h_weaken := displayedMergeRequest_refines_right F C γ scaleCoeff scaleRep R Q h_src
  let A_disp := A_base.weaken h_weaken rfl
  let E_disp := fun i => displayedEvaluationOfBase F C γ scaleCoeff scaleRep h_src (E_base i)
  let M := displayedNormalization F C γ scaleCoeff scaleRep R ι A_disp E_disp i sign r hr
  have hzM : z ∈ ((A_disp.test i).geometry.room sign r.band).domain :=
    (A_base.test i).mem_weaken_domain_of_backstep h_weaken rfl hz
  obtain ⟨WM, vM, hWM_open, hxM, hM_atoms, -, hM_jet⟩ := M.local_formula z hzM
  obtain ⟨WN, vN, hWN_open, hxN, hN_atoms, -, hN_jet⟩ := N.local_formula z hz
  let x₀ := (A_base.test i).input z
  have h_open : IsOpen (WM ∩ WN) := hWM_open.inter hWN_open
  have hx₀ : x₀ ∈ WM ∩ WN := ⟨hxM, hxN⟩
  have heq : Set.EqOn
      ((PacketFormula.normalization sign r.band r.exponent).eval vM)
      ((PacketFormula.normalization sign r.band r.exponent).eval vN)
      (WM ∩ WN) := by
    intro w hw
    have hval : ∀ l : Fin m, vM (.logarithm sign r.band l) w = vN (.logarithm sign r.band l) w := by
      intro l
      have haM : (PacketAtom.logarithm sign r.band l : PacketAtom (displayedCore F C γ scaleCoeff scaleRep)) ∈
          (PacketFormula.normalization sign r.band r.exponent).atoms := by
        rw [normalization_atoms]
        exact ⟨l, rfl⟩
      have haN : (PacketAtom.logarithm sign r.band l : PacketAtom C) ∈
          (PacketFormula.normalization sign r.band r.exponent).atoms := by
        rw [normalization_atoms]
        exact ⟨l, rfl⟩
      obtain ⟨rM, htagM, hdomM, hvalM⟩ := hM_atoms _ haM
      obtain ⟨rN, htagN, hdomN, hvalN⟩ := hN_atoms _ haN
      have h1 : (C.logarithm sign r.band l).tag rM = (E_base i).lift sign r.band := by
        exact htagM.trans (((E_disp i).logarithm_lift sign r.band l).trans
          (congrFun (congrFun (displayedEvaluationOfBase_lift F C γ scaleCoeff scaleRep h_src (E_base i)) sign) r.band))
      have h2 : (C.logarithm sign r.band l).tag rN = (E_base i).lift sign r.band := by
        exact htagN.trans ((E_base i).logarithm_lift sign r.band l)
      have htag : (C.logarithm sign r.band l).tag rM = (C.logarithm sign r.band l).tag rN :=
        h1.trans h2.symm
      have hoverlap := (C.logarithm sign r.band l).overlap rM rN htag
      have hw_dom : w ∈ (C.logarithm sign r.band l).domain rM ∩ (C.logarithm sign r.band l).domain rN :=
        ⟨hdomM hw.1, hdomN hw.2⟩
      exact (hvalM hw.1).trans ((hoverlap hw_dom).trans (hvalN hw.2).symm)
    have hsum : (∑ l, (r.exponent l : ℂ) * Complex.exp (vM (.logarithm sign r.band l) w)) =
        (∑ l, (r.exponent l : ℂ) * Complex.exp (vN (.logarithm sign r.band l) w)) :=
      Finset.sum_congr (s₁ := Finset.univ) rfl (fun l _ => congrArg (fun t : ℂ => (r.exponent l : ℂ) * Complex.exp t) (hval l))
    have hterm := congrArg Complex.exp hsum
    exact (normalization_eval sign r.band r.exponent vM w).trans (hterm.trans (normalization_eval sign r.band r.exponent vN w).symm)
  have hloc : Filter.EventuallyEq (nhds x₀)
      ((PacketFormula.normalization sign r.band r.exponent).eval vM)
      ((PacketFormula.normalization sign r.band r.exponent).eval vN) := by
    filter_upwards [h_open.mem_nhds hx₀] with y hy
    exact heq hy
  have hjet_eq := (complexIndependentJet_eventuallyEq hloc word).self_of_nhds
  rw [hM_jet word, hN_jet word]
  exact hjet_eq

end Hilbert16.ExponentialMonomial
