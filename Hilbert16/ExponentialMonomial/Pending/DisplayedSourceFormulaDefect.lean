import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.ImplicitCoefficientTailsData
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.DisplayedCore
import Hilbert16.ExponentialMonomial.DisplayedPlanData
import Hilbert16.ExponentialMonomial.DisplayedSourceFormulas
import Hilbert16.ExponentialMonomial.DisplayedTermConst
import Hilbert16.ExponentialMonomial.MonomialAnchorTests
import Hilbert16.ExponentialMonomial.Pending.DisplayedMergeRefinesRight
import Hilbert16.ExponentialMonomial.Pending.DisplayedNonrootCommonJets
import Hilbert16.ExponentialMonomial.Pending.TaylorRoomSeriesValue
import Hilbert16.ExponentialMonomial.SourceJetForms
import Hilbert16.ExponentialMonomial.TaylorRaws
import Hilbert16.ExponentialMonomial.TaylorSourceGerms
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.ExponentialMonomial.TaylorValues
import Hilbert16.PacketCalculus.CurrentMonomial
import Hilbert16.PacketCalculus.FormalRateTranslation
import Hilbert16.PacketCalculus.TriangularAnalytic
/-! # Nonroot displayed defects in their actual source formula -/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus Set Filter
open scoped Topology

/-- Independent directions use the source-formula jet identity. For the path
direction use it near z on the open original band intersected with the input
inverse image of S.domain. PacketTest.input_analyticAt gives continuity at z;
the actual band-domain inclusion gives admission at neighboring points. The
two jet functions therefore have the same real derivative at z.
Source: 04-calculus.tex:95–109,356–367,407–452. -/
theorem displayedNonroot_defect_eq_sourceFormula {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} (C : PacketCore Tag F n b) (gamma : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {R Q : PacketRequest m n k b}
    (h_src : (displayedSourceRequest F C gamma scaleCoeff scaleRep R).Refines Q)
    {T : PacketTest F n b Q} (E : PacketEvaluation C T)
    (sign : Bool) (band : Fin m) (hpos : band.val ≠ 0) (alpha : Space band.val)
    (S : TaylorRoom C sign band (displayedTerms C gamma sign band alpha))
    (V : TaylorSourceRealization S) (hlift : S.room.lift = E.lift sign band)
    {z : ℂ} (hrawdomain : z ∈
      (displayedEvaluationOfBase F C gamma scaleCoeff scaleRep h_src E).domain
        sign ⟨band.castSucc, alpha⟩)
    (hz : z ∈ (T.geometry.room sign band).domain) (hS : T.input z ∈ S.domain)
    (word : List (ComplexDerivativeSlot (n + k))) (direction : DefectDirection (n + k)) :
    liftedDefect ((displayedEvaluationOfBase F C gamma scaleCoeff scaleRep h_src E).raw
      sign ⟨band.castSucc, alpha⟩) word direction z =
        evaluatedAmbientSourceDefect T.input z
          ((sourceDisplayedFormula C gamma sign band alpha).eval V.valuation) word direction := by
  dsimp only [sourceDisplayedFormula]
  set Ev := displayedEvaluationOfBase F C gamma scaleCoeff scaleRep h_src E
  set formula := (sourceTaylorSeriesFormula C sign band
    (displayedTerms C gamma sign band alpha)).eval V.valuation
  have hsum : ∀ x : ComplexSpace (n + k),
      ((displayedTerms C gamma sign band alpha).map fun τ => τ.value (S.valuation x)).sum =
        S.value x := by
    intro x
    symm
    calc S.value x
        = TaylorSeries.value (S.valuation x) 0
            ((displayedTerms C gamma sign band alpha).map fun τ => (0, τ)) :=
          TaylorRoom.value_eq_seriesValue S x
      _ = ((displayedTerms C gamma sign band alpha).map
            fun τ => TaylorTerm.value (S.valuation x) τ).sum := by
          simp [TaylorSeries.value, TaylorSeries.weight, Function.comp_def]
  have hEq : EqOn (fun x =>
      ((displayedTerms C gamma sign band alpha).map fun τ => τ.value (S.valuation x)).sum)
      formula S.domain := by
    intro x hx
    change ((displayedTerms C gamma sign band alpha).map
      fun τ => τ.value (S.valuation x)).sum = formula x
    exact (hsum x).trans (V.formula_value hx).symm
  have hjetAt : ∀ (w : ℂ) (word' : List (ComplexDerivativeSlot (n + k))),
      w ∈ Ev.domain sign ⟨band.castSucc, alpha⟩ → T.input w ∈ S.domain →
      (Ev.raw sign ⟨band.castSucc, alpha⟩).jet word' w =
        complexIndependentJet word' formula (T.input w) := by
    intro w word' hw hSw
    refine (displayedNonroot_jets_eq_commonTaylorValues C gamma scaleCoeff scaleRep h_src E
      sign band hpos alpha (displayedTerms C gamma sign band alpha) S (fun _ ha => ha) hlift
      hw hSw word').trans ?_
    exact (Hilbert16.Blueprint.complexIndependentJet_eventuallyEq
      (by
        filter_upwards [S.domain_open.mem_nhds hSw] with y hy
        exact hEq hy) word').self_of_nhds
  cases direction with
  | independent j =>
      simp only [liftedDefect, evaluatedAmbientSourceDefect, ambientSourceDefect]
      rw [hjetAt z ((j, true) :: word) hrawdomain hS, hjetAt z ((j, false) :: word) hrawdomain hS]
      simp only [complexIndependentJet]
      rfl
  | path =>
      have hcont : ContinuousAt T.input z :=
        (PacketTest.input_analyticAt T (T.room_ordinary_range hz).1
          (T.geometry.path_domain sign band hz)).continuousAt
      have hnear : (Ev.raw sign ⟨band.castSucc, alpha⟩).jet word =ᶠ[𝓝 z]
          fun y => complexIndependentJet word formula (T.input y) := by
        filter_upwards [(Ev.domain_open sign ⟨band.castSucc, alpha⟩).mem_nhds hrawdomain,
          hcont.preimage_mem_nhds (S.domain_open.mem_nhds hS)] with w hw hSw
        exact hjetAt w word hw hSw
      simp only [liftedDefect, evaluatedAmbientSourceDefect, ambientSourceDefect]
      rw [hnear.fderiv_eq]

end Hilbert16.ExponentialMonomial
