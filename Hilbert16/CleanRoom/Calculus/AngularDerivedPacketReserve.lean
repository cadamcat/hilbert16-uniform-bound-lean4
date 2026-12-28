import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedBoundsOutputData
import Hilbert16.Blueprint.FlagCalculus.PreparedWeakening
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.LabelGrowthShape
import Hilbert16.Blueprint.Pending.OverlayRefinesRight
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularDerivativeReserveTransport
import Hilbert16.CleanRoom.Calculus.AngularTailReserveTransport
import Hilbert16.IndependentDerivatives.DerivFixedSourceData
import Hilbert16.IndependentDerivatives.EvalSpec
import Hilbert16.IndependentDerivatives.Pending.DerivBoundsTransport
import Hilbert16.IndependentDerivatives.RootPreparation
import Hilbert16.IndependentDerivatives.SourceControls.BackstepStable
import Hilbert16.IndependentDerivatives.SourceControls.DerivativeSourceOrigins
import Hilbert16.IndependentDerivatives.SourceControls.DerivativeWindow
import Hilbert16.IndependentDerivatives.SourceControls.TailFactors
import Hilbert16.OwningSymbols.Tails
import Hilbert16.PacketCalculus.PolyAssemblyBase
/-! # The source reserve on the actual derivative packet

The full bound construction keeps the original costs, term origins,
transition truncations and the common seam precision. The reserve fraction
is evaluated at the finite derivative window on the same input reply.
Source: 03-separation.tex:91–112,174–205; 04-calculus.tex:407–429,494–537.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.OwningSymbols Hilbert16.PacketCalculus Hilbert16.IndependentDerivatives

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Read the stronger source factor through the original derivative packet
bounds, retaining the background and normalizations. -/
theorem derivBoundsTransport_with_reserve_controls {C : PacketCore Tag F n b} {D : PacketData C} (hm : 0 < m)
    {g : Bool → LiftedFunction Tag (n + k)} (T' : PacketTailCore C D ⟨0, hm⟩ 0 g)
    (depth : PacketRequest m n k b → ℕ)
    (hcontrols : TruncatedTailReserveTransport T' depth) (stable : TailBackstepStable T') (core : PacketCore Tag F n b) (htree : core.tree = T'.atlas.tree)
    (hcut : core.Cutoff = C.Cutoff)
    (hbatlas : core.backgroundAtlas = C.backgroundAtlas) (hbackground : core.background = C.background)
    (hlog : core.logarithm = C.logarithm) (hcutoff : ∀ c, core.cutoff c = C.cutoff (cast hcut c))
    (ev : PreparedOverlayEvaluate C core (rootPrepare hm T') (rootPrepare_refines hm T'))
    (hspec : DerivEvaluateSpec hm T' core hcut ev) (hdom : DerivEvaluateDomains hm T' core ev)
    (hfringe : FringeCovered hm T') :
    ∀ (ι : Type) (R O : PacketRequest m n k b) (hPO : (rootPrepare hm T' R).Refines O)
      (A_base : ControlledPacketTests F b O ι)
      (E_base : ∀ i, PacketEvaluation C (A_base.test i)) (K : ℝ)
      (B : DifferentiatedPacketBounds A_base E_base),
      PacketLabelGrowth A_base E_base (rootPrepare hm T' R) K →
      derivSideNeed hm T' R K ≤ R.minimumSideWeight →
      ∃ B' : DifferentiatedPacketBounds
        (A_base.weaken (PacketRequest.overlay_refines_right
          ((rootPrepare_refines hm T' R).trans hPO)) rfl)
        (fun i => preparedOverlayEvaluation (rootPrepare hm T')
          (rootPrepare_refines hm T') ev hPO (E_base i)),
        PreparedBoundsOutput B B' ∧
        DerivativeUniformSourceFactors B core hcut B'.toUniformPacketBounds
          (B.joinReserve ^ depth (derivativeWindow R O)) ∧
        B'.joinPrecision = B.joinPrecision ∧ B.joinReserve ≤ B'.joinReserve ∧
        (∀ t (ht : t ∈ R.transitions), (B'.transition t ht).truncation =
          sourcePrefixTruncation core.tree t.sign t.band t.prefixValues t.budget) ∧
        (∀ l sign j t (ht : t ∈ R.transitions) (matchAt : t.Matches sign j 0),
          (B'.background_transition l sign j t ht matchAt).truncation.cutoff =
            (B.background_transition l sign j t
              (((rootPrepare_refines hm T' R).trans hPO).2.2.2.2.2.2.1 t ht) matchAt).truncation.cutoff) ∧
        ∀ i sign r (hr : r ∈ (R.overlay O).normalizations) word z,
          (B'.fixedSourceLossData.normalization i sign r hr).jet word z =
            (B.fixedSourceLossData.normalization i sign r hr).jet word z := by
  intro ι R O hPO A_base E_base K B hK hS
  have hW := derivativeWindow_demand hm T' stable hPO
  have back : R.backstep ≤ O.backstep :=
    ((rootPrepare_refines hm T' R).trans hPO).2.2.2.2.2.2.2.2.2.2.1
  have shape : (derivativeWindow R O).SameGrowthShape (IndependentDerivatives.guardedPart R) := ⟨rfl, rfl, rfl, rfl⟩
  have demand := T'.demand_sameShape _ _ (rootTailRequest hm _) (rootTailRequest hm _) shape
  have growth := PacketLabelGrowth.of_sameShape demand
    (PacketLabelGrowth.of_refines (rootPrepare_demand hm T' R) hK)
  have side : T'.sideNeed (derivativeWindow R O) K ≤ R.minimumSideWeight :=
    (stable.side (IndependentDerivatives.guardedPart R) O.backstep back K).trans_le hS
  obtain ⟨TB, factor, truncation⟩ := hcontrols (derivativeWindow R O) (rootTailRequest hm _)
    (IndependentDerivatives.guardedPart_guarded (R.withBackstep O.backstep back)) O hW ι A_base E_base B K growth side
  obtain ⟨W, hjoin, _, hreserve, origins⟩ :=
    derivFixedSourceData_of_tailBounds hm T' core htree hcut hbatlas hbackground hlog hcutoff
      ev hspec hdom hfringe stable hPO ι A_base E_base B K growth side TB factor truncation
  have horigins := origins _ factor
  rw [min_eq_right (pow_le_one₀ B.joinReserve_positive.le B.joinReserve_lt_one.le)] at horigins
  obtain ⟨B', ⟨hB', htransitions, hbackgrounds⟩, hUB, hfixedReserve, hfixed, _⟩ :=
    derivBoundsTransport_retaining_fixedSourceData hm T' core htree hcut hbatlas hbackground hlog
      hcutoff ev hspec hdom stable hPO ι A_base E_base B TB W hjoin
  have normalization (U : UniformPacketBounds _ _) (D' : FixedSourceLossData _ _ U)
      (hU : U = W.uniform) (hD : HEq D' W.fixed) :
      ∀ i sign r (hr : r ∈ (R.overlay O).normalizations) word z,
        (D'.normalization i sign r hr).jet word z =
          (B.fixedSourceLossData.normalization i sign r hr).jet word z := by
    subst hU
    rw [eq_of_heq hD]
    exact W.normalization_jet
  refine ⟨B', hB', ?_, ?_, ?_, htransitions, hbackgrounds,
    normalization B'.toUniformPacketBounds B'.fixedSourceLossData hUB hfixed⟩
  · rw [hUB]
    exact horigins
  · change B'.toUniformPacketBounds.joinPrecision = _
    rw [hUB]
    exact hjoin
  · rw [hfixedReserve]
    exact hreserve

#print axioms derivBoundsTransport_with_reserve_controls

end Hilbert16.CleanRoom
