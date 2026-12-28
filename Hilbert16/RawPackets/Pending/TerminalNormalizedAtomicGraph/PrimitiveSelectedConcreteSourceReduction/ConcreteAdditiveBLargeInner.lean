import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Boundary.BoundedKernelCorner
import Hilbert16.Blueprint.Terminal.Boundary.DivergentKernelCorner
import Hilbert16.Blueprint.Terminal.Boundary.KernelBoundaryReduction
import Hilbert16.Blueprint.Terminal.Boundary.KernelJetRewriting
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.PowerAnnuli.Additive.BKernel.Defs
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.EndpointControls
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.FieldArguments
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.NormalizedKernel
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.NormalizedSpec
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.SegmentRegime
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.SegmentTransfer
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.SlowLimits
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.Admission
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.CentralRegime
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.CompositionAnchors
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.CompositionArguments
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.CompositionDomains
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.CompositionIdentity
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.CutClocks
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.Endpoints
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.FixedEndpoints
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.FullJetRewriting
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.LeftSourceGraph
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.MovingMiddle
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.OpenCentralTransfer
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.Recenter
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.ResidualRegime
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.RightSourceGraph
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.SegmentAdmission
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.SideAdmission
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.SideRegimes
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.SideSources
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.SlowControls
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.SlowScale
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.SourceGraphRegimes
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.SourceKernel
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.ThreeSourceGraph
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.UniformCentralFlow
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.UniformMiddle
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBMiddleReference
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedConcreteSourceReduction.ConcreteAdditiveBSideSources
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedConcreteSourceReduction.ConcreteAdditiveBSourceControls
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedConcreteSourceReduction.ConcreteAdditiveBThreeCalls
import Hilbert16.RawPackets.PrimitiveLibraryConcretePlanSources
import Hilbert16.RawPackets.PrimitiveLibraryForwardPlanSources
import Hilbert16.RawPackets.TerminalMixedRatioRegimes
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
import Hilbert16.TerminalAnnuli.LayerField
import Hilbert16.TerminalAnnuli.LayerKernel
import Hilbert16.TerminalAnnuli.LayerRoom
/-! # Concrete plans on the infinite-ratio additive inner reduction

The middle source and the two side kernels keep the concrete plans of
their libraries. The three-call rewriting reads those plans, and the
kernel stores only the cohort projection already used by the graph.
Source: 10-terminal.tex:517–533,890–945,973–1029; 11-counting.tex:724–778.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint
open scoped Topology

/-- An infinite-ratio residual additive passage has a finite old-jet
rewriting whose calls keep concrete plan sources. Every choice follows this
fixed finite word request; independent admission cannot use graph ties.
Source: 10-terminal.tex:517–533,890–945,973–1029;
11-counting.tex:724–778. -/
theorem additiveB_infinite_ratio_large_inner_forwardPlan_source_reduction
    {a : ℕ} {K : ScalarKernel a} {S : AdditiveBSpec}
    (C : AdditiveBCertificate K S) (stateRoom : UniformKernelStateRoom K)
    (workingRoom : (PrimitiveCertificate.additiveB S C).WorkingRoom)
    (words : Finset (List (Fin a))) (sequence : ℕ → Space a)
    (admitted : ∀ q, sequence q ∈ K.domain)
    (inner_large : Tendsto (fun q => (C.layout (sequence q)).1) atTop atTop)
    (ratio_large : Tendsto (fun q =>
      (C.layout (sequence q)).2.1 / (C.layout (sequence q)).1) atTop atTop) :
    ∃ R : KernelBoundaryReduction K words sequence,
      (∀ j, PrimitiveLibraryForwardPlanSources (R.rewriting.call j).primitive.library) ∧
      ∀ j, Nonempty (TerminalCallSequenceRegime (R.rewriting.call j)
        (fun q => Fin.append (sequence (R.subsequence q))
          (R.rewriting.graph.branch (sequence (R.subsequence q))))) := by
  obtain ⟨σ, hσ, w, hw, hmiddle⟩ :=
    AdditiveBActionNormalization.large_inner_middle_reference C workingRoom
      sequence admitted inner_large
  obtain ⟨τ, hτ, δ, χ, η, hδ, hχ, hη, hlog, hslow, hparameter, htrim⟩ :=
    AdditiveBActionNormalization.selected_infinite_ratio_middle_controls C workingRoom
      (fun n => sequence (σ n)) (fun n => admitted _) (inner_large.comp hσ.tendsto_atTop)
      (ratio_large.comp hσ.tendsto_atTop)
  have hmiddle_selected (ε : ℝ) (hε : 0 < ε) :
      ∃ T : ℝ, 0 < T ∧ ∀ᶠ n in atTop,
        2 * T < additiveBActionLength C (sequence (σ (τ n))) ∧
          ∀ u ∈ Icc T (additiveBActionLength C (sequence (σ (τ n))) - T),
            let (q, Q, δ₀, _, e, d, _, _) := C.layout (sequence (σ (τ n)))
            let v := additiveBActionPoint C (sequence (σ (τ n))) u
            |additiveBActionState C (sequence (σ (τ n))) u - w| < ε ∧
              ‖additiveLeftProfiles S.left S.leftPower q δ₀ v e‖ < ε ∧
              ‖additiveRightProfiles S.right S.rightPower q Q δ₀ v d‖ < ε := by
    obtain ⟨T, hT, hm⟩ := hmiddle ε hε
    exact ⟨T, hT, hτ.tendsto_atTop.eventually hm⟩
  obtain ⟨Qsource, hQsource, c, hc, hbudget⟩ :=
    AdditiveBActionNormalization.recentered_source_controls_with_forwardPlan C w η hw hη
  have hc₁ : 1 < c := lt_trans (by norm_num) hc
  have hq := inner_large.comp (hσ.comp hτ).tendsto_atTop
  have hratio := ratio_large.comp (hσ.comp hτ).tendsto_atTop
  have hcuts := AdditiveBActionNormalization.multiplicative_cut_distances_large C
    (fun n => sequence (σ (τ n))) (fun n => admitted _) hq hratio c hc₁
  have hleft := AdditiveBActionNormalization.moving_middle_tendsto C
    (fun n => sequence (σ (τ n))) w hmiddle_selected
    (fun n => AdditiveBActionNormalization.multiplicativeLeftCut
      (C.layout (sequence (σ (τ n)))).1 (C.layout (sequence (σ (τ n)))).2.2.1 c)
    hcuts.1 hcuts.2.1
  have hright := AdditiveBActionNormalization.moving_middle_tendsto C
    (fun n => sequence (σ (τ n))) w hmiddle_selected
    (fun n => AdditiveBActionNormalization.multiplicativeRightCut
      (C.layout (sequence (σ (τ n)))).1 (C.layout (sequence (σ (τ n)))).2.1
      (C.layout (sequence (σ (τ n)))).2.2.1 c) hcuts.2.2.1 hcuts.2.2.2
  have hcentral_admitted := AdditiveBActionNormalization.multiplicative_source_admitted C
    (fun n => sequence (σ (τ n))) (fun n => admitted _) hq hratio w η hw hη
    Qsource c hc₁ hbudget hleft.1 hparameter
  have hcentral_endpoint : ∀ᶠ n in atTop,
      Qsource.certificate.outerEndpoint
          (AdditiveBActionNormalization.multiplicativeArgument (S := S) C c (sequence (σ (τ n)))) =
        additiveBActionPoint C (sequence (σ (τ n)))
          (AdditiveBActionNormalization.multiplicativeRightCut
            (C.layout (sequence (σ (τ n)))).1 (C.layout (sequence (σ (τ n)))).2.1
            (C.layout (sequence (σ (τ n)))).2.2.1 c) := by
    filter_upwards [hcentral_admitted] with n hn
    exact AdditiveBActionNormalization.multiplicative_source_endpoint C (admitted _)
      w η hw hη Qsource c hc₁ hn
  have hcentral_transfer := AdditiveBActionNormalization.multiplicative_source_transfer_eventually C
    (fun n => sequence (σ (τ n))) (fun n => admitted _) w η hw hη Qsource c hc₁
    hcentral_admitted hcuts.1 hcuts.2.2.2 (by
      intro ε hε
      obtain ⟨T, hT, hm⟩ := hmiddle_selected ε hε
      refine ⟨T, hT, ?_⟩
      filter_upwards [hm] with n hn
      intro u hu
      exact (hn.2 u hu).1)
  obtain ⟨Rleft, Qleft, Rright, Qright, hQleft, hQright⟩ :=
    AdditiveBActionNormalization.multiplicative_side_sources_with_forwardPlan S w χ η δ c hw hχ hη hδ hc₁
  obtain ⟨T, hT, hleft_clock, hright_clock, hleft_parameter, hright_parameter, hside_facts⟩ :=
    AdditiveBActionNormalization.multiplicative_side_source_admission C
      (fun n => sequence (σ (τ n))) (fun n => admitted _) hq hratio w χ η δ
      hlog hδ hparameter (fun T hT => (htrim T hT).1) c hc₁ Qleft Qright hmiddle_selected
  obtain ⟨υ, hυ, hleft_room, hright_room, hside_selected⟩ :=
    AdditiveBActionNormalization.original_segment_pair_rooms C Qleft Qright
      (fun n => sequence (σ (τ n))) (fun _ => T)
      (fun n => AdditiveBActionNormalization.multiplicativeLeftCut
        (C.layout (sequence (σ (τ n)))).1 (C.layout (sequence (σ (τ n)))).2.2.1 c - T)
      (fun n => AdditiveBActionNormalization.multiplicativeRightCut
        (C.layout (sequence (σ (τ n)))).1 (C.layout (sequence (σ (τ n)))).2.1
          (C.layout (sequence (σ (τ n)))).2.2.1 c)
      (fun n => additiveBActionLength C (sequence (σ (τ n))) - T -
        AdditiveBActionNormalization.multiplicativeRightCut
          (C.layout (sequence (σ (τ n)))).1 (C.layout (sequence (σ (τ n)))).2.1
            (C.layout (sequence (σ (τ n)))).2.2.1 c)
      hleft_clock hright_clock hleft_parameter hright_parameter hside_facts
  have hcentral_selected := hυ.tendsto_atTop.eventually
    (hcentral_admitted.and (hcentral_endpoint.and hcentral_transfer))
  have hq_selected := hq.comp hυ.tendsto_atTop
  have hratio_selected := hratio.comp hυ.tendsto_atTop
  obtain ⟨κ, hκ, hcentral_room⟩ :=
    AdditiveBActionNormalization.multiplicative_source_subsequence_room C
      (fun n => sequence (σ (τ (υ n)))) (fun n => admitted _) hq_selected hratio_selected
      w η hw hη Qsource c hc₁ hbudget
      (hleft.1.comp hυ.tendsto_atTop) (hparameter.comp hυ.tendsto_atTop)
  have hleft_room_final := (Classical.choice hleft_room).reindex κ hκ
  have hright_room_final := (Classical.choice hright_room).reindex κ hκ
  have hside_final := hκ.tendsto_atTop.eventually hside_selected
  have hcentral_final := hκ.tendsto_atTop.eventually hcentral_selected
  have hendpoint_fit : ∀ᶠ n in atTop,
      2 * T ≤ additiveBActionLength C (sequence (σ (τ (υ (κ n))))) := by
    filter_upwards [((hcuts.1.comp hυ.tendsto_atTop).comp hκ.tendsto_atTop).eventually_ge_atTop T,
      ((hcuts.2.1.comp hυ.tendsto_atTop).comp hκ.tendsto_atTop).eventually_ge_atTop T]
      with n hnleft hnright
    simp only [Function.comp_apply] at hnleft hnright
    linarith only [hnleft, hnright]
  obtain ⟨π, A, B, hπ, hA, hB, hendpoint_identity, hendpoint_facts⟩ :=
    AdditiveBActionNormalization.original_fixed_endpoint_pair C workingRoom
      (fun n => sequence (σ (τ (υ (κ n))))) (fun n => admitted _)
      (hq_selected.comp hκ.tendsto_atTop) T hT.le hendpoint_fit
  have hleft_room_complete := hleft_room_final.reindex π hπ
  have hcentral_room_complete := (Classical.choice hcentral_room).reindex π hπ
  have hright_room_complete := hright_room_final.reindex π hπ
  have hside_complete := hπ.tendsto_atTop.eventually hside_final
  have hcentral_complete := hπ.tendsto_atTop.eventually hcentral_final
  have hcentral_open (x : Space a) (hx : x ∈ K.domain)
      (had : AdditiveBActionNormalization.multiplicativeArgument (S := S) C c x ∈ Qsource.kernel.domain)
      (hend : AdditiveBActionNormalization.multiplicativeRightCut
        (C.layout x).1 (C.layout x).2.1 (C.layout x).2.2.1 c ≤ additiveBActionLength C x) :
      Qsource.kernel.transfer (AdditiveBActionNormalization.multiplicativeArgument (S := S) C c x) =
        additiveBActionState C x (AdditiveBActionNormalization.multiplicativeRightCut
          (C.layout x).1 (C.layout x).2.1 (C.layout x).2.2.1 c) :=
    AdditiveBActionNormalization.multiplicative_source_open_transfer C w η hw hη Qsource c hc₁
      workingRoom hx had hend
  have hcomposition_open := AdditiveBActionNormalization.fivePieceDomain_open C c T w A B
    Qleft.room.kernel Qsource.kernel Qright.room.kernel hT.le
  have hcomposition_analytic := AdditiveBActionNormalization.fivePieceTransfer_analytic C c T w A B
    Qleft.room.kernel Qsource.kernel Qright.room.kernel hT.le
  have hcomposition_identity (x : Space a)
      (hx : x ∈ AdditiveBActionNormalization.fivePieceDomain C c T w A B
        Qleft.room.kernel Qsource.kernel Qright.room.kernel) :
      K.transfer x = AdditiveBActionNormalization.fivePieceTransfer C c T w A B
        Qleft.room.kernel.transfer Qsource.kernel.transfer Qright.room.kernel.transfer x :=
    AdditiveBActionNormalization.fivePiece_transfer_identity C c T w A B Rleft Qleft Rright Qright
      η hw hη Qsource workingRoom hc₁ hT.le hendpoint_identity hx
  have hcomposition_admitted : ∀ᶠ n in atTop,
      sequence (σ (τ (υ (κ (π n))))) ∈ AdditiveBActionNormalization.fivePieceDomain C c T w A B
        Qleft.room.kernel Qsource.kernel Qright.room.kernel := by
    filter_upwards [hendpoint_facts, hside_complete, hcentral_complete] with n he hs hc
    have hclock := AdditiveBActionNormalization.fivePieceClockDomain_of_sources C c T w
      Rleft Qleft Rright Qright η hw hη Qsource hc₁ (admitted _) hs.1.1 hc.1 hs.2.1
    exact AdditiveBActionNormalization.fivePieceDomain_of_native_values C c T w A B
      Qleft.room.kernel Qsource.kernel Qright.room.kernel hclock he.1 he.2.2.1
      hs.1.1 hs.1.2.1 hc.1 hc.2.2 hs.2.1 hs.2.2.1 he.2.1
  let rewriting := AdditiveBActionNormalization.largeInnerFullJetRewriting C c T w A B
    Qleft.primitive Qsource.primitive Qright.primitive hc₁ hT hcomposition_identity words
  have hrewriting_sources : ∀ j,
      PrimitiveLibraryForwardPlanSources (rewriting.call j).primitive.library :=
    AdditiveBActionNormalization.largeInnerFullJetRewriting_forwardPlanSources C c T w A B
      Qleft.primitive Qsource.primitive Qright.primitive hc₁ hT hcomposition_identity words
      hQleft hQsource hQright
  have hrewriting_admitted : ∀ᶠ n in atTop,
      sequence (σ (τ (υ (κ (π n))))) ∈ rewriting.graph.base := hcomposition_admitted
  have hrewriting_diverges : Tendsto
      (fun n => rewriting.graph.branch (sequence (σ (τ (υ (κ (π n))))))
        (AdditiveBActionNormalization.largeInnerLogqSlot S)) atTop atTop := by
    have he (n : ℕ) := AdditiveBActionNormalization.largeInnerFullJetRewriting_logq C c T w A B
      Qleft.primitive Qsource.primitive Qright.primitive hc₁ hT hcomposition_identity words
      (sequence (σ (τ (υ (κ (π n))))))
    exact (Real.tendsto_log_atTop.comp
      ((hq_selected.comp hκ.tendsto_atTop).comp hπ.tendsto_atTop)).congr (fun n => (he n).symm)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hrewriting_admitted
  have hshift : StrictMono (fun n : ℕ => n + N) := fun _ _ h => Nat.add_lt_add_right h N
  let selected := fun n => sequence (σ (τ (υ (κ (π (n + N))))))
  have hselected (n : ℕ) : selected n ∈ AdditiveBActionNormalization.fivePieceDomain C c T w A B
      Qleft.room.kernel Qsource.kernel Qright.room.kernel := hN (n + N) (by omega)
  have hnative (n : ℕ) := AdditiveBActionNormalization.fivePiece_native_arguments C c T w A B
    Rleft Qleft Rright Qright η hw hη Qsource workingRoom hc₁ hT.le
    (hendpoint_identity A (by simp)) (hselected n)
  have hleft_arguments :
      (fun n => AdditiveBActionNormalization.fivePieceLeftArguments C c T w A (selected n)) =
        (fun n => AdditiveBActionNormalization.segmentPoint C (selected n) w T
          (AdditiveBActionNormalization.multiplicativeLeftCut
            (C.layout (selected n)).1 (C.layout (selected n)).2.2.1 c - T)) :=
    funext fun n => (hnative n).2.1
  have hcentral_arguments :
      (fun n => AdditiveBActionNormalization.fivePieceCentralArguments (S := S) C c T w A
        Qleft.room.kernel.transfer (selected n)) =
          (fun n => AdditiveBActionNormalization.multiplicativeArgument (S := S) C c (selected n)) :=
    funext fun n => (hnative n).2.2.1
  have hright_arguments :
      (fun n => AdditiveBActionNormalization.fivePieceRightArguments C c T w A
        Qleft.room.kernel.transfer Qsource.kernel.transfer (selected n)) =
          (fun n => AdditiveBActionNormalization.segmentPoint C (selected n) w
            (AdditiveBActionNormalization.multiplicativeRightCut
              (C.layout (selected n)).1 (C.layout (selected n)).2.1 (C.layout (selected n)).2.2.1 c)
            (additiveBActionLength C (selected n) - T -
              AdditiveBActionNormalization.multiplicativeRightCut
                (C.layout (selected n)).1 (C.layout (selected n)).2.1 (C.layout (selected n)).2.2.1 c)) :=
    funext fun n => (hnative n).2.2.2.1
  have hlreg : Nonempty (TerminalCallSequenceRegime
      (AdditiveBActionNormalization.largeInnerSourceCall Qleft.primitive)
      (fun n => AdditiveBActionNormalization.fivePieceLeftArguments C c T w A (selected n))) := by
    rw [hleft_arguments]
    exact ⟨.large (hleft_room_complete.reindex (fun n => n + N) hshift)⟩
  have hmreg : Nonempty (TerminalCallSequenceRegime
      (AdditiveBActionNormalization.largeInnerSourceCall Qsource.primitive)
      (fun n => AdditiveBActionNormalization.fivePieceCentralArguments (S := S) C c T w A
        Qleft.room.kernel.transfer (selected n))) := by
    rw [hcentral_arguments]
    exact ⟨.large (hcentral_room_complete.reindex (fun n => n + N) hshift)⟩
  have hrreg : Nonempty (TerminalCallSequenceRegime
      (AdditiveBActionNormalization.largeInnerSourceCall Qright.primitive)
      (fun n => AdditiveBActionNormalization.fivePieceRightArguments C c T w A
        Qleft.room.kernel.transfer Qsource.kernel.transfer (selected n))) := by
    rw [hright_arguments]
    exact ⟨.large (hright_room_complete.reindex (fun n => n + N) hshift)⟩
  have hregimes := AdditiveBActionNormalization.largeInnerThreeSourceGraph_regimes C c T w A B
    Qleft.primitive Qsource.primitive Qright.primitive hc₁ hT selected hselected hlreg hmreg hrreg
  let coordinate : Fin rewriting.extra := AdditiveBActionNormalization.largeInnerLogqSlot S
  have hdiv : Tendsto (fun n => |Fin.append (selected n) (rewriting.graph.branch (selected n))
      (coordinate.natAdd a)|) atTop atTop := by
    simp only [Fin.append_right]
    exact tendsto_atTop_mono (fun n => le_abs_self _)
      (hrewriting_diverges.comp hshift.tendsto_atTop)
  let R : KernelBoundaryReduction K words sequence := {
    subsequence := fun n => σ (τ (υ (κ (π (n + N)))))
    strictMono := (hσ.comp (hτ.comp (hυ.comp (hκ.comp hπ)))).comp hshift
    rewriting := rewriting
    admissible := fun n => hN (n + N) (by omega)
    alternative := Or.inr ⟨{
      coordinate := coordinate.natAdd a
      diverges := hdiv }⟩ }
  exact ⟨R, hrewriting_sources, hregimes⟩

theorem additiveB_infinite_ratio_large_inner_concretePlan_source_reduction
    {a : ℕ} {K : ScalarKernel a} {S : AdditiveBSpec}
    (C : AdditiveBCertificate K S) (stateRoom : UniformKernelStateRoom K)
    (workingRoom : (PrimitiveCertificate.additiveB S C).WorkingRoom)
    (words : Finset (List (Fin a))) (sequence : ℕ → Space a)
    (admitted : ∀ q, sequence q ∈ K.domain)
    (inner_large : Tendsto (fun q => (C.layout (sequence q)).1) atTop atTop)
    (ratio_large : Tendsto (fun q =>
      (C.layout (sequence q)).2.1 / (C.layout (sequence q)).1) atTop atTop) :
    ∃ R : KernelBoundaryReduction K words sequence,
      (∀ j, PrimitiveLibraryConcretePlanSources (R.rewriting.call j).primitive.library) ∧
      ∀ j, Nonempty (TerminalCallSequenceRegime (R.rewriting.call j)
        (fun q => Fin.append (sequence (R.subsequence q))
          (R.rewriting.graph.branch (sequence (R.subsequence q))))) := by
  obtain ⟨R, hplan, hregime⟩ := additiveB_infinite_ratio_large_inner_forwardPlan_source_reduction
    C stateRoom workingRoom words sequence admitted inner_large ratio_large
  exact ⟨R, fun j => (hplan j).concretePlans, hregime⟩

#print axioms additiveB_infinite_ratio_large_inner_forwardPlan_source_reduction

end Hilbert16.RawPackets
