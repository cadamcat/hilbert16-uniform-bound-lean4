import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedLibraryBounds
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedTreeLibrarySize
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientBox
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.FamilyThresholdEvents
import Hilbert16.Blueprint.FlagCalculus.ErrorFromStart
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PacketSourceCoverage
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FrameOverlay
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.NumericalChartFrameControl
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.NumericalEnteringCostsEmpty
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ChartLeaf
import Hilbert16.CleanRoom.Calculus.DispersalChartLeaf
import Hilbert16.CleanRoom.Calculus.MixedChargeChartPlans
import Hilbert16.CleanRoom.Calculus.WeakenSame
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.Tools.JointLawGrowthReaders
import Hilbert16.FramePolynomial.NumericalRestriction
import Hilbert16.MixedLayers.Charge.Chart
import Hilbert16.MixedLayers.Charge.Coverage
import Hilbert16.MixedLayers.Charge.Dispersal
import Hilbert16.MixedLayers.Charge.InnerBox
import Hilbert16.MixedLayers.Charge.Pending.ColumnCertificate
import Hilbert16.MixedLayers.Charge.Pending.ColumnCertificate.BackgroundGrowth
import Hilbert16.MixedLayers.Charge.Pending.ColumnCertificate.CanonicalNormalization
import Hilbert16.MixedLayers.Charge.Pending.ColumnCertificate.HolomorphicSources
import Hilbert16.MixedLayers.Charge.Pending.ColumnCertificate.RawAnalytic
import Hilbert16.MixedLayers.Charge.Pending.ColumnCertificate.RestrictRawRooms
import Hilbert16.MixedLayers.Charge.Pending.ColumnCertificate.UnweakenTransition
import Hilbert16.MixedLayers.Charge.Pending.RawDomainRetag
import Hilbert16.MixedLayers.Charge.Plan
import Hilbert16.MixedLayers.Charge.RawJet
import Hilbert16.MixedLayers.Charge.Transitions
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.Rooms
import Hilbert16.OneRateLayers.ChartDispersalDefs
import Hilbert16.OneRateLayers.ChartFrame
import Hilbert16.OneRateLayers.ChartResponse
import Hilbert16.OneRateLayers.ChartRestriction
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.LayerPlan
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.Pending.BackgroundJetsBounded
import Hilbert16.OneRateLayers.Pending.ChartBoundsOfRaw
import Hilbert16.OneRateLayers.Pending.ChartDefectDomain
import Hilbert16.OneRateLayers.Pending.ChartReevaluationExists
import Hilbert16.OneRateLayers.Pending.ChartSeedWindow
import Hilbert16.OneRateLayers.Pending.EventualGrowthOfRoom
import Hilbert16.OneRateLayers.Pending.OrdinaryPreimageAnalytic
import Hilbert16.OneRateLayers.Pending.SameFamilyPlannedFrom.CoverageCut
import Hilbert16.OneRateLayers.Pending.SameFamilyPlannedFrom.RawEvaluation
import Hilbert16.OneRateLayers.Pending.ScaleLargeEventually
import Hilbert16.OneRateLayers.PlanRoom
import Hilbert16.OneRateLayers.RawPlanning
import Hilbert16.PacketCalculus.EvaluationWindow
import Hilbert16.RequestRooms.AngularRooms
/-! # The packet of a mixed charge chart as a primitive leaf

The plans of a mixed charge chart truncate every transition at its source prefix. The column bounds on the frame
overlay of such a plan keep these truncations: the uniform transitions of the overlay are those of the plan at its
Taylor order, the raw bounds keep their truncations, the differentiated bounds read from them keep them and the
background truncations, and removing the sources and replacing the normalizations copies every transition. On every
family of controls which pay a plan, at the demands of the plan, with tests in the chart rooms, every flag evaluation
then has an evaluation with its lifts and the backgrounds of the frame, and bounds with the source truncations, no
source, their cross control and every ready column after the common start safe. With the plan laws, the packet of the
dispersal of a charge chart in its chart frame is a primitive leaf.
Source: `08-mixed.tex:438–517,1138–1423`; `03-separation.tex:91–112,149–204`; `04-calculus.tex:34–77,90–158`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers Hilbert16.MixedLayers

open private noPacketSourceIndex_of_sourceCount_zero from
  Hilbert16.MixedLayers.Charge.Pending.ColumnCertificate.CanonicalNormalization

open private charge_overlay_roomGrowth charge_terminal_logBound charge_scaleDomination_of_terminalBound from
  Hilbert16.MixedLayers.Charge.Pending.ColumnCertificate

section Bounds

/-- When every requested defect vanishes, differentiated bounds have empty source lists with the same constant,
threshold, normalizations and transitions. -/
theorem bounds_without_sources_keeping {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {core : PacketCore Tag F n b}
    {R : PacketRequest m n k b} {ι : Type} {T : ControlledPacketTests F b R ι}
    {Ev : ∀ i, PacketEvaluation core (T.test i)} (D : DifferentiatedPacketBounds T Ev)
    (hzero : ∀ i sign j a, RequestedSourceObject R sign j a →
      ∀ w ∈ R.derivatives, ∀ direction z, z ∈ (T.test i).sourceRegion D.threshold sign j a →
        liftedDefect (a.evaluation (Ev i)) w direction z = 0) :
    ∃ D' : DifferentiatedPacketBounds T Ev,
      D'.threshold = D.threshold ∧ D'.constant = D.constant ∧
      D'.normalization = D.normalization ∧ D'.sourceCount = 0 ∧
      D'.sourcePrecision = 1 ∧ D'.joinPrecision = D.joinPrecision ∧
      (∀ t ht, (D'.transition t ht).truncation = (D.transition t ht).truncation) ∧
      ∀ l sign j t ht matchAt, (D'.background_transition l sign j t ht matchAt).truncation =
        (D.background_transition l sign j t ht matchAt).truncation := by
  let U : UniformPacketBounds T Ev := { D.toUniformPacketBounds with
      sourceCount := 0
      sourcePrecision := 1
      sourcePrecision_positive := one_pos
      sources := fun i sign j a ha word hw direction =>
        { count := 0
          source := fun q => q.elim0
          atom_domain := (D.sources i sign j a ha word hw direction).atom_domain
          exact_sum := fun z hz => by
            refine (hzero i sign j a ha word hw direction z hz).trans ?_
            exact (Fin.sum_univ_zero _).symm
          root_count := fun _ => rfl }
      source_count := fun _ _ _ _ _ _ _ _ => le_refl _
      source_precision := fun _ _ _ _ _ _ _ _ q => q.elim0
      source_prefactor := fun _ _ _ _ _ _ _ _ q => q.elim0
      source_cost_lower := fun _ _ _ _ _ _ _ _ q => q.elim0 }
  let L : FixedSourceLossData T Ev U := {
    normalization := D.normalization
    joinWeight := D.joinWeight
    joinWeight_nonnegative := D.joinWeight_nonnegative
    joinReserve := D.joinReserve
    joinReserve_positive := D.joinReserve_positive
    joinReserve_lt_one := D.joinReserve_lt_one
    join_precision_room := fun s => (Nat.not_lt_zero _ s.index.isLt).elim }
  have hL : FixedSourceLossEvent T Ev U L := by
    intro epsilon hepsilon
    obtain ⟨K₀, H₀, hH₀, htail⟩ := D.sourceLossEvent epsilon hepsilon
    refine ⟨K₀, H₀, hH₀, ?_⟩
    intro K H hK hH
    refine ⟨(htail K H hK hH).1, fun _ => ?_⟩
    exact {
      cost_large := fun s => (Nat.not_lt_zero _ s.index.isLt).elim
      cutoff_raw_loss := fun s => (Nat.not_lt_zero _ s.index.isLt).elim
      cutoff_background_raw_loss := fun s => (Nat.not_lt_zero _ s.index.isLt).elim
      cutoff_background_loss := fun s => (Nat.not_lt_zero _ s.index.isLt).elim
      cutoff_rule_loss := fun s => (Nat.not_lt_zero _ s.index.isLt).elim
      cutoff_normalization_loss := fun s => (Nat.not_lt_zero _ s.index.isLt).elim
      cutoff_scale_loss := fun s => (Nat.not_lt_zero _ s.index.isLt).elim
      join_normalization_loss := fun s => (Nat.not_lt_zero _ s.index.isLt).elim
      later_join_normalization_loss := fun s => (Nat.not_lt_zero _ s.index.isLt).elim
      join_factor_loss := fun s => (Nat.not_lt_zero _ s.index.isLt).elim }
  refine ⟨{
      toUniformPacketBounds := U
      fixedSourceLossData := L
      sourceLossEvent := hL
      background_transition := D.background_transition
      background_label_transition := D.background_label_transition
      differentiated_background_join := D.differentiated_background_join },
    rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, fun _ _ _ _ _ _ => rfl⟩

/-- With empty source lists the normalizations may be replaced, with the same constant, threshold and transitions. -/
theorem bounds_normalization_keeping
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {core : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
    {T : ControlledPacketTests F b R ι}
    {Ev : ∀ i, PacketEvaluation core (T.test i)} (D : DifferentiatedPacketBounds T Ev)
    (hzero : D.sourceCount = 0)
    (norm : ∀ i sign r, r ∈ R.normalizations →
      FormulaEvaluation (Ev i) (PacketFormula.normalization sign r.band r.exponent)
        ((T.test i).geometry.room sign r.band).domain) :
    ∃ D' : DifferentiatedPacketBounds T Ev,
      D'.threshold = D.threshold ∧ D'.constant = D.constant ∧
      D'.normalization = norm ∧ D'.sourceCount = 0 ∧
      D'.sourcePrecision = D.sourcePrecision ∧ D'.joinPrecision = D.joinPrecision ∧
      (∀ t ht, (D'.transition t ht).truncation = (D.transition t ht).truncation) ∧
      ∀ l sign j t ht matchAt, (D'.background_transition l sign j t ht matchAt).truncation =
        (D.background_transition l sign j t ht matchAt).truncation := by
  let L : FixedSourceLossData T Ev D.toUniformPacketBounds :=
    { D.fixedSourceLossData with normalization := norm }
  have hL : FixedSourceLossEvent T Ev D.toUniformPacketBounds L := by
    intro epsilon hepsilon
    obtain ⟨K₀, H₀, hH₀, htail⟩ := D.sourceLossEvent epsilon hepsilon
    refine ⟨K₀, H₀, hH₀, ?_⟩
    intro K H hK hH
    refine ⟨(htail K H hK hH).1, fun _ => ?_⟩
    exact {
      cost_large := fun s => (noPacketSourceIndex_of_sourceCount_zero hzero s).elim
      cutoff_raw_loss := fun s => (noPacketSourceIndex_of_sourceCount_zero hzero s).elim
      cutoff_background_raw_loss := fun s =>
        (noPacketSourceIndex_of_sourceCount_zero hzero s).elim
      cutoff_background_loss := fun s =>
        (noPacketSourceIndex_of_sourceCount_zero hzero s).elim
      cutoff_rule_loss := fun s => (noPacketSourceIndex_of_sourceCount_zero hzero s).elim
      cutoff_normalization_loss := fun s =>
        (noPacketSourceIndex_of_sourceCount_zero hzero s).elim
      cutoff_scale_loss := fun s => (noPacketSourceIndex_of_sourceCount_zero hzero s).elim
      join_normalization_loss := fun s =>
        (noPacketSourceIndex_of_sourceCount_zero hzero s).elim
      later_join_normalization_loss := fun s =>
        (noPacketSourceIndex_of_sourceCount_zero hzero s).elim
      join_factor_loss := fun s => (noPacketSourceIndex_of_sourceCount_zero hzero s).elim }
  refine ⟨{ D with fixedSourceLossData := L, sourceLossEvent := hL },
    rfl, rfl, rfl, hzero, rfl, rfl, fun _ _ => rfl, fun _ _ _ _ _ _ => rfl⟩

end Bounds

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {G : MixedTreeCoefficients S} {c₀ : ℝ} {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

/-- The sources of bounds on a charge chart can be removed, with the canonical normalizations and the same transitions.
-/
theorem charge_remove_sources_keeping (X : MixedChargeChart G c₀ word A)
    (array : PairedArray m n b) {R : PacketRequest m n k b} {ι : Type}
    (T : ControlledPacketTests F b R ι)
    {Ev : ∀ i, PacketEvaluation ((X.jet array).toCore X.nodes_pos) (T.test i)}
    (B : DifferentiatedPacketBounds T Ev) :
    ∃ B' : DifferentiatedPacketBounds T Ev,
      B'.threshold = B.threshold ∧ B'.constant = B.constant ∧
      B'.normalization = (fun i sign r _ => chartNormalization (Ev i) sign r) ∧
      B'.sourceCount = 0 ∧ B'.sourcePrecision = 1 ∧ B'.joinPrecision = B.joinPrecision ∧
      NumericalChartFrameEnteringCosts T B' ∧
      (∀ t ht, (B'.transition t ht).truncation = (B.transition t ht).truncation) ∧
      ∀ l sign j t ht matchAt, (B'.background_transition l sign j t ht matchAt).truncation =
        (B.background_transition l sign j t ht matchAt).truncation := by
  have hbg : ∀ (l : Fin m) (α : PacketLabel m) r,
      AnalyticOnNhd ℂ ((flagBackgroundRaw X.extension l α).value r)
        ((flagBackgroundRaw X.extension l α).domain r) := by
    intro l α r
    change AnalyticOnNhd ℂ
      (fun x => if α.2 = 0 then X.extension.background (complexOrdinaryPart x) l else 0)
      {x | complexOrdinaryPart x ∈ X.extension.domain}
    split_ifs
    · exact analyticOnNhd_comp_complexOrdinaryPart (X.extension.background_analytic l)
    · exact analyticOnNhd_const
  have hz : ∀ i sign j a, RequestedSourceObject R sign j a →
      ∀ w ∈ R.derivatives, ∀ direction z, z ∈ (T.test i).sourceRegion B.threshold sign j a →
        liftedDefect (a.evaluation (Ev i)) w direction z = 0 := by
    intro i sign j a ha w hw direction z hz
    have admitted := (B.sources i sign j a ha w hw direction).atom_domain hz
    have room := BandRoom.belowSide_subset_domain _ hz.1.1
    rcases ha with ⟨α, rfl, _⟩ | ⟨l, rfl⟩ | ⟨l, α, rfl, _⟩
    · exact analyticDefect_on_domain ((Ev i).raw sign ⟨j.castSucc, α⟩)
        (X.raw_analytic_on_representatives array sign ⟨j.castSucc, α⟩) ((Ev i).domain_open _ _)
        sign j room admitted w direction
    · exact analyticDefect_on_domain ((Ev i).background sign j l) (hbg l ⟨j.castSucc, 0⟩)
        ((T.test i).geometry.room sign j).isOpen_domain sign j room admitted w direction
    · exact analyticDefect_on_domain ((Ev i).backgroundRaw l sign ⟨j.castSucc, α⟩)
        (hbg l ⟨j.castSucc, α⟩) ((Ev i).backgroundRawDomain_open _ _ _)
        sign j room admitted w direction
  obtain ⟨B', hH, hK, hnorm, hcount, hsource, hjoin, htr, hbt⟩ := bounds_without_sources_keeping B hz
  obtain ⟨B'', hH', hK', hnorm', hcount', hsource', hjoin', htr', hbt'⟩ :=
    bounds_normalization_keeping B' hcount
      (fun i sign r _ => chartNormalization (Ev i) sign r)
  exact ⟨B'', hH'.trans hH, hK'.trans hK, hnorm', hcount', hsource'.trans hsource, hjoin'.trans hjoin,
    numericalChartFrameEnteringCosts_of_sourceCount_zero T B'' hcount',
    fun t ht => (htr' t ht).trans (htr t ht),
    fun l sign j t ht matchAt => (hbt' l sign j t ht matchAt).trans (hbt l sign j t ht matchAt)⟩

/-- The transitions of an overlay are truncated at their source prefixes. -/
theorem charge_overlay_transitions_source (X : MixedChargeChart G c₀ word A)
    (array : PairedArray m n b) (harray : array = X.array)
    (R O : PacketRequest m n k b) (hO : (X.plan array R).working.Refines O)
    {ι : Type} (T : ControlledPacketTests F b O ι)
    (hT : T.Covers (X.plan array R).comparisons)
    (seed E' : ∀ i, PacketEvaluation ((X.jet array).toCore X.nodes_pos)
      ((T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl).test i))
    (hE : ∀ i, ChartReevaluation (X.jet array) X.nodes_pos
      ((T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl).test i) (seed i) (E' i))
    (window : PacketFamilyCoverage (T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl) seed) :
    EventuallyInThreshold (T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl)
      fun K H => ∀ t (_ : t ∈ ((X.plan array R).working.frameOverlay O).transitions),
        ∃ U : UniformTransition (T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl)
          E' t H K, U.truncation = sourcePrefixTruncation ((X.jet array).toCore X.nodes_pos).tree
            t.sign t.band t.prefixValues t.budget := by
  let R₂ : PacketRequest m n k b := { R with
    taylorOrder := O.taylorOrder
    backstep := O.backstep
    backstep_positive := O.backstep_positive }
  let P := (X.plan array R).working.frameOverlay O
  let Tp := T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl
  have hp : (X.plan array R₂).working =
      { (X.plan array R).working with
        taylorOrder := O.taylorOrder
        backstep := O.backstep
        backstep_positive := O.backstep_positive } := rfl
  have hWP : (X.plan array R₂).working.Refines P := by
    rw [hp]
    rcases hO with ⟨_, hj, _, _, hs, he, _, _, hjet, _, _, hsmall, hlarge⟩
    exact ⟨Subset.rfl, hj, Subset.rfl, fun _ hu => hu, hs, he, fun _ ht => ht,
      Subset.rfl, hjet, le_rfl, le_rfl, hsmall, hlarge⟩
  have hTaylor : (X.plan array R₂).working.taylorOrder = P.taylorOrder := by
    rw [hp]
    rfl
  have hwords : P.derivatives ⊆ (X.plan array R₂).working.derivatives := by
    rw [hp]
    exact Subset.rfl
  have htrans : ∀ t, t ∈ P.transitions → t ∈ (X.plan array R₂).working.transitions := by
    intro t ht
    rw [hp]
    exact ht
  have hback : (X.plan array R₂).working.backstep = P.backstep := by rw [hp]; rfl
  let U := Tp.weaken hWP hTaylor
  let seedU := fun i => (seed i).weaken hWP
  let EU := fun i => (E' i).weaken hWP
  have hEU : ∀ i, ChartReevaluation (X.jet array) X.nodes_pos (U.test i)
      (seedU i) (EU i) := by
    intro i
    exact ⟨(hE i).lift, (hE i).domain, (hE i).raw_jet, (hE i).background_jet,
      (hE i).backgroundRaw_domain, (hE i).backgroundRaw_jet, (hE i).cutoff_domain,
      (hE i).cutoff_jet, (hE i).cutoff_overlap⟩
  have hcov : U.Covers (X.plan array R₂).comparisons := hT
  have windowU : PacketFamilyCoverage U seedU := by
    obtain ⟨H, expr, covered⟩ := window
    exact ⟨H, expr, covered⟩
  obtain ⟨K₀, H₀, hH₀, hevent⟩ :=
    X.eventualTransitions_of_cases array R₂ U seedU EU harray hcov hEU windowU
  refine ⟨K₀, H₀, hH₀, ?_⟩
  intro K H hK hH t ht
  obtain ⟨V, hV⟩ := hevent K H hK hH t (htrans t ht)
  obtain ⟨V', hV'⟩ := V.exists_unweaken Tp E' hWP hTaylor hwords hback
  exact ⟨V', hV'.trans hV⟩

/-- Overlay evaluations have differentiated bounds safe on every ready column, with no sources, the canonical
normalizations and the source truncations on the transitions and the background transitions. -/
theorem charge_overlay_bounds_truncated (X : MixedChargeChart G c₀ word A)
    (array : PairedArray m n b) (harray : array = X.array)
    (R O : PacketRequest m n k b) (hO : (X.plan array R).working.Refines O)
    {ι : Type} (T : ControlledPacketTests F b O ι)
    (hT : T.Covers (X.plan array R).comparisons)
    (seed E' : ∀ i, PacketEvaluation ((X.jet array).toCore X.nodes_pos)
      ((T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl).test i))
    (hE : ∀ i, ChartReevaluation (X.jet array) X.nodes_pos
      ((T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl).test i) (seed i) (E' i))
    (window : PacketFamilyCoverage (T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl) seed) :
    ∃ B : DifferentiatedPacketBounds
        (T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl) E',
      B.normalization = (fun i sign r _ => chartNormalization (E' i) sign r) ∧
      B.sourceCount = 0 ∧ B.sourcePrecision = 1 ∧ B.joinPrecision = 1 ∧
      NumericalChartFrameEnteringCosts (T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl) B ∧
      (∀ i u, (T.test i).path.start < u → B.threshold.Ready (T.test i).path u →
        SafeColumn (E' i) B.threshold B.constant u) ∧
      (∀ t ht, (B.transition t ht).truncation =
        sourcePrefixTruncation ((X.jet array).toCore X.nodes_pos).tree t.sign t.band t.prefixValues t.budget) ∧
      ∀ l sign j t ht matchAt, (B.background_transition l sign j t ht matchAt).truncation =
        sourcePrefixTruncation (((X.jet array).toCore X.nodes_pos).backgroundAtlas l).tree sign j 0 t.budget := by
  let P := (X.plan array R).working.frameOverlay O
  let Tp := T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl
  have hlarge : O.ordinary.larger ⊆ (X.plan array R).working.ordinary.larger := hO.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hbox : P.ordinary.larger ⊆ X.boxRoom := by
    intro x hx
    exact (fitPlanRoom_inside _ _ (X.isOpen_planRoom array _)
      (X.germ_mem_planRoom array _) (hlarge hx)).1
  have hroom : P.ordinary.larger ⊆ X.extension.domain := by
    intro x hx
    exact (X.boxRoom_sub (hbox hx)).1.1.1.1.1
  have hjets : ∃ M : ℝ, ∀ l, ∀ w ∈ P.derivatives, ∀ x : ComplexSpace (n + k),
      complexOrdinaryPart x ∈ P.ordinary.larger →
        ‖complexIndependentJet w (fun y => X.extension.background (complexOrdinaryPart y) l) x‖ ≤ M := by
    obtain ⟨M, hM⟩ := exists_background_jets_bound X.baseExtension X.radius_pos
      (fun z hz => (X.ball_inside (Metric.ball_subset_ball (by linarith [X.radius_pos]) hz)).1.1.1)
      P.derivatives
    refine ⟨M, fun l w hw x hx => hM l w hw x ?_⟩
    exact (X.boxRoom_sub (hbox hx)).1.2
  let tr := fun t (_ : t ∈ P.transitions) =>
    sourcePrefixTruncation ((X.jet array).toCore X.nodes_pos).tree t.sign t.band t.prefixValues t.budget
  have htr := charge_overlay_transitions_source X array harray R O hO T hT seed E' hE window
  obtain ⟨B, hBtr, hEvery, cover⟩ := exists_rawPacketBounds_planned_everyColumn_with Tp E'
    (fun i sign r _ => chartNormalization (E' i) sign r) tr (eventually_scale_large Tp)
    (eventualGrowth_of_roomGrowth Tp E' (charge_overlay_roomGrowth X array R O hO T seed E' hE))
    htr (X.eventualSources_anyRequest array Tp seed E' hE window) _ window.event
  let bt := fun l sign j t (_ : t ∈ P.transitions) (_ : t.Matches sign j 0) =>
    sourcePrefixTruncation (((X.jet array).toCore X.nodes_pos).backgroundAtlas l).tree sign j 0 t.budget
  obtain ⟨D', hDtr, hDbt, hsafe, _, _, _, _, join, _⟩ := exists_chartBounds_of_rawBounds_numerical (X.jet array) X.nodes_pos
    Tp seed E' hE hroom hjets B cover bt
    (fun l sign j t _ _ => sourcePrefixTruncation_positive _ sign j 0 t.budget)
    (by intro l sign j t ht hm a ha; exact ((bt l sign j t ht hm).exact_terms a).mp ha |>.2)
  obtain ⟨D'', hH, hK, hnorm, hcount, source, joinEq, henter, hDtr', hDbt'⟩ := charge_remove_sources_keeping X array Tp D'
  refine ⟨D'', hnorm, hcount, source, joinEq.trans join, henter, ?_, fun t ht => (hDtr' t ht).trans ((hDtr t ht).trans (hBtr t ht)),
    fun l sign j t ht matchAt => (hDbt' l sign j t ht matchAt).trans (hDbt l sign j t ht matchAt)⟩
  intro i u hstart hready
  rw [hH, hK]
  exact hsafe hEvery i u hstart (hH ▸ hready)

/-- From flag evaluations of a charge chart on a family covered by one chart threshold, evaluations with the same
lifts which cover the family. -/
theorem exists_chargeSeed_of_flag (X : MixedChargeChart G c₀ word A) (array : PairedArray m n b)
    {Q : PacketRequest m n k b} {ι : Type} (T : ControlledPacketTests F b Q ι)
    (flag : ∀ i, PacketFlagEvaluation ((X.jet array).toCore X.nodes_pos) (T.test i))
    (H : RateThreshold m) (hH : ∀ e ∈ H.comparisons, ChartComparison e)
    (covered : ∀ i, ChartCovered (X.jet array) (T.test i) H)
    (hroom : Q.ordinary.larger ⊆ X.extension.domain) :
    ∃ seed : ∀ i, PacketEvaluation ((X.jet array).toCore X.nodes_pos) (T.test i),
      (∀ i, (seed i).lift = (flag i).lift) ∧ PacketFamilyCoverage T seed := by
  have expr : ∀ e ∈ H.comparisons, ∃ t ∈ T.threshold.comparisons, e.1 = t.1 := by
    intro e he
    rcases hH e he with ⟨j, hj⟩ | ⟨j, l, hjl, hgap⟩
    · obtain ⟨t, ht, eq⟩ := T.logarithm_comparisons j
      exact ⟨t, ht, hj.trans eq.symm⟩
    · obtain ⟨t, ht, eq⟩ := T.gap_comparisons j l hjl
      exact ⟨t, ht, hgap.trans eq.symm⟩
  have ready (i : ι) : ∀ᶠ u in Filter.atTop, H.Ready (T.test i).path u := by
    obtain ⟨s, _, hs, _⟩ := PlannedFrom.coverage_cut (T.test i) H hH
    exact (Filter.eventually_gt_atTop s).mono hs
  choose raw _ hbound _ using fun i =>
    PlannedFrom.rawEvaluation_exists_with_terminalLift_eventually (X.jet array) X.nodes_pos
      (T.test i) (flag i) (fun sign => (flag i).lift sign ⟨0, X.nodes_pos⟩) H (covered i) (ready i) hroom
      (X.raw_domain_retag array)
  refine ⟨fun i => (flag i).extend (raw i), fun _ => rfl, H, expr, ?_⟩
  intro i z window
  apply PacketEvaluation.coverAtOfWindow
  change (T.test i).InWindow (raw i).coverageThreshold z.re
  rw [hbound i]
  exact window

set_option maxHeartbeats 1600000 in
/-- **Bounds of a charge chart at the demands of a plan** on every family of controls which pay the plan, with tests
in the chart rooms, for flag evaluations: evaluations with their lifts and the backgrounds of the frame, and bounds
with the source truncations, no source with a join, their cross control and every ready column after the path start
safe.
Source: `08-mixed.tex:438–517,1138–1423`; `03-separation.tex:91–112,149–204`; `04-calculus.tex:90–158`. -/
theorem charge_plannedBounds (X : MixedChargeChart G c₀ word A) (array : PairedArray m n b)
    (harray : array = X.array) (Rq O : PacketRequest m n k b)
    (hO : (X.plan array Rq).working.Refines (O.withItems (X.plan array Rq).working))
    {ι : Type} (Af : ControlledPacketTests F b O ι)
    (rooms : ∀ i, ChartTestRooms X.extension ((Af.withItems (X.plan array Rq).working).test i))
    (flag : ∀ i, PacketFlagEvaluation ((X.jet array).toCore X.nodes_pos)
      ((Af.withItems (X.plan array Rq).working).test i)) :
    ∃ (Ev : ∀ i, PacketEvaluation ((X.jet array).toCore X.nodes_pos)
        ((Af.withItems (X.plan array Rq).working).test i))
      (Db : DifferentiatedPacketBounds (Af.withItems (X.plan array Rq).working) Ev),
      Db.sourcePrecision = 1 ∧ Db.joinPrecision = 1 ∧
      (∀ i, (Ev i).lift = (flag i).lift) ∧
      (∀ i, ChartFrameBackgroundEvaluation X.extension (flagChartRegular X.extension) (Ev i)) ∧
      (∀ t ht, (Db.transition t ht).truncation =
        sourcePrefixTruncation ((X.jet array).toCore X.nodes_pos).tree t.sign t.band t.prefixValues t.budget) ∧
      (∀ l sign j t ht matchAt, (Db.background_transition l sign j t ht matchAt).truncation =
        sourcePrefixTruncation (((X.jet array).toCore X.nodes_pos).backgroundAtlas l).tree sign j 0 t.budget) ∧
      (∀ src : PacketSourceIndex Db.toUniformPacketBounds, src.term.mechanism.joinIndex = none) ∧
      NumericalChartFrameCrossControl (Af.withItems (X.plan array Rq).working) Db ∧
      ∀ i u, (Af.test i).path.start < u → Db.threshold.Ready (Af.test i).path u →
        SafeColumn (Ev i) Db.threshold Db.constant u := by
  classical
  let W := (X.plan array Rq).working
  let Ow := O.withItems W
  let T := Af.withItems W
  have main : ∀ T' : ControlledPacketTests F b Ow ι,
      T' = T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl →
      ∀ flag' : ∀ i, PacketFlagEvaluation ((X.jet array).toCore X.nodes_pos) (T'.test i),
      ∃ (Ev : ∀ i, PacketEvaluation ((X.jet array).toCore X.nodes_pos) (T'.test i))
        (Db : DifferentiatedPacketBounds T' Ev),
        Db.sourcePrecision = 1 ∧ Db.joinPrecision = 1 ∧
        (∀ i, (Ev i).lift = (flag' i).lift) ∧
        (∀ i, ChartFrameBackgroundEvaluation X.extension (flagChartRegular X.extension) (Ev i)) ∧
        (∀ t ht, (Db.transition t ht).truncation =
          sourcePrefixTruncation ((X.jet array).toCore X.nodes_pos).tree t.sign t.band t.prefixValues t.budget) ∧
        (∀ l sign j t ht matchAt, (Db.background_transition l sign j t ht matchAt).truncation =
          sourcePrefixTruncation (((X.jet array).toCore X.nodes_pos).backgroundAtlas l).tree sign j 0 t.budget) ∧
        (∀ src : PacketSourceIndex Db.toUniformPacketBounds, src.term.mechanism.joinIndex = none) ∧
        NumericalChartFrameCrossControl T' Db ∧
        ∀ i u, (T'.test i).path.start < u → Db.threshold.Ready (T'.test i).path u →
          SafeColumn (Ev i) Db.threshold Db.constant u := by
    rintro T' rfl flag'
    let Tp := T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl
    let P := W.frameOverlay Ow
    have hlarge : Ow.ordinary.larger ⊆ W.ordinary.larger :=
      hO.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hbox : ∀ i sign j z, z ∈ ((Tp.test i).geometry.room sign j).domain →
        (Tp.test i).ordinary.value z ∈ X.boxRoom := by
      intro i sign j z hz
      exact (fitPlanRoom_inside _ _ (X.isOpen_planRoom array _)
        (X.germ_mem_planRoom array _) (hlarge ((Tp.test i).room_ordinary_range hz).2)).1
    have hroom : P.ordinary.larger ⊆ X.extension.domain := by
      intro x hx
      exact (X.boxRoom_sub (fitPlanRoom_inside _ _ (X.isOpen_planRoom array _)
        (X.germ_mem_planRoom array _) (hlarge hx)).1).1.1.1.1.1
    let R₂ : PacketRequest m n k b := { Rq with
      taylorOrder := Ow.taylorOrder
      backstep := Ow.backstep
      backstep_positive := Ow.backstep_positive }
    have hp : (X.plan array R₂).working =
        { W with
          taylorOrder := Ow.taylorOrder
          backstep := Ow.backstep
          backstep_positive := Ow.backstep_positive } := rfl
    have hWP : (X.plan array R₂).working.Refines P := by
      rw [hp]
      rcases hO with ⟨_, hj, _, _, hs, he, _, _, hjet, _, hb, hsmall, hlarge⟩
      exact ⟨Subset.rfl, hj, Subset.rfl, fun _ hu => hu, hs, he, fun _ ht => ht,
        Subset.rfl, hjet, le_rfl, le_rfl, hsmall, hlarge⟩
    have hTaylor : (X.plan array R₂).working.taylorOrder = P.taylorOrder := by
      rw [hp]
      rfl
    let U := Tp.weaken hWP hTaylor
    obtain ⟨H, listed, raw⟩ := X.coverage array R₂ U.commonBound
      (max U.bufferBound U.polylogBound) U.geometry_error
    have hc : ∀ i, ChartCovered (X.jet array) (Tp.test i) H :=
      fun i => RequestBoundsRestriction.chartRawCovered_unweaken (Tp.test i) hWP
        (by rw [hp]; rfl) (by rw [hp]; rfl) (by rw [hp]; rfl)
        (raw (U.test i).errorFromStart
          (RequestBoundsRestriction.chartRooms_weaken hWP
            (RequestBoundsRestriction.chartRooms_weaken (PacketRequest.frameOverlay_refines_right hO)
              (rooms i))) (U.geometry_bound i)
          ((U.buffer_bound i).trans (le_max_left _ _))
          ((U.polylog_bound i).trans (le_max_right _ _)) (U.errorFromStart_error_le i))
    obtain ⟨whole, lift, hwhole⟩ := exists_chargeSeed_of_flag X array Tp flag' H listed hc hroom
    choose seed hseedLift _terminal preserve hseedDom using
      fun i => (whole i).exists_raw_domains_in_retained_rooms_window
    have window : PacketFamilyCoverage Tp seed := by
      obtain ⟨H₀, expr, cover⟩ := hwhole
      exact ⟨H₀, expr, fun i z time => preserve i z (cover i z time)⟩
    choose E' hE using fun i => exists_chartReevaluation (X.jet array) X.nodes_pos (Tp.test i)
      (seed i) (fun c => c.elim) (fun c => c.elim) (fun c => c.elim)
    have hdom : ∀ i sign α z, z ∈ (E' i).domain sign α →
        ∃ (sign' : Bool) (j : Fin m), j.val ≤ α.1.val ∧
          z ∈ ((Tp.test i).geometry.room sign' j).domain := by
      intro i sign α z hz
      rw [(hE i).domain] at hz
      exact hseedDom i sign α z hz
    have hjets : ∃ M : ℝ, ∀ l, ∀ w ∈ P.derivatives, ∀ x : ComplexSpace (n + k),
        complexOrdinaryPart x ∈ P.ordinary.larger →
          ‖complexIndependentJet w (fun y => X.extension.background (complexOrdinaryPart y) l) x‖ ≤ M := by
      obtain ⟨M, hM⟩ := exists_background_jets_bound X.baseExtension X.radius_pos
        (fun z hz => (X.ball_inside (Metric.ball_subset_ball (by linarith [X.radius_pos]) hz)).1.1.1)
        P.derivatives
      refine ⟨M, fun l w hw x hx => hM l w hw x ?_⟩
      exact (X.boxRoom_sub (fitPlanRoom_inside _ _ (X.isOpen_planRoom array _)
        (X.germ_mem_planRoom array _) (hlarge hx)).1).1.2
    obtain ⟨Kbg, hKbg, hbg⟩ := X.background_logBound array Tp seed E' hE hroom hjets
    obtain ⟨Kt, ht⟩ := charge_terminal_logBound X array harray Rq Ow hO T E' (by
      intro i sign α z hz
      obtain ⟨s, j, hj, hz'⟩ := hdom i sign α z hz
      exact ⟨s, j, hj, (T.test i).weaken_domain_subset (PacketRequest.frameOverlay_refines_right hO) hz'⟩)
    have covers : T.Covers (X.plan array Rq).comparisons := by
      intro e he
      change e ∈ ([] : List (RateExpression m)) at he
      simp at he
    obtain ⟨B, hnorm, hcount, source, join, henter, hsafe, htrunc, hbtrunc⟩ :=
      charge_overlay_bounds_truncated X array harray Rq Ow hO T covers seed E' hE window
    refine ⟨E', B, source, join, fun i => (hE i).lift.trans ((hseedLift i).trans (lift i)),
      fun i => ⟨fun sign j z hz => ⟨((Tp.test i).room_ordinary_range hz).1,
        hroom ((Tp.test i).room_ordinary_range hz).2⟩,
        fun l sign α w z hz => (hE i).backgroundRaw_jet l sign α w z hz⟩,
      htrunc, hbtrunc, ?_, ⟨henter, charge_scaleDomination_of_terminalBound X array Tp
        E' B hnorm hbox hdom Kbg Kt hKbg hbg ht⟩,
      hsafe⟩
    intro src
    have hzero : B.toUniformPacketBounds.sourceCount = 0 := hcount
    have hcnt := B.toUniformPacketBounds.source_count src.member src.sign src.band src.atom
      src.requested src.word src.word_requested src.direction
    rw [hzero] at hcnt
    have hi := src.index.isLt
    omega
  exact main T (T.weaken_self _).symm flag

/-- A charge chart has the named bounds at its chart frame, core and plans. -/
theorem charge_plannedBoundsPremise (X : MixedChargeChart G c₀ word A) (array : PairedArray m n b)
    (harray : array = X.array) (hE : FlagChartRegular X.extension) :
    PlannedBoundsAll X.extension hE ((X.jet array).toCore X.nodes_pos) (X.plan array) := by
  intro Rq O refines ι Af _ rooms seed
  obtain ⟨Ev, Db, _, _, lift, frame, truncations, backgrounds, cutoffs, control, safe⟩ :=
    charge_plannedBounds X array harray Rq O refines Af rooms seed
  exact ⟨Ev, Db, lift, frame, truncations, backgrounds, cutoffs, control, fun i u after ready =>
    safe i u (((Af.test i).path_backstep.trans_eq (Af.test i).geometry_backstep.symm).trans_lt after) ready⟩

/-- **The dispersal of a charge chart is a primitive leaf in its own chart frame**: its core and plans have the laws
of chart plans and the named bounds. -/
theorem charge_dispersalLeaf (X : MixedChargeChart G c₀ word A) (array : PairedArray m n b)
    (harray : array = X.array) : DispersalLeaf (X.dispersal array harray) :=
  ⟨mixedChargePlan_laws X array, charge_plannedBoundsPremise X array harray (flagChartRegular _)⟩

#print axioms bounds_without_sources_keeping
#print axioms bounds_normalization_keeping
#print axioms charge_remove_sources_keeping
#print axioms charge_overlay_transitions_source
#print axioms charge_overlay_bounds_truncated
#print axioms exists_chargeSeed_of_flag
#print axioms charge_plannedBounds
#print axioms charge_plannedBoundsPremise
#print axioms charge_dispersalLeaf

end Hilbert16.CleanRoom.JointGrowth
