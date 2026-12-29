# From the manuscript to the formal proof

The table lists every numbered theorem, proposition, lemma and definition of the manuscript and Lean declarations which correspond to it. Links lead to the line of the declaration.

The formal proof was not written statement by statement, so the correspondence is of two kinds:

- **states it**: the declarations state the result or define the notion, in the form which the formal proof uses. The hypotheses are packed into structures, and the wording can differ from the manuscript.
- **in part**: no single declaration has the content of the numbered statement. The declarations named prove a main part of it or the case which the proof needs, sometimes under additional hypotheses which other files establish, or they are the closest ones. The rest is in files which cite the same lines.

The numbers are those of the PDF. The manuscript column gives the LaTeX file and the lines of the statement. To find every declaration which cites a passage, search for the file name and look at the line ranges, for example

```
grep -rn "09-subdivision.tex" Hilbert16
```

The remarks 2.5, 5.8 and 11.3 and the examples 8.4, 9.3 and 10.4 have no entry. Assumption 4.2 on primitive data is not an axiom of the formal proof: `Hilbert16.Blueprint.RetestablePrimitiveLibrary` collects such data, and the theorems of sections 6 to 8 construct them.


## 1. Introduction

| No. | Statement | Manuscript | Relation | Lean declarations |
| --- | --- | --- | --- | --- |
| 1.1 | Theorem: Uniform boundedness | `01-introduction.tex:12–16` | states it | [`Hilbert16.Blueprint.main`](Hilbert16/Blueprint/Main.lean#L25)<br>[`Hilbert16.Blueprint.hyperbolic_square_bound`](Hilbert16/Blueprint/Main.lean#L17)<br>[`Hilbert16.Statement`](Hilbert16/Challenge.lean#L61) |

## 2. Finite logarithmic flags and angular paths

| No. | Statement | Manuscript | Relation | Lean declarations |
| --- | --- | --- | --- | --- |
| 2.1 | Definition: Logarithmic flag | `02-flags.tex:33–61` | states it | [`Hilbert16.Blueprint.FlagSignature`](Hilbert16/Blueprint/FlagGeometry.lean#L28)<br>[`Hilbert16.Blueprint.RealFlagCoordinates`](Hilbert16/Blueprint/PrimitiveFlags.lean#L22) |
| 2.2 | Lemma: Finite saturation and preservation of free coordinates | `02-flags.tex:92–107` | states it | [`Hilbert16.FlagSequences.linear_reduction`](Hilbert16/FlagSequences/LinearReduction.lean#L267)<br>[`Hilbert16.FlagSequences.logarithmInsertion_normalized_shape`](Hilbert16/CleanRoom/Tools/AffineInsertionShape.lean#L287)<br>[`Hilbert16.FlagSequences.protected_saturation_trace`](Hilbert16/CleanRoom/Tools/NormalizedSaturationTrace.lean#L154)<br>[`Hilbert16.FlagSequences.ordinaryPromotionOfSaturatedExtension`](Hilbert16/FlagSequences/OrdinaryPromotion.lean#L23) |
| 2.3 | Lemma: Stability under bounded backgrounds | `02-flags.tex:197–218` | states it | [`Hilbert16.Blueprint.Packages.flag_bounded_background_stability_proof`](Hilbert16/FlagSequences/BackgroundStability.lean#L70)<br>[`Hilbert16.Blueprint.StableBackgroundScales`](Hilbert16/Blueprint/FlagCalculus/Sequences.lean#L160) |
| 2.4 | Lemma: Real and angular path estimates | `02-flags.tex:366–407` | states it | [`Hilbert16.Blueprint.Packages.flag_path_estimates_on_path_proof`](Hilbert16/OneRateLayers/PathSupply/OnPath/PathEstimates.lean#L14)<br>[`Hilbert16.Blueprint.Packages.flag_path_estimates_proof`](Hilbert16/FlagPaths/PathEstimates.lean#L12) |
| 2.6 | Lemma: Good contours and buffered sides | `02-flags.tex:581–634` | states it | [`Hilbert16.Blueprint.flag_buffered_contours_of_compatible`](Hilbert16/Blueprint/FlagCalculus/CompatibleContourProofs.lean#L9)<br>[`Hilbert16.OneRateLayers.PathSupply.exists_uniformContours_seed`](Hilbert16/OneRateLayers/PathSupply/SeedContours.lean#L21)<br>[`Hilbert16.OneRateLayers.PathSupply.flag_retained_contours_of_compatible`](Hilbert16/OneRateLayers/PathSupply/RetainedContours.lean#L24) |
| 2.7 | Lemma: Sensitivity to background jets | `02-flags.tex:735–750` | in part | [`Hilbert16.Separation.uniform_log_sensitivity`](Hilbert16/Separation/Pending/UniformLogSensitivity.lean#L642)<br>[`Hilbert16.CleanRoom.controlledFamily_logPerturbation_of_order`](Hilbert16/CleanRoom/Calculus/TrialLogPerturbation.lean#L168) |
| 2.8 | Lemma: The exceptional anchor constant | `02-flags.tex:793–806` | in part | [`Hilbert16.Blueprint.Packages.flag_path_estimates_proof`](Hilbert16/FlagPaths/PathEstimates.lean#L12)<br>[`Hilbert16.CleanRoom.exceptional_offset_speed_lower`](Hilbert16/CleanRoom/Calculus/PreparedExceptionalModulus.lean#L106)<br>[`Hilbert16.MixedLayers.freeRules_log_enteringRate_le`](Hilbert16/MixedLayers/Weighted/Pending/FreeRuleEnteringRate.lean#L403) |
| 2.9 | Lemma: Common safe columns | `02-flags.tex:842–877` | states it | [`Hilbert16.Blueprint.FamilyPoleSweeps.exists_safe_columns`](Hilbert16/Blueprint/Pending/FamilyCommonSafeColumns.lean#L35)<br>[`Hilbert16.CleanRoom.CurveColumns.exists_common_columns`](Hilbert16/CleanRoom/CurveColumns.lean#L168) |

## 3. Separation of packets

| No. | Statement | Manuscript | Relation | Lean declarations |
| --- | --- | --- | --- | --- |
| 3.1 | Definition: Packet data | `03-separation.tex:62–207` | states it | [`Hilbert16.Blueprint.PacketCore`](Hilbert16/Blueprint/PacketRealizations.lean#L71)<br>[`Hilbert16.Blueprint.PacketData`](Hilbert16/Blueprint/PacketData.lean#L2314)<br>[`Hilbert16.Blueprint.UniformPacketBounds`](Hilbert16/Blueprint/PacketBounds.lean#L295) |
| 3.2 | Theorem: Separation | `03-separation.tex:222–254` | states it | [`Hilbert16.CleanRoom.realZeroSeparation`](Hilbert16/CleanRoom/Calculus/ZeroTargets.lean#L20)<br>[`Hilbert16.CleanRoom.realLeadingSeparation`](Hilbert16/CleanRoom/Calculus/LeadingTargets.lean#L19)<br>[`Hilbert16.Blueprint.LeadingSeparation`](Hilbert16/Blueprint/SeparationResults.lean#L69) |
| 3.3 | Lemma: Holomorphic proxies and Cauchy correction | `03-separation.tex:321–347` | in part | [`Hilbert16.Blueprint.Packages.separation_holomorphic_proxies`](Hilbert16/Blueprint/FlagCalculus/Sources/SeparationHolomorphicProxies.lean#L31) |
| 3.4 | Lemma: Propagation of coupled growth | `03-separation.tex:435–448` | states it | [`Hilbert16.Blueprint.Packages.separation_coupled_growth`](Hilbert16/Blueprint/FlagCalculus/Sources/SeparationCoupledGrowth.lean#L28)<br>[`Hilbert16.Blueprint.coupled_growth_propagation_proof`](Hilbert16/ZeroTargets/AnalyticDepth.lean#L44) |
| 3.5 | Lemma: Source ratios | `03-separation.tex:522–552` | states it | [`Hilbert16.Blueprint.Packages.separation_source_ratios`](Hilbert16/Blueprint/FlagCalculus/SourceRatios/Part1.lean#L121)<br>[`Hilbert16.Blueprint.CoupledSourceRatios`](Hilbert16/Blueprint/FlagCalculus/SourceRatios/Part1.lean#L55) |
| 3.6 | Lemma: Weighted maximum estimate | `03-separation.tex:799–820` | states it | [`Hilbert16.Blueprint.Packages.separation_weighted_maximum_proof`](Hilbert16/Separation/WeightedMaximumPackage.lean#L25) |
| 3.7 | Lemma: Upgrade at the preceding transition | `03-separation.tex:901–907` | states it | [`Hilbert16.ZeroTargets.precedingUpgrade_of_weighted`](Hilbert16/ZeroTargets/PrelimPackage.lean#L33)<br>[`Hilbert16.Blueprint.Packages.separation_child_upgrade_transport_proof`](Hilbert16/ZeroTargets/TransportPackage.lean#L139) |
| 3.8 | Lemma: One finite transition | `03-separation.tex:1065–1078` | states it | [`Hilbert16.Blueprint.Packages.separation_finite_child_isolation_proof`](Hilbert16/Separation/ChildIsolationPackage.lean#L22)<br>[`Hilbert16.Blueprint.ChildIsolation`](Hilbert16/Blueprint/FlagCalculus/IsolationData.lean#L131) |
| 3.9 | Lemma: Comparison of terminal coefficients | `03-separation.tex:1118–1126` | states it | [`Hilbert16.CleanRoom.realLeadingSeparation`](Hilbert16/CleanRoom/Calculus/LeadingTargets.lean#L19)<br>[`Hilbert16.Blueprint.Packages.separation_terminal_window_limits_proof`](Hilbert16/Separation/TerminalComparisonPackage.lean#L28) |
| 3.10 | Lemma: Uniformity for a controlled finite request | `03-separation.tex:1335–1355` | in part | [`Hilbert16.Separation.firstLeafTargetPlan_of_clauses`](Hilbert16/Separation/Pending/FirstLeafTargetPlanExists.lean#L30)<br>[`Hilbert16.Blueprint.Packages.separation_zero_root_target_families_proof`](Hilbert16/RootTargets/RootSkeleton.lean#L47) |

## 4. Differentiated packet calculus and regular ordinary charts

| No. | Statement | Manuscript | Relation | Lean declarations |
| --- | --- | --- | --- | --- |
| 4.1 | Definition: Controlled families for one finite request | `04-calculus.tex:46–78` | states it | [`Hilbert16.Blueprint.ControlledPacketTests`](Hilbert16/Blueprint/PacketTests.lean#L469)<br>[`Hilbert16.Blueprint.PacketRequest`](Hilbert16/Blueprint/PacketTests.lean#L159) |
| 4.3 | Definition | `04-calculus.tex:175–182` | states it | [`Hilbert16.Blueprint.PairedArray.IsPositive`](Hilbert16/Blueprint/PacketCoefficients.lean#L46) |
| 4.4 | Theorem: Packet calculus | `04-calculus.tex:184–237` | in part | [`Hilbert16.CleanRoom.Route.measuredExtensions`](Hilbert16/CleanRoom/Calculus/ScheduledMeasuredExtensions.lean#L27)<br>[`Hilbert16.FramePolynomial.preparedTerminalCalculus_proof`](Hilbert16/FramePolynomial/Pending/CanonicalFramePolyPath/Design/PreparedTerminalCalculusProof.lean#L16) |
| 4.5 | Lemma: Finite coefficient rules | `04-calculus.tex:245–253` | in part | [`Hilbert16.PacketCalculus.polyOrdinaryPolynomialPacket`](Hilbert16/PacketCalculus/PolyPacket.lean#L31) |
| 4.6 | Lemma: Differentiation of the symbols | `04-calculus.tex:351–359` | in part | [`Hilbert16.CleanRoom.Calculation.symbols`](Hilbert16/CleanRoom/Operations.lean#L88)<br>[`Hilbert16.Blueprint.Packages.packet_independent_differentiation_retained`](Hilbert16/IndependentDerivatives/Assembly.lean#L61) |
| 4.7 | Lemma: Propagation of differentiated source errors | `04-calculus.tex:407–430` | in part | [`Hilbert16.Blueprint.Packages.packet_independent_differentiation_with_sources`](Hilbert16/IndependentDerivatives/Assembly.lean#L29)<br>[`Hilbert16.Blueprint.FrameEstimates`](Hilbert16/Blueprint/FlagCalculus/FrameInputs.lean#L91) |
| 4.8 | Lemma: Differentiated cleanup | `04-calculus.tex:494–502` | in part | [`Hilbert16.CleanRoom.Cleanup.cleanedTransition_of_childDecay`](Hilbert16/CleanRoom/Calculus/CleanedTransitions.lean#L362)<br>[`Hilbert16.CleanRoom.PositiveAnalytic.cleaned_last`](Hilbert16/CleanRoom/Calculus/PositiveAnalyticLastBand.lean#L30) |
| 4.9 | Lemma: Uniform separation for a controlled family | `04-calculus.tex:540–548` | in part | [`Hilbert16.Separation.exists_uniform_child_step`](Hilbert16/Separation/Pending/UniformChildStep.lean#L329)<br>[`Hilbert16.Separation.uniform_child_upgrade_of_members`](Hilbert16/Separation/Pending/UniformChildUpgradeOfMembers.lean#L40) |
| 4.10 | Lemma: Bounds, limits, and free derivatives | `04-calculus.tex:561–567` | in part | [`Hilbert16.CleanRoom.realPositiveTarget_value`](Hilbert16/CleanRoom/Calculus/PositiveTargetValue.lean#L66)<br>[`Hilbert16.CleanRoom.positive_of_local_bound`](Hilbert16/CleanRoom/BoundedCriterion.lean#L38) |
| 4.11 | Lemma: Regular analytic operations | `04-calculus.tex:623–630` | in part | [`Hilbert16.FrameMaps.ordinaryFunctionSourceField_construction`](Hilbert16/FrameMaps/OrdinaryFunctionDomainPreparation.lean#L25)<br>[`Hilbert16.CleanRoom.PositiveAnalytic.analyticReplyAt_of_longerFamily`](Hilbert16/CleanRoom/Calculus/PositiveAnalyticLiteralReply.lean#L65) |
| 4.12 | Lemma: Interpolation with fixed lower jets | `04-calculus.tex:695–712` | states it | [`Hilbert16.Blueprint.Packages.ordinary_fixed_jet_interpolation_proof`](Hilbert16/ImplicitRoots/InterpolationScheme.lean#L619)<br>[`Hilbert16.Blueprint.Packages.ordinary_interpolation_controlled_family_proof`](Hilbert16/ImplicitRoots/InterpolationFamily.lean#L207) |
| 4.13 | Lemma: Retesting a finite chart recipe | `04-calculus.tex:1107–1118` | in part | [`Hilbert16.Blueprint.RetestablePrimitiveLibrary`](Hilbert16/Blueprint/RetestCoordinates.lean#L169)<br>[`Hilbert16.CleanRoom.Route.ScheduledRootRecords.retest_graph_recipe`](Hilbert16/CleanRoom/Calculus/PreparedRouteScheduledGraphRetest.lean#L30) |

## 5. Ordinary elimination and absolute isolated zeros

| No. | Statement | Manuscript | Relation | Lean declarations |
| --- | --- | --- | --- | --- |
| 5.1 | Lemma: Promotion and logarithmic sensitivities | `05-elimination.tex:100–135` | in part | [`Hilbert16.Blueprint.RetestCoordinates`](Hilbert16/Blueprint/RetestCoordinates.lean#L80)<br>[`Hilbert16.CleanRoom.Route.prepared_chain_root_promotion_exists`](Hilbert16/CleanRoom/Calculus/PreparedRouteBalancedPromotion.lean#L30) |
| 5.2 | Lemma: A quantitative local inverse estimate | `05-elimination.tex:184–201` | in part | [`Hilbert16.CleanRoom.Route.scheduled_local_hit`](Hilbert16/CleanRoom/Calculus/PreparedRouteScheduledReplayLocalHit.lean#L18) |
| 5.3 | Lemma: Taylor replay at current backgrounds | `05-elimination.tex:233–253` | in part | [`Hilbert16.CleanRoom.Route.ScheduledAfterSolve.lift`](Hilbert16/CleanRoom/Calculus/PreparedRouteScheduledReplayLift.lean#L93)<br>[`Hilbert16.CleanRoom.Route.ScheduledReplayTail.of_chain`](Hilbert16/CleanRoom/Calculus/PreparedRouteScheduledReplayHistory.lean#L32) |
| 5.4 | Lemma: Common domains for accuracy refinements | `05-elimination.tex:403–436` | in part | [`Hilbert16.CleanRoom.ScheduledPreparedEndpoint.NoCut.common_forward`](Hilbert16/CleanRoom/Calculus/PreparedRouteScheduledPrefixForward.lean#L54)<br>[`Hilbert16.CleanRoom.ScheduledPreparedEndpoint.NearSamples.prefix_boxes`](Hilbert16/CleanRoom/Calculus/PreparedRouteScheduledPrefixBoxes.lean#L29) |
| 5.5 | Proposition: Elimination with a deferred floor | `05-elimination.tex:618–674` | in part | [`Hilbert16.CleanRoom.Route.ScheduledPreparedRouteLaws.elimination`](Hilbert16/CleanRoom/Calculus/PreparedRouteScheduledElimination.lean#L26) |
| 5.6 | Definition | `05-elimination.tex:1038–1051` | in part | [`Hilbert16.CleanRoom.Joint.Test`](Hilbert16/CleanRoom/JointRetest.lean#L53)<br>[`Hilbert16.Blueprint.RetestCoordinates`](Hilbert16/Blueprint/RetestCoordinates.lean#L80) |
| 5.7 | Theorem: Absolute isolated-zero finiteness | `05-elimination.tex:1053–1084` | in part | [`Hilbert16.Blueprint.Elimination.terminal_absolute_zero_closure`](Hilbert16/Blueprint/Elimination/AbsoluteClosure.lean#L56)<br>[`Hilbert16.Blueprint.Elimination.terminal_sequential_resolution`](Hilbert16/Blueprint/Elimination/AbsoluteClosure.lean#L48) |

## 6. The two additive passage models

| No. | Statement | Manuscript | Relation | Lean declarations |
| --- | --- | --- | --- | --- |
| 6.1 | Theorem: Additive primitive packets | `06-additive.tex:105–121` | states it | [`Hilbert16.Blueprint.Packages.additive_a_retestable_library`](Hilbert16/Blueprint/Elimination/AdditiveLibraries/AdditiveARetestableLibrary.lean#L37)<br>[`Hilbert16.Blueprint.Packages.additive_b_retestable_library`](Hilbert16/Blueprint/Elimination/AdditiveLibraries/AdditiveBRetestableLibrary.lean#L40) |
| 6.2 | Lemma: Slow coefficients on a common fast radius | `06-additive.tex:285–317` | states it | [`Hilbert16.Blueprint.Packages.additive_a_slow_coefficients`](Hilbert16/Blueprint/Elimination/AdditiveSlowCoefficients/AdditiveASlowCoefficients.lean#L31)<br>[`Hilbert16.Blueprint.Packages.additive_b_slow_coefficients`](Hilbert16/Blueprint/Elimination/AdditiveResidualSlow/AdditiveBSlowCoefficients.lean#L32) |
| 6.3 | Lemma: Normalized slow primitives | `06-additive.tex:755–788` | states it | [`Hilbert16.Blueprint.Packages.additive_a_common_primitive_rooms`](Hilbert16/Blueprint/Elimination/AdditiveLibraries/AdditiveACommonPrimitiveRooms.lean#L29)<br>[`Hilbert16.Blueprint.Packages.additive_b_common_primitive_rooms`](Hilbert16/Blueprint/Elimination/AdditiveLibraries/AdditiveBCommonPrimitiveRooms.lean#L29) |
| 6.4 | Lemma: Bounded analytic Gevrey operations | `06-additive.tex:1023–1036` | in part | [`Hilbert16.Blueprint.Elimination.AdditiveACommonPrimitives`](Hilbert16/Blueprint/Elimination/AdditiveLibraries/AdditiveACommonPrimitives.lean#L23)<br>[`Hilbert16.Blueprint.Elimination.AdditiveBCommonPrimitives`](Hilbert16/Blueprint/Elimination/AdditiveLibraries/AdditiveBCommonPrimitives.lean#L24) |
| 6.5 | Proposition: Finite charge expansion | `06-additive.tex:1173–1187` | in part | [`Hilbert16.AdditiveB.AdditiveChargeDescription`](Hilbert16/AdditiveB/ChargeDescription.lean#L204) |
| 6.6 | Proposition: Dispersal and retirement | `06-additive.tex:1274–1285` | in part | [`Hilbert16.AdditiveA.AdditivePrefixEstimates`](Hilbert16/AdditiveA/DispersalEstimates.lean#L77)<br>[`Hilbert16.Blueprint.Packages.additive_a_retestable_library`](Hilbert16/Blueprint/Elimination/AdditiveLibraries/AdditiveARetestableLibrary.lean#L37)<br>[`Hilbert16.Blueprint.Packages.additive_b_retestable_library`](Hilbert16/Blueprint/Elimination/AdditiveLibraries/AdditiveBRetestableLibrary.lean#L40) |
| 6.7 | Lemma: Uniformity over a fixed controlled family | `06-additive.tex:1596–1609` | in part | [`Hilbert16.Blueprint.Packages.additive_a_retestable_library`](Hilbert16/Blueprint/Elimination/AdditiveLibraries/AdditiveARetestableLibrary.lean#L37)<br>[`Hilbert16.Blueprint.Packages.additive_b_retestable_library`](Hilbert16/Blueprint/Elimination/AdditiveLibraries/AdditiveBRetestableLibrary.lean#L40) |

## 7. One-rate regular and stable passages

| No. | Statement | Manuscript | Relation | Lean declarations |
| --- | --- | --- | --- | --- |
| 7.1 | Theorem: One-rate passage packets | `07-regular.tex:24–58` | states it | [`Hilbert16.Blueprint.Elimination.one_rate_layer_library_family`](Hilbert16/Blueprint/Elimination/OneRateLibraries/OneRateLayerLibraryFamily.lean#L33)<br>[`Hilbert16.Blueprint.Packages.one_rate_stable_retestable_library`](Hilbert16/Blueprint/Elimination/OneRateLibraries/OneRateStableRetestableLibrary.lean#L31) |
| 7.2 | Lemma: Finite charge description | `07-regular.tex:138–154` | states it | [`Hilbert16.OneRateLayers.exists_layerChargeDescription`](Hilbert16/OneRateLayers/ChargeDescription.lean#L20)<br>[`Hilbert16.OneRateLayers.StableChargeDescription`](Hilbert16/OneRateLayers/Stable/ChargeDefs.lean#L38) |
| 7.3 | Lemma: Slow-strip formal normalization | `07-regular.tex:183–221` | states it | [`Hilbert16.Blueprint.Packages.one_rate_layer_normalization`](Hilbert16/Blueprint/Elimination/OneRateNormalization/OneRateLayerNormalization.lean#L28)<br>[`Hilbert16.Blueprint.Elimination.LayerFormalNormalization`](Hilbert16/Blueprint/Elimination/OneRateNormalization/LayerFormalNormalization.lean#L21) |
| 7.4 | Lemma | `07-regular.tex:558–567` | in part | [`Hilbert16.Blueprint.Elimination.EveryColumnPrimitiveLibrary`](Hilbert16/Blueprint/Elimination/OneRateLibraries/EveryColumnPrimitiveLibrary.lean#L23)<br>[`Hilbert16.Blueprint.Packages.one_rate_layer_retestable_library`](Hilbert16/Blueprint/Elimination/OneRateLibraries/OneRateLayerRetestableLibrary.lean#L30) |

## 8. Passages with two logarithmic scales

| No. | Statement | Manuscript | Relation | Lean declarations |
| --- | --- | --- | --- | --- |
| 8.1 | Theorem: Mixed passage packets | `08-mixed.tex:41–65` | states it | [`Hilbert16.Blueprint.Elimination.mixed_library_family`](Hilbert16/Blueprint/Elimination/MixedLibraries/MixedLibraryFamily.lean#L31)<br>[`Hilbert16.Blueprint.Elimination.mixed_damped_library_family_explicit`](Hilbert16/Blueprint/Elimination/MixedLibraries/MixedDampedLibraryFamilyExplicit.lean#L29) |
| 8.2 | Lemma: Ratio geometry | `08-mixed.tex:105–151` | in part | [`Hilbert16.MixedLayers.MixedRegime`](Hilbert16/MixedLayers/TerminalRecipe.lean#L42)<br>[`Hilbert16.MixedLayers.MixedUnbalancedClockData.rows_facts`](Hilbert16/MixedLayers/UnbalancedGeometryDefs.lean#L54) |
| 8.3 | Lemma: Continuation in the leading band | `08-mixed.tex:211–217` | in part | [`Hilbert16.Blueprint.MixedCertificate`](Hilbert16/Blueprint/PrimitiveModels.lean#L404)<br>[`Hilbert16.Blueprint.Packages.mixed_tree_coefficients`](Hilbert16/Blueprint/Elimination/MixedTrees/MixedTreeCoefficients2.lean#L32) |
| 8.5 | Lemma: Ordered cost and contour bounds | `08-mixed.tex:345–369` | in part | [`Hilbert16.MixedLayers.exists_mixedContourBase`](Hilbert16/MixedLayers/ContourBase.lean#L48)<br>[`Hilbert16.MixedLayers.mixed_contour_high`](Hilbert16/MixedLayers/HighEstimate.lean#L32) |
| 8.6 | Lemma: Meromorphic losses and their derivatives | `08-mixed.tex:578–597` | in part | [`Hilbert16.MixedLayers.MixedWeightedChart.weightedBandGrowth`](Hilbert16/MixedLayers/Weighted/Pending/WeightedBandGrowth.lean#L2191)<br>[`Hilbert16.Blueprint.FamilyPoleSweeps`](Hilbert16/Blueprint/FlagChartFrame.lean#L486) |
| 8.7 | Lemma: Small-damping formal replacement | `08-mixed.tex:707–721` | in part | [`Hilbert16.MixedLayers.fastChargeTerm_cutoff_tail`](Hilbert16/MixedLayers/Weighted/Pending/FastChargeCutoffTail.lean#L2402)<br>[`Hilbert16.Blueprint.Packages.mixed_undamped_retestable_library`](Hilbert16/Blueprint/Elimination/MixedLibraries/MixedUndampedRetestableLibrary.lean#L29) |
| 8.8 | Lemma: Compatible layer charts | `08-mixed.tex:800–814` | states it | [`Hilbert16.Blueprint.Packages.mixed_fast_compatible_charts`](Hilbert16/Blueprint/Elimination/MixedFastCharts/MixedFastCompatibleCharts.lean#L32)<br>[`Hilbert16.Blueprint.Elimination.MixedFastChart`](Hilbert16/Blueprint/Elimination/MixedFastCharts/MixedFastChart.lean#L25) |
| 8.9 | Lemma: Fast-damping leading transition | `08-mixed.tex:918–929` | in part | [`Hilbert16.MixedLayers.mixedFastRecipe`](Hilbert16/MixedLayers/FastRecipe.lean#L82)<br>[`Hilbert16.MixedLayers.MixedWeightedChart.transition_sideWeight`](Hilbert16/MixedLayers/Weighted/Pending/TransitionSideWeight.lean#L34) |
| 8.10 | Lemma: Gevrey estimates for full charts | `08-mixed.tex:1073–1081` | in part | [`Hilbert16.MixedLayers.fastRecipeRoom`](Hilbert16/MixedLayers/FastAdmissibilityDefs.lean#L24)<br>[`Hilbert16.Blueprint.Packages.mixed_damped_retestable_library`](Hilbert16/Blueprint/Elimination/MixedLibraries/MixedDampedRetestableLibrary.lean#L29) |
| 8.11 | Lemma: Uniformity for one controlled family | `08-mixed.tex:1228–1238` | in part | [`Hilbert16.MixedLayers.MixedWeightedChart.familyCoverage_of_controlled`](Hilbert16/MixedLayers/Weighted/Pending/FamilyCoverageOfControls.lean#L20) |
| 8.12 | Proposition: Quantitative primitive input bounds | `08-mixed.tex:1428–1438` | states it | [`Hilbert16.LocalElimination.PrimitiveSource.PrimitiveControlledFamilyEstimates`](Hilbert16/Blueprint/PrimitiveControlledFamilyEstimates.lean#L27)<br>[`Hilbert16.LocalElimination.PrimitiveSource.primitiveArrayControlledFamilyEstimates_of_origin`](Hilbert16/RawPackets/PrimitiveControlledFamilyEstimates.lean#L116) |

## 9. Finite real subdivision and passage words

| No. | Statement | Manuscript | Relation | Lean declarations |
| --- | --- | --- | --- | --- |
| 9.1 | Theorem: Simultaneous globally subanalytic preparation | `09-subdivision.tex:23–39` | states it | [`Hilbert16.Blueprint.Packages.simultaneous_preparation`](Hilbert16/Blueprint/Interfaces/SimultaneousPreparation.lean#L20) |
| 9.2 | Lemma: Compatible change of Euler center | `09-subdivision.tex:78–90` | in part | [`Hilbert16.Blueprint.ScalarIdentityPiece`](Hilbert16/Blueprint/Subdivision/ScalarForms.lean#L41)<br>[`Hilbert16.Blueprint.Packages.rational_scalar_subdivision`](Hilbert16/Blueprint/Subdivision/Covers/RationalScalarSubdivision.lean#L21) |
| 9.4 | Lemma: Uniform box data | `09-subdivision.tex:311–326` | states it | [`Hilbert16.Blueprint.UniformBoxForm`](Hilbert16/Blueprint/Subdivision/ScalarForms.lean#L192)<br>[`Hilbert16.Blueprint.Packages.rational_scalar_subdivision`](Hilbert16/Blueprint/Subdivision/Covers/RationalScalarSubdivision.lean#L21) |
| 9.5 | Lemma: Termination of the resonant redo | `09-subdivision.tex:597–605` | states it | [`Hilbert16.Blueprint.Packages.resonant_scalar_redo`](Hilbert16/Blueprint/Subdivision/Covers/ResonantScalarRedo.lean#L21) |
| 9.6 | Lemma: Crossings of a boundary arc | `09-subdivision.tex:688–694` | states it | [`Hilbert16.Blueprint.Packages.boundary_arc_crossings_proof`](Hilbert16/BoundaryPassages/Boundary.lean#L16) |
| 9.7 | Theorem: Finite passage templates | `09-subdivision.tex:746–772` | states it | [`Hilbert16.Blueprint.Packages.terminal_catalog_assembly_proof`](Hilbert16/TerminalCatalogs/CatalogAssembly.lean#L22)<br>[`Hilbert16.Blueprint.GeometricTemplates`](Hilbert16/Blueprint/Subdivision/Templates/GeometricTemplates.lean#L18) |

## 10. Terminal passages and their independent arguments

| No. | Statement | Manuscript | Relation | Lean declarations |
| --- | --- | --- | --- | --- |
| 10.1 | Theorem: Terminal reduction | `10-terminal.tex:9–52` | states it | [`Hilbert16.Blueprint.terminal_prepared_catalog`](Hilbert16/Blueprint/Terminal/Assembly.lean#L22) |
| 10.2 | Lemma: Rational diagonal primitives | `10-terminal.tex:97–111` | states it | [`Hilbert16.TerminalModels.analytic_diagonal_realizes_series`](Hilbert16/TerminalModels/AnalyticDiagonalRealization.lean#L18) |
| 10.3 | Lemma: Identity on the nearby tied endpoint graph | `10-terminal.tex:764–770` | in part | [`Hilbert16.Blueprint.TiedEndpointIdentity`](Hilbert16/Blueprint/Terminal/Presentations.lean#L73)<br>[`Hilbert16.TerminalModels.exists_endpoint_flow_germ_in_region`](Hilbert16/TerminalModels/EndpointFlows.lean#L41) |
| 10.5 | Lemma: Structural extensions and the physical chain rule | `10-terminal.tex:846–856` | in part | [`Hilbert16.RawPackets.TerminalCallSequenceRegime`](Hilbert16/RawPackets/TerminalRegimeGraphDefs.lean#L71)<br>[`Hilbert16.Blueprint.LiftedGeneratorJets`](Hilbert16/Blueprint/Matching/Clearing/LiftedGeneratorJets.lean#L27) |
| 10.6 | Lemma: Boundary corners of the chosen domains | `10-terminal.tex:948–962` | in part | [`Hilbert16.Blueprint.KernelBoundaryReduction`](Hilbert16/Blueprint/Terminal/Boundary/KernelBoundaryReduction.lean#L21)<br>[`Hilbert16.RawPackets.original_kernel_bounded_corner`](Hilbert16/RawPackets/Pending/TerminalNormalizedAtomicGraph/OriginalKernelCorner.lean#L52) |

## 11. Projection, matching, and the cycle count

| No. | Statement | Manuscript | Relation | Lean declarations |
| --- | --- | --- | --- | --- |
| 11.1 | Definition: Admissible open data | `11-counting.tex:22–57` | states it | [`Hilbert16.Blueprint.OpenSystem`](Hilbert16/Blueprint/Systems.lean#L32) |
| 11.2 | Theorem: Projection count | `11-counting.tex:64–77` | states it | [`Hilbert16.Blueprint.Packages.projection_count`](Hilbert16/Blueprint/Interfaces/ProjectionCount.lean#L17) |
| 11.4 | Theorem: Matching systems | `11-counting.tex:221–247` | states it | [`Hilbert16.Blueprint.Packages.matching_systems`](Hilbert16/Blueprint/Matching/Assembly/MatchingSystems.lean#L23) |
| 11.5 | Lemma: Graph and finite-jet lifting | `11-counting.tex:551–564` | in part | [`Hilbert16.Blueprint.Packages.bounded_terminal_generator_jets_proof`](Hilbert16/GeneratorJets/LimitGraph.lean#L1097)<br>[`Hilbert16.Blueprint.BoundedGeneratorJetLift`](Hilbert16/Blueprint/Matching/JetLifts/BoundedGeneratorJetLift.lean#L27) |
| 11.6 | Lemma: Cleared finite differential closure | `11-counting.tex:611–625` | states it | [`Hilbert16.Blueprint.Packages.cleared_finite_differential_closure_proof`](Hilbert16/DifferentialClearing/Clearing.lean#L597) |
| 11.7 | Lemma: Recovery after graph enlargement | `11-counting.tex:669–680` | states it | [`Hilbert16.Blueprint.Packages.regular_graph_recovery`](Hilbert16/Blueprint/Interfaces/RegularGraphRecovery.lean#L20)<br>[`Hilbert16.RawPackets.terminalGraph_local_free_recovery`](Hilbert16/RawPackets/Pending/NormalizedAtomicGraphFrameChart/LocalRecovery.lean#L44) |
| 11.8 | Lemma: Hyperbolic realization of a finite cycle count | `11-counting.tex:938–945` | states it | [`Hilbert16.Blueprint.Packages.finite_selection_rotation`](Hilbert16/Blueprint/Interfaces/FiniteSelectionRotation.lean#L16)<br>[`Hilbert16.Blueprint.Packages.periodic_curve`](Hilbert16/Blueprint/Foundations/PeriodicCurve.lean#L18) |
