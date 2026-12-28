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
| 1.1 | Theorem: Uniform boundedness | `01-introduction.tex:12–16` | states it | [`Hilbert16.Blueprint.main`](Hilbert16/Blueprint/Main.lean#L26)<br>[`Hilbert16.Blueprint.hyperbolic_square_bound`](Hilbert16/Blueprint/Main.lean#L18)<br>[`Hilbert16.Statement`](Hilbert16/Challenge.lean#L61) |

## 2. Finite logarithmic flags and angular paths

| No. | Statement | Manuscript | Relation | Lean declarations |
| --- | --- | --- | --- | --- |
| 2.1 | Definition: Logarithmic flag | `02-flags.tex:33–61` | states it | [`Hilbert16.Blueprint.FlagSignature`](Hilbert16/Blueprint/FlagGeometry.lean#L30)<br>[`Hilbert16.Blueprint.RealFlagCoordinates`](Hilbert16/Blueprint/PrimitiveFlags.lean#L26) |
| 2.2 | Lemma: Finite saturation and preservation of free coordinates | `02-flags.tex:92–107` | states it | [`Hilbert16.Blueprint.Packages.flag_finite_saturation`](Hilbert16/Blueprint/FlagCalculus/Sequences.lean#L577)<br>[`Hilbert16.Blueprint.Packages.flag_linear_reduction`](Hilbert16/Blueprint/FlagCalculus/Sequences.lean#L195)<br>[`Hilbert16.Blueprint.Packages.flag_insert_logarithm`](Hilbert16/Blueprint/FlagCalculus/Sequences.lean#L235) |
| 2.3 | Lemma: Stability under bounded backgrounds | `02-flags.tex:197–218` | states it | [`Hilbert16.Blueprint.Packages.flag_bounded_background_stability`](Hilbert16/Blueprint/FlagCalculus/Sequences.lean#L2969)<br>[`Hilbert16.Blueprint.StableBackgroundScales`](Hilbert16/Blueprint/FlagCalculus/Sequences.lean#L175) |
| 2.4 | Lemma: Real and angular path estimates | `02-flags.tex:366–407` | states it | [`Hilbert16.Blueprint.Packages.flag_path_estimates_on_path`](Hilbert16/Blueprint/FlagCalculus/Paths.lean#L67)<br>[`Hilbert16.Blueprint.Packages.flag_path_estimates`](Hilbert16/Blueprint/FlagCalculus/Paths.lean#L29) |
| 2.6 | Lemma: Good contours and buffered sides | `02-flags.tex:581–634` | states it | [`Hilbert16.Blueprint.Packages.flag_buffered_contours`](Hilbert16/Blueprint/FlagCalculus/Paths.lean#L39)<br>[`Hilbert16.Blueprint.Packages.flag_uniform_contours`](Hilbert16/Blueprint/FlagCalculus/Paths.lean#L52)<br>[`Hilbert16.Blueprint.Packages.flag_retained_contours`](Hilbert16/Blueprint/FlagCalculus/Paths.lean#L84) |
| 2.7 | Lemma: Sensitivity to background jets | `02-flags.tex:735–750` | states it | [`Hilbert16.Blueprint.Packages.flag_background_sensitivity`](Hilbert16/Blueprint/FlagCalculus/Backgrounds.lean#L46)<br>[`Hilbert16.Blueprint.Packages.flag_background_margin_order`](Hilbert16/Blueprint/FlagCalculus/Backgrounds.lean#L66) |
| 2.8 | Lemma: The exceptional anchor constant | `02-flags.tex:793–806` | in part | [`Hilbert16.Blueprint.Packages.flag_path_estimates`](Hilbert16/Blueprint/FlagCalculus/Paths.lean#L29)<br>[`Hilbert16.CleanRoom.exceptional_offset_speed_lower`](Hilbert16/CleanRoom/Calculus/PreparedExceptionalModulus.lean#L107) |
| 2.9 | Lemma: Common safe columns | `02-flags.tex:842–877` | states it | [`Hilbert16.Blueprint.Packages.flag_common_safe_columns`](Hilbert16/Blueprint/FlagCalculus/SafeColumns.lean#L105)<br>[`Hilbert16.Blueprint.Packages.flag_safe_collar_windows`](Hilbert16/Blueprint/FlagCalculus/SafeColumns.lean#L185) |

## 3. Separation of packets

| No. | Statement | Manuscript | Relation | Lean declarations |
| --- | --- | --- | --- | --- |
| 3.1 | Definition: Packet data | `03-separation.tex:62–207` | states it | [`Hilbert16.Blueprint.PacketCore`](Hilbert16/Blueprint/PacketRealizations.lean#L76)<br>[`Hilbert16.Blueprint.PacketData`](Hilbert16/Blueprint/PacketData.lean#L2600)<br>[`Hilbert16.Blueprint.UniformPacketBounds`](Hilbert16/Blueprint/PacketBounds.lean#L301) |
| 3.2 | Theorem: Separation | `03-separation.tex:222–254` | states it | [`Hilbert16.Blueprint.packet_real_separation`](Hilbert16/Blueprint/FlagCalculus/ZeroTargets.lean#L167)<br>[`Hilbert16.Blueprint.LeadingSeparation`](Hilbert16/Blueprint/SeparationResults.lean#L81) |
| 3.3 | Lemma: Holomorphic proxies and Cauchy correction | `03-separation.tex:321–347` | in part | [`Hilbert16.Blueprint.Packages.separation_holomorphic_proxies`](Hilbert16/Blueprint/FlagCalculus/Sources/SeparationHolomorphicProxies.lean#L37) |
| 3.4 | Lemma: Propagation of coupled growth | `03-separation.tex:435–448` | states it | [`Hilbert16.Blueprint.Packages.separation_coupled_growth`](Hilbert16/Blueprint/FlagCalculus/Sources/SeparationCoupledGrowth.lean#L34)<br>[`Hilbert16.Blueprint.coupled_growth_propagation`](Hilbert16/Blueprint/FlagCalculus/Sources/CoupledGrowthPropagation.lean#L39) |
| 3.5 | Lemma: Source ratios | `03-separation.tex:522–552` | states it | [`Hilbert16.Blueprint.Packages.separation_source_ratios`](Hilbert16/Blueprint/FlagCalculus/SourceRatios/Part1.lean#L135)<br>[`Hilbert16.Blueprint.CoupledSourceRatios`](Hilbert16/Blueprint/FlagCalculus/SourceRatios/Part1.lean#L69) |
| 3.6 | Lemma: Weighted maximum estimate | `03-separation.tex:799–820` | states it | [`Hilbert16.Blueprint.Packages.separation_weighted_maximum`](Hilbert16/Blueprint/FlagCalculus/WeightedMaximum/Part1.lean#L142) |
| 3.7 | Lemma: Upgrade at the preceding transition | `03-separation.tex:901–907` | states it | [`Hilbert16.Blueprint.separation_upgrade_from_weighted`](Hilbert16/Blueprint/FlagCalculus/ZeroUpgrade/Part1.lean#L305)<br>[`Hilbert16.Blueprint.Packages.separation_child_upgrade_transport`](Hilbert16/Blueprint/FlagCalculus/ZeroTrees.lean#L119) |
| 3.8 | Lemma: One finite transition | `03-separation.tex:1065–1078` | states it | [`Hilbert16.Blueprint.Packages.separation_finite_child_isolation`](Hilbert16/Blueprint/FlagCalculus/Isolation.lean#L28)<br>[`Hilbert16.Blueprint.Packages.separation_first_leaf_isolation`](Hilbert16/Blueprint/FlagCalculus/FirstLeaf.lean#L30) |
| 3.9 | Lemma: Comparison of terminal coefficients | `03-separation.tex:1118–1126` | states it | [`Hilbert16.Blueprint.terminal_germ_comparison`](Hilbert16/Blueprint/FlagCalculus/TerminalComparison.lean#L725)<br>[`Hilbert16.Blueprint.Packages.separation_terminal_window_limits`](Hilbert16/Blueprint/FlagCalculus/TerminalComparison.lean#L411) |
| 3.10 | Lemma: Uniformity for a controlled finite request | `03-separation.tex:1335–1355` | in part | [`Hilbert16.Blueprint.Packages.separation_first_leaf_target_families`](Hilbert16/Blueprint/FlagCalculus/TargetFamilies.lean#L40)<br>[`Hilbert16.Blueprint.Packages.separation_zero_root_target_families`](Hilbert16/Blueprint/FlagCalculus/ZeroTargets.lean#L97) |

## 4. Differentiated packet calculus and regular ordinary charts

| No. | Statement | Manuscript | Relation | Lean declarations |
| --- | --- | --- | --- | --- |
| 4.1 | Definition: Controlled families for one finite request | `04-calculus.tex:46–78` | states it | [`Hilbert16.Blueprint.ControlledPacketTests`](Hilbert16/Blueprint/PacketTests.lean#L510)<br>[`Hilbert16.Blueprint.PacketRequest`](Hilbert16/Blueprint/PacketTests.lean#L171) |
| 4.3 | Definition | `04-calculus.tex:175–182` | states it | [`Hilbert16.Blueprint.PairedArray.IsPositive`](Hilbert16/Blueprint/PacketCoefficients.lean#L48) |
| 4.4 | Theorem: Packet calculus | `04-calculus.tex:184–237` | in part | [`Hilbert16.CleanRoom.Route.measuredExtensions`](Hilbert16/CleanRoom/Calculus/ScheduledMeasuredExtensions.lean#L54)<br>[`Hilbert16.FramePolynomial.preparedTerminalCalculus_proof`](Hilbert16/FramePolynomial/Pending/CanonicalFramePolyPath/Design/PreparedTerminalCalculusProof.lean#L19) |
| 4.5 | Lemma: Finite coefficient rules | `04-calculus.tex:245–253` | in part | [`Hilbert16.Blueprint.Packages.packet_polynomial_calculus_proof`](Hilbert16/PacketCalculus/PolyPacket.lean#L70) |
| 4.6 | Lemma: Differentiation of the symbols | `04-calculus.tex:351–359` | in part | [`Hilbert16.Blueprint.Packages.packet_owning_derivative_symbols_proof`](Hilbert16/OwningSymbols/Assembly.lean#L27)<br>[`Hilbert16.Blueprint.Packages.packet_independent_differentiation_proof`](Hilbert16/IndependentDerivatives/Assembly.lean#L105) |
| 4.7 | Lemma: Propagation of differentiated source errors | `04-calculus.tex:407–430` | in part | [`Hilbert16.Blueprint.Packages.packet_independent_differentiation`](Hilbert16/Blueprint/FlagCalculus/Differentiation.lean#L54)<br>[`Hilbert16.Blueprint.FrameEstimates`](Hilbert16/Blueprint/FlagCalculus/FrameInputs.lean#L100) |
| 4.8 | Lemma: Differentiated cleanup | `04-calculus.tex:494–502` | in part | [`Hilbert16.Blueprint.DifferentiatedCleanup`](Hilbert16/Blueprint/FlagCalculus/Cleanup/DifferentiatedCleanup.lean#L30)<br>[`Hilbert16.CleanRoom.insideLimitSequences_of_supply`](Hilbert16/CleanRoom/Calculus/PositiveInsideWords.lean#L167) |
| 4.9 | Lemma: Uniform separation for a controlled family | `04-calculus.tex:540–548` | in part | [`Hilbert16.Blueprint.UniformPositivePacketBounds`](Hilbert16/Blueprint/FlagCalculus/Positive/UniformPositivePacketBounds.lean#L32)<br>[`Hilbert16.CleanRoom.PositiveAnalytic.cleanedTransition_of_memberChildDecay`](Hilbert16/CleanRoom/Calculus/PositiveAnalyticPreparedCleanup.lean#L138) |
| 4.10 | Lemma: Bounds, limits, and free derivatives | `04-calculus.tex:561–567` | in part | [`Hilbert16.Blueprint.RealOrdinaryPacketLimit`](Hilbert16/Blueprint/FlagCalculus/Positive/RealOrdinaryPacketLimit.lean#L36)<br>[`Hilbert16.CleanRoom.positive_of_local_bound`](Hilbert16/CleanRoom/BoundedCriterion.lean#L56) |
| 4.11 | Lemma: Regular analytic operations | `04-calculus.tex:623–630` | in part | [`Hilbert16.Blueprint.Packages.packet_ordinary_function_source_proof`](Hilbert16/OrdinaryPacketPackages/Pending/FunctionSource.lean#L58)<br>[`Hilbert16.CleanRoom.PositiveAnalytic.operation`](Hilbert16/CleanRoom/Calculus/PositiveAnalyticCore.lean#L742) |
| 4.12 | Lemma: Interpolation with fixed lower jets | `04-calculus.tex:695–712` | states it | [`Hilbert16.Blueprint.original_controlled_trial_family`](Hilbert16/Blueprint/FlagCalculus/OriginalTrialFamilies.lean#L31)<br>[`Hilbert16.Blueprint.real_anchor_interpolation`](Hilbert16/Blueprint/FlagCalculus/RealAnchorInterpolation.lean#L134) |
| 4.13 | Lemma: Retesting a finite chart recipe | `04-calculus.tex:1107–1118` | in part | [`Hilbert16.Blueprint.FieldRetest`](Hilbert16/Blueprint/RetestableFields.lean#L112)<br>[`Hilbert16.Blueprint.FieldRetestable`](Hilbert16/Blueprint/RetestableFields.lean#L178) |

## 5. Ordinary elimination and absolute isolated zeros

| No. | Statement | Manuscript | Relation | Lean declarations |
| --- | --- | --- | --- | --- |
| 5.1 | Lemma: Promotion and logarithmic sensitivities | `05-elimination.tex:100–135` | in part | [`Hilbert16.Blueprint.RetestCoordinates`](Hilbert16/Blueprint/RetestCoordinates.lean#L96)<br>[`Hilbert16.Blueprint.Elimination.FlagRaise`](Hilbert16/Blueprint/Elimination/FlagRefinement.lean#L50) |
| 5.2 | Lemma: A quantitative local inverse estimate | `05-elimination.tex:184–201` | states it | [`Hilbert16.Blueprint.Packages.quantitative_local_inverse`](Hilbert16/Blueprint/Elimination/QuantitativeInverse/QuantitativeLocalInverse.lean#L35)<br>[`Hilbert16.Blueprint.Elimination.InverseScaleBounds`](Hilbert16/Blueprint/Elimination/QuantitativeInverse/InverseScaleBounds.lean#L23) |
| 5.3 | Lemma: Taylor replay at current backgrounds | `05-elimination.tex:233–253` | in part | [`Hilbert16.CleanRoom.Packages.EliminationLift`](Hilbert16/CleanRoom/Lift.lean#L229) |
| 5.4 | Lemma: Common domains for accuracy refinements | `05-elimination.tex:403–436` | in part | [`Hilbert16.CleanRoom.Packages.EliminationCommonDomain`](Hilbert16/CleanRoom/Lift.lean#L247) |
| 5.5 | Proposition: Elimination with a deferred floor | `05-elimination.tex:618–674` | in part | [`Hilbert16.CleanRoom.Route.ScheduledPreparedRouteLaws.elimination`](Hilbert16/CleanRoom/Calculus/PreparedRouteScheduledElimination.lean#L49) |
| 5.6 | Definition | `05-elimination.tex:1038–1051` | states it | [`Hilbert16.Blueprint.Elimination.RetestableField`](Hilbert16/Blueprint/Elimination/SourceData.lean#L76)<br>[`Hilbert16.Blueprint.Elimination.EliminationSource`](Hilbert16/Blueprint/Elimination/SourceData.lean#L88) |
| 5.7 | Theorem: Absolute isolated-zero finiteness | `05-elimination.tex:1053–1084` | in part | [`Hilbert16.Blueprint.Elimination.terminal_absolute_zero_closure`](Hilbert16/Blueprint/Elimination/AbsoluteClosure.lean#L72)<br>[`Hilbert16.Blueprint.Elimination.terminal_sequential_resolution`](Hilbert16/Blueprint/Elimination/AbsoluteClosure.lean#L64) |

## 6. The two additive passage models

| No. | Statement | Manuscript | Relation | Lean declarations |
| --- | --- | --- | --- | --- |
| 6.1 | Theorem: Additive primitive packets | `06-additive.tex:105–121` | states it | [`Hilbert16.Blueprint.Packages.additive_a_retestable_library`](Hilbert16/Blueprint/Elimination/AdditiveLibraries/AdditiveARetestableLibrary.lean#L50)<br>[`Hilbert16.Blueprint.Packages.additive_b_retestable_library`](Hilbert16/Blueprint/Elimination/AdditiveLibraries/AdditiveBRetestableLibrary.lean#L53) |
| 6.2 | Lemma: Slow coefficients on a common fast radius | `06-additive.tex:285–317` | states it | [`Hilbert16.Blueprint.Packages.additive_a_slow_coefficients`](Hilbert16/Blueprint/Elimination/AdditiveSlowCoefficients/AdditiveASlowCoefficients.lean#L37)<br>[`Hilbert16.Blueprint.Packages.additive_b_slow_coefficients`](Hilbert16/Blueprint/Elimination/AdditiveResidualSlow/AdditiveBSlowCoefficients.lean#L38) |
| 6.3 | Lemma: Normalized slow primitives | `06-additive.tex:755–788` | states it | [`Hilbert16.Blueprint.Packages.additive_a_common_primitive_rooms`](Hilbert16/Blueprint/Elimination/AdditiveLibraries/AdditiveACommonPrimitiveRooms.lean#L37)<br>[`Hilbert16.Blueprint.Packages.additive_b_common_primitive_rooms`](Hilbert16/Blueprint/Elimination/AdditiveLibraries/AdditiveBCommonPrimitiveRooms.lean#L37) |
| 6.4 | Lemma: Bounded analytic Gevrey operations | `06-additive.tex:1023–1036` | in part | [`Hilbert16.Blueprint.Elimination.AdditiveACommonPrimitives`](Hilbert16/Blueprint/Elimination/AdditiveLibraries/AdditiveACommonPrimitives.lean#L30)<br>[`Hilbert16.Blueprint.Elimination.AdditiveBCommonPrimitives`](Hilbert16/Blueprint/Elimination/AdditiveLibraries/AdditiveBCommonPrimitives.lean#L30) |
| 6.5 | Proposition: Finite charge expansion | `06-additive.tex:1173–1187` | in part | [`Hilbert16.AdditiveB.AdditiveChargeDescription`](Hilbert16/AdditiveB/ChargeDescription.lean#L214) |
| 6.6 | Proposition: Dispersal and retirement | `06-additive.tex:1274–1285` | in part | [`Hilbert16.AdditiveA.AdditivePrefixEstimates`](Hilbert16/AdditiveA/DispersalEstimates.lean#L95)<br>[`Hilbert16.Blueprint.Packages.additive_a_retestable_library`](Hilbert16/Blueprint/Elimination/AdditiveLibraries/AdditiveARetestableLibrary.lean#L50)<br>[`Hilbert16.Blueprint.Packages.additive_b_retestable_library`](Hilbert16/Blueprint/Elimination/AdditiveLibraries/AdditiveBRetestableLibrary.lean#L53) |
| 6.7 | Lemma: Uniformity over a fixed controlled family | `06-additive.tex:1596–1609` | in part | [`Hilbert16.Blueprint.Packages.additive_a_retestable_library`](Hilbert16/Blueprint/Elimination/AdditiveLibraries/AdditiveARetestableLibrary.lean#L50)<br>[`Hilbert16.Blueprint.Packages.additive_b_retestable_library`](Hilbert16/Blueprint/Elimination/AdditiveLibraries/AdditiveBRetestableLibrary.lean#L53) |

## 7. One-rate regular and stable passages

| No. | Statement | Manuscript | Relation | Lean declarations |
| --- | --- | --- | --- | --- |
| 7.1 | Theorem: One-rate passage packets | `07-regular.tex:24–58` | states it | [`Hilbert16.Blueprint.Elimination.one_rate_layer_library_family`](Hilbert16/Blueprint/Elimination/OneRateLibraries/OneRateLayerLibraryFamily.lean#L41)<br>[`Hilbert16.Blueprint.Packages.one_rate_stable_retestable_library`](Hilbert16/Blueprint/Elimination/OneRateLibraries/OneRateStableRetestableLibrary.lean#L40) |
| 7.2 | Lemma: Finite charge description | `07-regular.tex:138–154` | states it | [`Hilbert16.OneRateLayers.exists_layerChargeDescription`](Hilbert16/OneRateLayers/ChargeDescription.lean#L26)<br>[`Hilbert16.OneRateLayers.StableChargeDescription`](Hilbert16/OneRateLayers/Stable/ChargeDefs.lean#L43) |
| 7.3 | Lemma: Slow-strip formal normalization | `07-regular.tex:183–221` | states it | [`Hilbert16.Blueprint.Packages.one_rate_layer_normalization`](Hilbert16/Blueprint/Elimination/OneRateNormalization/OneRateLayerNormalization.lean#L31)<br>[`Hilbert16.Blueprint.Elimination.LayerFormalNormalization`](Hilbert16/Blueprint/Elimination/OneRateNormalization/LayerFormalNormalization.lean#L32) |
| 7.4 | Lemma | `07-regular.tex:558–567` | in part | [`Hilbert16.Blueprint.Elimination.EveryColumnPrimitiveLibrary`](Hilbert16/Blueprint/Elimination/OneRateLibraries/EveryColumnPrimitiveLibrary.lean#L31)<br>[`Hilbert16.Blueprint.Packages.one_rate_layer_retestable_library`](Hilbert16/Blueprint/Elimination/OneRateLibraries/OneRateLayerRetestableLibrary.lean#L38) |

## 8. Passages with two logarithmic scales

| No. | Statement | Manuscript | Relation | Lean declarations |
| --- | --- | --- | --- | --- |
| 8.1 | Theorem: Mixed passage packets | `08-mixed.tex:41–65` | states it | [`Hilbert16.Blueprint.Elimination.mixed_library_family`](Hilbert16/Blueprint/Elimination/MixedLibraries/MixedLibraryFamily.lean#L46)<br>[`Hilbert16.Blueprint.Elimination.mixed_damped_library_family_explicit`](Hilbert16/Blueprint/Elimination/MixedLibraries/MixedDampedLibraryFamilyExplicit.lean#L43) |
| 8.2 | Lemma: Ratio geometry | `08-mixed.tex:105–151` | in part | [`Hilbert16.MixedLayers.MixedRegime`](Hilbert16/MixedLayers/TerminalRecipe.lean#L51)<br>[`Hilbert16.MixedLayers.MixedUnbalancedClockData.rows_facts`](Hilbert16/MixedLayers/UnbalancedGeometryDefs.lean#L61) |
| 8.3 | Lemma: Continuation in the leading band | `08-mixed.tex:211–217` | in part | [`Hilbert16.Blueprint.MixedCertificate`](Hilbert16/Blueprint/PrimitiveModels.lean#L406)<br>[`Hilbert16.Blueprint.Packages.mixed_tree_coefficients`](Hilbert16/Blueprint/Elimination/MixedTrees/MixedTreeCoefficients2.lean#L37) |
| 8.5 | Lemma: Ordered cost and contour bounds | `08-mixed.tex:345–369` | in part | [`Hilbert16.MixedLayers.exists_mixedContourBase`](Hilbert16/MixedLayers/ContourBase.lean#L63)<br>[`Hilbert16.MixedLayers.mixed_contour_high`](Hilbert16/MixedLayers/HighEstimate.lean#L45) |
| 8.6 | Lemma: Meromorphic losses and their derivatives | `08-mixed.tex:578–597` | in part | [`Hilbert16.MixedLayers.MixedWeightedChart.weightedBandGrowth`](Hilbert16/MixedLayers/Weighted/Pending/WeightedBandGrowth.lean#L2401)<br>[`Hilbert16.Blueprint.FamilyPoleSweeps`](Hilbert16/Blueprint/FlagChartFrame.lean#L502) |
| 8.7 | Lemma: Small-damping formal replacement | `08-mixed.tex:707–721` | in part | [`Hilbert16.MixedLayers.fastChargeTerm_cutoff_tail`](Hilbert16/MixedLayers/Weighted/Pending/FastChargeCutoffTail.lean#L2442)<br>[`Hilbert16.Blueprint.Packages.mixed_undamped_retestable_library`](Hilbert16/Blueprint/Elimination/MixedLibraries/MixedUndampedRetestableLibrary.lean#L37) |
| 8.8 | Lemma: Compatible layer charts | `08-mixed.tex:800–814` | states it | [`Hilbert16.Blueprint.Packages.mixed_fast_compatible_charts`](Hilbert16/Blueprint/Elimination/MixedFastCharts/MixedFastCompatibleCharts.lean#L36)<br>[`Hilbert16.Blueprint.Elimination.MixedFastChart`](Hilbert16/Blueprint/Elimination/MixedFastCharts/MixedFastChart.lean#L39) |
| 8.9 | Lemma: Fast-damping leading transition | `08-mixed.tex:918–929` | in part | [`Hilbert16.MixedLayers.mixedFastRecipe`](Hilbert16/MixedLayers/FastRecipe.lean#L95)<br>[`Hilbert16.MixedLayers.MixedWeightedChart.transition_sideWeight`](Hilbert16/MixedLayers/Weighted/Pending/TransitionSideWeight.lean#L47) |
| 8.10 | Lemma: Gevrey estimates for full charts | `08-mixed.tex:1073–1081` | in part | [`Hilbert16.MixedLayers.fastRecipeRoom`](Hilbert16/MixedLayers/FastAdmissibilityDefs.lean#L36)<br>[`Hilbert16.Blueprint.Packages.mixed_damped_retestable_library`](Hilbert16/Blueprint/Elimination/MixedLibraries/MixedDampedRetestableLibrary.lean#L42) |
| 8.11 | Lemma: Uniformity for one controlled family | `08-mixed.tex:1228–1238` | in part | [`Hilbert16.MixedLayers.MixedWeightedChart.familyCoverage_of_controlled`](Hilbert16/MixedLayers/Weighted/Pending/FamilyCoverageOfControls.lean#L32) |
| 8.12 | Proposition: Quantitative primitive input bounds | `08-mixed.tex:1428–1438` | states it | [`Hilbert16.LocalElimination.PrimitiveSource.PrimitiveControlledFamilyEstimates`](Hilbert16/Blueprint/PrimitiveControlledFamilyEstimates.lean#L39)<br>[`Hilbert16.LocalElimination.PrimitiveSource.primitiveArrayControlledFamilyEstimates_of_origin`](Hilbert16/RawPackets/PrimitiveControlledFamilyEstimates.lean#L154) |

## 9. Finite real subdivision and passage words

| No. | Statement | Manuscript | Relation | Lean declarations |
| --- | --- | --- | --- | --- |
| 9.1 | Theorem: Simultaneous globally subanalytic preparation | `09-subdivision.tex:23–39` | states it | [`Hilbert16.Blueprint.Packages.simultaneous_preparation`](Hilbert16/Blueprint/Interfaces/SimultaneousPreparation.lean#L25) |
| 9.2 | Lemma: Compatible change of Euler center | `09-subdivision.tex:78–90` | in part | [`Hilbert16.Blueprint.ScalarIdentityPiece`](Hilbert16/Blueprint/Subdivision/ScalarForms.lean#L46)<br>[`Hilbert16.Blueprint.Packages.rational_scalar_subdivision`](Hilbert16/Blueprint/Subdivision/Covers/RationalScalarSubdivision.lean#L27) |
| 9.4 | Lemma: Uniform box data | `09-subdivision.tex:311–326` | states it | [`Hilbert16.Blueprint.UniformBoxForm`](Hilbert16/Blueprint/Subdivision/ScalarForms.lean#L197)<br>[`Hilbert16.Blueprint.Packages.rational_scalar_subdivision`](Hilbert16/Blueprint/Subdivision/Covers/RationalScalarSubdivision.lean#L27) |
| 9.5 | Lemma: Termination of the resonant redo | `09-subdivision.tex:597–605` | states it | [`Hilbert16.Blueprint.Packages.resonant_scalar_redo`](Hilbert16/Blueprint/Subdivision/Covers/ResonantScalarRedo.lean#L28) |
| 9.6 | Lemma: Crossings of a boundary arc | `09-subdivision.tex:688–694` | states it | [`Hilbert16.Blueprint.Packages.boundary_arc_crossings_proof`](Hilbert16/BoundaryPassages/Boundary.lean#L27) |
| 9.7 | Theorem: Finite passage templates | `09-subdivision.tex:746–772` | states it | [`Hilbert16.Blueprint.Packages.finite_passage_templates_proof`](Hilbert16/BoundaryPassages/Templates.lean#L117)<br>[`Hilbert16.Blueprint.GeometricTemplates`](Hilbert16/Blueprint/Subdivision/Templates/GeometricTemplates.lean#L26) |

## 10. Terminal passages and their independent arguments

| No. | Statement | Manuscript | Relation | Lean declarations |
| --- | --- | --- | --- | --- |
| 10.1 | Theorem: Terminal reduction | `10-terminal.tex:9–52` | states it | [`Hilbert16.Blueprint.terminal_prepared_catalog`](Hilbert16/Blueprint/Terminal/Assembly.lean#L54) |
| 10.2 | Lemma: Rational diagonal primitives | `10-terminal.tex:97–111` | states it | [`Hilbert16.TerminalModels.analytic_diagonal_decomposition`](Hilbert16/TerminalModels/AnalyticDiagonalRealization.lean#L79) |
| 10.3 | Lemma: Identity on the nearby tied endpoint graph | `10-terminal.tex:764–770` | in part | [`Hilbert16.Blueprint.TiedEndpointIdentity`](Hilbert16/Blueprint/Terminal/Presentations.lean#L86)<br>[`Hilbert16.BoxKernels.exists_endpoint_flow_germ_in_region`](Hilbert16/BoxKernels/EndpointGerm.lean#L46) |
| 10.5 | Lemma: Structural extensions and the physical chain rule | `10-terminal.tex:846–856` | in part | [`Hilbert16.RawPackets.TerminalCallSequenceRegime`](Hilbert16/RawPackets/TerminalRegimeGraphDefs.lean#L77)<br>[`Hilbert16.Blueprint.LiftedGeneratorJets`](Hilbert16/Blueprint/Matching/Clearing/LiftedGeneratorJets.lean#L29) |
| 10.6 | Lemma: Boundary corners of the chosen domains | `10-terminal.tex:948–962` | in part | [`Hilbert16.Blueprint.KernelBoundaryReduction`](Hilbert16/Blueprint/Terminal/Boundary/KernelBoundaryReduction.lean#L25)<br>[`Hilbert16.RawPackets.bounded_kernel_boundary_reduction_call_free`](Hilbert16/RawPackets/Pending/TerminalNormalizedAtomicGraph/BoundedKernelReduction.lean#L36) |

## 11. Projection, matching, and the cycle count

| No. | Statement | Manuscript | Relation | Lean declarations |
| --- | --- | --- | --- | --- |
| 11.1 | Definition: Admissible open data | `11-counting.tex:22–57` | states it | [`Hilbert16.Blueprint.OpenSystem`](Hilbert16/Blueprint/Systems.lean#L34) |
| 11.2 | Theorem: Projection count | `11-counting.tex:64–77` | states it | [`Hilbert16.Blueprint.Packages.projection_count`](Hilbert16/Blueprint/Interfaces/ProjectionCount.lean#L26) |
| 11.4 | Theorem: Matching systems | `11-counting.tex:221–247` | states it | [`Hilbert16.Blueprint.Packages.matching_systems`](Hilbert16/Blueprint/Matching/Assembly/MatchingSystems.lean#L38) |
| 11.5 | Lemma: Graph and finite-jet lifting | `11-counting.tex:551–564` | in part | [`Hilbert16.Blueprint.Packages.bounded_terminal_generator_jets_proof`](Hilbert16/GeneratorJets/LimitGraph.lean#L1118)<br>[`Hilbert16.Blueprint.BoundedGeneratorJetLift`](Hilbert16/Blueprint/Matching/JetLifts/BoundedGeneratorJetLift.lean#L29) |
| 11.6 | Lemma: Cleared finite differential closure | `11-counting.tex:611–625` | states it | [`Hilbert16.Blueprint.Packages.cleared_finite_differential_closure_proof`](Hilbert16/DifferentialClearing/Clearing.lean#L603) |
| 11.7 | Lemma: Recovery after graph enlargement | `11-counting.tex:669–680` | states it | [`Hilbert16.Blueprint.Packages.regular_graph_recovery`](Hilbert16/Blueprint/Interfaces/RegularGraphRecovery.lean#L25)<br>[`Hilbert16.RawPackets.terminalGraph_local_free_recovery`](Hilbert16/RawPackets/Pending/NormalizedAtomicGraphFrameChart/LocalRecovery.lean#L51) |
| 11.8 | Lemma: Hyperbolic realization of a finite cycle count | `11-counting.tex:938–945` | states it | [`Hilbert16.Blueprint.Packages.finite_selection_rotation`](Hilbert16/Blueprint/Interfaces/FiniteSelectionRotation.lean#L25)<br>[`Hilbert16.Blueprint.Packages.periodic_curve`](Hilbert16/Blueprint/Foundations/PeriodicCurve.lean#L23) |
