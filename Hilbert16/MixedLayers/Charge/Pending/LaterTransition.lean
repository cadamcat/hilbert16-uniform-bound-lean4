import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedLibraryBounds
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedTreeLibrarySize
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientBox
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PositiveBelowVertical
import Hilbert16.ExactZeroCharts.ComplexJetCauchy
import Hilbert16.MixedLayers.Charge.Chart
import Hilbert16.MixedLayers.Charge.InnerBox
import Hilbert16.MixedLayers.Charge.Pending.Motion
import Hilbert16.MixedLayers.Charge.Plan
import Hilbert16.MixedLayers.Charge.Raw
import Hilbert16.MixedLayers.Charge.RawJet
import Hilbert16.MixedLayers.Charge.TransitionDefs
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.ComparablePresentation
import Hilbert16.MixedLayers.ComparableRaw
import Hilbert16.MixedLayers.Pending.MixedPassageJetBoundAnalyticAtMixedCentralOuter
import Hilbert16.MixedLayers.Pending.MixedPassageJetBoundExistsJetBound
import Hilbert16.MixedLayers.Pending.MixedRawFacts
import Hilbert16.MixedLayers.Rooms
import Hilbert16.OneRateLayers.ChartResponse
import Hilbert16.OneRateLayers.ChartRestriction
import Hilbert16.OneRateLayers.FlagAtlas
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.InitialPlanUses
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.LayerRawLabels
import Hilbert16.OneRateLayers.PathSupply.Pending.RealTaylorJet
import Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedFreeAimedTests
import Hilbert16.OneRateLayers.Pending.EvaluationChartBackground
import Hilbert16.OneRateLayers.Pending.ExpFlagLogarithms
import Hilbert16.OneRateLayers.Pending.ExtractAnalytic
import Hilbert16.OneRateLayers.Pending.ExtractDomainOpen
import Hilbert16.OneRateLayers.Pending.ExtractSum
import Hilbert16.OneRateLayers.Pending.FlagScalesInput
import Hilbert16.OneRateLayers.Pending.FlagTransition
import Hilbert16.OneRateLayers.Pending.InverseClockArgument
import Hilbert16.OneRateLayers.Pending.LeafComponentRoom
import Hilbert16.OneRateLayers.Pending.LogAbsorb
import Hilbert16.OneRateLayers.Pending.MatchesFinite
import Hilbert16.OneRateLayers.Pending.WeightedBidisk
import Hilbert16.OneRateLayers.PlanRoom
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-!
# Transitions of a charge chart after the leading node
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {G : MixedTreeCoefficients S} {c₀ : ℝ} {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}


/- Proof sketch (larger, assembly; model `layer_laterTransition_jets` cases (c), (d), OneRateLayers/Pending/
LaterTransitionJets.lean, without weights). `i := mixedLeadNode A < j := t.band`, `α := t.prefixValues`,
`ν := mixedLeadCharge A α` (children `snoc α a` have the same charge: the node-`i` entry is unchanged). If `ν < 0` all raw values
are `0`. Otherwise `Pν := X.rawPres ν hν`; the raw values are `Pν.extract j α` and `Pν.extract (j+1) (snoc α a)`
(`X.rawFun`), or, if `j + 1 = m`, the terminal coefficients, equal on the plan room to `X.leafValue (snoc α a)`, the band-`m`
extraction of `Pν` (`X.leaf` with `harray`, connected `leafComponentRoom`, identity theorem). Apply
`FlagPresentation.extract_transition_bound Pν j hj α cut` with `cut := max 0 budget + 1` and `v := Pν.value`
(`Pν.withValue Pν.value _ = Pν`): the truncation terms are the children `< cut`, and every `a < cut` with a matching `β` at
`j + 1` is a child (its exponent lies in the monoid). At `x` near the fringe test input: `ρ, M` from `X.later_bound ν hν j` (polydisc about `pointAt (j+1) x`
in the wide room, value bounded there; apply `extract_transition_bound` to `X.widePres`, whose extractions are those of
`X.pres`), current arguments `≤ K₁ exp (-μ_{t,j} Re Z_j / 2) ≤ ρ/4`,
`‖shifted (j+1)‖ ≤ W := exp (θ Re Z_j)` (side buffer, later ratios, plan side weight `X.sideWeight`), and every dropped pair has
node exponent `≥ cut`, so the bound is `Cst M (W/ρ)^Nw exp (-(budget + 1) Re Z_j)`. Jets by Cauchy on balls
(`complexIndependentJet_bound_of_ball`, `mixedLatePoint_motion`), absorbed into `exp (-(1/2) Re Z_j)` (`exists_log_absorb`).
The absorption `θ Nw ≤ 1/4` uses the explicit `Nw = matchDegree + transitionDegree + 1` of `extract_transition_bound`
(its first conjunct: every dropped pair has node exponent `≥ cut`): `X.transitionWeight t = 4 (1 + Nw) (1 + mass)` for the
presentation of the charge (`X.widePres`, `X.rawPres` have the exponents of `X.pres`), at most `X.transitionSideWeight W₀`
(`t` is among the transitions of the initial plan `W₀`; induction on the list as in `transitionSideWeight_nonneg`), below the
plan side weight by `X.transition_sideWeight`; with `side_buffer`, `θ ≤ mass / sideWeight`, so `θ Nw ≤ 1/4`. -/
/-- The charge of a child label at a band after the leading node is the charge of its parent: the
entry at the leading node is unchanged. -/
private theorem charge_snoc (t : TransitionRequest m) (hj : mixedLeadNode A < t.band) (c : ℝ) :
    mixedLeadCharge A (Fin.snoc t.prefixValues c) = mixedLeadCharge A t.prefixValues := by
  unfold mixedLeadCharge
  have hlt : (mixedLeadNode A).val < t.band.val + 1 := by
    have := Fin.lt_def.mp hj
    omega
  rw [dif_pos hlt, dif_pos (Fin.lt_def.mp hj)]
  congr 1
  have hidx : (⟨(mixedLeadNode A).val, hlt⟩ : Fin (t.band.val + 1)) =
      Fin.castSucc ⟨(mixedLeadNode A).val, Fin.lt_def.mp hj⟩ := Fin.ext rfl
  rw [hidx, Fin.snoc_castSucc]

/-- Two presentations of the same charge are the same presentation. -/
private theorem rawPres_congr (X : MixedChargeChart G c₀ word A) {ν₁ ν₂ : ℝ}
    (h₁ : 0 ≤ ν₁) (h₂ : 0 ≤ ν₂) (hν : ν₁ = ν₂) :
    X.rawPres ν₁ h₁ = X.rawPres ν₂ h₂ := by
  subst hν
  exact congrArg (fun p : 0 ≤ ν₁ => X.rawPres ν₁ p) (Subsingleton.elim h₁ h₂)

/-- The raw value at a present label after the leading node is the extraction of the charge
presentation of its prefix. -/
private theorem rawFun_parent (X : MixedChargeChart G c₀ word A) (array : PairedArray m n b)
    (t : TransitionRequest m)
    (hpres : ¬ labelAbsent (X.jet array).tree t.sign ⟨t.band.castSucc, t.prefixValues⟩)
    (hj : mixedLeadNode A < t.band) :
    X.rawFun array t.sign ⟨t.band.castSucc, t.prefixValues⟩ =
      (if hν : 0 ≤ mixedLeadCharge A t.prefixValues then
        (X.rawPres _ hν).extract t.band.val t.band.isLt.le t.prefixValues else fun _ => 0) := by
  funext x
  unfold MixedChargeChart.rawFun
  have h0 : (⟨t.band.castSucc, t.prefixValues⟩ : PacketLabel m).1 ≠ 0 := by
    intro h
    have hv := congrArg Fin.val h
    simp at hv
    have := t.band.isLt
    omega
  rw [if_neg h0]
  rw [if_neg hpres]
  have hlast : (⟨t.band.castSucc, t.prefixValues⟩ : PacketLabel m).1 ≠ Fin.last m := by
    intro h
    have hv := congrArg Fin.val h
    simp at hv
    have := t.band.isLt
    omega
  rw [dif_neg hlast]
  have hle : ¬ ((⟨t.band.castSucc, t.prefixValues⟩ : PacketLabel m).1.val ≤
      (mixedLeadNode A).val) := by
    simp only [Fin.val_castSucc]
    exact not_le.mpr hj
  rw [if_neg hle]
  rfl

/-- The raw value at a present child label of a band after the leading node, short of the terminal
band, is the extraction of the same charge at the next band. -/
private theorem rawFun_child (X : MixedChargeChart G c₀ word A) (array : PairedArray m n b)
    (t : TransitionRequest m) (hj : mixedLeadNode A < t.band) (c : ℝ)
    (habs : ¬ labelAbsent (X.jet array).tree t.sign (PacketLabel.child t.band t.prefixValues c))
    (hnt : t.band.val + 1 ≠ m) :
    X.rawFun array t.sign (PacketLabel.child t.band t.prefixValues c) =
      (if hν : 0 ≤ mixedLeadCharge A t.prefixValues then
        (X.rawPres _ hν).extract (t.band.val + 1) (by omega) (Fin.snoc t.prefixValues c)
      else fun _ => 0) := by
  funext x
  have hchild : (PacketLabel.child t.band t.prefixValues c : PacketLabel m) =
      ⟨⟨t.band.val + 1, by omega⟩, Fin.snoc t.prefixValues c⟩ := rfl
  rw [hchild] at habs ⊢
  unfold MixedChargeChart.rawFun
  have h0 : (⟨⟨t.band.val + 1, by omega⟩, Fin.snoc t.prefixValues c⟩ : PacketLabel m).1 ≠ 0 := by
    intro h
    have hv := congrArg Fin.val h
    simp at hv
  rw [if_neg h0]
  rw [if_neg habs]
  have hlast : (⟨⟨t.band.val + 1, by omega⟩, Fin.snoc t.prefixValues c⟩ : PacketLabel m).1 ≠ Fin.last m := by
    intro h
    have hv := congrArg Fin.val h
    simp at hv
    exact hnt hv
  rw [dif_neg hlast]
  have hle : ¬ ((⟨⟨t.band.val + 1, by omega⟩, Fin.snoc t.prefixValues c⟩ : PacketLabel m).1.val ≤
      (mixedLeadNode A).val) := by
    simp only
    have := Fin.lt_def.mp hj
    omega
  rw [if_neg hle]
  by_cases h : 0 ≤ mixedLeadCharge A (Fin.snoc t.prefixValues c)
  · have h' : 0 ≤ mixedLeadCharge A t.prefixValues := (charge_snoc t hj c) ▸ h
    simp only [dif_pos h, dif_pos h']
    rw [rawPres_congr X h h' (charge_snoc t hj c)]
  · have h' : ¬ 0 ≤ mixedLeadCharge A t.prefixValues :=
      fun hp => h ((charge_snoc t hj c) ▸ hp)
    simp only [dif_neg h, dif_neg h']

/-- The real inclusion into the complexes has derivative one. -/
private theorem terminal_hasDerivAt_ofRealCLM_coe :
    HasDerivAt (⇑Complex.ofRealCLM) 1 (0 : ℝ) := by
  have h2 := Complex.ofRealCLM.hasFDerivAt.hasDerivAt (x := (0 : ℝ))
  simpa [Complex.ofRealCLM_apply, Complex.ofReal_one] using h2

/-- Restricting a complex-differentiable function to the real line through `x` in direction `v`
gives derivative `f' v` at `0`. -/
private theorem terminal_hasDerivAt_real_line {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {f : E → F} {f' : E →L[ℂ] F} {x v : E}
    (h : HasFDerivAt f f' x) :
    HasDerivAt (fun t : ℝ => f (x + (Complex.ofRealCLM t) • v)) (f' v) 0 := by
  have hsm : HasDerivAt (fun t : ℝ => (Complex.ofRealCLM t) • v) ((1 : ℂ) • v) 0 :=
    terminal_hasDerivAt_ofRealCLM_coe.smul_const v
  have hadd : HasDerivAt (fun t : ℝ => x + (Complex.ofRealCLM t) • v) ((1 : ℂ) • v) 0 :=
    hsm.const_add x
  have hxy : x = (fun t : ℝ => x + (Complex.ofRealCLM t) • v) 0 := by
    simp [Complex.ofRealCLM_apply]
  have hR : HasFDerivAt f (f'.restrictScalars ℝ) x := h.restrictScalars ℝ
  have hcomp : HasDerivAt (f ∘ fun t : ℝ => x + (Complex.ofRealCLM t) • v)
      ((f'.restrictScalars ℝ) ((1 : ℂ) • v)) 0 :=
    HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hR hadd hxy
  simpa [Function.comp_def, one_smul] using hcomp

/-- First derivatives agree: two holomorphic functions agreeing on real points of a ball have equal
complex derivatives at a real point of the ball. -/
private theorem terminal_fderiv_agree_of_real_agree {n : ℕ} {c : ComplexSpace n} {r : ℝ}
    {x₀ : Space n} {M : Type*} [NormedAddCommGroup M] [NormedSpace ℂ M]
    {F G : ComplexSpace n → M}
    {F' G' : ComplexSpace n →L[ℂ] M}
    (hF : HasFDerivAt F F' (fun j => ((x₀ j : ℝ) : ℂ)))
    (hG : HasFDerivAt G G' (fun j => ((x₀ j : ℝ) : ℂ)))
    (hmem : (fun j => ((x₀ j : ℝ) : ℂ)) ∈ Metric.ball c r)
    (hagree : ∀ x : Space n, (fun j => ((x j : ℝ) : ℂ)) ∈ Metric.ball c r →
      F (fun j => ((x j : ℝ) : ℂ)) = G (fun j => ((x j : ℝ) : ℂ))) :
    F' = G' := by
  have hdir : ∀ i : Fin n,
      F' (Pi.single i 1) = G' (Pi.single i 1) := by
    intro i
    set s : Space n := Pi.single i 1 with hs
    set y : ℝ → Space n := fun t j => x₀ j + t * s j with hy
    have hcast : ∀ t : ℝ, (fun j => (((y t j : ℝ)) : ℂ)) =
        (fun j => ((x₀ j : ℝ) : ℂ)) + (Complex.ofRealCLM t) • Pi.single i (1 : ℂ) := by
      intro t
      funext j
      simp only [Pi.add_apply, Pi.smul_apply, Complex.ofRealCLM_apply]
      by_cases hj : j = i
      · subst hj
        simp only [hy, hs, Pi.single_eq_same]
        push_cast
        ring
      · simp only [hy, hs, Pi.single_eq_of_ne hj]
        push_cast
        ring
    have hcurve : HasDerivAt
        (fun t : ℝ => (fun j => ((x₀ j : ℝ) : ℂ)) + (Complex.ofRealCLM t) • Pi.single i (1 : ℂ))
        ((1 : ℂ) • Pi.single i (1 : ℂ)) 0 :=
      (terminal_hasDerivAt_ofRealCLM_coe.smul_const _).const_add _
    have hcont : ContinuousAt (fun t : ℝ => (fun j => (((y t j : ℝ)) : ℂ))) 0 := by
      rw [funext hcast]
      exact hcurve.continuousAt
    have hy0 : (fun j => (((y 0 j : ℝ)) : ℂ)) = (fun j => ((x₀ j : ℝ) : ℂ)) := by
      funext j
      simp [hy]
    have hmem0 : (fun j => (((y 0 j : ℝ)) : ℂ)) ∈ Metric.ball c r := by
      rw [hy0]
      exact hmem
    have hmem_ev : ∀ᶠ t in nhds (0 : ℝ),
        (fun j => (((y t j : ℝ)) : ℂ)) ∈ Metric.ball c r :=
      hcont.eventually (Metric.isOpen_ball.mem_nhds hmem0)
    have hag_ev : (fun t : ℝ => F (fun j => (((y t j : ℝ)) : ℂ))) =ᶠ[nhds (0 : ℝ)]
        (fun t : ℝ => G (fun j => (((y t j : ℝ)) : ℂ))) := by
      filter_upwards [hmem_ev] with t ht
      exact hagree (y t) ht
    have hfun : (fun t : ℝ => F ((fun j => ((x₀ j : ℝ) : ℂ)) +
        (Complex.ofRealCLM t) • Pi.single i (1 : ℂ)))
        = (fun t : ℝ => F (fun j => (((y t j : ℝ)) : ℂ))) := by
      funext t
      rw [hcast t]
    have hFline : HasDerivAt (fun t : ℝ => F (fun j => (((y t j : ℝ)) : ℂ)))
        (F' (Pi.single i 1)) 0 := by
      have h0 := terminal_hasDerivAt_real_line hF (v := Pi.single i (1 : ℂ))
      rwa [hfun] at h0
    have hGline : HasDerivAt (fun t : ℝ => G (fun j => (((y t j : ℝ)) : ℂ)))
        (G' (Pi.single i 1)) 0 := by
      have h0 := terminal_hasDerivAt_real_line hG (v := Pi.single i (1 : ℂ))
      have hgun : (fun t : ℝ => G ((fun j => ((x₀ j : ℝ) : ℂ)) +
          (Complex.ofRealCLM t) • Pi.single i (1 : ℂ)))
          = (fun t : ℝ => G (fun j => (((y t j : ℝ)) : ℂ))) := by
        funext t
        rw [hcast t]
      rwa [hgun] at h0
    have hGline' : HasDerivAt (fun t : ℝ => F (fun j => (((y t j : ℝ)) : ℂ)))
        (G' (Pi.single i 1)) 0 :=
      hGline.congr_of_eventuallyEq hag_ev
    exact hFline.unique hGline'
  have hexpand : ∀ L : ComplexSpace n →L[ℂ] M, ∀ v : ComplexSpace n,
      L v = ∑ i, (v i) • L (Pi.single i 1) := by
    intro L v
    have hb := (Pi.basisFun ℂ (Fin n)).sum_repr v
    conv_lhs => rw [← hb]
    simp only [map_sum, map_smul, Pi.basisFun_apply, Pi.basisFun_repr]
  apply ContinuousLinearMap.ext
  intro v
  rw [hexpand F' v, hexpand G' v]
  apply Finset.sum_congr rfl
  intro i _
  rw [hdir i]

/-- All iterated derivatives agree at a real point of a ball, to every order. -/
private theorem terminal_iteratedFDeriv_agree_of_real_agree {n : ℕ} {c : ComplexSpace n} {r : ℝ}
    {x₀ : Space n}
    (hmem : (fun j => ((x₀ j : ℝ) : ℂ)) ∈ Metric.ball c r)
    (k : ℕ) {M : Type*} [NormedAddCommGroup M] [NormedSpace ℂ M]
    [CompleteSpace M]
    {Φ Ψ : ComplexSpace n → M}
    (hΦ : AnalyticOnNhd ℂ Φ (Metric.ball c r))
    (hΨ : AnalyticOnNhd ℂ Ψ (Metric.ball c r))
    (hag : ∀ x : Space n, (fun j => ((x j : ℝ) : ℂ)) ∈ Metric.ball c r →
      Φ (fun j => ((x j : ℝ) : ℂ)) = Ψ (fun j => ((x j : ℝ) : ℂ))) :
    iteratedFDeriv ℂ k Φ (fun j => ((x₀ j : ℝ) : ℂ)) =
      iteratedFDeriv ℂ k Ψ (fun j => ((x₀ j : ℝ) : ℂ)) := by
  revert M Φ Ψ hΦ hΨ hag
  induction k with
  | zero =>
    intro M _ _ _ Φ Ψ hΦ hΨ hag
    apply ContinuousMultilinearMap.ext
    intro m
    rw [iteratedFDeriv_zero_apply, iteratedFDeriv_zero_apply]
    exact hag x₀ hmem
  | succ k ih =>
    intro M _ _ _ Φ Ψ hΦ hΨ hag
    have hag_deriv : ∀ x : Space n, (fun j => ((x j : ℝ) : ℂ)) ∈ Metric.ball c r →
        fderiv ℂ Φ (fun j => ((x j : ℝ) : ℂ)) =
          fderiv ℂ Ψ (fun j => ((x j : ℝ) : ℂ)) := by
      intro x hx
      exact terminal_fderiv_agree_of_real_agree
        ((hΦ _ hx).differentiableAt.hasFDerivAt)
        ((hΨ _ hx).differentiableAt.hasFDerivAt)
        hx hag
    have hIH := ih (M := ComplexSpace n →L[ℂ] M)
      (Φ := fun y => fderiv ℂ Φ y) (Ψ := fun y => fderiv ℂ Ψ y)
      hΦ.fderiv hΨ.fderiv hag_deriv
    apply ContinuousMultilinearMap.ext
    intro m
    rw [iteratedFDeriv_succ_apply_right, iteratedFDeriv_succ_apply_right, hIH]

/-- Local identity theorem: two holomorphic functions agreeing on real points of a ball agree on a
complex neighbourhood of each real point of the ball. Each function is the sum of its Taylor series at
that point, and the two series coincide termwise. -/
private theorem terminal_eventuallyEq_of_real_agree {n : ℕ} {c : ComplexSpace n} {r : ℝ}
    {x₀ : Space n} {F G : ComplexSpace n → ℂ}
    (hFan : AnalyticOnNhd ℂ F (Metric.ball c r))
    (hGan : AnalyticOnNhd ℂ G (Metric.ball c r))
    (hmem : (fun j => ((x₀ j : ℝ) : ℂ)) ∈ Metric.ball c r)
    (hagree : ∀ x : Space n, (fun j => ((x j : ℝ) : ℂ)) ∈ Metric.ball c r →
      F (fun j => ((x j : ℝ) : ℂ)) = G (fun j => ((x j : ℝ) : ℂ))) :
    F =ᶠ[nhds (fun j => ((x₀ j : ℝ) : ℂ))] G := by
  obtain ⟨_, _, hF⟩ := hFan _ hmem
  obtain ⟨_, _, hG⟩ := hGan _ hmem
  have eF : ∀ᶠ y in nhds (0 : ComplexSpace n),
      HasSum (fun n_ => ((Nat.factorial n_ : ℂ))⁻¹ •
        iteratedFDeriv ℂ n_ F (fun j => ((x₀ j : ℝ) : ℂ)) (fun _ => y))
        (F ((fun j => ((x₀ j : ℝ) : ℂ)) + y)) := by
    filter_upwards [Metric.eball_mem_nhds (0 : ComplexSpace n) hF.r_pos] with y hy
    exact hF.hasSum_iteratedFDeriv hy
  have eG : ∀ᶠ y in nhds (0 : ComplexSpace n),
      HasSum (fun n_ => ((Nat.factorial n_ : ℂ))⁻¹ •
        iteratedFDeriv ℂ n_ G (fun j => ((x₀ j : ℝ) : ℂ)) (fun _ => y))
        (G ((fun j => ((x₀ j : ℝ) : ℂ)) + y)) := by
    filter_upwards [Metric.eball_mem_nhds (0 : ComplexSpace n) hG.r_pos] with y hy
    exact hG.hasSum_iteratedFDeriv hy
  have h0 : ∀ᶠ y in nhds (0 : ComplexSpace n),
      F ((fun j => ((x₀ j : ℝ) : ℂ)) + y) =
        G ((fun j => ((x₀ j : ℝ) : ℂ)) + y) := by
    filter_upwards [eF, eG] with y hFy hGy
    have hterms : ∀ n_ : ℕ, ((Nat.factorial n_ : ℂ))⁻¹ •
          iteratedFDeriv ℂ n_ F (fun j => ((x₀ j : ℝ) : ℂ)) (fun _ => y) =
          ((Nat.factorial n_ : ℂ))⁻¹ •
            iteratedFDeriv ℂ n_ G (fun j => ((x₀ j : ℝ) : ℂ)) (fun _ => y) := by
      intro n_
      rw [terminal_iteratedFDeriv_agree_of_real_agree hmem n_ hFan hGan hagree]
    rw [← funext hterms] at hGy
    exact hFy.unique hGy
  have hsub : Tendsto (fun z : ComplexSpace n => z - (fun j => ((x₀ j : ℝ) : ℂ)))
      (nhds (fun j => ((x₀ j : ℝ) : ℂ))) (nhds 0) := by
    have h2 : Tendsto (fun z : ComplexSpace n => z - (fun j => ((x₀ j : ℝ) : ℂ)))
        (nhds (fun j => ((x₀ j : ℝ) : ℂ)))
        (nhds ((fun j => ((x₀ j : ℝ) : ℂ)) - (fun j => ((x₀ j : ℝ) : ℂ)))) :=
      tendsto_id.sub tendsto_const_nhds
    simpa using h2
  have hshift := hsub.eventually h0
  have hfin : ∀ᶠ z in nhds (fun j => ((x₀ j : ℝ) : ℂ)), F z = G z := by
    simpa using hshift
  exact hfin

/-- The first index of a nonzero exponent tuple lies below the length of the tuple. -/
private theorem terminal_flagFirstIndex_lt {p : ℕ} {ν : Space p}
    (hpos : 0 < exponentOfCoordinates p ν) : flagFirstIndex ν < p := by
  classical
  have hex : ∃ l : ℕ, ∃ hl : l < p, ν ⟨l, hl⟩ ≠ 0 := by
    by_contra hno
    have h0 : ν = 0 := funext fun l => by
      by_contra hl
      exact hno ⟨l.val, l.isLt, hl⟩
    rw [h0, exponentOfCoordinates_zero] at hpos
    exact lt_irrefl _ hpos
  unfold flagFirstIndex
  rw [dif_pos hex]
  obtain ⟨hl, -⟩ := Nat.find_spec hex
  exact hl

/-- At a band where every argument is early, the point of evaluation keeps only the ordinary part. -/
private theorem terminal_pointAt_of_early {E : FlagChartExtension D} (P : FlagPresentation E)
    (j : ℕ) (x : ComplexSpace (n + k)) (h : ∀ t, P.Early j t) :
    P.pointAt j x = ((fun _ => (0 : ℂ)), complexOrdinaryPart x) := by
  simp [FlagPresentation.pointAt, h]

/-- The map `w ↦ (w, 0)` into the ordinary and free coordinates is holomorphic. -/
private theorem terminal_appendZero_analyticAt (w : ComplexSpace n) :
    AnalyticAt ℂ (fun w' : ComplexSpace n => Fin.append w' (0 : ComplexSpace k)) w := by
  refine AnalyticAt.pi fun i => ?_
  induction i using Fin.addCases with
  | left j =>
    simp only [Fin.append_left]
    exact (ContinuousLinearMap.proj j : ComplexSpace n →L[ℂ] ℂ).analyticAt w
  | right j =>
    simp only [Fin.append_right, Pi.zero_apply]
    exact analyticAt_const

/-- The terminal value of a charge chart is holomorphic at every point of its box room: its band-`m`
extraction is evaluated at a point whose arguments are all early, hence in the extraction domain. -/
private theorem terminal_leafValue_analyticAt (X : MixedChargeChart G c₀ word A) (e : Space m)
    {w : ComplexSpace n} (hw : w ∈ X.boxRoom) : AnalyticAt ℂ (X.leafValue e) w := by
  by_cases hν : 0 ≤ mixedLeadCharge A e
  · have hfun : X.leafValue e = fun w' =>
        (X.pres _ hν).extract m le_rfl e (Fin.append w' (0 : ComplexSpace k)) := by
      funext w'
      simp only [MixedChargeChart.leafValue, dif_pos hν]
    have hord : complexOrdinaryPart (Fin.append w (0 : ComplexSpace k)) = w := by
      funext i
      exact Fin.append_left w 0 i
    have hearly : ∀ t, (X.pres _ hν).Early m t := fun t =>
      terminal_flagFirstIndex_lt ((X.pres _ hν).exponent_positive t)
    have hdom : Fin.append w (0 : ComplexSpace k) ∈ (X.pres _ hν).extractDomain m := by
      obtain ⟨δ, -, hδ⟩ := X.extract_small _ hν
      obtain ⟨hr1, hr2⟩ := hδ m (Fin.append w (0 : ComplexSpace k)) (by rw [hord]; exact hw)
        (fun t ht => absurd (hearly t) ht)
      have hpt := terminal_pointAt_of_early (X.pres _ hν) m (Fin.append w (0 : ComplexSpace k)) hearly
      have hpt' := terminal_pointAt_of_early ((X.pres _ hν).restrictBall X.radius X.radius_pos) m
        (Fin.append w (0 : ComplexSpace k)) hearly
      rw [FlagPresentation.extractDomain, Set.mem_setOf_eq]
      refine ⟨hr1.1, ?_⟩
      rw [hpt]
      rw [hpt'] at hr2
      exact hr2.1
    rw [hfun]
    have hext := (X.pres _ hν).analyticOnNhd_extract m le_rfl e _ hdom
    exact AnalyticAt.comp (f := fun w' : ComplexSpace n => Fin.append w' (0 : ComplexSpace k)) (x := w)
      hext (terminal_appendZero_analyticAt w)
  · have hfun : X.leafValue e = fun _ => 0 := by
      funext w'
      simp only [MixedChargeChart.leafValue, dif_neg hν]
    rw [hfun]
    exact analyticAt_const

/-- An ordinary germ built from a real-analytic function is that function's germ. -/
private theorem terminal_ordinaryGermAt_eq_ofFun {g : Space n → ℂ} (hg : AnalyticAt ℝ g b) :
    ordinaryGermAt b g = ComplexOrdinaryGerm.ofFun g hg := by
  unfold ordinaryGermAt
  exact dif_pos hg

/-- A holomorphic representative of a coefficient germ equal to `ofFun g` agrees with `g` on real points
near the base point. -/
private theorem terminal_eventuallyEq_of_coefficient_germ {c : ComplexOrdinaryGerm b}
    (U : OrdinaryCoefficient n b c) {g : Space n → ℂ} (hg : AnalyticAt ℝ g b)
    (hc : c = ComplexOrdinaryGerm.ofFun g hg) :
    (fun t : Space n => U.value (fun j => ((t j : ℝ) : ℂ))) =ᶠ[nhds b] g := by
  subst hc
  have h2 : ((fun t : Space n => U.value (fun j => ((t j : ℝ) : ℂ))) : Filter.Germ (nhds b) ℂ) =
      ((g : Space n → ℂ) : Filter.Germ (nhds b) ℂ) := U.coefficient_germ
  exact Filter.Germ.coe_eq.mp h2

/-- **Terminal coefficients on the plan room**: at every point of the plan room of a request, the
representative of a requested terminal coefficient is defined and equals the chart's band-`m` extraction.
Source: `08-mixed.tex:1381–1405`; `04-calculus.tex:245–277`. -/
private theorem later_coefficient_eq_leafValue (X : MixedChargeChart G c₀ word A)
    (array : PairedArray m n b) (harray : array = X.array) (W : PacketRequest m n k b)
    (sign : Bool) (α : PacketLabel m) (h : α.1 = Fin.last m) (hα : W.RequestedMainLabel sign α)
    {w : ComplexSpace n} (hw : w ∈ X.planRoom array W) :
    w ∈ ((X.jet array).coefficient sign (α.terminalExponent h)).domain ∧
      ((X.jet array).coefficient sign (α.terminalExponent h)).value w =
        X.leafValue (α.terminalExponent h) w := by
  subst harray
  obtain ⟨-, hwLeaf, -⟩ := hw
  set e := α.terminalExponent h with he
  set U := (X.jet X.array).coefficient sign e with hUdef
  set V := connectedComponentIn (U.domain ∩ X.boxRoom) (fun j => (b j : ℂ)) with hVdef
  have hwV : w ∈ V := by
    rcases hα with listed | ⟨use, used, _, rfl, rfl, _⟩
    · have hroom := Set.mem_iInter₂.mp hwLeaf.2 (sign, α) listed
      dsimp only at hroom
      rwa [dif_pos h] at hroom
    · have hroom := Set.mem_iInter₂.mp hwLeaf.1 use used
      rwa [dif_pos h] at hroom
  have hbmem : (fun j => (b j : ℂ)) ∈ U.domain ∩ X.boxRoom := ⟨U.contains_germ, X.germ_mem_boxRoom⟩
  have hVopen : IsOpen V := (U.domain_open.inter X.boxRoom_open).connectedComponentIn
  have hVpre : IsPreconnected V := isPreconnected_connectedComponentIn
  have hVb : (fun j => (b j : ℂ)) ∈ V := mem_connectedComponentIn hbmem
  have hVsub : V ⊆ U.domain ∩ X.boxRoom := connectedComponentIn_subset _ _
  have hF : AnalyticOnNhd ℂ U.value V := fun x hx => U.analytic x (hVsub hx).1
  have hG : AnalyticOnNhd ℂ (X.leafValue e) V := fun x hx =>
    terminal_leafValue_analyticAt X e (hVsub hx).2
  -- the terminal value is real-analytic at the base point, so the leaf germ is an ordinary germ
  have hcoe : AnalyticAt ℝ (fun t : Space n => (fun j => ((t j : ℝ) : ℂ))) b :=
    AnalyticAt.pi fun j => (Complex.ofRealCLM.analyticAt _).comp
      ((ContinuousLinearMap.proj j : Space n →L[ℝ] ℝ).analyticAt _)
  have hG_real : AnalyticAt ℝ (X.leafValue e) (fun j => ((b j : ℝ) : ℂ)) :=
    (terminal_leafValue_analyticAt X e X.germ_mem_boxRoom).restrictScalars
  have hreal : AnalyticAt ℝ (fun t : Space n => X.leafValue e (fun j => ((t j : ℝ) : ℂ))) b :=
    AnalyticAt.comp (g := X.leafValue e) (f := fun t : Space n => (fun j => ((t j : ℝ) : ℂ)))
      (x := b) hG_real hcoe
  have hc : ((X.jet X.array).tree.array sign).coeff (exponentOfCoordinates m e) =
      ComplexOrdinaryGerm.ofFun (fun t : Space n => X.leafValue e (fun j => ((t j : ℝ) : ℂ))) hreal := by
    rw [(X.jet X.array).tree_array, X.leaf sign e]
    exact terminal_ordinaryGermAt_eq_ofFun hreal
  have hgerm : (fun t : Space n => U.value (fun j => ((t j : ℝ) : ℂ))) =ᶠ[nhds b]
      (fun t : Space n => X.leafValue e (fun j => ((t j : ℝ) : ℂ))) :=
    terminal_eventuallyEq_of_coefficient_germ U hreal hc
  -- real agreement on a small ball around the base point, inside V
  have hgerm' : ∀ᶠ y in nhds b, U.value (fun j => ((y j : ℝ) : ℂ)) =
      X.leafValue e (fun j => ((y j : ℝ) : ℂ)) := hgerm
  obtain ⟨ε, hε, hεgerm⟩ := Metric.eventually_nhds_iff.mp hgerm'
  obtain ⟨ε₁, hε₁, hball⟩ := Metric.isOpen_iff.mp hVopen _ hVb
  have hrpos : 0 < min ε₁ ε := lt_min hε₁ hε
  have hsub : Metric.ball (fun j => (b j : ℂ)) (min ε₁ ε) ⊆ V :=
    (Metric.ball_subset_ball (min_le_left _ _)).trans hball
  have hagree : ∀ x : Space n,
      (fun j => ((x j : ℝ) : ℂ)) ∈ Metric.ball (fun j => (b j : ℂ)) (min ε₁ ε) →
      U.value (fun j => ((x j : ℝ) : ℂ)) = X.leafValue e (fun j => ((x j : ℝ) : ℂ)) := by
    intro x hx
    have hd : dist (fun j => ((x j : ℝ) : ℂ)) (fun j => (b j : ℂ)) < min ε₁ ε := hx
    have hxb : dist x b ≤ dist (fun j => ((x j : ℝ) : ℂ)) (fun j => (b j : ℂ)) := by
      refine (dist_pi_le_iff dist_nonneg).2 fun j => ?_
      have hj := dist_le_pi_dist (fun j => ((x j : ℝ) : ℂ)) (fun j => (b j : ℂ)) j
      simpa only [Complex.isometry_ofReal.dist_eq] using hj
    exact hεgerm (lt_of_le_of_lt hxb (lt_of_lt_of_le hd (min_le_right _ _)))
  have hFG := terminal_eventuallyEq_of_real_agree (x₀ := b)
    (c := fun j => (b j : ℂ)) (hF.mono hsub) (hG.mono hsub) (Metric.mem_ball_self hrpos) hagree
  have hEq : EqOn U.value (X.leafValue e) V :=
    AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq hF hG hVpre hVb hFG
  exact ⟨(hVsub hwV).1, hEq hwV⟩

/-- Independent jets of the zero function vanish. -/
private theorem later_complexIndependentJet_zero {d : ℕ}
    (wd : List (ComplexDerivativeSlot d)) :
    complexIndependentJet wd (0 : ComplexSpace d → ℂ) = 0 := by
  induction wd with
  | nil => rfl
  | cons slot rest ih =>
    funext x
    obtain ⟨j, im⟩ := slot
    change fderiv ℝ (complexIndependentJet rest (0 : ComplexSpace d → ℂ)) x _ = 0
    rw [ih]
    change fderiv ℝ (fun _ : ComplexSpace d => (0 : ℂ)) x _ = 0
    rw [fderiv_const_apply]
    rfl

/-- Independent jets are local: functions that agree on an open set have equal jets on that set. -/
private theorem later_complexIndependentJet_eqOn {d : ℕ} {f g : ComplexSpace d → ℂ}
    {U : Set (ComplexSpace d)} (hU : IsOpen U) (hfg : Set.EqOn f g U) :
    ∀ wd : List (ComplexDerivativeSlot d), ∀ y ∈ U,
      complexIndependentJet wd f y = complexIndependentJet wd g y := by
  intro wd
  induction wd with
  | nil =>
    intro y hy
    exact hfg hy
  | cons slot rest ih =>
    intro y hy
    obtain ⟨j, im⟩ := slot
    have hev : complexIndependentJet rest f =ᶠ[nhds y] complexIndependentJet rest g :=
      Filter.eventually_of_mem (hU.mem_nhds hy) fun z hz => ih z hz
    simp only [complexIndependentJet]
    rw [hev.fderiv_eq]

/-- The ordinary projection is 1-Lipschitz. -/
private theorem later_norm_ordinary_sub_le {n k : ℕ} (x y : ComplexSpace (n + k)) :
    ‖complexOrdinaryPart x - complexOrdinaryPart y‖ ≤ ‖x - y‖ := by
  have hsub : complexOrdinaryPart x - complexOrdinaryPart y = complexOrdinaryPart (x - y) := by
    funext j
    simp [complexOrdinaryPart]
  rw [hsub]
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => ?_
  simpa [complexOrdinaryPart] using norm_le_pi_norm (x - y) (Fin.castAdd k j)

/-- Chart scales read only the background, so the restricted extension has the same scales. -/
private theorem later_flagScales_extension (X : MixedChargeChart G c₀ word A)
    (x : ComplexSpace (n + k)) (l : Fin m) :
    flagScales X.extension x l = flagScales X.baseExtension x l := rfl

/-- The wide room does not change the extraction. -/
private theorem later_extract_wide (X : MixedChargeChart G c₀ word A) (ν : ℝ) (hν : 0 ≤ ν)
    (j : ℕ) (hj : j ≤ m) (α : Space j) (x : ComplexSpace (n + k)) :
    (X.widePres ν hν).extract j hj α x = (X.pres ν hν).extract j hj α x := rfl

/-- The chart restriction does not change the extraction. -/
private theorem later_extract_raw (X : MixedChargeChart G c₀ word A) (ν : ℝ) (hν : 0 ≤ ν)
    (j : ℕ) (hj : j ≤ m) (α : Space j) (x : ComplexSpace (n + k)) :
    (X.rawPres ν hν).extract j hj α x = (X.pres ν hν).extract j hj α x := rfl

/-- A coordinate projection is holomorphic. -/
private theorem later_analyticAt_coordinate {N : ℕ} (l : Fin N) (x : ComplexSpace N) :
    AnalyticAt ℂ (fun y : ComplexSpace N => y l) x :=
  (ContinuousLinearMap.proj l : ComplexSpace N →L[ℂ] ℂ).analyticAt x

/-- The ordinary part is holomorphic. -/
private theorem later_analyticOnNhd_complexOrdinaryPart (s : Set (ComplexSpace (n + k))) :
    AnalyticOnNhd ℂ (fun x : ComplexSpace (n + k) => complexOrdinaryPart x) s :=
  fun x _ => AnalyticAt.pi (fun j => later_analyticAt_coordinate (Fin.castAdd k j) x)

/-- One free coordinate is holomorphic. -/
private theorem later_analyticOnNhd_complexFreePart (s : Set (ComplexSpace (n + k))) (l : Fin k) :
    AnalyticOnNhd ℂ (fun x : ComplexSpace (n + k) => complexFreePart x l) s :=
  fun x _ => later_analyticAt_coordinate (Fin.natAdd n l) x

/-- A background coordinate, read on the ordinary part, is holomorphic over the chart domain. -/
private theorem later_analyticOnNhd_background_ordinary (E : FlagChartExtension D) (l : Fin m) :
    AnalyticOnNhd ℂ (fun x : ComplexSpace (n + k) => E.background (complexOrdinaryPart x) l)
      {x | complexOrdinaryPart x ∈ E.domain} :=
  (E.background_analytic l).comp (later_analyticOnNhd_complexOrdinaryPart _) (fun _ hx => hx)

/-- One triangular scale step is holomorphic when its inputs are. -/
private theorem later_analyticOnNhd_flagScaleStep_apply {S : Set (ComplexSpace (n + k))}
    (B : ComplexSpace (n + k) → ComplexSpace m) (X : ComplexSpace (n + k) → ComplexSpace k)
    (Z : ComplexSpace (n + k) → Fin m → ℂ)
    (hB : ∀ j : Fin m, AnalyticOnNhd ℂ (fun x => B x j) S)
    (hX : ∀ l : Fin k, AnalyticOnNhd ℂ (fun x => X x l) S)
    (hZ : ∀ j : Fin m, AnalyticOnNhd ℂ (fun x => Z x j) S) (i : Fin m) :
    AnalyticOnNhd ℂ (fun x => flagScaleStep F (B x) (X x) (Z x) i) S := by
  by_cases h : i ∈ Set.range F.freeNode
  · have key : ∀ x, flagScaleStep F (B x) (X x) (Z x) i = X x (Classical.choose h) := by
      intro x
      simp only [flagScaleStep, h, ↓reduceDIte]
    simp only [key]
    exact hX _
  · have key : ∀ x, flagScaleStep F (B x) (X x) (Z x) i =
        Complex.exp (∑ j, (F.coefficient i j : ℂ) * Z x j + B x i) := by
      intro x
      simp only [flagScaleStep, h, ↓reduceDIte]
    simp only [key]
    refine AnalyticOnNhd.cexp (AnalyticOnNhd.add ?_ (hB i))
    exact Finset.analyticOnNhd_fun_sum Finset.univ
      (fun j _ => analyticOnNhd_const.mul (hZ j))

/-- Every iterate of the scale step is holomorphic over the chart domain. -/
private theorem later_analyticOnNhd_flagScaleIterate (E : FlagChartExtension D) (j : ℕ) :
    ∀ i : Fin m, AnalyticOnNhd ℂ (fun x : ComplexSpace (n + k) =>
      (flagScaleStep F (E.background (complexOrdinaryPart x)) (complexFreePart x))^[j] 0 i)
      {x | complexOrdinaryPart x ∈ E.domain} := by
  induction j with
  | zero =>
    intro i
    simp only [Function.iterate_zero, id_eq, Pi.zero_apply]
    exact analyticOnNhd_const
  | succ j ih =>
    intro i
    simp only [Function.iterate_succ_apply']
    exact later_analyticOnNhd_flagScaleStep_apply (fun x => E.background (complexOrdinaryPart x))
      (fun x => complexFreePart x)
      (fun x => (flagScaleStep F (E.background (complexOrdinaryPart x))
        (complexFreePart x))^[j] 0)
      (fun l => later_analyticOnNhd_background_ordinary E l)
      (fun l => later_analyticOnNhd_complexFreePart _ l) ih i

/-- Each flag scale is holomorphic where the ordinary part lies in the chart domain. -/
private theorem later_analyticOnNhd_flagScales (E : FlagChartExtension D) (i : Fin m) :
    AnalyticOnNhd ℂ (fun x : ComplexSpace (n + k) => flagScales E x i)
      {x | complexOrdinaryPart x ∈ E.domain} :=
  later_analyticOnNhd_flagScaleIterate E m i

/-- `exp (A + c L)` is absorbed by `exp (δ G)` once `G` dominates `exp L / (P L^{s+1})`. -/
private theorem later_exists_exp_over_buffer (A c P δ : ℝ) (hP : 0 < P) (hδ : 0 < δ) :
    ∃ T₀ K₀ : ℝ, 1 ≤ T₀ ∧ 0 ≤ K₀ ∧ ∀ L G s : ℝ, T₀ ≤ L → 0 ≤ s → s ≤ 4 →
      Real.exp L / (P * Real.rpow L (s + 1)) ≤ G →
        Real.exp (A + c * L) ≤ K₀ * Real.exp (δ * G) := by
  refine ⟨max 1 ((|A| + |c|) * P * (Nat.factorial 7 : ℝ) / δ), 1, le_max_left _ _,
      by positivity, ?_⟩
  intro L G s hL _hs0 hs hG
  have hL1 : (1 : ℝ) ≤ L := le_trans (le_max_left _ _) hL
  have hLP : (|A| + |c|) * P * (Nat.factorial 7 : ℝ) / δ ≤ L :=
    le_trans (le_max_right _ _) hL
  have hL0 : 0 < L := by linarith
  have hF : (0 : ℝ) < (Nat.factorial 7 : ℝ) := by exact_mod_cast Nat.factorial_pos 7
  have hfac : (|A| + |c|) * P * (Nat.factorial 7 : ℝ) ≤ δ * L := by
    have hfac' := (div_le_iff₀ hδ).mp hLP
    rw [mul_comm L δ] at hfac'
    exact hfac'
  have hpow : L ^ 7 / (Nat.factorial 7 : ℝ) ≤ Real.exp L :=
    Real.pow_div_factorial_le_exp L hL0.le 7
  have hpoly : (|A| + |c|) * P * L ^ 6 ≤ δ * Real.exp L := by
    have hsplit : (|A| + |c|) * P * L ^ 6 =
        ((|A| + |c|) * P * (Nat.factorial 7 : ℝ)) * (L ^ 6 / (Nat.factorial 7 : ℝ)) := by
      field_simp [hF.ne']
    calc (|A| + |c|) * P * L ^ 6
        = ((|A| + |c|) * P * (Nat.factorial 7 : ℝ)) * (L ^ 6 / (Nat.factorial 7 : ℝ)) := hsplit
      _ ≤ (δ * L) * (L ^ 6 / (Nat.factorial 7 : ℝ)) :=
          mul_le_mul_of_nonneg_right hfac (div_nonneg (pow_nonneg hL0.le 6) hF.le)
      _ = δ * (L ^ 7 / (Nat.factorial 7 : ℝ)) := by ring
      _ ≤ δ * Real.exp L := mul_le_mul_of_nonneg_left hpow hδ.le
  have hr : Real.rpow L (s + 1) ≤ L ^ 5 := by
    have h := Real.rpow_le_rpow_of_exponent_le hL1 (show s + 1 ≤ (5 : ℝ) by linarith)
    rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h
    exact h
  have hQ : 0 < Real.rpow L (s + 1) := Real.rpow_pos_of_pos hL0 _
  have hPQ : 0 < P * Real.rpow L (s + 1) := mul_pos hP hQ
  have hP5 : 0 < P * L ^ 5 := mul_pos hP (pow_pos hL0 5)
  have hden : P * Real.rpow L (s + 1) ≤ P * L ^ 5 :=
    mul_le_mul_of_nonneg_left hr hP.le
  have hdiv : Real.exp L / (P * L ^ 5) ≤ Real.exp L / (P * Real.rpow L (s + 1)) :=
    div_le_div_of_nonneg_left (Real.exp_pos _).le hPQ hden
  have hG' : Real.exp L / (P * L ^ 5) ≤ G := hdiv.trans hG
  have hAL : A + c * L ≤ (|A| + |c|) * L := by
    have hA : A ≤ |A| * L :=
      le_trans (le_abs_self A) (le_mul_of_one_le_right (abs_nonneg A) hL1)
    have hc : c * L ≤ |c| * L := mul_le_mul_of_nonneg_right (le_abs_self c) hL0.le
    linarith
  have hlin : (|A| + |c|) * L ≤ δ * (Real.exp L / (P * L ^ 5)) := by
    have hrewδ : δ * (Real.exp L / (P * L ^ 5)) = δ * Real.exp L / (P * L ^ 5) := by ring
    rw [hrewδ, le_div_iff₀ hP5]
    have hrew : (|A| + |c|) * L * (P * L ^ 5) = (|A| + |c|) * P * L ^ 6 := by ring
    rw [hrew]
    exact hpoly
  have hAG : A + c * L ≤ δ * G := by
    calc A + c * L ≤ (|A| + |c|) * L := hAL
      _ ≤ δ * (Real.exp L / (P * L ^ 5)) := hlin
      _ ≤ δ * G := mul_le_mul_of_nonneg_left hG' hδ.le
  calc Real.exp (A + c * L) ≤ Real.exp (δ * G) := Real.exp_le_exp.mpr hAG
    _ = 1 * Real.exp (δ * G) := by ring

/-- A shifted weight `max (1, C exp (θ Re))` is at most `max (1, C) exp (θ Re)` when `θ Re ≥ 0`. -/
private theorem later_shift_weight_le (C θ Re : ℝ) (hθ : 0 ≤ θ * Re) :
    max 1 (C * Real.exp (θ * Re)) ≤ max 1 C * Real.exp (θ * Re) := by
  have hexp : 1 ≤ Real.exp (θ * Re) := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr hθ
  refine max_le ?_ ?_
  · exact le_trans hexp (le_mul_of_one_le_left (Real.exp_pos _).le (le_max_left _ _))
  · exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le

/-- `(max (1, C exp (θ Re)) / ρ) ^ Nw` loses at most `exp (θ Nw Re)`. -/
private theorem later_shift_power_le (C θ Re ρ : ℝ) (Nw : ℕ) (hρ : 0 < ρ) (hθ : 0 ≤ θ * Re) :
    (max 1 (C * Real.exp (θ * Re)) / ρ) ^ Nw ≤
      (max 1 C / ρ) ^ Nw * Real.exp (θ * (Nw : ℝ) * Re) := by
  have hbase : max 1 (C * Real.exp (θ * Re)) / ρ ≤
      (max 1 C / ρ) * Real.exp (θ * Re) := by
    have hdiv : (max 1 C * Real.exp (θ * Re)) / ρ =
        (max 1 C / ρ) * Real.exp (θ * Re) := by ring
    rw [← hdiv]
    exact div_le_div_of_nonneg_right (later_shift_weight_le C θ Re hθ) hρ.le
  have hnonneg : 0 ≤ max 1 (C * Real.exp (θ * Re)) / ρ :=
    div_nonneg (le_trans (by norm_num : (0 : ℝ) ≤ 1) (le_max_left _ _)) hρ.le
  have hpow := pow_le_pow_left₀ hnonneg hbase Nw
  rw [mul_pow, ← Real.exp_nat_mul] at hpow
  have hcoeff : (↑Nw * (θ * Re)) = θ * (Nw : ℝ) * Re := by ring
  rw [hcoeff] at hpow
  exact hpow

/-- Once the real part dominates `exp L`, the Cauchy prefactor and the quarter from the shifted
weight leave a full budget of decay. -/
private theorem later_budget_majorant (B cut θNw ε Re A c L Kabs Cpre : ℝ)
    (hcut : cut = max 0 B + 1) (hθ : θNw ≤ 1 / 4) (hRe : 0 ≤ Re)
    (hK : 0 ≤ Kabs) (hC : 0 ≤ Cpre)
    (habs : Real.exp (A + c * L) ≤ Kabs * Real.exp ((3 / 4) * Re)) :
    Cpre * Real.exp (θNw * Re) * Real.exp (-cut * (Re - ε)) * Real.exp (A + c * L) ≤
      Kabs * Cpre * Real.exp (cut * ε) * Real.exp (-B * Re) := by
  have hcut1 : cut - 1 = max 0 B := by rw [hcut]; ring
  have hBRe : B * Re ≤ (cut - 1) * Re := by
    rw [hcut1]
    exact mul_le_mul_of_nonneg_right (le_max_right 0 B) hRe
  have hθRe : θNw * Re ≤ (1 / 4) * Re := mul_le_mul_of_nonneg_right hθ hRe
  have hleft : 0 ≤ Cpre * Real.exp (θNw * Re) * Real.exp (-cut * (Re - ε)) := by
    positivity
  have hstep : Cpre * Real.exp (θNw * Re) * Real.exp (-cut * (Re - ε)) * Real.exp (A + c * L) ≤
      Cpre * Real.exp (θNw * Re) * Real.exp (-cut * (Re - ε)) *
        (Kabs * Real.exp ((3 / 4) * Re)) :=
    mul_le_mul_of_nonneg_left habs hleft
  have hform : Cpre * Real.exp (θNw * Re) * Real.exp (-cut * (Re - ε)) *
      (Kabs * Real.exp ((3 / 4) * Re)) =
      Kabs * Cpre * Real.exp (θNw * Re + (-cut * (Re - ε)) + (3 / 4) * Re) := by
    calc Cpre * Real.exp (θNw * Re) * Real.exp (-cut * (Re - ε)) *
          (Kabs * Real.exp ((3 / 4) * Re))
        = Kabs * Cpre * (Real.exp (θNw * Re) * Real.exp (-cut * (Re - ε)) *
            Real.exp ((3 / 4) * Re)) := by ring
      _ = Kabs * Cpre * Real.exp (θNw * Re + (-cut * (Re - ε)) + (3 / 4) * Re) := by
          rw [← Real.exp_add, ← Real.exp_add]
  have hexp : θNw * Re + (-cut * (Re - ε)) + (3 / 4) * Re ≤ cut * ε - B * Re := by
    have hlin : θNw * Re + (-cut * (Re - ε)) + (3 / 4) * Re ≤
        (1 / 4) * Re + (-cut * (Re - ε)) + (3 / 4) * Re := by linarith
    have hrest : (1 / 4) * Re + (-cut * (Re - ε)) + (3 / 4) * Re =
        cut * ε - (cut - 1) * Re := by ring
    linarith [hBRe]
  have htail : Kabs * Cpre * Real.exp (θNw * Re + (-cut * (Re - ε)) + (3 / 4) * Re) ≤
      Kabs * Cpre * Real.exp (cut * ε - B * Re) :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (mul_nonneg hK hC)
  have hsplit : Kabs * Cpre * Real.exp (cut * ε - B * Re) =
      Kabs * Cpre * Real.exp (cut * ε) * Real.exp (-B * Re) := by
    rw [show cut * ε - B * Re = cut * ε + (-B * Re) by ring, Real.exp_add]
    ring
  exact hstep.trans ((le_of_eq hform).trans (htail.trans (le_of_eq hsplit)))

/-- The Cauchy weight of one transition is at most the folded maximum of a list containing it. -/
private theorem later_transitionWeight_mem_le (X : MixedChargeChart G c₀ word A)
    (t : TransitionRequest m) (l : List (TransitionRequest m)) (ht : t ∈ l) :
    X.transitionWeight t ≤ l.foldr (fun s acc => max (X.transitionWeight s) acc) 0 := by
  induction l with
  | nil => simp at ht
  | cons u l ih =>
    simp only [List.foldr, List.mem_cons] at ht ⊢
    rcases ht with rfl | ht
    · exact le_max_left _ _
    · exact (ih ht).trans (le_max_right _ _)

/-- Coordinate exponents add. -/
private theorem later_exponentOfCoordinates_add (q : ℕ) (x y : Space q) :
    exponentOfCoordinates q (x + y) =
      exponentOfCoordinates q x + exponentOfCoordinates q y := by
  induction q with
  | zero => rfl
  | succ q ih =>
    change toLex ((x + y) 0, exponentOfCoordinates q (Fin.tail (x + y))) =
      toLex (x 0, exponentOfCoordinates q (Fin.tail x)) +
        toLex (y 0, exponentOfCoordinates q (Fin.tail y))
    rw [show Fin.tail (x + y) = Fin.tail x + Fin.tail y by rfl, ih]
    simp only [Pi.add_apply]
    rw [← Prod.mk_add_mk]
    exact toLex_add _ _

/-- Coordinate exponents commute with natural scaling. -/
private theorem later_exponentOfCoordinates_nsmul (q c : ℕ) (x : Space q) :
    exponentOfCoordinates q (c • x) = c • exponentOfCoordinates q x := by
  induction c with
  | zero => simp [exponentOfCoordinates_zero]
  | succ c ih =>
    rw [succ_nsmul, later_exponentOfCoordinates_add, ih, succ_nsmul]

/-- Coordinate exponents commute with finite sums. -/
private theorem later_exponentOfCoordinates_sum {ι : Type*} (q : ℕ) (s : Finset ι)
    (f : ι → Space q) :
    exponentOfCoordinates q (∑ i ∈ s, f i) = ∑ i ∈ s, exponentOfCoordinates q (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [exponentOfCoordinates_zero]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha, later_exponentOfCoordinates_add, ih]

/-- A negative leading coordinate, after a string of zeros, is lexicographically negative. -/
private theorem later_exponent_neg_of_leading {q : ℕ} {ν : Space q} {j : Fin q}
    (hν : ν j < 0) (hzero : ∀ l, l < j → ν l = 0) :
    exponentOfCoordinates q ν < 0 := by
  induction q with
  | zero => exact Fin.elim0 j
  | succ q ih =>
    rw [← exponentOfCoordinates_zero (q + 1)]
    change toLex (ν 0, exponentOfCoordinates q (Fin.tail ν)) <
      toLex (0, exponentOfCoordinates q 0)
    apply Prod.Lex.toLex_lt_toLex.mpr
    by_cases hj0 : j = 0
    · exact Or.inl (by simpa [hj0] using hν)
    · have hjpos : 0 < j.val := by
        have hjne : j.val ≠ 0 := fun h => hj0 (Fin.ext h)
        omega
      have hhead : ν 0 = 0 := hzero 0 (by simpa using hjpos)
      let j' : Fin q := ⟨j.val - 1, by omega⟩
      have hj' : j'.succ = j := by
        apply Fin.ext
        dsimp [j']
        omega
      refine Or.inr ⟨?_, ?_⟩
      · simpa [hhead]
      · rw [exponentOfCoordinates_zero q]
        exact ih (j := j') (by simpa only [Fin.tail, hj'] using hν) (by
          intro l hl
          apply hzero l.succ
          rw [← hj']
          exact Fin.succ_lt_succ_iff.mpr hl)

/-- The first index is the witness found by `Nat.find`. -/
private theorem later_flagFirstIndex_eq_find {q : ℕ} {ν : Space q}
    (h : ∃ l : ℕ, ∃ hl : l < q, ν ⟨l, hl⟩ ≠ 0) :
    flagFirstIndex ν = Nat.find h := by
  classical
  simp only [flagFirstIndex]
  exact dif_pos h

/-- Coordinates before the first index vanish. -/
private theorem later_flagFirstIndex_zero_before {q : ℕ} {ν : Space q} {l : ℕ}
    (hl : l < q) (h : l < flagFirstIndex ν) : ν ⟨l, hl⟩ = 0 := by
  classical
  by_contra hne
  have hex : ∃ l' : ℕ, ∃ hl' : l' < q, ν ⟨l', hl'⟩ ≠ 0 := ⟨l, hl, hne⟩
  rw [later_flagFirstIndex_eq_find hex] at h
  exact Nat.find_min hex h ⟨hl, hne⟩

/-- The first nonzero coordinate of a lexicographically positive exponent is positive. -/
private theorem later_flagFirstIndex_pos {q : ℕ} {ν : Space q}
    (hpos : 0 < exponentOfCoordinates q ν) {hf : flagFirstIndex ν < q} :
    0 < ν ⟨flagFirstIndex ν, hf⟩ := by
  have hex : ∃ l : ℕ, ∃ hl : l < q, ν ⟨l, hl⟩ ≠ 0 := by
    by_contra h
    push_neg at h
    have hzero : ν = 0 := funext fun l => h l.val l.isLt
    rw [hzero, exponentOfCoordinates_zero] at hpos
    exact (lt_irrefl _ hpos)
  have hne : ν ⟨flagFirstIndex ν, hf⟩ ≠ 0 := by
    have hidx : (⟨flagFirstIndex ν, hf⟩ : Fin q) = ⟨Nat.find hex, (Nat.find_spec hex).1⟩ := by
      apply Fin.ext
      exact later_flagFirstIndex_eq_find hex
    intro hz
    exact (Nat.find_spec hex).2 (by rwa [hidx] at hz)
  rcases lt_trichotomy (ν ⟨flagFirstIndex ν, hf⟩) 0 with hneg | heq | hpos'
  · have hbefore : ∀ l, l < (⟨flagFirstIndex ν, hf⟩ : Fin q) → ν l = 0 := by
      intro l hl
      exact later_flagFirstIndex_zero_before l.isLt hl
    exact False.elim ((not_lt_of_ge hpos.le) (later_exponent_neg_of_leading hneg hbefore))
  · exact False.elim (hne heq)
  · exact hpos'

/-- Taylor coefficients of the zero function vanish. -/
private theorem later_smallTaylorCoeff_zero {p n : ℕ}
    (y : (Fin p → ℂ) × ComplexSpace n) (β : Fin p → ℕ) :
    smallTaylorCoeff (fun _ => (0 : ℂ)) y β = 0 := by
  unfold smallTaylorCoeff
  rw [iteratedFDeriv_fun_zero]
  simp

/-- An extraction whose value is identically zero is the zero function. -/
private theorem later_extract_of_zero {E : FlagChartExtension D} (P : FlagPresentation E)
    (hP : P.value = fun _ => 0) (j : ℕ) (hj : j ≤ m) (α : Space j) (x : ComplexSpace (n + k)) :
    P.extract j hj α x = 0 := by
  rw [P.extract_eq_sum j hj α (P.matches_finite j hj α) x]
  refine Finset.sum_eq_zero fun β _ => ?_
  rw [hP, later_smallTaylorCoeff_zero, zero_mul]

/-- The zero function determines the zero ordinary germ. -/
private theorem later_ordinaryGermAt_zero :
    ordinaryGermAt b (fun _ : Space n => (0 : ℂ)) = 0 := by
  unfold ordinaryGermAt
  rw [dif_pos (analyticAt_const : AnalyticAt ℝ (fun _ : Space n => (0 : ℂ)) b)]
  apply Subtype.ext
  rfl

/-- Factors of one presentation are bounded on the closed ball of radius `2 ρ`. -/
private theorem later_factor_bound (X : MixedChargeChart G c₀ word A) (ν : ℝ) (hν : 0 ≤ ν) :
    ∃ Kf : ℝ, 0 ≤ Kf ∧ ∀ w ∈ Metric.closedBall (fun i => (b i : ℂ)) (2 * X.radius),
      ∀ t, ‖(X.pres ν hν).factor t w‖ ≤ Kf := by
  have hsub : Metric.closedBall (fun i => (b i : ℂ)) (2 * X.radius) ⊆
      (X.pres ν hν).ordinaryDomain := by
    rw [X.pres_ordinary ν hν]
    exact (Metric.closedBall_subset_ball (by linarith [X.radius_pos])).trans X.ball_inside
  let P := X.pres ν hν
  choose Kt hKt using fun t : Fin P.count =>
    (isCompact_closedBall (fun i => (b i : ℂ)) (2 * X.radius)).exists_bound_of_continuousOn
      (f := P.factor t)
      (fun w hw => ((P.factor_analytic t) w (hsub hw)).continuousAt.continuousWithinAt)
  refine ⟨∑ t, max (Kt t) 0, Finset.sum_nonneg fun _ _ => le_max_right _ _, ?_⟩
  intro w hw t
  have hle : ‖P.factor t w‖ ≤ Kt t := hKt t w hw
  exact hle.trans (le_trans (le_max_left _ _)
    (Finset.single_le_sum (f := fun t => max (Kt t) 0)
      (fun _ _ => le_max_right _ _) (Finset.mem_univ t)))

/-- A child coordinate that the tree records is not an absent label. -/
private theorem later_not_absent_child (T : PacketTree m n b) (sign : Bool) (j : Fin m)
    (α : Space j.val) (a : ℝ) (ha : a ∈ T.children sign j α) :
    ¬ labelAbsent T sign (PacketLabel.child j α a) := by
  intro habs
  rcases habs with ⟨i, hi, hmiss⟩
  have hlen : (PacketLabel.child j α a).1.val = j.val + 1 := by
    simp [PacketLabel.child]
  have hval : i.val = j.val := by
    have hi' : i.val + 1 = j.val + 1 := by
      rw [← hlen]
      exact hi
    omega
  have hcoord : (PacketLabel.child j α a).2 ⟨i.val, by omega⟩ = a := by
    have hidx : (⟨i.val, by omega⟩ : Fin (j.val + 1)) = Fin.last j.val := by
      apply Fin.ext
      rw [Fin.val_last]
      exact hval
    simp only [PacketLabel.child, hidx, Fin.snoc_last]
  have hprefix : (fun q : Fin i.val => (PacketLabel.child j α a).2 ⟨q.val, by omega⟩) =
      fun q : Fin i.val => α (Fin.cast hval q) := by
    funext q
    have hpi : (⟨q.val, by omega⟩ : Fin (j.val + 1)) =
        Fin.castSucc (Fin.cast hval q) := by
      apply Fin.ext
      simp [Fin.val_castSucc, Fin.val_cast]
    simp only [PacketLabel.child, hpi, Fin.snoc_castSucc]
  have hmiss' : a ∉ T.children sign i (fun q : Fin i.val => α (Fin.cast hval q)) := by
    intro hbad
    apply hmiss
    rw [hcoord, hprefix]
    exact hbad
  have htransport : a ∈ T.children sign i (fun q : Fin i.val => α (Fin.cast hval q)) := by
    have hmem : a ∈ T.children sign ⟨i.val, Eq.mp (congrArg (fun n => n < m) hval.symm) j.isLt⟩
        (hval.symm ▸ α) := by
      refine Eq.rec (motive := fun v hv => a ∈ T.children sign
          ⟨v, Eq.mp (congrArg (fun n => n < m) hv) j.isLt⟩ (hv ▸ α)) ha hval.symm
    have hidx : (⟨i.val, Eq.mp (congrArg (fun n => n < m) hval.symm) j.isLt⟩ : Fin m) = i :=
      Fin.ext rfl
    have hfun : hval.symm ▸ α = fun q : Fin i.val => α (Fin.cast hval q) := by
      funext q
      revert q
      refine Eq.rec (motive := fun v hv => ∀ q : Fin v,
          (hv ▸ α) q = α (Fin.cast hv.symm q)) ?_ hval.symm
      intro q
      simp [Fin.cast_eq_self]
    have hmemI : a ∈ T.children sign i
        (Eq.mp (congrArg (fun t : Fin m => Space t.val) hidx) (hval.symm ▸ α)) := by
      refine Eq.rec (motive := fun k hk => a ∈ T.children sign k
          (Eq.mp (congrArg (fun t : Fin m => Space t.val) hk) (hval.symm ▸ α))) hmem hidx
    have hcast : Eq.mp (congrArg (fun t : Fin m => Space t.val) hidx) (hval.symm ▸ α) =
        hval.symm ▸ α := by
      have hr : congrArg (fun t : Fin m => Space t.val) hidx =
          (rfl : Space i.val = Space i.val) := Subsingleton.elim _ _
      rw [hr]
      rfl
    rw [hcast, hfun] at hmemI
    exact hmemI
  exact hmiss' htransport

/-- A multi-index matching a snoc prefix is a monoid child of that prefix. -/
private theorem later_child_of_match (X : MixedChargeChart G c₀ word A)
    (array : PairedArray m n b) (ν : ℝ) (hν : 0 ≤ ν) (hmem : ν ∈ X.chargeSet)
    (sign : Bool) (j : Fin m) (α : Space j.val) (a : ℝ)
    (β : Fin (X.pres ν hν).count → ℕ)
    (hβ : (X.pres ν hν).Matches (j.val + 1) j.isLt (Fin.snoc α a) β) :
    a ∈ (X.jet array).tree.children sign j α := by
  classical
  let P := X.pres ν hν
  let v : Space m := fun l => ∑ t, (β t : ℝ) * P.exponent t l
  have hv : v = ∑ t, (β t) • P.exponent t := by
    funext l
    simp only [v]
    rw [Finset.sum_apply]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Pi.smul_apply, nsmul_eq_mul]
  let S : AddSubmonoid (Retest.FlagExponent m) :=
    AddSubmonoid.closure {e | ∃ ν ∈ X.chargeSet, ∃ hν : 0 ≤ ν, ∃ t,
      e = exponentOfCoordinates m ((X.pres ν hν).exponent t)}
  have hmon : exponentOfCoordinates m v ∈ S := by
    rw [hv, later_exponentOfCoordinates_sum]
    refine AddSubmonoid.sum_mem S fun t _ => ?_
    rw [later_exponentOfCoordinates_nsmul]
    exact AddSubmonoid.nsmul_mem S
      (AddSubmonoid.subset_closure ⟨ν, hmem, hν, t, rfl⟩) (β t)
  have hmon' : exponentOfCoordinates m v ∈ X.monoid := by
    simpa [MixedChargeChart.monoid, S] using hmon
  have hpre : PacketLabel.takePrefix v j = α := by
    funext q
    simp only [PacketLabel.takePrefix, v]
    have hsum := hβ.2 (Fin.castSucc q)
    have hidx : (⟨(Fin.castSucc q).val, lt_of_lt_of_le (Fin.castSucc q).isLt j.isLt⟩ : Fin m) =
        ⟨q.val, lt_trans q.isLt j.isLt⟩ := by
      apply Fin.ext
      simp [Fin.coe_castSucc]
    rw [show ∑ t, (β t : ℝ) * P.exponent t ⟨q.val, lt_trans q.isLt j.isLt⟩ =
        ∑ t, (β t : ℝ) * P.exponent t
          ⟨(Fin.castSucc q).val, lt_of_lt_of_le (Fin.castSucc q).isLt j.isLt⟩ from
      congrArg (fun i : Fin m => ∑ t, (β t : ℝ) * P.exponent t i) hidx.symm]
    rw [hsum, Fin.snoc_castSucc]
  have ha : v j = a := by
    simp only [v]
    have hl : j.val < j.val + 1 := by omega
    have hsum := hβ.2 ⟨j.val, hl⟩
    have hidx : (⟨j.val, lt_of_lt_of_le hl j.isLt⟩ : Fin m) = ⟨j.val, j.isLt⟩ := Fin.ext rfl
    have hlast : (⟨j.val, hl⟩ : Fin (j.val + 1)) = Fin.last j.val := by
      apply Fin.ext
      simp [Fin.last]
    rw [show ∑ t, (β t : ℝ) * P.exponent t ⟨j.val, j.isLt⟩ =
        ∑ t, (β t : ℝ) * P.exponent t ⟨j.val, lt_of_lt_of_le hl j.isLt⟩ from
      congrArg (fun i : Fin m => ∑ t, (β t : ℝ) * P.exponent t i) hidx.symm]
    rw [hsum, hlast, Fin.snoc_last]
  have htree : (X.jet array).tree = supportPacketTree array X.monoid X.monoid_finite := rfl
  rw [htree]
  change a ∈ PacketDesign.supportNext
    (Function.support ((array sign).coeff) ∪ X.monoid) j α
  refine ⟨v, Or.inr hmon', hpre, ha⟩

/-- After the leading node, a negative charge makes every raw value in the transition zero. -/
private theorem later_rawFun_neg (X : MixedChargeChart G c₀ word A) (array : PairedArray m n b)
    (t : TransitionRequest m) (hj : mixedLeadNode A < t.band)
    (hν : ¬ 0 ≤ mixedLeadCharge A t.prefixValues) (harray : array = X.array)
    (c : ℝ) (x : ComplexSpace (n + k)) :
    X.rawFun array t.sign (PacketLabel.child t.band t.prefixValues c) x = 0 := by
  classical
  set lab : PacketLabel m := PacketLabel.child t.band t.prefixValues c
  have hlab : lab = ⟨⟨t.band.val + 1, by omega⟩, Fin.snoc t.prefixValues c⟩ := rfl
  unfold MixedChargeChart.rawFun
  rw [hlab]
  have h0 : (⟨⟨t.band.val + 1, by omega⟩, Fin.snoc t.prefixValues c⟩ : PacketLabel m).1 ≠ 0 := by
    intro h
    have hv := congrArg Fin.val h
    simp at hv
  rw [if_neg h0]
  by_cases habs : labelAbsent (X.jet array).tree t.sign
      ⟨⟨t.band.val + 1, by omega⟩, Fin.snoc t.prefixValues c⟩
  · simp [habs]
  · rw [if_neg habs]
    by_cases hlast : (⟨⟨t.band.val + 1, by omega⟩, Fin.snoc t.prefixValues c⟩ : PacketLabel m).1 =
        Fin.last m
    · rw [dif_pos hlast]
      set e : Space m := leafExponent
        (⟨⟨t.band.val + 1, by omega⟩, Fin.snoc t.prefixValues c⟩ : PacketLabel m) hlast
      have hcharge : ¬ 0 ≤ mixedLeadCharge A e := by
        have hdim : t.band.val + 1 = m := by
          have hv := congrArg Fin.val hlast
          simp only [Fin.val_last] at hv
          exact hv
        have hlt : (mixedLeadNode A).val < m := by
          have := Fin.lt_def.mp hj
          omega
        have hcoord : e ⟨(mixedLeadNode A).val, hlt⟩ =
            t.prefixValues ⟨(mixedLeadNode A).val, Fin.lt_def.mp hj⟩ := by
          simp only [e, leafExponent]
          have hidx (p : (mixedLeadNode A).val < t.band.val + 1) :
              (⟨(mixedLeadNode A).val, p⟩ : Fin (t.band.val + 1)) =
                Fin.castSucc ⟨(mixedLeadNode A).val, Fin.lt_def.mp hj⟩ := Fin.ext rfl
          rw [hidx, Fin.snoc_castSucc]
        have heq : mixedLeadCharge A e = mixedLeadCharge A t.prefixValues := by
          unfold mixedLeadCharge
          rw [dif_pos hlt, dif_pos (Fin.lt_def.mp hj), hcoord]
        rw [heq]
        exact hν
      have hgerm : ((X.jet array).tree.array t.sign).coeff (exponentOfCoordinates m e) = 0 := by
        rw [(X.jet array).tree_array, harray, X.leaf t.sign e]
        have hfun : (fun s : Space n => if h : 0 ≤ mixedLeadCharge A e then
            (X.pres _ h).extract m le_rfl e (Fin.append (complexify s) (0 : ComplexSpace k))
            else 0) = fun _ => 0 := by
          funext s
          simp [dif_neg hcharge]
        rw [hfun]
        exact later_ordinaryGermAt_zero
      rw [flagCoefficient_value_of_eq_zero hgerm]
    · rw [dif_neg hlast]
      have hle : ¬ ((⟨⟨t.band.val + 1, by omega⟩,
          Fin.snoc t.prefixValues c⟩ : PacketLabel m).1.val ≤ (mixedLeadNode A).val) := by
        simp only
        have := Fin.lt_def.mp hj
        omega
      rw [if_neg hle]
      have hneg : ¬ 0 ≤ mixedLeadCharge A (Fin.snoc t.prefixValues c) := by
        rw [charge_snoc t hj c]
        exact hν
      simp [hneg]

/-- A charge outside the chart makes the extractions, and the transition raw values, zero. -/
private theorem later_rawFun_outside (X : MixedChargeChart G c₀ word A) (array : PairedArray m n b)
    (t : TransitionRequest m) (hj : mixedLeadNode A < t.band)
    (hν : 0 ≤ mixedLeadCharge A t.prefixValues)
    (hmem : mixedLeadCharge A t.prefixValues ∉ X.chargeSet)
    (harray : array = X.array) (c : ℝ) (x : ComplexSpace (n + k)) :
    X.rawFun array t.sign (PacketLabel.child t.band t.prefixValues c) x = 0 := by
  classical
  have hzero : (X.pres _ hν).value = fun _ => 0 := X.value_zero _ hν hmem
  set lab : PacketLabel m := PacketLabel.child t.band t.prefixValues c
  have hlab : lab = ⟨⟨t.band.val + 1, by omega⟩, Fin.snoc t.prefixValues c⟩ := rfl
  unfold MixedChargeChart.rawFun
  rw [hlab]
  have h0 : (⟨⟨t.band.val + 1, by omega⟩, Fin.snoc t.prefixValues c⟩ : PacketLabel m).1 ≠ 0 := by
    intro h
    have hv := congrArg Fin.val h
    simp at hv
  rw [if_neg h0]
  by_cases habs : labelAbsent (X.jet array).tree t.sign
      ⟨⟨t.band.val + 1, by omega⟩, Fin.snoc t.prefixValues c⟩
  · simp [habs]
  · rw [if_neg habs]
    by_cases hlast : (⟨⟨t.band.val + 1, by omega⟩, Fin.snoc t.prefixValues c⟩ : PacketLabel m).1 =
        Fin.last m
    · rw [dif_pos hlast]
      set e : Space m := leafExponent
        (⟨⟨t.band.val + 1, by omega⟩, Fin.snoc t.prefixValues c⟩ : PacketLabel m) hlast
      have hdim : t.band.val + 1 = m := by
        have hv := congrArg Fin.val hlast
        simp only [Fin.val_last] at hv
        exact hv
      have hlt : (mixedLeadNode A).val < m := by
        have := Fin.lt_def.mp hj
        omega
      have hcoord : e ⟨(mixedLeadNode A).val, hlt⟩ =
          t.prefixValues ⟨(mixedLeadNode A).val, Fin.lt_def.mp hj⟩ := by
        simp only [e, leafExponent]
        have hidx (p : (mixedLeadNode A).val < t.band.val + 1) :
            (⟨(mixedLeadNode A).val, p⟩ : Fin (t.band.val + 1)) =
              Fin.castSucc ⟨(mixedLeadNode A).val, Fin.lt_def.mp hj⟩ := Fin.ext rfl
        rw [hidx, Fin.snoc_castSucc]
      have heq : mixedLeadCharge A e = mixedLeadCharge A t.prefixValues := by
        unfold mixedLeadCharge
        rw [dif_pos hlt, dif_pos (Fin.lt_def.mp hj), hcoord]
      have hcharge : 0 ≤ mixedLeadCharge A e := by
        rw [heq]
        exact hν
      have hnot : mixedLeadCharge A e ∉ X.chargeSet := by
        rw [heq]
        exact hmem
      have hval : (X.pres _ hcharge).value = fun _ => 0 := by
        rw [X.value_zero _ hcharge hnot]
        funext
        rfl
      have hgerm : ((X.jet array).tree.array t.sign).coeff (exponentOfCoordinates m e) = 0 := by
        rw [(X.jet array).tree_array, harray, X.leaf t.sign e]
        have hfun : (fun s : Space n => if h : 0 ≤ mixedLeadCharge A e then
            (X.pres _ h).extract m le_rfl e (Fin.append (complexify s) (0 : ComplexSpace k))
            else 0) = fun _ => 0 := by
          funext s
          rw [dif_pos hcharge]
          exact later_extract_of_zero (X.pres _ hcharge) hval m le_rfl e _
        rw [hfun]
        exact later_ordinaryGermAt_zero
      rw [flagCoefficient_value_of_eq_zero hgerm]
    · rw [dif_neg hlast]
      have hle : ¬ ((⟨⟨t.band.val + 1, by omega⟩,
          Fin.snoc t.prefixValues c⟩ : PacketLabel m).1.val ≤ (mixedLeadNode A).val) := by
        simp only
        have := Fin.lt_def.mp hj
        omega
      rw [if_neg hle]
      have hpos : 0 ≤ mixedLeadCharge A (Fin.snoc t.prefixValues c) := by
        rw [charge_snoc t hj c]
        exact hν
      have hnot : mixedLeadCharge A (Fin.snoc t.prefixValues c) ∉ X.chargeSet := by
        rw [charge_snoc t hj c]
        exact hmem
      have hraw : (X.rawPres _ hpos).value = fun _ => 0 := by
        change (X.pres _ hpos).value = fun _ => 0
        rw [X.value_zero _ hpos hnot]
        funext
        rfl
      simp only [dif_pos hpos]
      exact later_extract_of_zero (X.rawPres _ hpos) hraw _ (by omega) _ x

/-- A negative charge makes the whole transition remainder zero. -/
private theorem later_transitionFun_of_neg (X : MixedChargeChart G c₀ word A)
    (array : PairedArray m n b) (t : TransitionRequest m) (terms : Finset ℝ)
    (hpres : ¬ labelAbsent (X.jet array).tree t.sign ⟨t.band.castSucc, t.prefixValues⟩)
    (hj : mixedLeadNode A < t.band) (hν : ¬ 0 ≤ mixedLeadCharge A t.prefixValues)
    (harray : array = X.array) (x : ComplexSpace (n + k)) :
    X.transitionFun array t terms x = 0 := by
  have hparent := congr_fun (rawFun_parent X array t hpres hj) x
  simp only [dif_neg hν] at hparent
  unfold MixedChargeChart.transitionFun
  rw [hparent, sub_eq_zero]
  exact (Finset.sum_eq_zero fun c _ => by
    rw [later_rawFun_neg X array t hj hν harray c x, mul_zero]).symm

/-- A charge outside the chart makes the whole transition remainder zero. -/
private theorem later_transitionFun_of_outside (X : MixedChargeChart G c₀ word A)
    (array : PairedArray m n b) (t : TransitionRequest m) (terms : Finset ℝ)
    (hpres : ¬ labelAbsent (X.jet array).tree t.sign ⟨t.band.castSucc, t.prefixValues⟩)
    (hj : mixedLeadNode A < t.band) (hν : 0 ≤ mixedLeadCharge A t.prefixValues)
    (hmem : mixedLeadCharge A t.prefixValues ∉ X.chargeSet) (harray : array = X.array)
    (x : ComplexSpace (n + k)) :
    X.transitionFun array t terms x = 0 := by
  have hparent : X.rawFun array t.sign ⟨t.band.castSucc, t.prefixValues⟩ x = 0 := by
    rw [congr_fun (rawFun_parent X array t hpres hj) x]
    simp only [dif_pos hν]
    have hraw : (X.rawPres _ hν).value = fun _ => 0 := by
      change (X.pres _ hν).value = fun _ => 0
      rw [X.value_zero _ hν hmem]
      funext
      rfl
    exact later_extract_of_zero (X.rawPres _ hν) hraw t.band.val t.band.isLt.le t.prefixValues x
  unfold MixedChargeChart.transitionFun
  rw [hparent, sub_eq_zero]
  exact (Finset.sum_eq_zero fun c _ => by
    rw [later_rawFun_outside X array t hj hν hmem harray c x, mul_zero]).symm

/-- The zero remainder has vanishing jets, so the threshold bound holds with constant zero. -/
private theorem later_eventually_of_zero (X : MixedChargeChart G c₀ word A)
    (array : PairedArray m n b) (R' : PacketRequest m n k b) {ι : Type}
    (T : ControlledPacketTests F b (X.plan array R').working ι)
    (t : TransitionRequest m) (ht : t ∈ (X.plan array R').working.transitions)
    (hzero : X.transitionFun array t ((X.plan array R').truncation t ht).terms = 0) :
    EventuallyInThreshold T fun K H => ∀ i word', word' ∈ (X.plan array R').working.derivatives →
      ∀ z, z ∈ ((T.test i).geometry.room t.sign t.band).fringe → H.Ready (T.test i).path z.re →
        ‖complexIndependentJet word'
            (X.transitionFun array t ((X.plan array R').truncation t ht).terms)
            ((T.test i).input z)‖ ≤
          K * Real.exp (-t.budget *
            (((T.test i).geometry.determination t.sign t.band).scale t.band z).re) := by
  refine ⟨0, ⟨[]⟩, ?_, ?_⟩
  · intro e he
    simp at he
  · intro K H hK _ i word' _ z _ _
    rw [hzero, later_complexIndependentJet_zero]
    simp only [Pi.zero_apply, norm_zero]
    exact mul_nonneg hK (le_of_lt (Real.exp_pos _))

/-- A matching child below the budget cutoff is one of the plan's retained terms. -/
private theorem later_term_of_match (X : MixedChargeChart G c₀ word A)
    (array : PairedArray m n b) (R' : PacketRequest m n k b)
    (t : TransitionRequest m) (ht : t ∈ (X.plan array R').working.transitions)
    (ν : ℝ) (hν : 0 ≤ ν) (hmem : ν ∈ X.chargeSet)
    (hcharge : ν = mixedLeadCharge A t.prefixValues) (a : ℝ)
    (ha : a < max 0 t.budget + 1)
    (hβ : ∃ β, (X.pres ν hν).Matches (t.band.val + 1) t.band.isLt
      (Fin.snoc t.prefixValues a) β) :
    a ∈ ((X.plan array R').truncation t ht).terms := by
  rcases hβ with ⟨β, hβ⟩
  have _ := hcharge
  have hchild := later_child_of_match X array ν hν hmem t.sign t.band t.prefixValues a β hβ
  have htrunc : (X.plan array R').truncation t ht =
      sourcePrefixTruncation ((X.jet array).toCore X.nodes_pos).tree
        t.sign t.band t.prefixValues t.budget := by
    rfl
  have htree : ((X.jet array).toCore X.nodes_pos).tree = (X.jet array).tree := rfl
  have hex : a ∈ ((X.plan array R').truncation t ht).terms ↔
      a ∈ ((X.jet array).toCore X.nodes_pos).tree.children t.sign t.band t.prefixValues ∧
        a < max 0 t.budget + 1 := by
    rw [htrunc, PrefixTruncation.exact_terms]
    rfl
  exact hex.mpr ⟨by simpa [htree] using hchild, ha⟩

/-- A polynomial denominator loses to the exponential: `exp L / (1 + L) ^ p` exceeds any fixed real. -/
private theorem later_exists_exp_div_pow (p : ℕ) (M : ℝ) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ L : ℝ, T ≤ L → M ≤ Real.exp L / (1 + L) ^ p := by
  refine ⟨max 1 ((Nat.factorial (p + 1) : ℝ) * (2 : ℝ) ^ p * max M 1), le_max_left _ _, ?_⟩
  intro L hL
  have hL1 : (1 : ℝ) ≤ L := le_trans (le_max_left _ _) hL
  have hL0 : 0 < L := lt_of_lt_of_le zero_lt_one hL1
  have hfact : (0 : ℝ) < (Nat.factorial (p + 1) : ℝ) := by
    exact_mod_cast Nat.factorial_pos (p + 1)
  have htwo : (0 : ℝ) < (2 : ℝ) ^ p := pow_pos (by norm_num) p
  have hden : 0 < (Nat.factorial (p + 1) : ℝ) * (2 : ℝ) ^ p := mul_pos hfact htwo
  have hbound : (Nat.factorial (p + 1) : ℝ) * (2 : ℝ) ^ p * max M 1 ≤ L :=
    le_trans (le_max_right _ _) hL
  have h1L : 1 + L ≤ 2 * L := by linarith
  have hpow : (1 + L) ^ p ≤ (2 * L) ^ p :=
    pow_le_pow_left₀ (by linarith : (0 : ℝ) ≤ 1 + L) h1L p
  have hsplit : (2 * L) ^ p = (2 : ℝ) ^ p * L ^ p := by rw [mul_pow]
  have hden1 : 0 < (1 + L) ^ p := pow_pos (by linarith) p
  have hden2 : 0 < (2 : ℝ) ^ p * L ^ p := mul_pos htwo (pow_pos hL0 p)
  have hcmp : (1 + L) ^ p ≤ (2 : ℝ) ^ p * L ^ p := by
    rw [← hsplit]
    exact hpow
  have hseries : L ^ (p + 1) / (Nat.factorial (p + 1) : ℝ) ≤ Real.exp L :=
    Real.pow_div_factorial_le_exp L hL0.le (p + 1)
  have hstep1 : Real.exp L / ((2 : ℝ) ^ p * L ^ p) ≤ Real.exp L / (1 + L) ^ p :=
    div_le_div_of_nonneg_left (Real.exp_pos _).le hden1 hcmp
  have hstep2 : (L ^ (p + 1) / (Nat.factorial (p + 1) : ℝ)) / ((2 : ℝ) ^ p * L ^ p) ≤
      Real.exp L / ((2 : ℝ) ^ p * L ^ p) :=
    div_le_div_of_nonneg_right hseries (le_of_lt hden2)
  have hrew : (L ^ (p + 1) / (Nat.factorial (p + 1) : ℝ)) / ((2 : ℝ) ^ p * L ^ p) =
      L / ((Nat.factorial (p + 1) : ℝ) * (2 : ℝ) ^ p) := by
    have hLp : L ^ p ≠ 0 := (pow_pos hL0 p).ne'
    rw [div_div, pow_succ, mul_comm (L ^ p) L]
    have hassoc : (Nat.factorial (p + 1) : ℝ) * ((2 : ℝ) ^ p * L ^ p) =
        ((Nat.factorial (p + 1) : ℝ) * (2 : ℝ) ^ p) * L ^ p := by ring
    rw [hassoc, mul_div_mul_right _ _ hLp]
  have hquot : L / ((Nat.factorial (p + 1) : ℝ) * (2 : ℝ) ^ p) ≤
      Real.exp L / (1 + L) ^ p :=
    (hrew ▸ hstep2).trans hstep1
  have hM1 : max M 1 ≤ L / ((Nat.factorial (p + 1) : ℝ) * (2 : ℝ) ^ p) := by
    rw [le_div_iff₀ hden]
    have hord : max M 1 * ((Nat.factorial (p + 1) : ℝ) * (2 : ℝ) ^ p) =
        (Nat.factorial (p + 1) : ℝ) * (2 : ℝ) ^ p * max M 1 := by ring
    rw [hord]
    exact hbound
  calc M ≤ max M 1 := le_max_left _ _
    _ ≤ L / ((Nat.factorial (p + 1) : ℝ) * (2 : ℝ) ^ p) := hM1
    _ ≤ Real.exp L / (1 + L) ^ p := hquot

/-- The modulus of a real multiple of one scale is the exponential of the negative real part. -/
private theorem later_exp_neg_mul_norm (a : ℝ) (z : ℂ) :
    ‖Complex.exp (-(a : ℂ) * z)‖ = Real.exp (-a * z.re) := by
  rw [Complex.norm_exp]
  congr 1
  rw [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- The real part of a real linear combination of complex scales. -/
private theorem later_sum_re (ν : Fin m → ℝ) (Z : Fin m → ℂ) :
    (∑ l : Fin m, (ν l : ℂ) * Z l).re = ∑ l : Fin m, ν l * (Z l).re := by
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  simp

/-- A shift monomial from node `j` has modulus `exp` of the negative weighted real parts. -/
private theorem later_shift_norm {E : FlagChartExtension D} (j : ℕ) (ν : Space m)
    (x : ComplexSpace (n + k)) :
    ‖flagShiftFrom E j ν x‖ =
      Real.exp (-∑ l : Fin m, if j ≤ l.val then ν l * (flagScales E x l).re else 0) := by
  unfold flagShiftFrom
  rw [Complex.norm_exp]
  congr 1
  have hsum : (-(∑ l : Fin m, if j ≤ l.val then (ν l : ℂ) * flagScales E x l else (0 : ℂ))).re =
      -∑ l : Fin m, (if j ≤ l.val then (ν l : ℂ) * flagScales E x l else (0 : ℂ)).re := by
    rw [Complex.neg_re, Complex.re_sum]
  rw [hsum]
  refine congrArg Neg.neg ?_
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases hl : j ≤ l.val
  · simp only [hl, if_true, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    ring
  · simp [hl, Complex.zero_re]

/-- At the terminal band every argument is early, so the extraction depends only on the ordinary part. -/
private theorem later_extract_band_ordinary {E : FlagChartExtension D} (P : FlagPresentation E)
    (e : Space m) (x y : ComplexSpace (n + k))
    (hxy : complexOrdinaryPart x = complexOrdinaryPart y) :
    P.extract m le_rfl e x = P.extract m le_rfl e y := by
  classical
  have hpt : ∀ u, P.pointAt m u = (fun _ => (0 : ℂ), complexOrdinaryPart u) := by
    intro u
    refine Prod.ext ?_ rfl
    funext s
    rw [FlagPresentation.pointAt]
    exact if_pos (terminal_flagFirstIndex_lt (P.exponent_positive s))
  have hsh : ∀ u s, P.shifted m s u = P.factor s (complexOrdinaryPart u) := by
    intro u s
    unfold FlagPresentation.shifted flagShiftFrom
    have hsum : (∑ l : Fin m, if m ≤ l.val then
        ((P.exponent s l : ℂ) * flagScales E u l) else 0) = 0 := by
      refine Finset.sum_eq_zero fun l _ => ?_
      simp [not_le.mpr l.isLt]
    rw [hsum, neg_zero, Complex.exp_zero, one_mul]
  rw [P.extract_eq_sum m le_rfl e (P.matches_finite m le_rfl e) x,
    P.extract_eq_sum m le_rfl e (P.matches_finite m le_rfl e) y]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [hpt x, hpt y, hxy]
  congr 1
  refine Finset.prod_congr rfl fun s _ => ?_
  rw [hsh x, hsh y, hxy]

/-- The present parent after the leading node is the wide extraction of its charge. -/
private theorem later_parent_raw_eq_extract (X : MixedChargeChart G c₀ word A)
    (array : PairedArray m n b) (t : TransitionRequest m)
    (hpres : ¬ labelAbsent (X.jet array).tree t.sign ⟨t.band.castSucc, t.prefixValues⟩)
    (hj : mixedLeadNode A < t.band) (hν : 0 ≤ mixedLeadCharge A t.prefixValues)
    (x : ComplexSpace (n + k)) :
    X.rawFun array t.sign ⟨t.band.castSucc, t.prefixValues⟩ x =
      (X.widePres _ hν).extract t.band.val t.band.isLt.le t.prefixValues x := by
  have h := congrFun (rawFun_parent X array t hpres hj) x
  rw [h, dif_pos hν, later_extract_raw, later_extract_wide]

/-- A retained child is the wide extraction at the next band, once a terminal child is read on the
plan room of the initial request. -/
private theorem later_child_raw_eq_extract (X : MixedChargeChart G c₀ word A)
    (array : PairedArray m n b) (R' : PacketRequest m n k b) (t : TransitionRequest m)
    (ht : t ∈ (X.plan array R').working.transitions) (harray : array = X.array)
    (hj : mixedLeadNode A < t.band) (hν : 0 ≤ mixedLeadCharge A t.prefixValues)
    (a : ℝ) (ha : a ∈ ((X.plan array R').truncation t ht).terms)
    (x : ComplexSpace (n + k))
    (hx : t.band.val + 1 ≠ m ∨ complexOrdinaryPart x ∈ X.planRoom array
      (buildInitialSourcePlan ((X.jet array).toCore X.nodes_pos) R').toPlannedPacketRequest.working) :
    X.rawFun array t.sign (PacketLabel.child t.band t.prefixValues a) x =
      (X.widePres _ hν).extract (t.band.val + 1) t.band.isLt
        (Fin.snoc t.prefixValues a) x := by
  classical
  let W0 := (buildInitialSourcePlan ((X.jet array).toCore X.nodes_pos) R').toPlannedPacketRequest.working
  have htruncEq : (X.plan array R').truncation t ht =
      sourcePrefixTruncation ((X.jet array).toCore X.nodes_pos).tree
        t.sign t.band t.prefixValues t.budget := rfl
  have htree : ((X.jet array).toCore X.nodes_pos).tree = (X.jet array).tree := rfl
  have hchildMem : a ∈ (X.jet array).tree.children t.sign t.band t.prefixValues := by
    rw [htruncEq] at ha
    have h := ((sourcePrefixTruncation ((X.jet array).toCore X.nodes_pos).tree
      t.sign t.band t.prefixValues t.budget).exact_terms a).mp ha
    simpa [htree] using h.1
  have habs := later_not_absent_child (X.jet array).tree t.sign t.band t.prefixValues a hchildMem
  by_cases hterm : t.band.val + 1 = m
  · have hord : complexOrdinaryPart x ∈ X.planRoom array W0 := by
      rcases hx with hne | hmem
      · exact False.elim (hne hterm)
      · exact hmem
    set lab : PacketLabel m := PacketLabel.child t.band t.prefixValues a
    have hlab : lab = ⟨⟨t.band.val + 1, by omega⟩, Fin.snoc t.prefixValues a⟩ := rfl
    have hlast : lab.1 = Fin.last m := by
      apply Fin.ext
      simp [lab, PacketLabel.child, hterm, Fin.val_last]
    unfold MixedChargeChart.rawFun
    have h0 : lab.1 ≠ 0 := by
      intro h
      have hv := congrArg Fin.val h
      simp [hlab, Fin.val_last] at hv
    rw [if_neg h0]
    rw [if_neg habs]
    rw [dif_pos hlast]
    set e : Space m := leafExponent lab hlast
    let P0 := (buildInitialSourcePlan ((X.jet array).toCore X.nodes_pos) R').toPlannedPacketRequest
    have hlabW : W0.RequestedMainLabel t.sign lab := by
      have ht0 : t ∈ P0.working.transitions := ht
      have ha0 : a ∈ (P0.truncation t ht0).terms := by
        have hsame : P0.truncation t ht0 = (X.plan array R').truncation t ht := rfl
        rw [hsame]
        exact ha
      exact initialPlan_childRequested ((X.jet array).toCore X.nodes_pos) R' t ht0 a ha0
    have hcoeff := later_coefficient_eq_leafValue X array harray W0 t.sign lab hlast hlabW hord
    have hleaf : (flagCoefficient (((X.jet array).tree.array t.sign).coeff
        (exponentOfCoordinates m e))).value (complexOrdinaryPart x) =
        X.leafValue e (complexOrdinaryPart x) := by
      have hsame : leafExponent lab hlast = lab.terminalExponent hlast := by
        funext i
        unfold leafExponent PacketLabel.terminalExponent
        apply congrArg lab.2
        exact Fin.ext rfl
      have hcoe : flagCoefficient (((X.jet array).tree.array t.sign).coeff
          (exponentOfCoordinates m (lab.terminalExponent hlast))) =
          (X.jet array).coefficient t.sign (lab.terminalExponent hlast) := rfl
      simp only [e, hsame, hcoe]
      exact hcoeff.2
    rw [hleaf]
    let eSnoc : Space m := fun i =>
      Fin.snoc (α := fun _ => ℝ) t.prefixValues a
        (⟨i.val, by rw [hterm]; exact i.isLt⟩ : Fin (t.band.val + 1))
    have heqFun : e = eSnoc := by
      funext i
      have h2 : lab.2 = Fin.snoc t.prefixValues a := by
        simp [lab, PacketLabel.child]
      simp only [e, eSnoc, leafExponent]
      rw [h2]
      exact congrArg (Fin.snoc (α := fun _ => ℝ) t.prefixValues a) (Fin.ext rfl)
    have hlt : (mixedLeadNode A).val < m := by
      have := Fin.lt_def.mp hj
      omega
    have hltS : (mixedLeadNode A).val < t.band.val + 1 := by
      have := Fin.lt_def.mp hj
      omega
    have hcoord : e ⟨(mixedLeadNode A).val, hlt⟩ =
        t.prefixValues ⟨(mixedLeadNode A).val, Fin.lt_def.mp hj⟩ := by
      have happ : e ⟨(mixedLeadNode A).val, hlt⟩ =
          (Fin.snoc (α := fun _ => ℝ) t.prefixValues a) ⟨(mixedLeadNode A).val, hltS⟩ := by
        rw [heqFun]
      rw [happ]
      have hidx : (⟨(mixedLeadNode A).val, hltS⟩ : Fin (t.band.val + 1)) =
          Fin.castSucc ⟨(mixedLeadNode A).val, Fin.lt_def.mp hj⟩ := Fin.ext rfl
      rw [hidx, Fin.snoc_castSucc]
    have hcharge : mixedLeadCharge A e = mixedLeadCharge A t.prefixValues := by
      unfold mixedLeadCharge
      rw [dif_pos hlt, dif_pos (Fin.lt_def.mp hj), hcoord]
    have hνe : 0 ≤ mixedLeadCharge A e := by rw [hcharge]; exact hν
    simp only [MixedChargeChart.leafValue, dif_pos hνe]
    have hpresEq : (X.pres _ hνe).extract m le_rfl e
        (Fin.append (complexOrdinaryPart x) (0 : ComplexSpace k)) =
        (X.pres _ hν).extract m le_rfl e
          (Fin.append (complexOrdinaryPart x) (0 : ComplexSpace k)) := by
      have hνeq : mixedLeadCharge A e = mixedLeadCharge A t.prefixValues := hcharge
      generalize hAe : mixedLeadCharge A e = νe at hνe hνeq ⊢
      generalize hAp : mixedLeadCharge A t.prefixValues = νp at hν hνeq ⊢
      subst hνeq
      exact congrArg
        (fun p : 0 ≤ νe => (X.pres νe p).extract m le_rfl e
          (Fin.append (complexOrdinaryPart x) (0 : ComplexSpace k)))
        (Subsingleton.elim hνe hν)
    rw [hpresEq, heqFun]
    have hordAppend : complexOrdinaryPart (Fin.append (complexOrdinaryPart x) (0 : ComplexSpace k)) =
        complexOrdinaryPart x := by
      funext i
      simp [complexOrdinaryPart, Fin.append_left]
    rw [later_extract_band_ordinary (X.pres _ hν) eSnoc
      (Fin.append (complexOrdinaryPart x) (0 : ComplexSpace k)) x hordAppend]
    rw [← later_extract_wide]
    have hα : eSnoc = hterm ▸ (Fin.snoc (α := fun _ => ℝ) t.prefixValues a) := by
      funext i
      have happ : (hterm ▸ (Fin.snoc (α := fun _ => ℝ) t.prefixValues a)) i =
          (Fin.snoc (α := fun _ => ℝ) t.prefixValues a) (Fin.cast hterm.symm i) := by
        revert i
        refine Eq.rec (motive := fun n (hn : t.band.val + 1 = n) => ∀ i : Fin n,
            (hn ▸ (Fin.snoc (α := fun _ => ℝ) t.prefixValues a)) i =
              (Fin.snoc (α := fun _ => ℝ) t.prefixValues a) (Fin.cast hn.symm i)) ?_ hterm
        intro i
        simp [Fin.cast_eq_self]
      rw [happ]
      simp only [eSnoc]
      apply congrArg (Fin.snoc (α := fun _ => ℝ) t.prefixValues a)
      apply Fin.ext
      simp [Fin.val_cast, Fin.coe_cast]
    have hextract {j₁ j₂ : ℕ} (hjeq : j₂ = j₁) (hj₁ : j₁ ≤ m) (hj₂ : j₂ ≤ m)
        (α₁ : Space j₁) (α₂ : Space j₂) (hα' : α₁ = hjeq ▸ α₂) :
        (X.widePres _ hν).extract j₁ hj₁ α₁ x =
          (X.widePres _ hν).extract j₂ hj₂ α₂ x := by
      cases hjeq
      cases hα'
      exact congrArg (fun h => (X.widePres _ hν).extract _ h _ x) (Subsingleton.elim _ _)
    exact hextract hterm le_rfl t.band.isLt eSnoc
      (Fin.snoc (α := fun _ => ℝ) t.prefixValues a) hα
  · have hfun := congrFun (rawFun_child X array t hj a habs hterm) x
    rw [hfun, dif_pos hν, later_extract_raw, later_extract_wide]

/-- `Kf exp(-logTerm) ≤ ρ/4` for the logarithm that clears a factor bound `Kf`. -/
private theorem later_logTerm_small (Kf ρ logTerm : ℝ) (hρ : 0 < ρ) (hKf : 0 ≤ Kf)
    (hlog : logTerm = if Kf = 0 then 0 else max 0 (Real.log (4 * Kf / ρ))) :
    Kf * Real.exp (-logTerm) ≤ ρ / 4 := by
  rw [hlog]
  by_cases h0 : Kf = 0
  · rw [if_pos h0, h0, neg_zero, Real.exp_zero, mul_one]
    exact div_nonneg hρ.le (by norm_num : (0 : ℝ) ≤ 4)
  · have hpos : 0 < Kf := lt_of_le_of_ne hKf (Ne.symm h0)
    have harg : 0 < 4 * Kf / ρ := by positivity
    rw [if_neg h0]
    by_cases hlg : Real.log (4 * Kf / ρ) ≤ 0
    · rw [max_eq_left hlg, neg_zero, Real.exp_zero, mul_one]
      have hle : 4 * Kf / ρ ≤ 1 := by
        rw [← Real.exp_log harg, ← Real.exp_zero]
        exact (Real.exp_le_exp).mpr hlg
      have h4 : Kf * 4 ≤ ρ := by
        rw [mul_comm]
        exact (div_le_one hρ).mp hle
      exact (le_div_iff₀ (by norm_num : (0 : ℝ) < 4)).mpr h4
    · have hlg0 : 0 ≤ Real.log (4 * Kf / ρ) := le_of_lt (lt_of_not_ge hlg)
      rw [max_eq_right hlg0, Real.exp_neg, Real.exp_log harg, inv_div]
      have hKfne : (4 : ℝ) * Kf ≠ 0 := by positivity
      field_simp
      exact le_rfl

/-- A lexicographically positive exponent has its first nonzero coordinate before the last node. -/
private theorem later_flagFirstIndex_lt {q : ℕ} {ν : Space q}
    (hpos : 0 < exponentOfCoordinates q ν) : flagFirstIndex ν < q := by
  classical
  by_cases hex : ∃ l : ℕ, ∃ hl : l < q, ν ⟨l, hl⟩ ≠ 0
  · rw [later_flagFirstIndex_eq_find hex]
    exact (Nat.find_spec hex).1
  · have hzero : ν = 0 := by
      funext l
      by_contra hne
      exact hex ⟨l.val, l.isLt, hne⟩
    rw [hzero, exponentOfCoordinates_zero] at hpos
    exact (lt_irrefl _ hpos).elim

/-- The absolute value of a real zero is zero. -/
private theorem later_abs_eq_zero {a : ℝ} (h : a = 0) : |a| = 0 := by
  simp [h]

/-- A zero real factor kills a product. -/
private theorem later_mul_eq_zero_left {a b : ℝ} (h : a = 0) : a * b = 0 := by
  simp [h]

/-- The tail mass after the first index is the first coordinate times the ratio sum. -/
private theorem later_tail_abs (ν : Space m) (hpos : 0 < exponentOfCoordinates m ν) :
    ∑ l ∈ (Finset.univ : Finset (Fin m)).filter (fun l => flagFirstIndex ν < l.val), |ν l| =
      ν ⟨flagFirstIndex ν, later_flagFirstIndex_lt hpos⟩ *
        ∑ l : Fin m, |if l = (⟨flagFirstIndex ν, later_flagFirstIndex_lt hpos⟩ : Fin m) then 0
          else ν l / ν ⟨flagFirstIndex ν, later_flagFirstIndex_lt hpos⟩| := by
  classical
  set hlt := later_flagFirstIndex_lt hpos
  set f : Fin m := ⟨flagFirstIndex ν, hlt⟩
  have hc : 0 < ν f := later_flagFirstIndex_pos hpos
  have hbefore : ∀ l : Fin m, l.val < f.val → ν l = (0 : ℝ) := by
    intro l hl
    exact later_flagFirstIndex_zero_before l.isLt (by simpa [f] using hl)
  have hsum : (∑ l : Fin m, |if l = f then 0 else ν l / ν f|) =
      ∑ l ∈ Finset.univ.erase f, |ν l| / ν f := by
    rw [← Finset.add_sum_erase Finset.univ
      (fun l => |if l = f then (0 : ℝ) else ν l / ν f|) (Finset.mem_univ f)]
    have hself : |if f = f then (0 : ℝ) else ν f / ν f| = 0 := by simp
    rw [hself, zero_add]
    refine Finset.sum_congr rfl fun l hl => ?_
    have hne : l ≠ f := (Finset.mem_erase.mp hl).1
    have hif : (if l = f then (0 : ℝ) else ν l / ν f) = ν l / ν f := by simp [hne]
    rw [hif, abs_div, abs_of_pos hc]
  have hmul : ν f * ∑ l : Fin m, |if l = f then 0 else ν l / ν f| =
      ∑ l ∈ Finset.univ.erase f, |ν l| := by
    rw [hsum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ => ?_
    field_simp [hc.ne']
  have hsub : (Finset.univ.filter (fun l : Fin m => f.val < l.val)) ⊆ Finset.univ.erase f := by
    intro l hl
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ l⟩
    intro heq
    have hlt := (Finset.mem_filter.mp hl).2
    rw [heq] at hlt
    exact lt_irrefl _ hlt
  have hrest : ∑ l ∈ Finset.univ.erase f \ Finset.univ.filter (fun l : Fin m => f.val < l.val),
      |ν l| = 0 := by
    refine Finset.sum_eq_zero fun l hl => ?_
    have hl1 := (Finset.mem_sdiff.mp hl).1
    have hl2 := (Finset.mem_sdiff.mp hl).2
    have hne : l ≠ f := (Finset.mem_erase.mp hl1).1
    have hnot : ¬ f.val < l.val := by
      intro hlt
      exact hl2 (Finset.mem_filter.mpr ⟨Finset.mem_univ l, hlt⟩)
    have hlt : l.val < f.val := by
      have hle : l.val ≤ f.val := le_of_not_gt hnot
      have hneq : l.val ≠ f.val := fun h => hne (Fin.ext h)
      omega
    have hv : ν l = (0 : ℝ) := hbefore l hlt
    simp only [hv, abs_zero]
  have hdecomp := Finset.sum_sdiff (f := fun l => |ν l|) hsub
  have htail : ∑ l ∈ Finset.univ.erase f, |ν l| =
      ∑ l ∈ Finset.univ.filter (fun l : Fin m => f.val < l.val), |ν l| := by
    rw [← hdecomp, hrest, zero_add]
  rw [show (Finset.univ.filter (fun l : Fin m => flagFirstIndex ν < l.val)) =
      Finset.univ.filter (fun l : Fin m => f.val < l.val) from rfl, ← htail, ← hmul]

/-- The Cauchy prefactor of a motion ball of radius `ε (C exp(L+1))^{-(m+1)}` is `exp(A + c L)`. -/
private theorem later_cauchy_exp (N : ℕ) (ε C L : ℝ) (hε : 0 < ε) (hC : 1 ≤ C) :
    (((N : ℝ) + 1) / (ε / (C * Real.exp (L + 1)) ^ (m + 1))) ^ N =
      Real.exp ((N : ℝ) * Real.log ((N : ℝ) + 1) - (N : ℝ) * Real.log ε +
        (N : ℝ) * ((m : ℝ) + 1) * (Real.log C + 1) + (N : ℝ) * ((m : ℝ) + 1) * L) := by
  have hCpos : 0 < C := lt_of_lt_of_le zero_lt_one hC
  have hexp : 0 < C * Real.exp (L + 1) := mul_pos hCpos (Real.exp_pos _)
  have hden : 0 < (C * Real.exp (L + 1)) ^ (m + 1) := pow_pos hexp _
  have hR : 0 < ε / (C * Real.exp (L + 1)) ^ (m + 1) := div_pos hε hden
  have hbase : 0 < ((N : ℝ) + 1) / (ε / (C * Real.exp (L + 1)) ^ (m + 1)) :=
    div_pos (by positivity) hR
  rw [← Real.exp_log hbase, ← Real.exp_nat_mul]
  congr 1
  rw [Real.log_div (by positivity) hR.ne', Real.log_div hε.ne' hden.ne', Real.log_pow,
    Real.log_mul hCpos.ne' (Real.exp_pos _).ne', Real.log_exp]
  push_cast
  ring

/-- The coordinate of the band evaluation point is the argument, or zero when that argument is early. -/
private theorem later_pointAt_coord {E : FlagChartExtension D} (P : FlagPresentation E)
    (j : ℕ) (t : Fin P.count) (x : ComplexSpace (n + k)) :
    (P.pointAt j x).1 t =
      @ite ℂ (P.Early j t) (Classical.propDecidable _) 0 (P.argument t x) := by
  rw [FlagPresentation.pointAt]

/-- The ordinary coordinate of the band evaluation point is the ordinary part. -/
private theorem later_pointAt_ordinary {E : FlagChartExtension D} (P : FlagPresentation E)
    (j : ℕ) (x : ComplexSpace (n + k)) :
    (P.pointAt j x).2 = complexOrdinaryPart x := by
  simp [FlagPresentation.pointAt]

/-- Widening the room does not change which multi-indices match a prefix. -/
private theorem later_matches_wide (X : MixedChargeChart G c₀ word A) (ν : ℝ) (hν : 0 ≤ ν)
    (j : ℕ) (hj : j ≤ m) (α : Space j) (β : Fin (X.pres ν hν).count → ℕ) :
    (X.widePres ν hν).Matches j hj α β ↔ (X.pres ν hν).Matches j hj α β := by
  rfl

/-- Widening the room does not change the matching degree. -/
private theorem later_matchDegree_wide (X : MixedChargeChart G c₀ word A) (ν : ℝ) (hν : 0 ≤ ν)
    (j : ℕ) (hj : j ≤ m) (α : Space j) :
    (X.widePres ν hν).matchDegree j hj α = (X.pres ν hν).matchDegree j hj α := by
  classical
  unfold FlagPresentation.matchDegree
  have hfin : ((X.widePres ν hν).matches_finite j hj α).toFinset =
      ((X.pres ν hν).matches_finite j hj α).toFinset := by
    ext β
    constructor
    · intro h
      exact Iff.mpr (Set.Finite.mem_toFinset
          (hs := (X.pres ν hν).matches_finite j hj α) (a := β))
        (Iff.mp (later_matches_wide X ν hν j hj α β)
          (Iff.mp (Set.Finite.mem_toFinset
            (hs := (X.widePres ν hν).matches_finite j hj α) (a := β)) h))
    · intro h
      exact Iff.mpr (Set.Finite.mem_toFinset
          (hs := (X.widePres ν hν).matches_finite j hj α) (a := β))
        (Iff.mpr (later_matches_wide X ν hν j hj α β)
          (Iff.mp (Set.Finite.mem_toFinset
            (hs := (X.pres ν hν).matches_finite j hj α) (a := β)) h))
  exact congrArg (fun s => s.sup fun β => ∑ t, β t) hfin

/-- Widening the room does not change the transition degree. -/
private theorem later_transitionDegree_wide (X : MixedChargeChart G c₀ word A) (ν : ℝ) (hν : 0 ≤ ν)
    (j : ℕ) (hj : j < m) (α : Space j) (cut : ℝ) :
    (X.widePres ν hν).transitionDegree j hj α cut =
      (X.pres ν hν).transitionDegree j hj α cut := by
  classical
  have hfin : ((X.widePres ν hν).matches_finite j hj.le α).toFinset =
      ((X.pres ν hν).matches_finite j hj.le α).toFinset := by
    ext β
    constructor
    · intro h
      exact Iff.mpr (Set.Finite.mem_toFinset
          (hs := (X.pres ν hν).matches_finite j hj.le α) (a := β))
        (Iff.mp (later_matches_wide X ν hν j hj.le α β)
          (Iff.mp (Set.Finite.mem_toFinset
            (hs := (X.widePres ν hν).matches_finite j hj.le α) (a := β)) h))
    · intro h
      exact Iff.mpr (Set.Finite.mem_toFinset
          (hs := (X.widePres ν hν).matches_finite j hj.le α) (a := β))
        (Iff.mpr (later_matches_wide X ν hν j hj.le α β)
          (Iff.mp (Set.Finite.mem_toFinset
            (hs := (X.pres ν hν).matches_finite j hj.le α) (a := β)) h))
  have hnode : ∀ β, (X.widePres ν hν).nodeExponent j hj β =
      (X.pres ν hν).nodeExponent j hj β := fun _ => rfl
  have hbound : (X.widePres ν hν).matchExponentBound j hj α =
      (X.pres ν hν).matchExponentBound j hj α := by
    unfold FlagPresentation.matchExponentBound
    rw [hfin]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [hnode]
  haveI hdecW : DecidablePred ((X.widePres ν hν).Current j) :=
    fun t => Classical.propDecidable _
  haveI hdecP : DecidablePred ((X.pres ν hν).Current j) :=
    fun t => Classical.propDecidable _
  have hfilter : Finset.univ.filter ((X.widePres ν hν).Current j) =
      Finset.univ.filter ((X.pres ν hν).Current j) := by
    ext t
    constructor
    · intro ht
      have hP : (X.widePres ν hν).Current j t :=
        ((@Finset.mem_filter _ ((X.widePres ν hν).Current j) hdecW Finset.univ t).mp ht).2
      exact (@Finset.mem_filter _ ((X.pres ν hν).Current j) hdecP Finset.univ t).mpr
        ⟨Finset.mem_univ t, by
          unfold FlagPresentation.Current at hP ⊢
          rw [show (X.widePres ν hν).exponent = (X.pres ν hν).exponent from rfl] at hP
          exact hP⟩
    · intro ht
      have hP : (X.pres ν hν).Current j t :=
        ((@Finset.mem_filter _ ((X.pres ν hν).Current j) hdecP Finset.univ t).mp ht).2
      exact (@Finset.mem_filter _ ((X.widePres ν hν).Current j) hdecW Finset.univ t).mpr
        ⟨Finset.mem_univ t, by
          unfold FlagPresentation.Current at hP ⊢
          rw [show (X.widePres ν hν).exponent = (X.pres ν hν).exponent from rfl]
          exact hP⟩
  have hExp : ∀ t, (X.widePres ν hν).exponent t ⟨j, hj⟩ =
      (X.pres ν hν).exponent t ⟨j, hj⟩ := fun _ => rfl
  have hmin : (X.widePres ν hν).currentExponentMin j hj =
      (X.pres ν hν).currentExponentMin j hj := by
    unfold FlagPresentation.currentExponentMin
    split
    · rename_i hneW
      split
      · rename_i hne
        apply WithTop.coe_injective
        rw [Finset.coe_inf', Finset.coe_inf']
        conv_lhs => rw [Finset.filter_congr_decidable]
        conv_rhs => rw [Finset.filter_congr_decidable]
        rw [hfilter]
        have hfun : (WithTop.some ∘ fun t => (X.widePres ν hν).exponent t ⟨j, hj⟩) =
            (WithTop.some ∘ fun t => (X.pres ν hν).exponent t ⟨j, hj⟩) := by
          funext t
          exact congrArg WithTop.some (hExp t)
        rw [hfun]
        rfl
      · rename_i hne
        exfalso
        apply hne
        rw [Finset.filter_congr_decidable] at hneW
        rw [hfilter] at hneW
        rwa [← Finset.filter_congr_decidable] at hneW
    · rename_i hneW
      split
      · rename_i hne
        exfalso
        apply hneW
        rw [Finset.filter_congr_decidable] at hne
        rw [← hfilter] at hne
        rwa [← Finset.filter_congr_decidable] at hne
      · rfl
  unfold FlagPresentation.transitionDegree
  rw [hbound, hmin]

/-- A positive exponent sum splits into the first coordinate and the strict tail. -/
private theorem later_sum_from_first (ν : Space m) (hpos : 0 < exponentOfCoordinates m ν)
    (Z : Fin m → ℝ) :
    ∑ l : Fin m, ν l * Z l =
      ν ⟨flagFirstIndex ν, later_flagFirstIndex_lt hpos⟩ *
          Z ⟨flagFirstIndex ν, later_flagFirstIndex_lt hpos⟩ +
        ∑ l ∈ (Finset.univ : Finset (Fin m)).filter (fun l => flagFirstIndex ν < l.val),
          ν l * Z l := by
  classical
  set hlt := later_flagFirstIndex_lt hpos
  set f : Fin m := ⟨flagFirstIndex ν, hlt⟩
  have hbefore : ∀ l : Fin m, l.val < f.val → ν l = (0 : ℝ) := by
    intro l hl
    exact later_flagFirstIndex_zero_before l.isLt (by simpa [f] using hl)
  rw [← Finset.add_sum_erase Finset.univ (fun l => ν l * Z l) (Finset.mem_univ f)]
  have hsub : (Finset.univ.filter (fun l : Fin m => f.val < l.val)) ⊆ Finset.univ.erase f := by
    intro l hl
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ l⟩
    intro heq
    have hlt2 := (Finset.mem_filter.mp hl).2
    rw [heq] at hlt2
    exact lt_irrefl _ hlt2
  have hrest : ∑ l ∈ Finset.univ.erase f \
      Finset.univ.filter (fun l : Fin m => f.val < l.val), ν l * Z l = 0 := by
    refine Finset.sum_eq_zero fun l hl => ?_
    have hl1 := (Finset.mem_sdiff.mp hl).1
    have hl2 := (Finset.mem_sdiff.mp hl).2
    have hne : l ≠ f := (Finset.mem_erase.mp hl1).1
    have hnot : ¬ f.val < l.val := by
      intro hlt2
      exact hl2 (Finset.mem_filter.mpr ⟨Finset.mem_univ l, hlt2⟩)
    have hlt2 : l.val < f.val := by
      have hle : l.val ≤ f.val := le_of_not_gt hnot
      have hneq : l.val ≠ f.val := fun h => hne (Fin.ext h)
      omega
    have hv : ν l = (0 : ℝ) := hbefore l hlt2
    simp only [hv, zero_mul]
  have hdecomp := Finset.sum_sdiff (f := fun l => ν l * Z l) hsub
  have htail : ∑ l ∈ Finset.univ.erase f, ν l * Z l =
      ∑ l ∈ Finset.univ.filter (fun l : Fin m => f.val < l.val), ν l * Z l := by
    rw [← hdecomp, hrest, zero_add]
  rw [show (Finset.univ.filter (fun l : Fin m => flagFirstIndex ν < l.val)) =
      Finset.univ.filter (fun l : Fin m => f.val < l.val) from rfl, ← htail]

/-- Moving the scales from one band on changes a real exponent sum by at most the mass times `ρ`. -/
private theorem later_real_perturb (j : ℕ) (mass rho : ℝ) (ν : Fin m → ℝ)
    (Z0 Z1 : Fin m → ℂ) (hmass : ∑ l : Fin m, |ν l| ≤ mass) (hrho : 0 ≤ rho)
    (hzero : ∀ l : Fin m, l.val < j → ν l = 0)
    (hmove : ∀ l : Fin m, j ≤ l.val → ‖Z1 l - Z0 l‖ ≤ rho) :
    |∑ l : Fin m, ν l * ((Z1 l).re - (Z0 l).re)| ≤ mass * rho := by
  have habs : |∑ l : Fin m, ν l * ((Z1 l).re - (Z0 l).re)| ≤
      ∑ l : Fin m, |ν l * ((Z1 l).re - (Z0 l).re)| :=
    Finset.abs_sum_le_sum_abs _ _
  refine habs.trans ?_
  have hterm : ∀ l : Fin m, |ν l * ((Z1 l).re - (Z0 l).re)| ≤ |ν l| * rho := by
    intro l
    by_cases hl : j ≤ l.val
    · rw [abs_mul]
      have hre : |(Z1 l).re - (Z0 l).re| ≤ ‖Z1 l - Z0 l‖ := by
        simpa [Complex.sub_re] using Complex.abs_re_le_norm (Z1 l - Z0 l)
      exact mul_le_mul_of_nonneg_left (hre.trans (hmove l hl)) (abs_nonneg _)
    · have hlt : l.val < j := Nat.lt_of_not_ge hl
      simp only [hzero l hlt, abs_zero, zero_mul]
      exact le_rfl
  refine (Finset.sum_le_sum fun l _ => hterm l).trans ?_
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right hmass hrho

/-- An argument whose weighted real part clears `logTerm` is at most `ρ/4`. -/
private theorem later_argument_small_of_real {E : FlagChartExtension D} (P : FlagPresentation E)
    (s : Fin P.count) (x : ComplexSpace (n + k)) (Kf rho logTerm : ℝ)
    (hKf : 0 ≤ Kf) (hsmall : Kf * Real.exp (-logTerm) ≤ rho / 4)
    (hfac : ‖P.factor s (complexOrdinaryPart x)‖ ≤ Kf)
    (hRe : logTerm ≤ ∑ l : Fin m, P.exponent s l * (flagScales E x l).re) :
    ‖P.argument s x‖ ≤ rho / 4 := by
  rw [FlagPresentation.argument, norm_mul]
  have hsh : ‖flagShiftFrom E 0 (P.exponent s) x‖ =
      Real.exp (-∑ l : Fin m, P.exponent s l * (flagScales E x l).re) := by
    rw [later_shift_norm]
    congr 1
  rw [hsh]
  calc Real.exp (-∑ l : Fin m, P.exponent s l * (flagScales E x l).re) *
        ‖P.factor s (complexOrdinaryPart x)‖
      ≤ Real.exp (-∑ l : Fin m, P.exponent s l * (flagScales E x l).re) * Kf :=
        mul_le_mul_of_nonneg_left hfac (Real.exp_pos _).le
    _ = Kf * Real.exp (-∑ l : Fin m, P.exponent s l * (flagScales E x l).re) := by ring
    _ ≤ Kf * Real.exp (-logTerm) := by
        refine mul_le_mul_of_nonneg_left ?_ hKf
        exact Real.exp_le_exp.mpr (neg_le_neg hRe)
    _ ≤ rho / 4 := hsmall

/-- The Cauchy quotient, the motion prefactor and the budget majorant chain to `K exp(-B Re)`. -/
private theorem later_jet_budget_chain
    (jetNorm Mball δ Rball Cpre thetaNw Rej cut rho Acoeff ccoeff Lj Kabs Kfinal B : ℝ)
    (nmax wordLen : ℕ) (hMball0 : 0 ≤ Mball)
    (hcauchy : jetNorm ≤ Mball / δ ^ wordLen)
    (hdivId : Mball / δ ^ wordLen =
      Mball * (((nmax : ℝ) + 1) / Rball) ^ wordLen)
    (hpowLen : (((nmax : ℝ) + 1) / Rball) ^ wordLen ≤
      (((nmax : ℝ) + 1) / Rball) ^ nmax)
    (hExp : (((nmax : ℝ) + 1) / Rball) ^ nmax = Real.exp (Acoeff + ccoeff * Lj))
    (hMeq : Mball * Real.exp (Acoeff + ccoeff * Lj) =
      Cpre * Real.exp (thetaNw * Rej) * Real.exp (-cut * (Rej - rho)) *
        Real.exp (Acoeff + ccoeff * Lj))
    (hmaj : Cpre * Real.exp (thetaNw * Rej) * Real.exp (-cut * (Rej - rho)) *
        Real.exp (Acoeff + ccoeff * Lj) ≤
      Kabs * Cpre * Real.exp (cut * rho) * Real.exp (-B * Rej))
    (hfold : Kabs * Cpre * Real.exp (cut * rho) = Kfinal) :
    jetNorm ≤ Kfinal * Real.exp (-B * Rej) := by
  calc jetNorm ≤ Mball / δ ^ wordLen := hcauchy
    _ = Mball * (((nmax : ℝ) + 1) / Rball) ^ wordLen := hdivId
    _ ≤ Mball * (((nmax : ℝ) + 1) / Rball) ^ nmax :=
        mul_le_mul_of_nonneg_left hpowLen hMball0
    _ = Mball * Real.exp (Acoeff + ccoeff * Lj) := by rw [hExp]
    _ = Cpre * Real.exp (thetaNw * Rej) * Real.exp (-cut * (Rej - rho)) *
          Real.exp (Acoeff + ccoeff * Lj) := hMeq
    _ ≤ Kabs * Cpre * Real.exp (cut * rho) * Real.exp (-B * Rej) := hmaj
    _ = Kfinal * Real.exp (-B * Rej) := by rw [hfold]

/-- On the fringe after the leading node, the transition remainder is bounded by the budget. -/
private theorem later_eventually_of_fringe
    (X : MixedChargeChart G c₀ word A) (array : PairedArray m n b)
    (R' : PacketRequest m n k b) {ι : Type}
    (T : ControlledPacketTests F b (X.plan array R').working ι)
    (E' : ∀ i, PacketEvaluation ((X.jet array).toCore X.nodes_pos) (T.test i))
    (t : TransitionRequest m) (ht : t ∈ (X.plan array R').working.transitions)
    (harray : array = X.array)
    (hpres : ¬ labelAbsent (X.jet array).tree t.sign ⟨t.band.castSucc, t.prefixValues⟩)
    (hj : mixedLeadNode A < t.band)
    (hν : 0 ≤ mixedLeadCharge A t.prefixValues)
    (hmem : mixedLeadCharge A t.prefixValues ∈ X.chargeSet) :
    EventuallyInThreshold T fun K H => ∀ i word', word' ∈ (X.plan array R').working.derivatives →
      ∀ z, z ∈ ((T.test i).geometry.room t.sign t.band).fringe → H.Ready (T.test i).path z.re →
        ‖complexIndependentJet word'
            (X.transitionFun array t ((X.plan array R').truncation t ht).terms)
            ((T.test i).input z)‖ ≤
          K * Real.exp (-t.budget *
            (((T.test i).geometry.determination t.sign t.band).scale t.band z).re) := by
  classical
  let nu : ℝ := mixedLeadCharge A t.prefixValues
  let W0 := (buildInitialSourcePlan ((X.jet array).toCore X.nodes_pos) R').toPlannedPacketRequest.working
  let terms : Finset ℝ := ((X.plan array R').truncation t ht).terms
  let P : FlagPresentation X.baseExtension := X.widePres nu hν
  let cut : ℝ := max 0 t.budget + 1
  let jn : ℕ := t.band.val
  have hjn : jn < m := t.band.isLt
  let Nw : ℕ := P.matchDegree jn t.band.isLt.le t.prefixValues +
    P.transitionDegree jn hjn t.prefixValues cut + 1
  let mass : ℝ := ∑ s, ∑ l, |(X.pres nu hν).exponent s l|
  have hmass0 : 0 ≤ mass :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hmassP : ∑ s, ∑ l, |P.exponent s l| = mass := by
    unfold mass
    rfl
  obtain ⟨rhoZ, MZ, hrhoZ, hzero⟩ := X.zero_section_bound nu hν
  have hMZ : 0 ≤ MZ := by
    have hsec := hzero (fun i => (b i : ℂ)) X.germ_mem_boxRoom
      (y := (fun _ => 0, fun i => (b i : ℂ)))
      (fun _ => by simp; exact hrhoZ.le) (by simp; exact hrhoZ.le)
    exact le_trans (norm_nonneg _) hsec.2
  let rho : ℝ := min (rhoZ / 2) 1
  have hrho : 0 < rho := lt_min (div_pos hrhoZ (by norm_num)) zero_lt_one
  have hrho1 : rho ≤ 1 := min_le_right _ _
  have hrhoHalf : rho ≤ rhoZ / 2 := min_le_left _ _
  have hfive : (5 / 4) * rho ≤ rhoZ := by linarith
  obtain ⟨Cmot, hCmot, hmotion⟩ := X.point_motion
  obtain ⟨Kf, hKf0, hKf⟩ := later_factor_bound X nu hν
  let dropped := P.droppedPairs jn hjn t.prefixValues cut
    (P.transitionDegree jn hjn t.prefixValues cut)
  let cardN : ℕ := dropped.card
  let nmax : ℕ := (X.plan array R').working.derivatives.sup List.length
  let Acoeff : ℝ := (nmax : ℝ) * Real.log ((nmax : ℝ) + 1) - (nmax : ℝ) * Real.log rho +
    (nmax : ℝ) * ((m : ℝ) + 1) * (Real.log Cmot + 1)
  let ccoeff : ℝ := (nmax : ℝ) * ((m : ℝ) + 1)
  obtain ⟨Tabs, Kabs, hTabs, hKabs, habsorb⟩ :=
    later_exists_exp_over_buffer Acoeff ccoeff T.commonBound (3 / 4)
      T.commonBound_positive (by norm_num)
  let coord : Fin P.count → ℝ := fun s =>
    P.exponent s ⟨flagFirstIndex (P.exponent s), later_flagFirstIndex_lt (P.exponent_positive s)⟩
  have hcoord_pos : ∀ s, 0 < coord s := fun s =>
    later_flagFirstIndex_pos (P.exponent_positive s)
  let muMin : ℝ := if h : P.count = 0 then 1 else
    (Finset.univ : Finset (Fin P.count)).inf'
      (by
        have : Nonempty (Fin P.count) := ⟨⟨0, Nat.pos_of_ne_zero h⟩⟩
        exact Finset.univ_nonempty)
      coord
  have hmu : 0 < muMin := by
    by_cases h0 : P.count = 0
    · unfold muMin
      rw [dif_pos h0]
      norm_num
    · unfold muMin
      rw [dif_neg h0]
      rw [Finset.lt_inf'_iff]
      intro s _
      exact hcoord_pos s
  let epsErr : ℝ := muMin / (2 * (1 + mass))
  have heps : 0 < epsErr := by
    dsimp [epsErr]
    positivity
  let logTerm : ℝ := if Kf = 0 then 0 else max 0 (Real.log (4 * Kf / rho))
  have hlogSmall : Kf * Real.exp (-logTerm) ≤ rho / 4 :=
    later_logTerm_small Kf rho logTerm hrho hKf0 rfl
  have hlog0 : 0 ≤ logTerm := by
    dsimp [logTerm]
    by_cases h0 : Kf = 0
    · rw [if_pos h0]
    · rw [if_neg h0]
      exact le_max_left _ _
  let Rneed : ℝ := max rho ((2 / muMin) * (mass * rho + logTerm))
  have hRneed0 : 0 ≤ Rneed := le_trans hrho.le (le_max_left _ _)
  have hRneedRho : rho ≤ Rneed := le_max_left _ _
  have hRneedClear : mass * rho + logTerm ≤ (muMin / 2) * Rneed := by
    have hinv : (muMin / 2) * (2 / muMin) = 1 := by field_simp
    calc mass * rho + logTerm
        = 1 * (mass * rho + logTerm) := by ring
      _ = ((muMin / 2) * (2 / muMin)) * (mass * rho + logTerm) := by rw [hinv]
      _ = (muMin / 2) * ((2 / muMin) * (mass * rho + logTerm)) := by ring
      _ ≤ (muMin / 2) * Rneed :=
        mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)
  obtain ⟨Tre, hTre, hdivPow⟩ := later_exists_exp_div_pow T.bufferBound Rneed
  obtain ⟨U, hU⟩ := Filter.eventually_atTop.1
    (T.geometry_error.tends_zero.eventually (gt_mem_nhds (lt_min heps zero_lt_one)))
  have hm : 0 < m := X.nodes_pos
  let last : Fin m := ⟨m - 1, by omega⟩
  let T₀ : ℝ := max Tre (max Tabs 1)
  have hT₀Tre : Tre ≤ T₀ := le_max_left _ _
  have hT₀Tabs : Tabs ≤ T₀ := le_trans (le_max_left _ _) (le_max_right _ _)
  have hT₀1 : (1 : ℝ) ≤ T₀ := le_trans (le_max_right _ _) (le_max_right _ _)
  let H₀ : RateThreshold m := ⟨
    (T.threshold.comparisons.map (fun e => (e.1, max e.2 0)) ++
      (List.finRange m).map (fun q => (.logarithm q, T₀))) ++
      [(.logarithm last, Real.exp U)]⟩
  have hH₀ : ∀ e ∈ H₀.comparisons, ∃ q ∈ T.threshold.comparisons, e.1 = q.1 := by
    intro e he
    change e ∈ (T.threshold.comparisons.map (fun q => (q.1, max q.2 0)) ++
      (List.finRange m).map (fun q => (.logarithm q, T₀))) ++
      [(.logarithm last, Real.exp U)] at he
    rcases List.mem_append.mp he with he | he
    · rcases List.mem_append.mp he with he | he
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp he
        exact ⟨q, hq, rfl⟩
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp he
        obtain ⟨r, hr, hre⟩ := T.logarithm_comparisons q
        exact ⟨r, hr, hre.symm⟩
    · simp only [List.mem_singleton] at he
      subst e
      obtain ⟨r, hr, hre⟩ := T.logarithm_comparisons last
      exact ⟨r, hr, hre.symm⟩
  obtain ⟨hdrop, Cst, hCst0, htrans⟩ :=
    FlagPresentation.extract_transition_bound P jn hjn t.prefixValues cut
  let Cshift : ℝ := Kf * Real.exp (mass * rho)
  let Cpre : ℝ := Cst * MZ * (max 1 Cshift / rho) ^ Nw * (cardN : ℝ)
  have hCpre : 0 ≤ Cpre := by
    dsimp [Cpre]
    refine mul_nonneg (mul_nonneg (mul_nonneg hCst0 hMZ) ?_) (Nat.cast_nonneg _)
    exact pow_nonneg (div_nonneg (le_trans (by norm_num : (0 : ℝ) ≤ 1) (le_max_left _ _)) hrho.le) _
  let Kfinal : ℝ := Kabs * Cpre * Real.exp (cut * rho)
  let g : ComplexSpace (n + k) → ℂ := fun x =>
    P.extract jn t.band.isLt.le t.prefixValues x -
      ∑ a ∈ terms, Complex.exp (-(a : ℂ) * flagScales X.baseExtension x t.band) *
        P.extract (jn + 1) hjn (Fin.snoc t.prefixValues a) x
  let agreeSet : Set (ComplexSpace (n + k)) :=
    if jn + 1 = m then {x | complexOrdinaryPart x ∈ X.planRoom array W0} else Set.univ
  have hEq : Set.EqOn (X.transitionFun array t terms) g agreeSet := by
    intro x hx
    unfold MixedChargeChart.transitionFun
    rw [later_parent_raw_eq_extract X array t hpres hj hν x]
    congr 1
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [later_flagScales_extension]
    congr 1
    apply later_child_raw_eq_extract X array R' t ht harray hj hν a ha x
    by_cases hterm : jn + 1 = m
    · exact Or.inr (by simpa [agreeSet, hterm] using hx)
    · exact Or.inl hterm
  have hOpen : IsOpen agreeSet := by
    by_cases hterm : jn + 1 = m
    · rw [show agreeSet = {x | complexOrdinaryPart x ∈ X.planRoom array W0} by simp [agreeSet, hterm]]
      refine (X.isOpen_planRoom array W0).preimage ?_
      rw [continuous_iff_continuousAt]
      intro x
      exact ((later_analyticOnNhd_complexOrdinaryPart Set.univ) x (Set.mem_univ x)).continuousAt
    · rw [show agreeSet = Set.univ by simp [agreeSet, hterm]]
      exact isOpen_univ
  have hcut_terms : ∀ a ∈ terms, a < cut := by
    intro a ha
    simpa [terms, cut] using (X.plan array R').truncation_terms t ht a ha
  have hcover : ∀ a, a < cut →
      (∃ β, P.Matches (jn + 1) hjn (Fin.snoc t.prefixValues a) β) → a ∈ terms := by
    intro a ha hβ
    rcases hβ with ⟨β, hβ⟩
    exact later_term_of_match X array R' t ht nu hν hmem rfl a ha
      ⟨β, (later_matches_wide X nu hν (jn + 1) hjn (Fin.snoc t.prefixValues a) β).mp hβ⟩
  have hNwEq : (Nw : ℝ) =
      ((X.pres nu hν).matchDegree jn t.band.isLt.le t.prefixValues : ℝ) +
        ((X.pres nu hν).transitionDegree jn hjn t.prefixValues cut : ℝ) + 1 := by
    have hmdeg := later_matchDegree_wide X nu hν jn t.band.isLt.le t.prefixValues
    have htdeg := later_transitionDegree_wide X nu hν jn hjn t.prefixValues cut
    rw [show Nw = P.matchDegree jn t.band.isLt.le t.prefixValues +
        P.transitionDegree jn hjn t.prefixValues cut + 1 from rfl, hmdeg, htdeg]
    simp [Nat.cast_add]
  have hweight : (4 : ℝ) * (1 + (Nw : ℝ)) * (1 + mass) ≤
      (X.plan array R').working.minimumSideWeight := by
    have hmemt : t ∈ W0.transitions := ht
    have hfold := (later_transitionWeight_mem_le X t W0.transitions hmemt).trans
      (X.transition_sideWeight array R')
    have htw : X.transitionWeight t = (4 : ℝ) * (1 + (Nw : ℝ)) * (1 + mass) := by
      unfold MixedChargeChart.transitionWeight
      rw [dif_pos hν]
      unfold mass
      rw [← hNwEq]
    rw [htw] at hfold
    exact hfold
  refine ⟨Kfinal, H₀, hH₀, ?_⟩
  intro Knew H hKnew hcomp i word' hword z hz hready
  let T' := T.test i
  let geom := T'.geometry
  have hzRoom : z ∈ (geom.room t.sign t.band).domain := hz.1
  let x0 : ComplexSpace (n + k) := T'.input z
  have hOrd : complexOrdinaryPart x0 = T'.ordinary.value z := by
    funext q
    simp [x0, complexOrdinaryPart, PacketTest.input, Fin.append_left]
  have hplan : T'.ordinary.value z ∈ X.planRoom array W0 :=
    fitPlanRoom_inside
      (buildInitialSourcePlan ((X.jet array).toCore X.nodes_pos) R').toPlannedPacketRequest
      (X.planRoom array W0) (X.isOpen_planRoom array W0) (X.germ_mem_planRoom array W0)
      ((T'.room_ordinary_range hzRoom).2)
  have hbox : complexOrdinaryPart x0 ∈ X.boxRoom := by
    rw [hOrd]
    exact hplan.1
  have hordBall : complexOrdinaryPart x0 ∈ Metric.ball (fun q => (b q : ℂ)) X.radius :=
    ((X.boxRoom_sub hbox).1).2
  have hx0 : x0 ∈ agreeSet := by
    by_cases hterm : jn + 1 = m
    · simpa [agreeSet, hterm, hOrd] using hplan
    · simp [agreeSet, hterm]
  have hbg : ∀ l, (geom.determination t.sign t.band).background z l =
      X.extension.background (T'.ordinary.value z) l :=
    fun l => chartBackground_of_evaluation (X.jet array) X.nodes_pos (E' i)
      t.sign t.band z hzRoom l
  have hscaleEq : ∀ l, flagScales X.baseExtension x0 l =
      (geom.determination t.sign t.band).scale l z := by
    intro l
    rw [← later_flagScales_extension]
    exact flagScales_input_eq_scale X.extension T' hzRoom hbg l
  have hpathStart : T'.path.start < z.re := by
    have hzstart := hzRoom.1
    rw [geom.common_start] at hzstart
    exact lt_of_le_of_lt geom.path_start hzstart
  have hlastEq : T'.path.smallestNode = last := by
    apply Fin.ext
    have hlast := T'.path.smallest_last
    simp only [last]
    omega
  have hreadyLast : Real.exp U ≤ T'.path.referenceLog last z.re := by
    have hmem0 : (RateExpression.logarithm last, Real.exp U) ∈ H₀.comparisons := by
      change (RateExpression.logarithm last, Real.exp U) ∈
        (T.threshold.comparisons.map (fun q => (q.1, max q.2 0)) ++
          (List.finRange m).map (fun q => (RateExpression.logarithm q, T₀))) ++
          [(RateExpression.logarithm last, Real.exp U)]
      apply List.mem_append_right
      simp
    have h := hready (RateExpression.logarithm last, Real.exp U) (hcomp _ hmem0)
    change Real.exp U ≤ T'.path.referenceLog last z.re at h
    exact h
  have hzU : U ≤ z.re := by
    rw [← hlastEq, T'.path.smallest_log z.re hpathStart, Real.exp_le_exp] at hreadyLast
    exact hreadyLast
  have herr0 : geom.error.value z.re < min epsErr 1 :=
    lt_of_le_of_lt (T.geometry_error_bound i z.re ((T.test i).cut_le_re_of_mem_room hzRoom))
      (hU z.re hzU)
  have herr : geom.error.value z.re ≤ epsErr := le_trans (le_of_lt herr0) (min_le_left _ _)
  have herr1 : geom.error.value z.re ≤ 1 := le_trans (le_of_lt herr0) (min_le_right _ _)
  have hmassErr : mass * geom.error.value z.re ≤ muMin / 2 := by
    have hle : mass * geom.error.value z.re ≤ mass * epsErr :=
      mul_le_mul_of_nonneg_left herr hmass0
    have hid : mass * epsErr = muMin * (mass / (2 * (1 + mass))) := by
      dsimp [epsErr]
      ring
    have hhalf : mass / (2 * (1 + mass)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [hmass0]
    calc mass * geom.error.value z.re ≤ mass * epsErr := hle
      _ = muMin * (mass / (2 * (1 + mass))) := hid
      _ ≤ muMin * (1 / 2) := mul_le_mul_of_nonneg_left hhalf hmu.le
      _ = muMin / 2 := by ring
  have hLog : ∀ q : Fin m, T₀ ≤ T'.path.referenceLog q z.re := by
    intro q
    have hmem0 : (RateExpression.logarithm q, T₀) ∈ H₀.comparisons := by
      change (RateExpression.logarithm q, T₀) ∈
        (T.threshold.comparisons.map (fun r => (r.1, max r.2 0)) ++
          (List.finRange m).map (fun r => (RateExpression.logarithm r, T₀))) ++
          [(RateExpression.logarithm last, Real.exp U)]
      apply List.mem_append_left
      apply List.mem_append_right
      exact List.mem_map.mpr ⟨q, List.mem_finRange q, rfl⟩
    have h := hready (RateExpression.logarithm q, T₀) (hcomp _ hmem0)
    change T₀ ≤ T'.path.referenceLog q z.re at h
    exact h
  let Lj : ℝ := T'.path.referenceLog t.band z.re
  have hLj : T₀ ≤ Lj := hLog t.band
  have hLj1 : 1 < Lj := geom.reference_positive t.sign t.band t.band z.re hzRoom.1
  have hReGe : ∀ q : Fin m, t.band ≤ q → Rneed ≤ ((geom.determination t.sign t.band).scale q z).re := by
    intro q hq
    have hLq : Tre ≤ T'.path.referenceLog q z.re := le_trans hT₀Tre (hLog q)
    have hret := geom.retained_buffer t.sign t.band q z hq hzRoom
    have hbuf : geom.bufferPower ≤ T.bufferBound := T.buffer_bound i
    have hden : (1 + T'.path.referenceLog q z.re) ^ geom.bufferPower ≤
        (1 + T'.path.referenceLog q z.re) ^ T.bufferBound :=
      pow_le_pow_right₀ (by linarith [hLog q, hT₀1]) hbuf
    have hdiv : Real.exp (T'.path.referenceLog q z.re) /
        (1 + T'.path.referenceLog q z.re) ^ T.bufferBound ≤
        T'.path.scale q z.re / (1 + T'.path.referenceLog q z.re) ^ geom.bufferPower := by
      rw [FreePath.scale]
      exact div_le_div_of_nonneg_left (Real.exp_pos _).le
        (pow_pos (by linarith [hLog q, hT₀1]) _) hden
    have hpow := hdivPow (T'.path.referenceLog q z.re) hLq
    exact le_trans hpow (hdiv.trans hret)
  let Rej : ℝ := ((geom.determination t.sign t.band).scale t.band z).re
  have hRej : Rneed ≤ Rej := hReGe t.band le_rfl
  have hRej0 : 0 ≤ Rej := le_trans hRneed0 hRej
  have hscales : ∀ l, t.band ≤ l → ‖(geom.determination t.sign t.band).scale l z‖ ≤
      Real.exp (Lj + 1) := by
    intro l hjl
    have hgap : 0 ≤ Lj - T'.path.referenceLog l z.re := by
      by_cases heq : t.band = l
      · subst heq
        simp [Lj]
      · have hlt : t.band < l := lt_of_le_of_ne hjl heq
        obtain ⟨e, he, heqE⟩ := T.gap_comparisons t.band l hlt
        have hmem : (e.1, max e.2 0) ∈ H₀.comparisons := by
          change (e.1, max e.2 0) ∈
            (T.threshold.comparisons.map (fun q => (q.1, max q.2 0)) ++
              (List.finRange m).map (fun q => (RateExpression.logarithm q, T₀))) ++
              [(RateExpression.logarithm last, Real.exp U)]
          exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨e, he, rfl⟩))
        have h := hready (e.1, max e.2 0) (hcomp _ hmem)
        change max e.2 0 ≤ e.1.eval T'.path z.re at h
        have heval : e.1.eval T'.path z.re = Lj - T'.path.referenceLog l z.re := by
          rw [heqE]
          simp [RateExpression.eval, Lj]
          ring
        have hzero : 0 ≤ max e.2 0 := le_max_right _ _
        exact le_trans hzero (by rwa [heval] at h)
    rw [BandDetermination.scale, Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    have hangular := geom.angular_real t.sign t.band l z hjl hzRoom
    have hlogupper : ((geom.determination t.sign t.band).logarithm l z).re ≤
        T'.path.referenceLog l z.re + geom.error.value z.re := by
      linarith [(abs_le.mp hangular).2]
    linarith [hgap, herr1]
  let Splus : ℝ := ∑ q ∈ Finset.univ.filter (fun q : Fin m => t.band < q),
    ((geom.determination t.sign t.band).scale q z).re
  have hSplus0 : 0 ≤ Splus := by
    refine Finset.sum_nonneg fun q hq => ?_
    have hlt : t.band < q := (Finset.mem_filter.mp hq).2
    exact le_trans hRneed0 (hReGe q hlt.le)
  have hSplusLe : Splus ≤ Rej / geom.sideWeight := by
    have hbuf := geom.side_buffer t.sign t.band z hz
    have hnn : 0 ≤ T'.path.scale t.band z.re /
        (geom.constant * Real.rpow (T'.path.referenceLog t.band z.re) (geom.sidePower + 1)) := by
      refine div_nonneg ?_ ?_
      · rw [FreePath.scale]
        exact (Real.exp_pos _).le
      · exact mul_nonneg geom.constant_positive.le (Real.rpow_nonneg (by linarith [hLj1]) _)
    have hdropS : geom.sideWeight * Splus ≤ Rej := by
      have hsame : ∑ q ∈ Finset.univ.filter (fun q : Fin m => t.band < q),
          ((geom.determination t.sign t.band).scale q z).re = Splus := rfl
      linarith
    have hordS : Splus * geom.sideWeight ≤ Rej := by
      rw [mul_comm]
      exact hdropS
    exact (le_div_iff₀ geom.sideWeight_positive).mpr hordS
  have hSide : P.sideWeight ≤ geom.sideWeight := by
    have ht0 : t ∈ W0.transitions := ht
    have hparent : (t.sign, ⟨t.band.castSucc, t.prefixValues⟩) ∈ W0.labels :=
      (buildInitialSourcePlan ((X.jet array).toCore X.nodes_pos) R').parent_requested t ht0
    have hparentPlan : (t.sign, ⟨t.band.castSucc, t.prefixValues⟩) ∈
        (X.plan array R').working.labels := hparent
    have hlab := X.label_sideWeight array R' hparentPlan
    have hpresW : (X.pres nu hν).sideWeight ≤ (X.plan array R').working.minimumSideWeight := by
      simpa [MixedChargeChart.labelWeight, nu, hν] using hlab
    have hPsw : P.sideWeight = (X.pres nu hν).sideWeight := rfl
    exact (hPsw.symm ▸ hpresW).trans T'.side_weight_guard
  have hReSum0 : ∀ s : Fin P.count, jn ≤ flagFirstIndex (P.exponent s) →
      (muMin / 2) * Rneed ≤
        ∑ l : Fin m, P.exponent s l * ((geom.determination t.sign t.band).scale l z).re := by
    intro s hs
    set νe : Space m := P.exponent s
    have hpos := P.exponent_positive s
    set hlt := later_flagFirstIndex_lt hpos
    set f : Fin m := ⟨flagFirstIndex νe, hlt⟩
    have hfBand : t.band ≤ f := Fin.le_def.mpr (by simpa [f, jn] using hs)
    have hcoord : 0 < νe f := later_flagFirstIndex_pos hpos
    have hmuLe : muMin ≤ νe f := by
      have hcount : P.count ≠ 0 := by
        have := Fin.pos s
        omega
      have hcoordEq : coord s = νe f := by
        simp [coord, νe, f, hlt]
      rw [← hcoordEq]
      unfold muMin
      rw [dif_neg hcount]
      rw [Finset.inf'_le_iff]
      exact ⟨s, Finset.mem_univ s, le_rfl⟩
    have hReF : Rneed ≤ ((geom.determination t.sign t.band).scale f z).re := hReGe f hfBand
    rw [later_sum_from_first νe hpos (fun l => ((geom.determination t.sign t.band).scale l z).re)]
    by_cases hcur : f.val = jn
    · have hratio : ∑ l : Fin m, |if l = f then (0 : ℝ) else νe l / νe f| ≤ P.sideWeight / 4 := by
        have hleS := FlagPresentation.le_sideWeight P s hlt
        have hsumId : ∑ l : Fin m, |if l = (⟨flagFirstIndex νe, hlt⟩ : Fin m) then 0
            else νe l / νe ⟨flagFirstIndex νe, hlt⟩| =
            ∑ l : Fin m, |if l = f then 0 else νe l / νe f| := by
          simp [f, hlt]
        have hleS' : 2 + 4 * ∑ l : Fin m, |if l = f then (0 : ℝ) else νe l / νe f| ≤
            P.sideWeight := by simpa [f, hlt] using hleS
        set S := ∑ l : Fin m, |if l = f then (0 : ℝ) else νe l / νe f|
        have h4 : 4 * S ≤ P.sideWeight := by
          calc 4 * S = (2 + 4 * S) - 2 := by ring
            _ ≤ P.sideWeight - 2 := sub_le_sub_right hleS' _
            _ ≤ P.sideWeight := sub_le_self _ (by norm_num)
        exact (le_div_iff₀ (by norm_num : (0 : ℝ) < 4)).mpr (by rw [mul_comm]; exact h4)
      have htailAbs : ∑ l ∈ Finset.univ.filter (fun l : Fin m => f.val < l.val), |νe l| =
          νe f * ∑ l : Fin m, |if l = f then (0 : ℝ) else νe l / νe f| := by
        simpa [νe, f, hlt] using later_tail_abs νe hpos
      have htailMass : ∑ l ∈ Finset.univ.filter (fun l : Fin m => f.val < l.val), |νe l| ≤
          νe f * (P.sideWeight / 4) := by
        rw [htailAbs]
        exact mul_le_mul_of_nonneg_left hratio hcoord.le
      have htailRe : ∑ l ∈ Finset.univ.filter (fun l : Fin m => f.val < l.val),
          νe l * ((geom.determination t.sign t.band).scale l z).re ≥
          -(νe f * Rej / 4) := by
        have hle : ∑ l ∈ Finset.univ.filter (fun l : Fin m => f.val < l.val),
            |νe l| * ((geom.determination t.sign t.band).scale l z).re ≤
            (∑ l ∈ Finset.univ.filter (fun l : Fin m => f.val < l.val), |νe l|) * Splus := by
          have hpt : ∀ l ∈ Finset.univ.filter (fun l : Fin m => f.val < l.val),
              ((geom.determination t.sign t.band).scale l z).re ≤ Splus := by
            intro l hl
            have hlt : t.band < l := by
              apply Fin.lt_def.mpr
              have hfv : f.val < l.val := (Finset.mem_filter.mp hl).2
              rw [hcur] at hfv
              dsimp [jn] at hfv
              exact hfv
            exact Finset.single_le_sum
              (fun q hq => le_trans hRneed0 (hReGe q (Finset.mem_filter.mp hq).2.le))
              (Finset.mem_filter.mpr ⟨Finset.mem_univ l, hlt⟩)
          refine (Finset.sum_le_sum fun l hl =>
            mul_le_mul_of_nonneg_left (hpt l hl) (abs_nonneg _)).trans ?_
          rw [← Finset.sum_mul]
        have habsTail : ∑ l ∈ Finset.univ.filter (fun l : Fin m => f.val < l.val),
            νe l * ((geom.determination t.sign t.band).scale l z).re ≥
            -∑ l ∈ Finset.univ.filter (fun l : Fin m => f.val < l.val),
              |νe l| * ((geom.determination t.sign t.band).scale l z).re := by
          have hterm : ∀ l ∈ Finset.univ.filter (fun l : Fin m => f.val < l.val),
              -( |νe l| * ((geom.determination t.sign t.band).scale l z).re) ≤
                νe l * ((geom.determination t.sign t.band).scale l z).re := by
            intro l hl
            have hRe0 : 0 ≤ ((geom.determination t.sign t.band).scale l z).re := by
              have hlt : t.band < l := by
                apply Fin.lt_def.mpr
                have hfv : f.val < l.val := (Finset.mem_filter.mp hl).2
                rw [hcur] at hfv
                dsimp [jn] at hfv
                exact hfv
              exact le_trans hRneed0 (hReGe l hlt.le)
            have habsν : -|νe l| ≤ νe l := neg_abs_le _
            have hmul := mul_le_mul_of_nonneg_right habsν hRe0
            rw [neg_mul] at hmul
            exact hmul
          have hsum := Finset.sum_le_sum hterm
          simpa [Finset.sum_neg_distrib] using hsum
        have hprod : (∑ l ∈ Finset.univ.filter (fun l : Fin m => f.val < l.val), |νe l|) * Splus ≤
            νe f * Rej / 4 := by
          have hS : Splus * geom.sideWeight ≤ Rej := by
            have := (le_div_iff₀ geom.sideWeight_positive).mp hSplusLe
            linarith
          calc (∑ l ∈ Finset.univ.filter (fun l : Fin m => f.val < l.val), |νe l|) * Splus
              ≤ (νe f * (P.sideWeight / 4)) * Splus :=
                mul_le_mul_of_nonneg_right htailMass hSplus0
            _ = νe f * (P.sideWeight / 4) * Splus := by ring
            _ ≤ νe f * (geom.sideWeight / 4) * Splus := by
                have hsw : P.sideWeight / 4 ≤ geom.sideWeight / 4 :=
                  div_le_div_of_nonneg_right hSide (by norm_num)
                exact mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hsw hcoord.le) hSplus0
            _ = νe f / 4 * (Splus * geom.sideWeight) := by ring
            _ ≤ νe f / 4 * Rej := mul_le_mul_of_nonneg_left hS (by positivity)
            _ = νe f * Rej / 4 := by ring
        linarith
      have hReFeq : ((geom.determination t.sign t.band).scale f z).re = Rej := by
        have hfEq : f = t.band := Fin.ext (by simpa [f, jn] using hcur)
        simp [hfEq, Rej]
      rw [hReFeq]
      have hlow : -(νe f * Rej / 4) ≤
          ∑ l ∈ Finset.univ.filter (fun l : Fin m => f.val < l.val),
            νe l * ((geom.determination t.sign t.band).scale l z).re := htailRe
      calc (muMin / 2) * Rneed ≤ (muMin / 2) * Rej :=
            mul_le_mul_of_nonneg_left hRej (div_nonneg hmu.le (by norm_num))
        _ ≤ (νe f / 2) * Rej :=
            mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hmuLe (by norm_num)) hRej0
        _ ≤ νe f * Rej + (-(νe f * Rej / 4)) := by
            have hnonneg : 0 ≤ νe f * Rej := mul_nonneg hcoord.le hRej0
            calc (νe f / 2) * Rej = (1 / 2) * (νe f * Rej) := by ring
              _ ≤ (3 / 4) * (νe f * Rej) :=
                  mul_le_mul_of_nonneg_right (by norm_num) hnonneg
              _ = νe f * Rej + (-(νe f * Rej / 4)) := by ring
        _ ≤ νe f * Rej + ∑ l ∈ Finset.univ.filter (fun l : Fin m => f.val < l.val),
              νe l * ((geom.determination t.sign t.band).scale l z).re :=
            add_le_add_right hlow _
    · have hgt : jn < f.val := by
        have hle : jn ≤ f.val := by simpa [f, jn] using hs
        omega
      have htailRe : ∑ l ∈ Finset.univ.filter (fun l : Fin m => f.val < l.val),
          νe l * ((geom.determination t.sign t.band).scale l z).re ≥
          -(mass * geom.error.value z.re *
            ((geom.determination t.sign t.band).scale f z).re) := by
        have hterm : ∀ l ∈ Finset.univ.filter (fun l : Fin m => f.val < l.val),
            νe l * ((geom.determination t.sign t.band).scale l z).re ≥
              -(|νe l| * geom.error.value z.re *
                ((geom.determination t.sign t.band).scale f z).re) := by
          intro l hl
          have hltf : f.val < l.val := (Finset.mem_filter.mp hl).2
          have hif : t.band < f := Fin.lt_def.mpr (by simpa [f] using hgt)
          have hil : f < l := Fin.lt_def.mpr hltf
          have hratioL := geom.later_ratio t.sign t.band f l z hif hil hz
          have hRe0 : 0 ≤ ((geom.determination t.sign t.band).scale l z).re := by
            exact le_trans hRneed0 (hReGe l (hif.trans hil).le)
          have habsν : -|νe l| ≤ νe l := neg_abs_le _
          have hmul := mul_le_mul_of_nonneg_right habsν hRe0
          have hReLe : ((geom.determination t.sign t.band).scale l z).re ≤
              geom.error.value z.re * ((geom.determination t.sign t.band).scale f z).re := hratioL
          have herr0' : 0 ≤ geom.error.value z.re := geom.error.nonnegative z.re
          have hReF0 : 0 ≤ ((geom.determination t.sign t.band).scale f z).re :=
            le_trans hRneed0 hReF
          calc -(|νe l| * geom.error.value z.re *
                ((geom.determination t.sign t.band).scale f z).re)
              ≤ -(|νe l| * ((geom.determination t.sign t.band).scale l z).re) := by
                refine neg_le_neg ?_
                calc |νe l| * ((geom.determination t.sign t.band).scale l z).re
                    ≤ |νe l| * (geom.error.value z.re *
                      ((geom.determination t.sign t.band).scale f z).re) :=
                      mul_le_mul_of_nonneg_left hReLe (abs_nonneg _)
                  _ = |νe l| * geom.error.value z.re *
                      ((geom.determination t.sign t.band).scale f z).re := by ring
            _ ≤ νe l * ((geom.determination t.sign t.band).scale l z).re := by
                rw [neg_mul] at hmul
                exact hmul
        have hsum := Finset.sum_le_sum fun l hl => hterm l hl
        have hmass1 : ∑ l ∈ Finset.univ.filter (fun l : Fin m => f.val < l.val), |νe l| ≤ mass := by
          have hsub : Finset.univ.filter (fun l : Fin m => f.val < l.val) ⊆ Finset.univ :=
            Finset.filter_subset _ _
          have hsumAbs : ∑ l ∈ Finset.univ.filter (fun l : Fin m => f.val < l.val), |νe l| ≤
              ∑ l : Fin m, |νe l| := Finset.sum_le_sum_of_subset_of_nonneg hsub
                (fun _ _ _ => abs_nonneg _)
          have hone : ∑ l : Fin m, |νe l| ≤ mass := by
            have hsingle : ∑ l : Fin m, |P.exponent s l| ≤
                ∑ r : Fin P.count, ∑ l : Fin m, |P.exponent r l| :=
              Finset.single_le_sum (f := fun r => ∑ l : Fin m, |P.exponent r l|)
                (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ s)
            have hνe : ∑ l : Fin m, |νe l| = ∑ l : Fin m, |P.exponent s l| := by
              simp [νe]
            rw [hmassP] at hsingle
            rw [hνe]
            exact hsingle
          exact le_trans hsumAbs hone
        have hnegSum : ∑ l ∈ Finset.univ.filter (fun l : Fin m => f.val < l.val),
            |νe l| * geom.error.value z.re *
              ((geom.determination t.sign t.band).scale f z).re ≤
            mass * geom.error.value z.re *
              ((geom.determination t.sign t.band).scale f z).re := by
          rw [← Finset.sum_mul, ← Finset.sum_mul]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hmass1 (geom.error.nonnegative z.re))
            (le_trans hRneed0 hReF)
        have hsumNeg : ∑ l ∈ Finset.univ.filter (fun l : Fin m => f.val < l.val),
            -(|νe l| * geom.error.value z.re *
              ((geom.determination t.sign t.band).scale f z).re) ≤
            ∑ l ∈ Finset.univ.filter (fun l : Fin m => f.val < l.val),
              νe l * ((geom.determination t.sign t.band).scale l z).re := hsum
        have hnegId : ∑ l ∈ Finset.univ.filter (fun l : Fin m => f.val < l.val),
            -(|νe l| * geom.error.value z.re *
              ((geom.determination t.sign t.band).scale f z).re) =
            -∑ l ∈ Finset.univ.filter (fun l : Fin m => f.val < l.val),
              |νe l| * geom.error.value z.re *
                ((geom.determination t.sign t.band).scale f z).re := by
          simp [Finset.sum_neg_distrib]
        rw [hnegId] at hsumNeg
        exact le_trans (neg_le_neg hnegSum) hsumNeg
      have hcoef : muMin / 2 ≤ νe f - mass * geom.error.value z.re := by
        calc muMin / 2 = muMin - muMin / 2 := by ring
          _ ≤ muMin - mass * geom.error.value z.re := sub_le_sub_left hmassErr muMin
          _ ≤ νe f - mass * geom.error.value z.re := sub_le_sub_right hmuLe _
      have hReF0 : 0 ≤ ((geom.determination t.sign t.band).scale f z).re :=
        le_trans hRneed0 hReF
      have htailLow : -(mass * geom.error.value z.re *
            ((geom.determination t.sign t.band).scale f z).re) ≤
          ∑ l ∈ Finset.univ.filter (fun l : Fin m => f.val < l.val),
            νe l * ((geom.determination t.sign t.band).scale l z).re := htailRe
      calc (muMin / 2) * Rneed ≤
            (muMin / 2) * ((geom.determination t.sign t.band).scale f z).re :=
            mul_le_mul_of_nonneg_left hReF (div_nonneg hmu.le (by norm_num))
        _ ≤ (νe f - mass * geom.error.value z.re) *
              ((geom.determination t.sign t.band).scale f z).re :=
            mul_le_mul_of_nonneg_right hcoef hReF0
        _ = νe f * ((geom.determination t.sign t.band).scale f z).re +
              (-(mass * geom.error.value z.re *
                ((geom.determination t.sign t.band).scale f z).re)) := by ring
        _ ≤ νe f * ((geom.determination t.sign t.band).scale f z).re +
              ∑ l ∈ Finset.univ.filter (fun l : Fin m => f.val < l.val),
                νe l * ((geom.determination t.sign t.band).scale l z).re :=
            add_le_add_right htailLow _
  have habsorb : Real.exp (Acoeff + ccoeff * Lj) ≤ Kabs * Real.exp ((3 / 4) * Rej) := by
    have hG : Real.exp Lj / (T.commonBound * Real.rpow Lj (geom.sidePower + 1)) ≤ Rej := by
      have hbuf := geom.side_buffer t.sign t.band z hz
      have hnn : 0 ≤ geom.sideWeight * Splus := mul_nonneg geom.sideWeight_positive.le hSplus0
      have hleft : T'.path.scale t.band z.re /
          (geom.constant * Real.rpow Lj (geom.sidePower + 1)) ≤ Rej := by
        rw [FreePath.scale]
        have hbuf' : geom.sideWeight * Splus +
            Real.exp Lj / (geom.constant * Real.rpow Lj (geom.sidePower + 1)) ≤ Rej := by
          rw [FreePath.scale] at hbuf
          dsimp only [Splus, Lj, Rej]
          exact hbuf
        exact le_trans (le_add_of_nonneg_left hnn) hbuf'
      have hden : geom.constant * Real.rpow Lj (geom.sidePower + 1) ≤
          T.commonBound * Real.rpow Lj (geom.sidePower + 1) :=
        mul_le_mul_of_nonneg_right (T.geometry_bound i)
          (Real.rpow_nonneg (by linarith) _)
      have hdiv := div_le_div_of_nonneg_left (Real.exp_pos Lj).le
        (mul_pos geom.constant_positive
          (Real.rpow_pos_of_pos (zero_lt_one.trans hLj1) (geom.sidePower + 1))) hden
      rw [FreePath.scale] at hleft
      exact (hdiv.trans hleft)
    exact habsorb Lj Rej geom.sidePower (le_trans hT₀Tabs hLj)
      (le_trans (by norm_num : (0 : ℝ) ≤ 2) geom.sidePower_lower) geom.sidePower_upper hG
  let theta : ℝ := mass / geom.sideWeight
  let thetaNw : ℝ := theta * (Nw : ℝ)
  have htheta : thetaNw ≤ 1 / 4 := by
    have hside : (4 : ℝ) * (1 + (Nw : ℝ)) * (1 + mass) ≤ geom.sideWeight :=
      hweight.trans T'.side_weight_guard
    have hposS : 0 < geom.sideWeight := geom.sideWeight_positive
    have hprod : (Nw : ℝ) * mass ≤ (1 + (Nw : ℝ)) * (1 + mass) := by
      refine mul_le_mul ?_ ?_ hmass0 ?_
      · exact le_add_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1)
      · exact le_add_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1)
      · exact add_nonneg (by norm_num) (Nat.cast_nonneg Nw)
    have hfour : (4 : ℝ) * ((Nw : ℝ) * mass) ≤ geom.sideWeight := by
      calc (4 : ℝ) * ((Nw : ℝ) * mass)
          ≤ (4 : ℝ) * ((1 + (Nw : ℝ)) * (1 + mass)) :=
            mul_le_mul_of_nonneg_left hprod (by norm_num)
        _ = (4 : ℝ) * (1 + (Nw : ℝ)) * (1 + mass) := by ring
        _ ≤ geom.sideWeight := hside
    dsimp only [thetaNw, theta]
    rw [div_mul_eq_mul_div, div_le_iff₀ hposS]
    rw [show (1 / 4) * geom.sideWeight = geom.sideWeight / 4 from by ring]
    rw [show mass * (Nw : ℝ) = (Nw : ℝ) * mass from by ring]
    refine (le_div_iff₀ (by norm_num : (0 : ℝ) < 4)).mpr ?_
    calc (Nw : ℝ) * mass * 4 = (4 : ℝ) * ((Nw : ℝ) * mass) := by ring
      _ ≤ geom.sideWeight := hfour
  let Wscale : ℝ := Real.exp (Lj + 1)
  have hWscale : 1 ≤ Wscale := by
    dsimp [Wscale]
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr
      (add_nonneg (le_trans (by norm_num : (0 : ℝ) ≤ 1) hLj1.le) (by norm_num))
  let Rball : ℝ := rho / (Cmot * Wscale) ^ (m + 1)
  have hRball : 0 < Rball := by
    dsimp [Rball]
    positivity
  have hRballRho : Rball ≤ rho := by
    dsimp [Rball]
    rw [div_le_iff₀ (by positivity)]
    have hmul1 : 1 ≤ Cmot * Wscale := by
      calc (1 : ℝ) = 1 * 1 := by ring
        _ ≤ Cmot * Wscale := mul_le_mul hCmot hWscale (by norm_num)
          (le_trans (by norm_num : (0 : ℝ) ≤ 1) hCmot)
    exact le_mul_of_one_le_right hrho.le (one_le_pow₀ hmul1)
  have hRball1 : Rball ≤ 1 := hRballRho.trans hrho1
  have hrhoLeZ : rho ≤ rhoZ := le_trans hrhoHalf (half_le_self hrhoZ.le)
  let δ : ℝ := Rball / ((nmax : ℝ) + 1)
  have hδ : 0 < δ := by
    dsimp [δ]
    positivity
  let Wshift : ℝ := max 1 (Cshift * Real.exp (theta * Rej))
  let Mball : ℝ := Cpre * Real.exp (thetaNw * Rej) * Real.exp (-cut * (Rej - rho))
  have hMball0 : 0 ≤ Mball := by
    dsimp [Mball]
    exact mul_nonneg (mul_nonneg hCpre (Real.exp_pos _).le) (Real.exp_pos _).le
  have hnear : ∀ y ∈ Metric.ball x0 Rball, ‖g y‖ ≤ Mball := by
    intro y hy
    have hdist : ‖y - x0‖ < Rball := by
      simpa [dist_eq_norm] using (Metric.mem_ball.mp hy)
    have hWarg : ∀ l, t.band ≤ l → ‖flagScales X.extension x0 l‖ ≤ Wscale := by
      intro l hl
      rw [later_flagScales_extension, hscaleEq]
      exact hscales l hl
    have hmot := hmotion t.band Wscale rho hWscale hrho hrho1 x0 y hordBall hWarg
      (by
        dsimp [Rball, Wscale] at hdist
        exact hdist)
    rcases hmot with ⟨hdom, hball32, _, _, hsc⟩
    have hclosed : complexOrdinaryPart y ∈
        Metric.closedBall (fun q => (b q : ℂ)) (2 * X.radius) := by
      have hlt := Metric.mem_ball.mp hball32
      have h32 : (3 / 2) * X.radius ≤ 2 * X.radius := by linarith [X.radius_pos]
      exact Metric.mem_closedBall.mpr (le_trans (le_of_lt hlt) h32)
    have hfacY : ∀ s, ‖P.factor s (complexOrdinaryPart y)‖ ≤ Kf := by
      intro s
      have hpresF : ‖(X.pres nu hν).factor s (complexOrdinaryPart y)‖ ≤ Kf := hKf _ hclosed _
      simpa [P, MixedChargeChart.widePres] using hpresF
    have hmove : ∀ l : Fin m, jn ≤ l.val →
        ‖flagScales X.baseExtension y l - flagScales X.baseExtension x0 l‖ ≤ rho := by
      intro l hl
      have hfin : t.band ≤ l := Fin.le_def.mpr hl
      simpa [later_flagScales_extension] using hsc l hfin
    have hzeroν : ∀ s : Fin P.count, jn ≤ flagFirstIndex (P.exponent s) →
        ∀ l : Fin m, l.val < jn → P.exponent s l = 0 := by
      intro s hs l hl
      exact later_flagFirstIndex_zero_before l.isLt (lt_of_lt_of_le hl hs)
    have hargY : ∀ s, jn ≤ flagFirstIndex (P.exponent s) → ‖P.argument s y‖ ≤ rho / 4 := by
      intro s hs
      have hmass1 : ∑ l : Fin m, |P.exponent s l| ≤ mass := by
        have hsingle : ∑ l : Fin m, |P.exponent s l| ≤
            ∑ r : Fin P.count, ∑ l : Fin m, |P.exponent r l| :=
          Finset.single_le_sum (f := fun r => ∑ l : Fin m, |P.exponent r l|)
            (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ s)
        rw [hmassP] at hsingle
        exact hsingle
      have hpert := later_real_perturb jn mass rho (fun l => P.exponent s l)
        (fun l => flagScales X.baseExtension x0 l) (fun l => flagScales X.baseExtension y l)
        hmass1 hrho.le (hzeroν s hs) hmove
      have hbase : (muMin / 2) * Rneed ≤
          ∑ l : Fin m, P.exponent s l * (flagScales X.baseExtension x0 l).re := by
        simpa [hscaleEq] using hReSum0 s hs
      have hlower : logTerm ≤ ∑ l : Fin m, P.exponent s l * (flagScales X.baseExtension y l).re := by
        have hsub : |∑ l : Fin m, P.exponent s l *
            ((flagScales X.baseExtension y l).re - (flagScales X.baseExtension x0 l).re)| ≤
            mass * rho := hpert
        have hdiff : ∑ l : Fin m, P.exponent s l * (flagScales X.baseExtension y l).re ≥
            ∑ l : Fin m, P.exponent s l * (flagScales X.baseExtension x0 l).re - mass * rho := by
          have hsplit : ∑ l : Fin m, P.exponent s l *
              ((flagScales X.baseExtension y l).re - (flagScales X.baseExtension x0 l).re) =
              ∑ l : Fin m, P.exponent s l * (flagScales X.baseExtension y l).re -
                ∑ l : Fin m, P.exponent s l * (flagScales X.baseExtension x0 l).re := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun _ _ => ?_
            ring
          linarith [abs_le.mp (hsplit ▸ hsub)]
        linarith [hRneedClear]
      exact later_argument_small_of_real P s y Kf rho logTerm hKf0 hlogSmall (hfacY s) hlower
    have hptLe : ∀ s, ‖(P.pointAt (jn + 1) y).1 s‖ ≤ rho / 4 := by
      intro s
      rw [later_pointAt_coord]
      by_cases hE : P.Early (jn + 1) s
      · simp [hE, norm_zero]
        exact div_nonneg hrho.le (by norm_num)
      · simp only [hE, if_false]
        apply hargY s
        dsimp [FlagPresentation.Early] at hE
        omega
    have hshiftY : ∀ s, ‖P.shifted (jn + 1) s y‖ ≤ Wshift := by
      intro s
      rw [FlagPresentation.shifted, norm_mul]
      have htail0 : -(theta * Rej) - mass * rho ≤
          ∑ l : Fin m, if jn + 1 ≤ l.val then P.exponent s l * (flagScales X.baseExtension y l).re
            else 0 := by
        have hcenter : -(theta * Rej) ≤ ∑ l : Fin m,
            if jn + 1 ≤ l.val then P.exponent s l * (flagScales X.baseExtension x0 l).re else 0 := by
          have hsumLe : (∑ l : Fin m, if jn + 1 ≤ l.val then
              |P.exponent s l| * (flagScales X.baseExtension x0 l).re else 0) ≤
              (∑ l : Fin m, |P.exponent s l|) * (Rej / geom.sideWeight) := by
            have hpt : ∀ l : Fin m, (if jn + 1 ≤ l.val then
                |P.exponent s l| * (flagScales X.baseExtension x0 l).re else 0) ≤
                |P.exponent s l| * Splus := by
              intro l
              by_cases hl : jn + 1 ≤ l.val
              · simp only [hl, if_true]
                have hlt : t.band < l := Fin.lt_def.mpr (by omega)
                have hRe0 : 0 ≤ (flagScales X.baseExtension x0 l).re := by
                  rw [hscaleEq]
                  exact le_trans hRneed0 (hReGe l hlt.le)
                have hleS : (flagScales X.baseExtension x0 l).re ≤ Splus := by
                  rw [hscaleEq]
                  exact Finset.single_le_sum
                    (fun q hq => le_trans hRneed0 (hReGe q (Finset.mem_filter.mp hq).2.le))
                    (Finset.mem_filter.mpr ⟨Finset.mem_univ l, hlt⟩)
                exact mul_le_mul_of_nonneg_left hleS (abs_nonneg _)
              · simp [hl]
                exact mul_nonneg (abs_nonneg _) hSplus0
            refine (Finset.sum_le_sum fun l _ => hpt l).trans ?_
            rw [← Finset.sum_mul]
            exact mul_le_mul_of_nonneg_left hSplusLe
              (Finset.sum_nonneg fun _ _ => abs_nonneg _)
          have hneg : (-(∑ l : Fin m, if jn + 1 ≤ l.val then
                |P.exponent s l| * (flagScales X.baseExtension x0 l).re else 0)) ≤
              (∑ l : Fin m, if jn + 1 ≤ l.val then
                P.exponent s l * (flagScales X.baseExtension x0 l).re else 0) := by
            have hterm : ∀ l ∈ Finset.univ, -(if jn + 1 ≤ l.val then
                |P.exponent s l| * (flagScales X.baseExtension x0 l).re else 0) ≤
                (if jn + 1 ≤ l.val then
                  P.exponent s l * (flagScales X.baseExtension x0 l).re else 0) := by
              intro l _
              by_cases hl : jn + 1 ≤ l.val
              · simp only [hl, if_true]
                have hRe0 : 0 ≤ (flagScales X.baseExtension x0 l).re := by
                  rw [hscaleEq]
                  exact le_trans hRneed0 (hReGe l (Fin.lt_def.mpr (by omega)).le)
                have hmul := mul_le_mul_of_nonneg_right (neg_abs_le (P.exponent s l)) hRe0
                rw [neg_mul] at hmul
                exact hmul
              · simp [hl]
            simpa [Finset.sum_neg_distrib] using Finset.sum_le_sum hterm
          have hmass1 : ∑ l : Fin m, |P.exponent s l| ≤ mass := by
            have hsingle : ∑ l : Fin m, |P.exponent s l| ≤
                ∑ r : Fin P.count, ∑ l : Fin m, |P.exponent r l| :=
              Finset.single_le_sum (f := fun r => ∑ l : Fin m, |P.exponent r l|)
                (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ s)
            rw [hmassP] at hsingle
            exact hsingle
          have hprod : (∑ l : Fin m, |P.exponent s l|) * (Rej / geom.sideWeight) ≤
              theta * Rej := by
            dsimp [theta]
            calc (∑ l : Fin m, |P.exponent s l|) * (Rej / geom.sideWeight)
                ≤ mass * (Rej / geom.sideWeight) :=
                  mul_le_mul_of_nonneg_right hmass1 (div_nonneg hRej0 geom.sideWeight_positive.le)
              _ = (mass / geom.sideWeight) * Rej := by
                  rw [mul_comm mass (Rej / geom.sideWeight), div_mul_eq_mul_div,
                    mul_comm Rej mass, ← div_mul_eq_mul_div]
              _ = theta * Rej := by
                  dsimp [theta]
          calc -(theta * Rej)
              ≤ -((∑ l : Fin m, |P.exponent s l|) * (Rej / geom.sideWeight)) :=
                neg_le_neg hprod
            _ ≤ (-(∑ l : Fin m, if jn + 1 ≤ l.val then
                |P.exponent s l| * (flagScales X.baseExtension x0 l).re else 0)) :=
                neg_le_neg hsumLe
            _ ≤ ∑ l : Fin m, if jn + 1 ≤ l.val then
                P.exponent s l * (flagScales X.baseExtension x0 l).re else 0 := hneg
        have hpartial : |∑ l : Fin m, (if jn + 1 ≤ l.val then
            P.exponent s l * ((flagScales X.baseExtension y l).re -
              (flagScales X.baseExtension x0 l).re) else 0)| ≤ mass * rho := by
          have habs := Finset.abs_sum_le_sum_abs (fun l : Fin m =>
            if jn + 1 ≤ l.val then P.exponent s l * ((flagScales X.baseExtension y l).re -
              (flagScales X.baseExtension x0 l).re) else 0) Finset.univ
          refine habs.trans ?_
          have hterm : ∀ l : Fin m, |if jn + 1 ≤ l.val then
              P.exponent s l * ((flagScales X.baseExtension y l).re -
                (flagScales X.baseExtension x0 l).re) else 0| ≤ |P.exponent s l| * rho := by
            intro l
            by_cases hl : jn + 1 ≤ l.val
            · simp only [hl, if_true, abs_mul]
              have hre : |(flagScales X.baseExtension y l).re -
                  (flagScales X.baseExtension x0 l).re| ≤
                  ‖flagScales X.baseExtension y l - flagScales X.baseExtension x0 l‖ := by
                rw [← Complex.sub_re]
                exact Complex.abs_re_le_norm (flagScales X.baseExtension y l -
                  flagScales X.baseExtension x0 l)
              exact mul_le_mul_of_nonneg_left (hre.trans (hmove l (le_trans (Nat.le_succ jn) hl)))
                (abs_nonneg _)
            · simp [hl]
              exact mul_nonneg (abs_nonneg _) hrho.le
          refine (Finset.sum_le_sum fun l _ => hterm l).trans ?_
          rw [← Finset.sum_mul]
          exact mul_le_mul_of_nonneg_right
            (by
              have hsingle : ∑ l : Fin m, |P.exponent s l| ≤
                  ∑ r : Fin P.count, ∑ l : Fin m, |P.exponent r l| :=
                Finset.single_le_sum (f := fun r => ∑ l : Fin m, |P.exponent r l|)
                  (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ s)
              rw [hmassP] at hsingle
              exact hsingle) hrho.le
        have hsplit : (∑ l : Fin m, if jn + 1 ≤ l.val then
            P.exponent s l * (flagScales X.baseExtension y l).re else 0) =
            (∑ l : Fin m, if jn + 1 ≤ l.val then
              P.exponent s l * (flagScales X.baseExtension x0 l).re else 0) +
            (∑ l : Fin m, if jn + 1 ≤ l.val then
              P.exponent s l * ((flagScales X.baseExtension y l).re -
                (flagScales X.baseExtension x0 l).re) else 0) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun l _ => ?_
          by_cases hl : jn + 1 ≤ l.val
          · simp only [hl, if_true]
            ring
          · simp [hl]
        have hdiff : -(mass * rho) ≤ ∑ l : Fin m, if jn + 1 ≤ l.val then
            P.exponent s l * ((flagScales X.baseExtension y l).re -
              (flagScales X.baseExtension x0 l).re) else 0 := (abs_le.mp hpartial).1
        rw [hsplit, sub_eq_add_neg]
        exact add_le_add hcenter hdiff
      have hsh : ‖flagShiftFrom X.baseExtension (jn + 1) (P.exponent s) y‖ ≤
          Real.exp (mass * rho) * Real.exp (theta * Rej) := by
        rw [later_shift_norm]
        have hsum : -(theta * Rej) - mass * rho ≤
            ∑ l : Fin m, if jn + 1 ≤ l.val then
              P.exponent s l * (flagScales X.baseExtension y l).re else 0 := htail0
        have hexp : Real.exp (-∑ l : Fin m, if jn + 1 ≤ l.val then
            P.exponent s l * (flagScales X.baseExtension y l).re else 0) ≤
            Real.exp (-((-(theta * Rej) - mass * rho))) := by
          exact Real.exp_le_exp.mpr (neg_le_neg hsum)
        have hrew : -((-(theta * Rej) - mass * rho)) = theta * Rej + mass * rho := by ring
        rw [hrew, Real.exp_add, mul_comm] at hexp
        exact hexp
      have hmul : ‖flagShiftFrom X.baseExtension (jn + 1) (P.exponent s) y‖ *
          ‖P.factor s (complexOrdinaryPart y)‖ ≤
          (Real.exp (mass * rho) * Real.exp (theta * Rej)) * Kf :=
        mul_le_mul hsh (hfacY s) (norm_nonneg _)
          (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
      have hW : Kf * Real.exp (mass * rho) * Real.exp (theta * Rej) ≤ Wshift := by
        dsimp [Wshift, Cshift]
        exact le_max_right _ _
      calc ‖flagShiftFrom X.baseExtension (jn + 1) (P.exponent s) y‖ *
            ‖P.factor s (complexOrdinaryPart y)‖
          ≤ (Real.exp (mass * rho) * Real.exp (theta * Rej)) * Kf := hmul
        _ = Kf * (Real.exp (mass * rho) * Real.exp (theta * Rej)) := by rw [mul_comm]
        _ = Kf * Real.exp (mass * rho) * Real.exp (theta * Rej) := by rw [mul_assoc]
        _ ≤ Wshift := hW
    have hpoly : ∀ u : (Fin P.count → ℂ) × ComplexSpace n,
        u.2 = (P.pointAt (jn + 1) y).2 →
        (∀ s, ‖u.1 s - (P.pointAt (jn + 1) y).1 s‖ ≤ rho) →
        u ∈ P.room ∧ ‖P.value u‖ ≤ MZ := by
      intro u hu2 hu1
      have hyn : ∀ s, ‖u.1 s‖ ≤ (5 / 4) * rho := by
        intro s
        have htri : ‖u.1 s‖ ≤ ‖u.1 s - (P.pointAt (jn + 1) y).1 s‖ +
            ‖(P.pointAt (jn + 1) y).1 s‖ := by
          simpa [sub_add_cancel] using norm_add_le (u.1 s - (P.pointAt (jn + 1) y).1 s)
            ((P.pointAt (jn + 1) y).1 s)
        have hsum : ‖u.1 s - (P.pointAt (jn + 1) y).1 s‖ + ‖(P.pointAt (jn + 1) y).1 s‖ ≤
            rho + rho / 4 := by linarith [hu1 s, hptLe s]
        have hrew : rho + rho / 4 = (5 / 4) * rho := by ring
        linarith
      have hord : ‖u.2 - complexOrdinaryPart x0‖ ≤ rhoZ := by
        rw [hu2, later_pointAt_ordinary]
        have hlip := later_norm_ordinary_sub_le y x0
        have hlt : ‖complexOrdinaryPart y - complexOrdinaryPart x0‖ < Rball :=
          lt_of_le_of_lt hlip hdist
        exact le_of_lt (lt_of_lt_of_le hlt (le_trans hRballRho hrhoLeZ))
      have hsec := hzero (complexOrdinaryPart x0) hbox u
        (fun s => le_trans (hyn s) hfive) hord
      exact hsec
    have hW1 : 1 ≤ Wshift := le_max_left _ _
    have hbound := htrans P.value P.analytic terms hcut_terms hcover y MZ rho Wshift
      hrho hrho1 hW1 hpoly (by
        intro s hs
        have hidx : jn ≤ flagFirstIndex (P.exponent s) := by
          dsimp [FlagPresentation.Current] at hs
          omega
        exact hargY s hidx) hshiftY
    have hextract (l : ℕ) (hl : l ≤ m) (β : Space l) :
        (P.withValue P.value P.analytic).extract l hl β y = P.extract l hl β y := by
      rfl
    have hnorm : ‖g y‖ ≤ Cst * MZ * (Wshift / rho) ^ Nw *
        ∑ p ∈ dropped, ‖Complex.exp (-(P.nodeExponent jn hjn (p.1 + p.2) : ℂ) *
          flagScales X.baseExtension y t.band)‖ := by
      simpa [g, hextract, Nw, dropped, jn] using hbound
    have hdropExp : ∑ p ∈ dropped, ‖Complex.exp (-(P.nodeExponent jn hjn (p.1 + p.2) : ℂ) *
        flagScales X.baseExtension y t.band)‖ ≤
        (cardN : ℝ) * Real.exp (-cut * (Rej - rho)) := by
      have hReY : Rej - rho ≤ (flagScales X.baseExtension y t.band).re := by
        have hmoveB := hmove t.band le_rfl
        have hre : |(flagScales X.baseExtension y t.band).re -
            (flagScales X.baseExtension x0 t.band).re| ≤ rho :=
          le_trans (by simpa [Complex.sub_re] using
            Complex.abs_re_le_norm (flagScales X.baseExtension y t.band -
              flagScales X.baseExtension x0 t.band)) hmoveB
        rw [hscaleEq] at hre
        rw [sub_eq_add_neg, add_comm]
        exact (le_sub_iff_add_le).mp (abs_le.mp hre).1
      have hnn : 0 ≤ (flagScales X.baseExtension y t.band).re := by linarith [hRej, hRneedRho]
      have hpoint : ∀ p ∈ dropped,
          ‖Complex.exp (-(P.nodeExponent jn hjn (p.1 + p.2) : ℂ) *
            flagScales X.baseExtension y t.band)‖ ≤
            Real.exp (-cut * (Rej - rho)) := by
        intro p hp
        have hnode : cut ≤ P.nodeExponent jn hjn (p.1 + p.2) := hdrop p hp
        have hmul : cut * (Rej - rho) ≤ P.nodeExponent jn hjn (p.1 + p.2) *
            (flagScales X.baseExtension y t.band).re := by
          have hcut0 : 0 ≤ cut := by dsimp [cut]; positivity
          calc cut * (Rej - rho) ≤ cut * (flagScales X.baseExtension y t.band).re :=
                mul_le_mul_of_nonneg_left hReY hcut0
            _ ≤ P.nodeExponent jn hjn (p.1 + p.2) *
                (flagScales X.baseExtension y t.band).re :=
                mul_le_mul_of_nonneg_right hnode hnn
        rw [later_exp_neg_mul_norm]
        exact Real.exp_le_exp.mpr (by linarith)
      exact (Finset.sum_le_sum hpoint).trans (le_of_eq (by
        dsimp [cardN]
        rw [Finset.sum_const, nsmul_eq_mul]))
    have hpow := later_shift_power_le Cshift theta Rej rho Nw hrho
      (mul_nonneg (div_nonneg hmass0 geom.sideWeight_positive.le) hRej0)
    have hWpow : (Wshift / rho) ^ Nw ≤ (max 1 Cshift / rho) ^ Nw *
        Real.exp (thetaNw * Rej) := by
      dsimp [Wshift, thetaNw]
      exact hpow
    have hnonnegW : 0 ≤ (Wshift / rho) ^ Nw := by positivity
    calc ‖g y‖ ≤ Cst * MZ * (Wshift / rho) ^ Nw *
          ∑ p ∈ dropped, ‖Complex.exp (-(P.nodeExponent jn hjn (p.1 + p.2) : ℂ) *
            flagScales X.baseExtension y t.band)‖ := hnorm
      _ ≤ Cst * MZ * (Wshift / rho) ^ Nw * ((cardN : ℝ) * Real.exp (-cut * (Rej - rho))) := by
          exact mul_le_mul_of_nonneg_left hdropExp (by positivity)
      _ ≤ Cst * MZ * ((max 1 Cshift / rho) ^ Nw * Real.exp (thetaNw * Rej)) *
            ((cardN : ℝ) * Real.exp (-cut * (Rej - rho))) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hWpow (mul_nonneg hCst0 hMZ))
            (mul_nonneg (Nat.cast_nonneg cardN) (Real.exp_pos _).le)
      _ = Mball := by
          dsimp [Mball, Cpre]
          rw [← mul_assoc (Cst * MZ) ((max 1 Cshift / rho) ^ Nw)
            (Real.exp (thetaNw * Rej))]
          rw [← mul_assoc (((Cst * MZ) * (max 1 Cshift / rho) ^ Nw) *
              Real.exp (thetaNw * Rej)) ((cardN : ℝ))
            (Real.exp (-cut * (Rej - rho)))]
          rw [mul_assoc ((Cst * MZ) * (max 1 Cshift / rho) ^ Nw)
            (Real.exp (thetaNw * Rej)) (cardN : ℝ)]
          rw [mul_comm (Real.exp (thetaNw * Rej)) (cardN : ℝ)]
          rw [← mul_assoc ((Cst * MZ) * (max 1 Cshift / rho) ^ Nw) (cardN : ℝ)
            (Real.exp (thetaNw * Rej))]
  have hana : AnalyticOnNhd ℂ g (Metric.ball x0 Rball) := by
    intro y hy
    have hyB : y ∈ Metric.ball x0 Rball := hy
    have hdist : ‖y - x0‖ < Rball := by simpa [dist_eq_norm] using Metric.mem_ball.mp hyB
    have hWarg : ∀ l, t.band ≤ l → ‖flagScales X.extension x0 l‖ ≤ Wscale := by
      intro l hl
      rw [later_flagScales_extension, hscaleEq]
      exact hscales l hl
    have hmot := hmotion t.band Wscale rho hWscale hrho hrho1 x0 y hordBall hWarg
      (by
        dsimp [Rball] at hdist
        exact hdist)
    rcases hmot with ⟨hdom, hball32, _, _, hsc⟩
    have hordEq : P.ordinaryDomain = X.baseData.ordinaryDomain := by
      simpa [P, MixedChargeChart.widePres] using X.pres_ordinary nu hν
    have hordP : complexOrdinaryPart y ∈ P.ordinaryDomain := by simpa [hordEq] using hdom
    have hbase : complexOrdinaryPart y ∈ X.baseExtension.domain :=
      P.ordinaryDomain_chart hordP
    have hptSmall : ∀ s, ‖(P.pointAt (jn + 1) y).1 s‖ ≤ rho / 4 ∧
        ‖(P.pointAt jn y).1 s - (P.pointAt (jn + 1) y).1 s‖ ≤ rho := by
      intro s
      have harg : jn ≤ flagFirstIndex (P.exponent s) → ‖P.argument s y‖ ≤ rho / 4 := by
        intro hs
        have hclosed : complexOrdinaryPart y ∈
            Metric.closedBall (fun q => (b q : ℂ)) (2 * X.radius) := by
          have hlt := Metric.mem_ball.mp hball32
          have h32 : (3 / 2) * X.radius ≤ 2 * X.radius := by linarith [X.radius_pos]
          exact Metric.mem_closedBall.mpr (le_trans (le_of_lt hlt) h32)
        have hfac : ‖P.factor s (complexOrdinaryPart y)‖ ≤ Kf := by
          simpa [P, MixedChargeChart.widePres] using hKf _ hclosed s
        have hmass1 : ∑ l : Fin m, |P.exponent s l| ≤ mass := by
          have hsingle : ∑ l : Fin m, |P.exponent s l| ≤
              ∑ r : Fin P.count, ∑ l : Fin m, |P.exponent r l| :=
            Finset.single_le_sum (f := fun r => ∑ l : Fin m, |P.exponent r l|)
              (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ s)
          rw [hmassP] at hsingle
          exact hsingle
        have hmove : ∀ l : Fin m, jn ≤ l.val →
            ‖flagScales X.baseExtension y l - flagScales X.baseExtension x0 l‖ ≤ rho := by
          intro l hl
          simpa [later_flagScales_extension] using hsc l (Fin.le_def.mpr hl)
        have hpert := later_real_perturb jn mass rho (fun l => P.exponent s l)
          (fun l => flagScales X.baseExtension x0 l) (fun l => flagScales X.baseExtension y l)
          hmass1 hrho.le
          (fun l hl => later_flagFirstIndex_zero_before l.isLt (lt_of_lt_of_le hl hs)) hmove
        have hbaseSum : (muMin / 2) * Rneed ≤
            ∑ l, P.exponent s l * (flagScales X.baseExtension x0 l).re := by
          simpa [hscaleEq] using hReSum0 s hs
        have hlower : logTerm ≤ ∑ l, P.exponent s l * (flagScales X.baseExtension y l).re := by
          have hsplit : ∑ l, P.exponent s l *
              ((flagScales X.baseExtension y l).re - (flagScales X.baseExtension x0 l).re) =
              ∑ l, P.exponent s l * (flagScales X.baseExtension y l).re -
                ∑ l, P.exponent s l * (flagScales X.baseExtension x0 l).re := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun _ _ => ?_
            ring
          linarith [abs_le.mp (hsplit ▸ hpert), hRneedClear]
        exact later_argument_small_of_real P s y Kf rho logTerm hKf0 hlogSmall hfac hlower
      rw [later_pointAt_coord, later_pointAt_coord]
      by_cases hE1 : P.Early (jn + 1) s
      · by_cases hEj : P.Early jn s
        · simp [hE1, hEj, norm_zero, sub_self]
          exact ⟨div_nonneg hrho.le (by norm_num), hrho.le⟩
        · simp only [hE1, hEj, if_true, if_false, sub_zero, norm_neg]
          have hidx : jn ≤ flagFirstIndex (P.exponent s) := by
            dsimp [FlagPresentation.Early] at hEj
            omega
          exact ⟨le_of_eq_of_le norm_zero
              (div_nonneg hrho.le (by norm_num : (0 : ℝ) ≤ 4)),
            le_trans (harg hidx) (div_le_self hrho.le (by norm_num : (1 : ℝ) ≤ 4))⟩
      · have hEj : ¬ P.Early jn s := by
          intro hEj
          exact hE1 (lt_trans hEj (Nat.lt_succ_self jn))
        simp only [hE1, hEj, if_false, sub_self, norm_zero]
        have hidx : jn ≤ flagFirstIndex (P.exponent s) := by
          dsimp [FlagPresentation.Early] at hE1
          omega
        exact ⟨harg hidx, hrho.le⟩
    have hsec1 : P.pointAt (jn + 1) y ∈ P.room := by
      have hsec := hzero (complexOrdinaryPart x0) hbox (P.pointAt (jn + 1) y)
        (fun s => le_trans (hptSmall s).1 (le_trans (by linarith : rho / 4 ≤ (5 / 4) * rho) hfive))
        (by
          rw [later_pointAt_ordinary]
          have hlip := later_norm_ordinary_sub_le y x0
          exact le_of_lt (lt_of_le_of_lt hlip (lt_of_lt_of_le hdist
            (le_trans hRballRho hrhoLeZ))))
      exact hsec.1
    have hsec0 : P.pointAt jn y ∈ P.room := by
      have hdist1 : ∀ s, ‖(P.pointAt jn y).1 s - (P.pointAt (jn + 1) y).1 s‖ ≤ rho :=
        fun s => (hptSmall s).2
      have hu : ∀ s, ‖(P.pointAt jn y).1 s‖ ≤ (5 / 4) * rho := by
        intro s
        have htri : ‖(P.pointAt jn y).1 s‖ ≤
            ‖(P.pointAt jn y).1 s - (P.pointAt (jn + 1) y).1 s‖ +
              ‖(P.pointAt (jn + 1) y).1 s‖ := by
          simpa [sub_add_cancel] using
            norm_add_le ((P.pointAt jn y).1 s - (P.pointAt (jn + 1) y).1 s)
              ((P.pointAt (jn + 1) y).1 s)
        linarith [hdist1 s, (hptSmall s).1]
      have hsec := hzero (complexOrdinaryPart x0) hbox (P.pointAt jn y)
        (fun s => le_trans (hu s) hfive)
        (by
          rw [later_pointAt_ordinary]
          have hlip := later_norm_ordinary_sub_le y x0
          exact le_of_lt (lt_of_le_of_lt hlip (lt_of_lt_of_le hdist
            (le_trans hRballRho hrhoLeZ))))
      exact hsec.1
    apply AnalyticAt.sub
    · exact P.analyticOnNhd_extract jn t.band.isLt.le t.prefixValues y ⟨hordP, hsec0⟩
    · refine Finset.analyticAt_fun_sum terms fun a ha => ?_
      apply AnalyticAt.mul
      · apply AnalyticAt.cexp
        apply AnalyticAt.mul
        · exact analyticAt_const
        · exact later_analyticOnNhd_flagScales X.baseExtension t.band y hbase
      · exact P.analyticOnNhd_extract (jn + 1) hjn (Fin.snoc t.prefixValues a) y ⟨hordP, hsec1⟩
  have hlen : word'.length ≤ nmax := Finset.le_sup hword
  have hballδ : x0 ∈ Metric.ball x0 (Rball - (word'.length : ℝ) * δ) := by
    rw [Metric.mem_ball, dist_self]
    have hprod : (word'.length : ℝ) * δ ≤ (nmax : ℝ) * δ :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hlen) hδ.le
    have hden1 : (0 : ℝ) < (nmax : ℝ) + 1 :=
      lt_of_lt_of_le zero_lt_one (le_add_of_nonneg_left (Nat.cast_nonneg nmax))
    have hfrac : (nmax : ℝ) / ((nmax : ℝ) + 1) < 1 := by
      rw [div_lt_one hden1]
      exact lt_add_of_pos_right (nmax : ℝ) zero_lt_one
    have hnmax : (nmax : ℝ) * δ < Rball := by
      calc (nmax : ℝ) * δ = (nmax : ℝ) * (Rball / ((nmax : ℝ) + 1)) := rfl
        _ = Rball * ((nmax : ℝ) / ((nmax : ℝ) + 1)) := by ring
        _ < Rball * 1 := mul_lt_mul_of_pos_left hfrac hRball
        _ = Rball := by ring
    exact sub_pos_of_lt (lt_of_le_of_lt hprod hnmax)
  have hcauchy := Hilbert16.ExactZeroCharts.complexIndependentJet_bound_of_ball
    (f := g) (x := x0) (R := Rball) (M := Mball) hana hnear word' hδ (y := x0) hballδ
  have hdivId : Mball / δ ^ word'.length =
      Mball * (((nmax : ℝ) + 1) / Rball) ^ word'.length := by
    have hδeq : δ = Rball / ((nmax : ℝ) + 1) := rfl
    rw [hδeq, div_eq_mul_inv, ← inv_pow, inv_div]
  have hbase1 : (1 : ℝ) ≤ ((nmax : ℝ) + 1) / Rball := by
    rw [one_le_div hRball]
    exact le_trans hRball1 (le_add_of_nonneg_left (Nat.cast_nonneg nmax))
  have hpowLen : (((nmax : ℝ) + 1) / Rball) ^ word'.length ≤
      (((nmax : ℝ) + 1) / Rball) ^ nmax :=
    pow_le_pow_right₀ hbase1 hlen
  have hExp : (((nmax : ℝ) + 1) / Rball) ^ nmax =
      Real.exp (Acoeff + ccoeff * Lj) := by
    have hR : Rball = rho / (Cmot * Real.exp (Lj + 1)) ^ (m + 1) := by
      simp [Rball, Wscale]
    rw [hR, later_cauchy_exp nmax rho Cmot Lj hrho hCmot]
  have hmaj := later_budget_majorant t.budget cut thetaNw rho Rej Acoeff ccoeff Lj Kabs Cpre
    rfl htheta hRej0 hKabs hCpre habsorb
  have hjet := later_complexIndependentJet_eqOn hOpen hEq word' x0 hx0
  rw [hjet]
  have hfold : Kabs * Cpre * Real.exp (cut * rho) = Kfinal := rfl
  have hMeq : Mball * Real.exp (Acoeff + ccoeff * Lj) =
      Cpre * Real.exp (thetaNw * Rej) * Real.exp (-cut * (Rej - rho)) *
        Real.exp (Acoeff + ccoeff * Lj) := rfl
  have hleft : ‖complexIndependentJet word' g x0‖ ≤
      Kfinal * Real.exp (-t.budget * Rej) :=
    later_jet_budget_chain ‖complexIndependentJet word' g x0‖ Mball δ Rball Cpre thetaNw Rej
      cut rho Acoeff ccoeff Lj Kabs Kfinal t.budget nmax word'.length hMball0 hcauchy hdivId
      hpowLen hExp hMeq hmaj hfold
  simpa [Rej] using le_trans hleft (mul_le_mul_of_nonneg_right hKnew (Real.exp_pos _).le)

/-- After the leading node the transition remainders of the charge extractions decay at the budget. -/
theorem MixedChargeChart.laterTransition_jets (X : MixedChargeChart G c₀ word A) (array : PairedArray m n b)
    (R' : PacketRequest m n k b) {ι : Type}
    (T : ControlledPacketTests F b (X.plan array R').working ι)
    (seed E' : ∀ i, PacketEvaluation ((X.jet array).toCore X.nodes_pos) (T.test i))
    (hE : ∀ i, ChartReevaluation (X.jet array) X.nodes_pos (T.test i) (seed i) (E' i))
    (t : TransitionRequest m) (ht : t ∈ (X.plan array R').working.transitions)
    (harray : array = X.array)
    (hT : T.Covers (X.plan array R').comparisons)
    (hpres : ¬ labelAbsent (X.jet array).tree t.sign ⟨t.band.castSucc, t.prefixValues⟩)
    (hj : mixedLeadNode A < t.band) :
    EventuallyInThreshold T fun K H => ∀ i word', word' ∈ (X.plan array R').working.derivatives →
      ∀ z, z ∈ ((T.test i).geometry.room t.sign t.band).fringe → H.Ready (T.test i).path z.re →
        ‖complexIndependentJet word'
            (X.transitionFun array t ((X.plan array R').truncation t ht).terms) ((T.test i).input z)‖ ≤
          K * Real.exp (-t.budget * (((T.test i).geometry.determination t.sign t.band).scale t.band z).re) := by
  classical
  by_cases hν : 0 ≤ mixedLeadCharge A t.prefixValues
  · by_cases hmem : mixedLeadCharge A t.prefixValues ∈ X.chargeSet
    · exact later_eventually_of_fringe X array R' T E' t ht harray hpres hj hν hmem
    · exact later_eventually_of_zero X array R' T t ht
        (funext fun x => later_transitionFun_of_outside X array t
          ((X.plan array R').truncation t ht).terms hpres hj hν hmem harray x)
  · exact later_eventually_of_zero X array R' T t ht
      (funext fun x => later_transitionFun_of_neg X array t
        ((X.plan array R').truncation t ht).terms hpres hj hν harray x)

end Hilbert16.MixedLayers
