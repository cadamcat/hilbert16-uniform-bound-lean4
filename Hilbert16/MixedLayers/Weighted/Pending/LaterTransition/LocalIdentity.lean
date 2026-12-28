import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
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
import Hilbert16.MixedLayers.Charge.Chart
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.Weighted.Bins
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.InnerBox
import Hilbert16.MixedLayers.Weighted.Pending.BinCover
import Hilbert16.MixedLayers.Weighted.Pending.BinWeightFar
import Hilbert16.MixedLayers.Weighted.Pending.BinWeightSupport
import Hilbert16.MixedLayers.Weighted.Pending.JetProductBound
import Hilbert16.MixedLayers.Weighted.Pending.Motion
import Hilbert16.MixedLayers.Weighted.Pending.WeightJetBound
import Hilbert16.MixedLayers.Weighted.Pending.WeightPartition
import Hilbert16.MixedLayers.Weighted.Pending.WeightedValueLocal
import Hilbert16.MixedLayers.Weighted.Plan
import Hilbert16.MixedLayers.Weighted.Raw
import Hilbert16.MixedLayers.Weighted.RawJet
import Hilbert16.MixedLayers.Weighted.TransitionDefs
import Hilbert16.OneRateLayers.ChartRestriction
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.InitialPlanUses
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.LayerRawLabels
import Hilbert16.OneRateLayers.PathSupply.Pending.RealTaylorJet
import Hilbert16.OneRateLayers.Pending.ExtractAnalytic
import Hilbert16.OneRateLayers.Pending.ExtractDomainOpen
import Hilbert16.OneRateLayers.Pending.ExtractSum
import Hilbert16.OneRateLayers.Pending.FlagScalesAnalytic
import Hilbert16.OneRateLayers.Pending.LeafComponentRoom
import Hilbert16.OneRateLayers.Pending.MatchesFinite
import Hilbert16.OneRateLayers.Pending.OrdinaryPreimageAnalytic
import Hilbert16.OneRateLayers.PlanRoom
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-!
# Local transition decomposition on bands with bins

On an open neighbourhood of a point `x₀` with positive bin modulus, the transition remainder of an
active band `t.band` with `X.lead < t.band` and `t.band.val < X.binLimit` decomposes over the active
dyadic bins `q ∈ Q ⊆ {p₀ - 1, p₀, p₀ + 1}` with `binModulus x₀ ∈ [2^{q-1}, 2^{q+1}]` into a
same-stage transition remainder `sameStageRem` and a stage-crossing difference `stageDiff`.
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

/-- The same-stage transition remainder of bin `q` at band `t.band`. -/
def MixedWeightedChart.sameStageRem (X : MixedWeightedChart word A) (array : PairedArray m n b)
    (R' : PacketRequest m n k b) (t : TransitionRequest m)
    (ht : t ∈ (X.plan array R').working.transitions)
    (hν : 0 ≤ X.charge t.prefixValues) (q : ℤ) (x : ComplexSpace (n + k)) : ℂ :=
  (X.pres (X.charge t.prefixValues) hν (bandStage X.binNode t.band.val) q).extract
      t.band.val t.band.isLt.le t.prefixValues x -
    ∑ c ∈ ((X.plan array R').truncation t ht).terms,
      Complex.exp (-(c : ℂ) * flagScales X.baseExtension x t.band) *
        (X.pres (X.charge t.prefixValues) hν (bandStage X.binNode t.band.val) q).extract
          (t.band.val + 1) t.band.isLt (Fin.snoc t.prefixValues c) x

/-- The stage-crossing child difference of bin `q` between `bandStage X.binNode t.band.val` and
`bandStage X.binNode (t.band.val + 1)`. -/
def MixedWeightedChart.stageDiff (X : MixedWeightedChart word A) (array : PairedArray m n b)
    (R' : PacketRequest m n k b) (t : TransitionRequest m)
    (ht : t ∈ (X.plan array R').working.transitions)
    (hν : 0 ≤ X.charge t.prefixValues) (q : ℤ) (x : ComplexSpace (n + k)) : ℂ :=
  ∑ c ∈ ((X.plan array R').truncation t ht).terms,
    Complex.exp (-(c : ℂ) * flagScales X.baseExtension x t.band) *
      ((X.pres (X.charge t.prefixValues) hν (bandStage X.binNode t.band.val) q).extract
          (t.band.val + 1) t.band.isLt (Fin.snoc t.prefixValues c) x -
        (X.pres (X.charge t.prefixValues) hν (bandStage X.binNode (t.band.val + 1)) q).extract
          (t.band.val + 1) t.band.isLt (Fin.snoc t.prefixValues c) x)

/-- Away from `X.binNode`, the stage does not change between `t.band.val` and `t.band.val + 1`, so
`stageDiff` vanishes identically. -/
theorem MixedWeightedChart.stageDiff_eq_zero_of_ne (X : MixedWeightedChart word A)
    (array : PairedArray m n b) (R' : PacketRequest m n k b) (t : TransitionRequest m)
    (ht : t ∈ (X.plan array R').working.transitions)
    (hν : 0 ≤ X.charge t.prefixValues) (hne : t.band ≠ X.binNode) (q : ℤ)
    (x : ComplexSpace (n + k)) :
    X.stageDiff array R' t ht hν q x = 0 := by
  have hstage : bandStage X.binNode (t.band.val + 1) = bandStage X.binNode t.band.val := by
    unfold bandStage
    have hval : t.band.val ≠ X.binNode.val := fun h => hne (Fin.ext h)
    by_cases hlt : X.binNode.val < t.band.val
    · have hlt' : X.binNode.val < t.band.val + 1 := by omega
      simp [hlt, hlt']
    · have hlt' : ¬ (X.binNode.val < t.band.val + 1) := by omega
      simp [hlt, hlt']
  unfold MixedWeightedChart.stageDiff
  rw [hstage]
  simp

/-- The sum of `sameStageRem` and `stageDiff` is the parent extraction at stage `t.band.val` minus
the retained child sum at stage `t.band.val + 1`. -/
theorem MixedWeightedChart.sameStageRem_add_stageDiff (X : MixedWeightedChart word A)
    (array : PairedArray m n b) (R' : PacketRequest m n k b) (t : TransitionRequest m)
    (ht : t ∈ (X.plan array R').working.transitions)
    (hν : 0 ≤ X.charge t.prefixValues) (q : ℤ) (x : ComplexSpace (n + k)) :
    X.sameStageRem array R' t ht hν q x + X.stageDiff array R' t ht hν q x =
      (X.pres (X.charge t.prefixValues) hν (bandStage X.binNode t.band.val) q).extract
          t.band.val t.band.isLt.le t.prefixValues x -
        ∑ c ∈ ((X.plan array R').truncation t ht).terms,
          Complex.exp (-(c : ℂ) * flagScales X.baseExtension x t.band) *
            (X.pres (X.charge t.prefixValues) hν (bandStage X.binNode (t.band.val + 1)) q).extract
              (t.band.val + 1) t.band.isLt (Fin.snoc t.prefixValues c) x := by
  unfold MixedWeightedChart.sameStageRem MixedWeightedChart.stageDiff
  simp only [mul_sub, Finset.sum_sub_distrib]
  ring

private theorem localId_lead_charge_snoc (X : MixedWeightedChart word A) (t : TransitionRequest m)
    (hj : X.lead < t.band) (c : ℝ) :
    X.charge (Fin.snoc t.prefixValues c) = X.charge t.prefixValues := by
  unfold MixedWeightedChart.charge weightedCharge
  have hlt : X.lead.val < t.band.val + 1 := by
    have := Fin.lt_def.mp hj
    omega
  rw [dif_pos hlt, dif_pos (Fin.lt_def.mp hj)]
  congr 1
  have hidx : (⟨X.lead.val, hlt⟩ : Fin (t.band.val + 1)) =
      Fin.castSucc ⟨X.lead.val, Fin.lt_def.mp hj⟩ := Fin.ext rfl
  rw [hidx, Fin.snoc_castSucc]

private theorem localId_pres_congr (X : MixedWeightedChart word A) {ν₁ ν₂ : ℝ}
    (h₁ : 0 ≤ ν₁) (h₂ : 0 ≤ ν₂) (hν : ν₁ = ν₂) (s : Bool) (p : ℤ) :
    X.pres ν₁ h₁ s p = X.pres ν₂ h₂ s p := by
  subst hν
  exact congrArg (fun h : 0 ≤ ν₁ => X.pres ν₁ h s p) (Subsingleton.elim h₁ h₂)

private theorem localId_rawPres_congr (X : MixedWeightedChart word A) {ν₁ ν₂ : ℝ}
    (h₁ : 0 ≤ ν₁) (h₂ : 0 ≤ ν₂) (hν : ν₁ = ν₂) (s : Bool) (p : ℤ) :
    X.rawPres ν₁ h₁ s p = X.rawPres ν₂ h₂ s p := by
  subst hν
  exact congrArg (fun h : 0 ≤ ν₁ => X.rawPres ν₁ h s p) (Subsingleton.elim h₁ h₂)

private theorem localId_hasDerivAt_ofRealCLM_coe :
    HasDerivAt (⇑Complex.ofRealCLM) 1 (0 : ℝ) := by
  have h2 := Complex.ofRealCLM.hasFDerivAt.hasDerivAt (x := (0 : ℝ))
  simpa [Complex.ofRealCLM_apply, Complex.ofReal_one] using h2

private theorem localId_hasDerivAt_real_line {E F' : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F'] [NormedSpace ℂ F']
    {f : E → F'} {f' : E →L[ℂ] F'} {x v : E}
    (h : HasFDerivAt f f' x) :
    HasDerivAt (fun t : ℝ => f (x + (Complex.ofRealCLM t) • v)) (f' v) 0 := by
  have hsm : HasDerivAt (fun t : ℝ => (Complex.ofRealCLM t) • v) ((1 : ℂ) • v) 0 :=
    localId_hasDerivAt_ofRealCLM_coe.smul_const v
  have hadd : HasDerivAt (fun t : ℝ => x + (Complex.ofRealCLM t) • v) ((1 : ℂ) • v) 0 :=
    hsm.const_add x
  have hxy : x = (fun t : ℝ => x + (Complex.ofRealCLM t) • v) 0 := by
    simp [Complex.ofRealCLM_apply]
  have hR : HasFDerivAt f (f'.restrictScalars ℝ) x := h.restrictScalars ℝ
  have hcomp : HasDerivAt (f ∘ fun t : ℝ => x + (Complex.ofRealCLM t) • v)
      ((f'.restrictScalars ℝ) ((1 : ℂ) • v)) 0 :=
    HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hR hadd hxy
  simpa [Function.comp_def, one_smul] using hcomp

private theorem localId_fderiv_agree_of_real_agree {n : ℕ} {c : ComplexSpace n} {r : ℝ}
    {x₀ : Space n} {M : Type*} [NormedAddCommGroup M] [NormedSpace ℂ M]
    {Φ Ψ : ComplexSpace n → M}
    {Φ' Ψ' : ComplexSpace n →L[ℂ] M}
    (hΦ : HasFDerivAt Φ Φ' (fun j => ((x₀ j : ℝ) : ℂ)))
    (hΨ : HasFDerivAt Ψ Ψ' (fun j => ((x₀ j : ℝ) : ℂ)))
    (hmem : (fun j => ((x₀ j : ℝ) : ℂ)) ∈ Metric.ball c r)
    (hagree : ∀ x : Space n, (fun j => ((x j : ℝ) : ℂ)) ∈ Metric.ball c r →
      Φ (fun j => ((x j : ℝ) : ℂ)) = Ψ (fun j => ((x j : ℝ) : ℂ))) :
    Φ' = Ψ' := by
  have hdir : ∀ i : Fin n,
      Φ' (Pi.single i 1) = Ψ' (Pi.single i 1) := by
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
      (localId_hasDerivAt_ofRealCLM_coe.smul_const _).const_add _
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
    have hag_ev : (fun t : ℝ => Φ (fun j => (((y t j : ℝ)) : ℂ))) =ᶠ[nhds (0 : ℝ)]
        (fun t : ℝ => Ψ (fun j => (((y t j : ℝ)) : ℂ))) := by
      filter_upwards [hmem_ev] with t ht
      exact hagree (y t) ht
    have hfun : (fun t : ℝ => Φ ((fun j => ((x₀ j : ℝ) : ℂ)) +
        (Complex.ofRealCLM t) • Pi.single i (1 : ℂ)))
        = (fun t : ℝ => Φ (fun j => (((y t j : ℝ)) : ℂ))) := by
      funext t
      rw [hcast t]
    have hΦline : HasDerivAt (fun t : ℝ => Φ (fun j => (((y t j : ℝ)) : ℂ)))
        (Φ' (Pi.single i 1)) 0 := by
      have h0 := localId_hasDerivAt_real_line hΦ (v := Pi.single i (1 : ℂ))
      rwa [hfun] at h0
    have hΨline : HasDerivAt (fun t : ℝ => Ψ (fun j => (((y t j : ℝ)) : ℂ)))
        (Ψ' (Pi.single i 1)) 0 := by
      have h0 := localId_hasDerivAt_real_line hΨ (v := Pi.single i (1 : ℂ))
      have hgun : (fun t : ℝ => Ψ ((fun j => ((x₀ j : ℝ) : ℂ)) +
          (Complex.ofRealCLM t) • Pi.single i (1 : ℂ)))
          = (fun t : ℝ => Ψ (fun j => (((y t j : ℝ)) : ℂ))) := by
        funext t
        rw [hcast t]
      rwa [hgun] at h0
    have hΨline' : HasDerivAt (fun t : ℝ => Φ (fun j => (((y t j : ℝ)) : ℂ)))
        (Ψ' (Pi.single i 1)) 0 :=
      hΨline.congr_of_eventuallyEq hag_ev
    exact hΦline.unique hΨline'
  have hexpand : ∀ L : ComplexSpace n →L[ℂ] M, ∀ v : ComplexSpace n,
      L v = ∑ i, (v i) • L (Pi.single i 1) := by
    intro L v
    have hb := (Pi.basisFun ℂ (Fin n)).sum_repr v
    conv_lhs => rw [← hb]
    simp only [map_sum, map_smul, Pi.basisFun_apply, Pi.basisFun_repr]
  apply ContinuousLinearMap.ext
  intro v
  rw [hexpand Φ' v, hexpand Ψ' v]
  apply Finset.sum_congr rfl
  intro i _
  rw [hdir i]

private theorem localId_iteratedFDeriv_agree_of_real_agree {n : ℕ} {c : ComplexSpace n} {r : ℝ}
    {x₀ : Space n}
    (hmem : (fun j => ((x₀ j : ℝ) : ℂ)) ∈ Metric.ball c r)
    (d : ℕ) {M : Type*} [NormedAddCommGroup M] [NormedSpace ℂ M]
    [CompleteSpace M]
    {Φ Ψ : ComplexSpace n → M}
    (hΦ : AnalyticOnNhd ℂ Φ (Metric.ball c r))
    (hΨ : AnalyticOnNhd ℂ Ψ (Metric.ball c r))
    (hag : ∀ x : Space n, (fun j => ((x j : ℝ) : ℂ)) ∈ Metric.ball c r →
      Φ (fun j => ((x j : ℝ) : ℂ)) = Ψ (fun j => ((x j : ℝ) : ℂ))) :
    iteratedFDeriv ℂ d Φ (fun j => ((x₀ j : ℝ) : ℂ)) =
      iteratedFDeriv ℂ d Ψ (fun j => ((x₀ j : ℝ) : ℂ)) := by
  revert M Φ Ψ hΦ hΨ hag
  induction d with
  | zero =>
    intro M _ _ _ Φ Ψ hΦ hΨ hag
    apply ContinuousMultilinearMap.ext
    intro m'
    rw [iteratedFDeriv_zero_apply, iteratedFDeriv_zero_apply]
    exact hag x₀ hmem
  | succ d ih =>
    intro M _ _ _ Φ Ψ hΦ hΨ hag
    have hag_deriv : ∀ x : Space n, (fun j => ((x j : ℝ) : ℂ)) ∈ Metric.ball c r →
        fderiv ℂ Φ (fun j => ((x j : ℝ) : ℂ)) =
          fderiv ℂ Ψ (fun j => ((x j : ℝ) : ℂ)) := by
      intro x hx
      exact localId_fderiv_agree_of_real_agree
        ((hΦ _ hx).differentiableAt.hasFDerivAt)
        ((hΨ _ hx).differentiableAt.hasFDerivAt)
        hx hag
    have hIH := ih (M := ComplexSpace n →L[ℂ] M)
      (Φ := fun y => fderiv ℂ Φ y) (Ψ := fun y => fderiv ℂ Ψ y)
      hΦ.fderiv hΨ.fderiv hag_deriv
    apply ContinuousMultilinearMap.ext
    intro m'
    rw [iteratedFDeriv_succ_apply_right, iteratedFDeriv_succ_apply_right, hIH]

private theorem localId_eventuallyEq_of_real_agree {n : ℕ} {c : ComplexSpace n} {r : ℝ}
    {x₀ : Space n} {Φ Ψ : ComplexSpace n → ℂ}
    (hΦan : AnalyticOnNhd ℂ Φ (Metric.ball c r))
    (hΨan : AnalyticOnNhd ℂ Ψ (Metric.ball c r))
    (hmem : (fun j => ((x₀ j : ℝ) : ℂ)) ∈ Metric.ball c r)
    (hagree : ∀ x : Space n, (fun j => ((x j : ℝ) : ℂ)) ∈ Metric.ball c r →
      Φ (fun j => ((x j : ℝ) : ℂ)) = Ψ (fun j => ((x j : ℝ) : ℂ))) :
    Φ =ᶠ[nhds (fun j => ((x₀ j : ℝ) : ℂ))] Ψ := by
  obtain ⟨_, _, hΦ⟩ := hΦan _ hmem
  obtain ⟨_, _, hΨ⟩ := hΨan _ hmem
  have eΦ : ∀ᶠ y in nhds (0 : ComplexSpace n),
      HasSum (fun n_ => ((Nat.factorial n_ : ℂ))⁻¹ •
        iteratedFDeriv ℂ n_ Φ (fun j => ((x₀ j : ℝ) : ℂ)) (fun _ => y))
        (Φ ((fun j => ((x₀ j : ℝ) : ℂ)) + y)) := by
    filter_upwards [Metric.eball_mem_nhds (0 : ComplexSpace n) hΦ.r_pos] with y hy
    exact hΦ.hasSum_iteratedFDeriv hy
  have eΨ : ∀ᶠ y in nhds (0 : ComplexSpace n),
      HasSum (fun n_ => ((Nat.factorial n_ : ℂ))⁻¹ •
        iteratedFDeriv ℂ n_ Ψ (fun j => ((x₀ j : ℝ) : ℂ)) (fun _ => y))
        (Ψ ((fun j => ((x₀ j : ℝ) : ℂ)) + y)) := by
    filter_upwards [Metric.eball_mem_nhds (0 : ComplexSpace n) hΨ.r_pos] with y hy
    exact hΨ.hasSum_iteratedFDeriv hy
  have h0 : ∀ᶠ y in nhds (0 : ComplexSpace n),
      Φ ((fun j => ((x₀ j : ℝ) : ℂ)) + y) =
        Ψ ((fun j => ((x₀ j : ℝ) : ℂ)) + y) := by
    filter_upwards [eΦ, eΨ] with y hΦy hΨy
    have hterms : ∀ n_ : ℕ, ((Nat.factorial n_ : ℂ))⁻¹ •
          iteratedFDeriv ℂ n_ Φ (fun j => ((x₀ j : ℝ) : ℂ)) (fun _ => y) =
          ((Nat.factorial n_ : ℂ))⁻¹ •
            iteratedFDeriv ℂ n_ Ψ (fun j => ((x₀ j : ℝ) : ℂ)) (fun _ => y) := by
      intro n_
      rw [localId_iteratedFDeriv_agree_of_real_agree hmem n_ hΦan hΨan hagree]
    rw [← funext hterms] at hΨy
    exact hΦy.unique hΨy
  have hsub : Tendsto (fun z : ComplexSpace n => z - (fun j => ((x₀ j : ℝ) : ℂ)))
      (nhds (fun j => ((x₀ j : ℝ) : ℂ))) (nhds 0) := by
    have h2 : Tendsto (fun z : ComplexSpace n => z - (fun j => ((x₀ j : ℝ) : ℂ)))
        (nhds (fun j => ((x₀ j : ℝ) : ℂ)))
        (nhds ((fun j => ((x₀ j : ℝ) : ℂ)) - (fun j => ((x₀ j : ℝ) : ℂ)))) :=
      tendsto_id.sub tendsto_const_nhds
    simpa using h2
  have hshift := hsub.eventually h0
  have hfin : ∀ᶠ z in nhds (fun j => ((x₀ j : ℝ) : ℂ)), Φ z = Ψ z := by
    simpa using hshift
  exact hfin

private theorem localId_flagFirstIndex_lt {p : ℕ} {ν : Space p}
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

private theorem localId_appendZero_analyticAt (w : ComplexSpace n) :
    AnalyticAt ℂ (fun w' : ComplexSpace n => Fin.append w' (0 : ComplexSpace k)) w := by
  refine AnalyticAt.pi fun i => ?_
  induction i using Fin.addCases with
  | left j =>
    simp only [Fin.append_left]
    exact (ContinuousLinearMap.proj j : ComplexSpace n →L[ℂ] ℂ).analyticAt w
  | right j =>
    simp only [Fin.append_right, Pi.zero_apply]
    exact analyticAt_const

/-- The terminal leaf function of a weighted chart at exponent `e`. -/
private def localId_leafValue (X : MixedWeightedChart word A) (e : Space m)
    (w : ComplexSpace n) : ℂ :=
  if hν : 0 ≤ weightedCharge X.lead X.leadCoeff e then
    (X.pres _ hν true (X.finalBin e)).extract m le_rfl e (Fin.append w (0 : ComplexSpace k))
  else 0

private theorem localId_leafValue_analyticAt (X : MixedWeightedChart word A) (e : Space m)
    {w : ComplexSpace n} (hw : w ∈ X.boxRoom) : AnalyticAt ℂ (localId_leafValue X e) w := by
  by_cases hν : 0 ≤ weightedCharge X.lead X.leadCoeff e
  · have hfun : localId_leafValue X e = fun w' =>
        (X.pres _ hν true (X.finalBin e)).extract m le_rfl e (Fin.append w' (0 : ComplexSpace k)) := by
      funext w'
      simp only [localId_leafValue, dif_pos hν]
    have hord : complexOrdinaryPart (Fin.append w (0 : ComplexSpace k)) = w := by
      funext i
      exact Fin.append_left w 0 i
    have hearly : ∀ t, (X.basePres _ hν).Early m t := fun t =>
      localId_flagFirstIndex_lt ((X.basePres _ hν).exponent_positive t)
    have hdom : Fin.append w (0 : ComplexSpace k) ∈ (X.pres _ hν true (X.finalBin e)).extractDomain m := by
      obtain ⟨δ, -, hδ⟩ := X.final_small _ hν (X.finalBin e)
      have hraw := hδ m (Fin.append w (0 : ComplexSpace k)) X.binLimit_le (by rw [hord]; exact hw)
        (fun t ht => absurd (hearly t) ht)
      exact ⟨hraw.1.1, hraw.2.1⟩
    rw [hfun]
    have hext := (X.pres _ hν true (X.finalBin e)).analyticOnNhd_extract m le_rfl e _ hdom
    exact AnalyticAt.comp (f := fun w' : ComplexSpace n => Fin.append w' (0 : ComplexSpace k)) (x := w)
      hext (localId_appendZero_analyticAt w)
  · have hfun : localId_leafValue X e = fun _ => 0 := by
      funext w'
      simp only [localId_leafValue, dif_neg hν]
    rw [hfun]
    exact analyticAt_const

private theorem localId_ordinaryGermAt_eq_ofFun {g : Space n → ℂ} (hg : AnalyticAt ℝ g b) :
    ordinaryGermAt b g = ComplexOrdinaryGerm.ofFun g hg := by
  unfold ordinaryGermAt
  exact dif_pos hg

private theorem localId_eventuallyEq_of_coefficient_germ {c : ComplexOrdinaryGerm b}
    (U : OrdinaryCoefficient n b c) {g : Space n → ℂ} (hg : AnalyticAt ℝ g b)
    (hc : c = ComplexOrdinaryGerm.ofFun g hg) :
    (fun t : Space n => U.value (fun j => ((t j : ℝ) : ℂ))) =ᶠ[nhds b] g := by
  subst hc
  have h2 : ((fun t : Space n => U.value (fun j => ((t j : ℝ) : ℂ))) : Filter.Germ (nhds b) ℂ) =
      ((g : Space n → ℂ) : Filter.Germ (nhds b) ℂ) := U.coefficient_germ
  exact Filter.Germ.coe_eq.mp h2

private theorem localId_coefficient_eq_leafValue (X : MixedWeightedChart word A)
    (array : PairedArray m n b) (harray : array = X.array) (W : PacketRequest m n k b)
    (sign : Bool) (α : PacketLabel m) (h : α.1 = Fin.last m) (hα : W.RequestedMainLabel sign α)
    {w : ComplexSpace n} (hw : w ∈ X.planRoom array W) :
    w ∈ ((X.jet array).coefficient sign (α.terminalExponent h)).domain ∧
      ((X.jet array).coefficient sign (α.terminalExponent h)).value w =
        localId_leafValue X (α.terminalExponent h) w := by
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
  have hG : AnalyticOnNhd ℂ (localId_leafValue X e) V := fun x hx =>
    localId_leafValue_analyticAt X e (hVsub hx).2
  have hcoe : AnalyticAt ℝ (fun t : Space n => (fun j => ((t j : ℝ) : ℂ))) b :=
    AnalyticAt.pi fun j => (Complex.ofRealCLM.analyticAt _).comp
      ((ContinuousLinearMap.proj j : Space n →L[ℝ] ℝ).analyticAt _)
  have hG_real : AnalyticAt ℝ (localId_leafValue X e) (fun j => ((b j : ℝ) : ℂ)) :=
    (localId_leafValue_analyticAt X e X.germ_mem_boxRoom).restrictScalars
  have hreal : AnalyticAt ℝ (fun t : Space n => localId_leafValue X e (fun j => ((t j : ℝ) : ℂ))) b :=
    AnalyticAt.comp (g := localId_leafValue X e) (f := fun t : Space n => (fun j => ((t j : ℝ) : ℂ)))
      (x := b) hG_real hcoe
  have hc : ((X.jet X.array).tree.array sign).coeff (exponentOfCoordinates m e) =
      ComplexOrdinaryGerm.ofFun (fun t : Space n => localId_leafValue X e (fun j => ((t j : ℝ) : ℂ))) hreal := by
    rw [(X.jet X.array).tree_array, X.leaf sign e]
    exact localId_ordinaryGermAt_eq_ofFun hreal
  have hgerm : (fun t : Space n => U.value (fun j => ((t j : ℝ) : ℂ))) =ᶠ[nhds b]
      (fun t : Space n => localId_leafValue X e (fun j => ((t j : ℝ) : ℂ))) :=
    localId_eventuallyEq_of_coefficient_germ U hreal hc
  have hgerm' : ∀ᶠ y in nhds b, U.value (fun j => ((y j : ℝ) : ℂ)) =
      localId_leafValue X e (fun j => ((y j : ℝ) : ℂ)) := hgerm
  obtain ⟨ε, hε, hεgerm⟩ := Metric.eventually_nhds_iff.mp hgerm'
  obtain ⟨ε₁, hε₁, hball⟩ := Metric.isOpen_iff.mp hVopen _ hVb
  have hrpos : 0 < min ε₁ ε := lt_min hε₁ hε
  have hsub : Metric.ball (fun j => (b j : ℂ)) (min ε₁ ε) ⊆ V :=
    (Metric.ball_subset_ball (min_le_left _ _)).trans hball
  have hagree : ∀ x : Space n,
      (fun j => ((x j : ℝ) : ℂ)) ∈ Metric.ball (fun j => (b j : ℂ)) (min ε₁ ε) →
      U.value (fun j => ((x j : ℝ) : ℂ)) = localId_leafValue X e (fun j => ((x j : ℝ) : ℂ)) := by
    intro x hx
    have hd : dist (fun j => ((x j : ℝ) : ℂ)) (fun j => (b j : ℂ)) < min ε₁ ε := hx
    have hxb : dist x b ≤ dist (fun j => ((x j : ℝ) : ℂ)) (fun j => (b j : ℂ)) := by
      refine (dist_pi_le_iff dist_nonneg).2 fun j => ?_
      have hj := dist_le_pi_dist (fun j => ((x j : ℝ) : ℂ)) (fun j => (b j : ℂ)) j
      simpa only [Complex.isometry_ofReal.dist_eq] using hj
    exact hεgerm (lt_of_le_of_lt hxb (lt_of_lt_of_le hd (min_le_right _ _)))
  have hFG := localId_eventuallyEq_of_real_agree (x₀ := b)
    (c := fun j => (b j : ℂ)) (hF.mono hsub) (hG.mono hsub) (Metric.mem_ball_self hrpos) hagree
  have hEq : EqOn U.value (localId_leafValue X e) V :=
    AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq hF hG hVpre hVb hFG
  exact ⟨(hVsub hwV).1, hEq hwV⟩

private theorem localId_extract_band_ordinary {E : FlagChartExtension D} (P : FlagPresentation E)
    (e : Space m) (x y : ComplexSpace (n + k))
    (hxy : complexOrdinaryPart x = complexOrdinaryPart y) :
    P.extract m le_rfl e x = P.extract m le_rfl e y := by
  classical
  have hpt : ∀ u, P.pointAt m u = (fun _ => (0 : ℂ), complexOrdinaryPart u) := by
    intro u
    refine Prod.ext ?_ rfl
    funext s
    rw [FlagPresentation.pointAt]
    exact if_pos (localId_flagFirstIndex_lt (P.exponent_positive s))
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

private theorem localId_not_absent_child (T : PacketTree m n b) (sign : Bool) (j : Fin m)
    (α : Space j.val) (c : ℝ) (hc : c ∈ T.children sign j α) :
    ¬ labelAbsent T sign (PacketLabel.child j α c) := by
  intro habs
  rcases habs with ⟨i, hi, hmiss⟩
  have hlen : (PacketLabel.child j α c).1.val = j.val + 1 := by
    simp [PacketLabel.child]
  have hval : i.val = j.val := by
    have hi' : i.val + 1 = j.val + 1 := by
      rw [← hlen]
      exact hi
    omega
  have hcoord : (PacketLabel.child j α c).2 ⟨i.val, by omega⟩ = c := by
    have hidx : (⟨i.val, by omega⟩ : Fin (j.val + 1)) = Fin.last j.val := by
      apply Fin.ext
      rw [Fin.val_last]
      exact hval
    simp only [PacketLabel.child, hidx, Fin.snoc_last]
  have hprefix : (fun q : Fin i.val => (PacketLabel.child j α c).2 ⟨q.val, by omega⟩) =
      fun q : Fin i.val => α (Fin.cast hval q) := by
    funext q
    have hpi : (⟨q.val, by omega⟩ : Fin (j.val + 1)) =
        Fin.castSucc (Fin.cast hval q) := by
      apply Fin.ext
      simp [Fin.val_castSucc, Fin.val_cast]
    simp only [PacketLabel.child, hpi, Fin.snoc_castSucc]
  have hmiss' : c ∉ T.children sign i (fun q : Fin i.val => α (Fin.cast hval q)) := by
    intro hbad
    apply hmiss
    rw [hcoord, hprefix]
    exact hbad
  have htransport : c ∈ T.children sign i (fun q : Fin i.val => α (Fin.cast hval q)) := by
    have hmem : c ∈ T.children sign ⟨i.val, Eq.mp (congrArg (fun n => n < m) hval.symm) j.isLt⟩
        (hval.symm ▸ α) := by
      refine Eq.rec (motive := fun v hv => c ∈ T.children sign
          ⟨v, Eq.mp (congrArg (fun n => n < m) hv) j.isLt⟩ (hv ▸ α)) hc hval.symm
    have hidx : (⟨i.val, Eq.mp (congrArg (fun n => n < m) hval.symm) j.isLt⟩ : Fin m) = i :=
      Fin.ext rfl
    have hfun : hval.symm ▸ α = fun q : Fin i.val => α (Fin.cast hval q) := by
      funext q
      revert q
      refine Eq.rec (motive := fun v hv => ∀ q : Fin v,
          (hv ▸ α) q = α (Fin.cast hv.symm q)) ?_ hval.symm
      intro q
      simp [Fin.cast_eq_self]
    have hmemI : c ∈ T.children sign i
        (Eq.mp (congrArg (fun t : Fin m => Space t.val) hidx) (hval.symm ▸ α)) := by
      refine Eq.rec (motive := fun k hk => c ∈ T.children sign k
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

private theorem localId_terms_children (X : MixedWeightedChart word A) (array : PairedArray m n b)
    (R' : PacketRequest m n k b) (t : TransitionRequest m) (ht : t ∈ (X.plan array R').working.transitions)
    (c : ℝ) (hc : c ∈ ((X.plan array R').truncation t ht).terms) :
    ¬ labelAbsent (X.jet array).tree t.sign (PacketLabel.child t.band t.prefixValues c) := by
  have htrunc : (X.plan array R').truncation t ht =
      sourcePrefixTruncation ((X.jet array).toCore X.nodes_pos).tree
        t.sign t.band t.prefixValues t.budget := rfl
  have hex : c ∈ ((X.plan array R').truncation t ht).terms ↔
      c ∈ ((X.jet array).toCore X.nodes_pos).tree.children t.sign t.band t.prefixValues ∧
        c < max 0 t.budget + 1 := by
    rw [htrunc, PrefixTruncation.exact_terms]
    rfl
  exact localId_not_absent_child _ t.sign t.band t.prefixValues c (hex.mp hc).1

private theorem localId_rawFun_parent_bin (X : MixedWeightedChart word A) (array : PairedArray m n b)
    (t : TransitionRequest m)
    (hpres : ¬ labelAbsent (X.jet array).tree t.sign ⟨t.band.castSucc, t.prefixValues⟩)
    (hj : X.lead < t.band) (hν : 0 ≤ X.charge t.prefixValues) (hb : t.band.val < X.binLimit) :
    X.rawFun array t.sign ⟨t.band.castSucc, t.prefixValues⟩ =
      X.weightedValue _ hν (bandStage X.binNode t.band.val) t.band.val t.band.isLt.le t.prefixValues := by
  classical
  have hl : X.lead.val < t.band.val := Fin.lt_def.mp hj
  unfold MixedWeightedChart.rawFun
  have h0 : (⟨t.band.castSucc, t.prefixValues⟩ : PacketLabel m).1 ≠ 0 := by
    intro h
    have hv := congrArg Fin.val h
    simp at hv
    omega
  have hlast : (⟨t.band.castSucc, t.prefixValues⟩ : PacketLabel m).1 ≠ Fin.last m := by
    intro h
    have hv := congrArg Fin.val h
    simp at hv
    have := t.band.isLt
    omega
  have hle : ¬ ((⟨t.band.castSucc, t.prefixValues⟩ : PacketLabel m).1.val ≤ X.lead.val) := by
    simp only [Fin.val_castSucc]
    omega
  have hb' : (⟨t.band.castSucc, t.prefixValues⟩ : PacketLabel m).1.val < X.binLimit := by
    simpa using hb
  rw [if_neg h0, if_neg hpres, dif_neg hlast]
  dsimp only
  rw [if_neg hle, dif_pos hν, if_pos hb']
  rfl

private theorem localId_rawFun_child_bin_present (X : MixedWeightedChart word A) (array : PairedArray m n b)
    (t : TransitionRequest m) (hj : X.lead < t.band)
    (hb : t.band.val + 1 < X.binLimit) (c : ℝ) (hν : 0 ≤ X.charge (Fin.snoc t.prefixValues c))
    (hpres : ¬ labelAbsent (X.jet array).tree t.sign (PacketLabel.child t.band t.prefixValues c)) :
    X.rawFun array t.sign (PacketLabel.child t.band t.prefixValues c) =
      X.weightedValue _ hν (bandStage X.binNode (t.band.val + 1)) (t.band.val + 1)
        (le_of_lt (lt_of_lt_of_le hb X.binLimit_le)) (Fin.snoc t.prefixValues c) := by
  classical
  have hl : X.lead.val < t.band.val := Fin.lt_def.mp hj
  have hm : t.band.val + 1 < m := lt_of_lt_of_le hb X.binLimit_le
  have hlast' : (PacketLabel.child t.band t.prefixValues c).1 ≠ Fin.last m := by
    intro h
    have hv := congrArg Fin.val h
    simp [PacketLabel.child, Fin.val_last] at hv
    omega
  have h0 : (PacketLabel.child t.band t.prefixValues c).1 ≠ 0 := by
    intro h
    have hv := congrArg Fin.val h
    simp [PacketLabel.child] at hv
  have hle : ¬ ((PacketLabel.child t.band t.prefixValues c).1.val ≤ X.lead.val) := by
    simp [PacketLabel.child]
    omega
  have hb' : (PacketLabel.child t.band t.prefixValues c).1.val < X.binLimit := hb
  have hν' : 0 ≤ X.charge (PacketLabel.child t.band t.prefixValues c).2 := hν
  unfold MixedWeightedChart.rawFun
  rw [if_neg h0, if_neg hpres, dif_neg hlast', if_neg hle, dif_pos hν', if_pos hb']
  rfl

private theorem localId_extract_heq (X : MixedWeightedChart word A)
    {ν : ℝ} (hν : 0 ≤ ν) {j₁ j₂ : ℕ} (hjeq : j₂ = j₁) (hj₁ : j₁ ≤ m) (hj₂ : j₂ ≤ m)
    (α₁ : Space j₁) (α₂ : Space j₂) (hα' : α₁ = hjeq ▸ α₂) (x : ComplexSpace (n + k)) :
    (X.pres ν hν true (X.finalBin α₁)).extract j₁ hj₁ α₁ x =
      (X.pres ν hν true (X.finalBin α₂)).extract j₂ hj₂ α₂ x := by
  subst hjeq
  subst hα'
  rfl

set_option maxHeartbeats 800000 in
/-- When `t.band.val + 1 = X.binLimit`, a retained child's raw value at `x` (whose ordinary part lies
in the initial plan room) equals the `finalBin` extraction of `(X.pres _ hν true (X.finalBin ...))` at
`t.band.val + 1`. -/
private theorem localId_rawFun_child_at_binLimit (X : MixedWeightedChart word A)
    (array : PairedArray m n b) (harray : array = X.array) (R' : PacketRequest m n k b)
    (t : TransitionRequest m) (ht : t ∈ (X.plan array R').working.transitions)
    (hj : X.lead < t.band) (hν : 0 ≤ X.charge t.prefixValues)
    (hbl : t.band.val + 1 = X.binLimit)
    (c : ℝ) (hc : c ∈ ((X.plan array R').truncation t ht).terms)
    (x : ComplexSpace (n + k))
    (hord : complexOrdinaryPart x ∈ X.planRoom array
      (buildInitialSourcePlan ((X.jet array).toCore X.nodes_pos) R').toPlannedPacketRequest.working) :
    X.rawFun array t.sign (PacketLabel.child t.band t.prefixValues c) x =
      (X.pres (X.charge t.prefixValues) hν true (X.finalBin (Fin.snoc t.prefixValues c))).extract
        (t.band.val + 1) t.band.isLt (Fin.snoc t.prefixValues c) x := by
  classical
  let W0 := (buildInitialSourcePlan ((X.jet array).toCore X.nodes_pos) R').toPlannedPacketRequest.working
  have habs := localId_terms_children X array R' t ht c hc
  have hcs : X.charge (Fin.snoc t.prefixValues c) = X.charge t.prefixValues :=
    localId_lead_charge_snoc X t hj c
  have hνc : 0 ≤ X.charge (Fin.snoc t.prefixValues c) := by
    rw [hcs]
    exact hν
  set lab : PacketLabel m := PacketLabel.child t.band t.prefixValues c
  have hlab : lab = ⟨⟨t.band.val + 1, by omega⟩, Fin.snoc t.prefixValues c⟩ := rfl
  have h0 : lab.1 ≠ 0 := by
    intro h
    have hv := congrArg Fin.val h
    simp [hlab] at hv
  by_cases hterm : t.band.val + 1 = m
  · have hlast : lab.1 = Fin.last m := by
      apply Fin.ext
      simp [hlab, hterm, Fin.val_last]
    have hraw : X.rawFun array t.sign lab x =
        (flagCoefficient (((X.jet array).tree.array t.sign).coeff
          (exponentOfCoordinates m (leafExponent lab hlast)))).value (complexOrdinaryPart x) := by
      unfold MixedWeightedChart.rawFun
      rw [if_neg h0, if_neg habs, dif_pos hlast]
    rw [hraw]
    set e : Space m := leafExponent lab hlast
    let P0 := (buildInitialSourcePlan ((X.jet array).toCore X.nodes_pos) R').toPlannedPacketRequest
    have hlabW : W0.RequestedMainLabel t.sign lab := by
      have ht0 : t ∈ P0.working.transitions := ht
      have hc0 : c ∈ (P0.truncation t ht0).terms := hc
      exact initialPlan_childRequested ((X.jet array).toCore X.nodes_pos) R' t ht0 c hc0
    have hcoeff := localId_coefficient_eq_leafValue X array harray W0 t.sign lab hlast hlabW hord
    have hleaf : (flagCoefficient (((X.jet array).tree.array t.sign).coeff
        (exponentOfCoordinates m e))).value (complexOrdinaryPart x) =
        localId_leafValue X e (complexOrdinaryPart x) := by
      have hsame : leafExponent lab hlast = lab.terminalExponent hlast := by
        funext i
        unfold leafExponent PacketLabel.terminalExponent
        apply congrArg lab.2
        exact Fin.ext rfl
      simp only [e, hsame]
      exact hcoeff.2
    rw [hleaf]
    let eSnoc : Space m := fun i =>
      Fin.snoc (α := fun _ => ℝ) t.prefixValues c
        (⟨i.val, by rw [hterm]; exact i.isLt⟩ : Fin (t.band.val + 1))
    have heqFun : e = eSnoc := by
      funext i
      have h2 : lab.2 = Fin.snoc t.prefixValues c := by
        simp [lab, PacketLabel.child]
      simp only [e, eSnoc, leafExponent]
      rw [h2]
      exact congrArg (Fin.snoc (α := fun _ => ℝ) t.prefixValues c) (Fin.ext rfl)
    have hlt : X.lead.val < m := by
      have := Fin.lt_def.mp hj
      omega
    have hltS : X.lead.val < t.band.val + 1 := by
      have := Fin.lt_def.mp hj
      omega
    have hcoord : e ⟨X.lead.val, hlt⟩ = t.prefixValues ⟨X.lead.val, Fin.lt_def.mp hj⟩ := by
      have happ : e ⟨X.lead.val, hlt⟩ =
          (Fin.snoc (α := fun _ => ℝ) t.prefixValues c) ⟨X.lead.val, hltS⟩ := by
        rw [heqFun]
      rw [happ]
      have hidx : (⟨X.lead.val, hltS⟩ : Fin (t.band.val + 1)) =
          Fin.castSucc ⟨X.lead.val, Fin.lt_def.mp hj⟩ := Fin.ext rfl
      rw [hidx, Fin.snoc_castSucc]
    have hcharge : weightedCharge X.lead X.leadCoeff e = X.charge t.prefixValues := by
      unfold MixedWeightedChart.charge weightedCharge
      rw [dif_pos hlt, dif_pos (Fin.lt_def.mp hj), hcoord]
    have hνe : 0 ≤ weightedCharge X.lead X.leadCoeff e := by rw [hcharge]; exact hν
    simp only [localId_leafValue, dif_pos hνe]
    rw [localId_pres_congr X hνe hν hcharge true (X.finalBin e), heqFun]
    have hordAppend : complexOrdinaryPart (Fin.append (complexOrdinaryPart x) (0 : ComplexSpace k)) =
        complexOrdinaryPart x := by
      funext i
      simp [complexOrdinaryPart, Fin.append_left]
    rw [localId_extract_band_ordinary (X.pres _ hν true (X.finalBin eSnoc)) eSnoc
      (Fin.append (complexOrdinaryPart x) (0 : ComplexSpace k)) x hordAppend]
    have hα : eSnoc = hterm ▸ (Fin.snoc (α := fun _ => ℝ) t.prefixValues c) := by
      funext i
      have happ : (hterm ▸ (Fin.snoc (α := fun _ => ℝ) t.prefixValues c)) i =
          (Fin.snoc (α := fun _ => ℝ) t.prefixValues c) (Fin.cast hterm.symm i) := by
        revert i
        refine Eq.rec (motive := fun d (hd : t.band.val + 1 = d) => ∀ i : Fin d,
            (hd ▸ (Fin.snoc (α := fun _ => ℝ) t.prefixValues c)) i =
              (Fin.snoc (α := fun _ => ℝ) t.prefixValues c) (Fin.cast hd.symm i)) ?_ hterm
        intro i
        simp [Fin.cast_eq_self]
      rw [happ]
      simp only [eSnoc]
      apply congrArg (Fin.snoc (α := fun _ => ℝ) t.prefixValues c)
      apply Fin.ext
      simp [Fin.val_cast]
    exact localId_extract_heq X hν hterm le_rfl t.band.isLt eSnoc
      (Fin.snoc (α := fun _ => ℝ) t.prefixValues c) hα x
  · have hlast : lab.1 ≠ Fin.last m := by
      intro h
      have hv := congrArg Fin.val h
      simp [hlab, Fin.val_last] at hv
      exact hterm hv
    have hle : ¬ (lab.1.val ≤ X.lead.val) := by
      simp only [hlab]
      have := Fin.lt_def.mp hj
      omega
    have hb' : ¬ (lab.1.val < X.binLimit) := by
      simp only [hlab]
      omega
    have hν2 : 0 ≤ X.charge lab.2 := hνc
    unfold MixedWeightedChart.rawFun
    rw [if_neg h0, if_neg habs, dif_neg hlast, if_neg hle, dif_pos hν2, if_neg hb']
    change (X.rawPres _ hνc true (X.finalBin (Fin.snoc t.prefixValues c))).extract
        (t.band.val + 1) t.band.isLt (Fin.snoc t.prefixValues c) x = _
    rw [localId_rawPres_congr X hνc hν hcs true (X.finalBin (Fin.snoc t.prefixValues c))]
    rfl

/-- Near `x₀`, the transition remainder equals the sum over the active bins
`Q ⊆ {p₀ - 1, p₀, p₀ + 1}` with `binModulus x₀ ∈ [2^{q-1}, 2^{q+1}]` of
`(X.weight q x : ℂ) * (X.sameStageRem ... q x + X.stageDiff ... q x)`. -/
theorem MixedWeightedChart.laterTransition_germ (X : MixedWeightedChart word A)
    (array : PairedArray m n b) (harray : array = X.array) (R' : PacketRequest m n k b)
    (t : TransitionRequest m) (ht : t ∈ (X.plan array R').working.transitions)
    (hpres : ¬ labelAbsent (X.jet array).tree t.sign ⟨t.band.castSucc, t.prefixValues⟩)
    (hj : X.lead < t.band) (hb : t.band.val < X.binLimit) (hν : 0 ≤ X.charge t.prefixValues)
    (x₀ : ComplexSpace (n + k)) (r : ℝ) (hr : 0 < r)
    (g : ComplexSpace (n + k) → ℂ) (hg : AnalyticOnNhd ℂ g (Metric.ball x₀ r))
    (hmod : ∀ x ∈ Metric.ball x₀ r, binModulus X.extension X.binNode x = Real.exp (g x).re)
    (hpos : 0 < binModulus X.extension X.binNode x₀)
    (hord : complexOrdinaryPart x₀ ∈ X.planRoom array
      (buildInitialSourcePlan ((X.jet array).toCore X.nodes_pos) R').toPlannedPacketRequest.working)
    (hfinal : t.band.val + 1 = X.binLimit →
      (∀ q : ℤ, binModulus X.extension X.binNode x₀ ∈ Set.Icc ((2 : ℝ) ^ (q - 1)) ((2 : ℝ) ^ (q + 1)) →
        (∀ c ∈ ((X.plan array R').truncation t ht).terms, X.finalBin (Fin.snoc t.prefixValues c) ≤ q) ∧
        x₀ ∈ (X.pres (X.charge t.prefixValues) hν true q).extractDomain (t.band.val + 1)) ∧
      (∀ c ∈ ((X.plan array R').truncation t ht).terms,
        x₀ ∈ (X.pres (X.charge t.prefixValues) hν true
          (X.finalBin (Fin.snoc t.prefixValues c))).extractDomain (t.band.val + 1))) :
    ∃ U : Set (ComplexSpace (n + k)), IsOpen U ∧ x₀ ∈ U ∧ U ⊆ Metric.ball x₀ r ∧
      ∃ Q : Finset ℤ, Q.card ≤ 3 ∧
        (∀ q ∈ Q, binModulus X.extension X.binNode x₀ ∈ Set.Icc ((2 : ℝ) ^ (q - 1)) ((2 : ℝ) ^ (q + 1))) ∧
        Set.EqOn (X.transitionFun array t ((X.plan array R').truncation t ht).terms)
          (fun x => ∑ q ∈ Q, (X.weight q x : ℂ) *
            (X.sameStageRem array R' t ht hν q x + X.stageDiff array R' t ht hν q x)) U := by
  classical
  let W0 := (buildInitialSourcePlan ((X.jet array).toCore X.nodes_pos) R').toPlannedPacketRequest.working
  set terms := ((X.plan array R').truncation t ht).terms with hterms_def
  set bm : ℝ := binModulus X.extension X.binNode x₀ with hbm
  obtain ⟨p₀, hp₀⟩ := exists_mem_binOpen hpos
  set S₀ : Finset ℤ := {p₀ - 1, p₀, p₀ + 1} with hS₀
  set Q : Finset ℤ := S₀.filter (fun q => bm ∈ Set.Icc ((2 : ℝ) ^ (q - 1)) ((2 : ℝ) ^ (q + 1))) with hQ
  have hQmem : ∀ q ∈ Q, bm ∈ Set.Icc ((2 : ℝ) ^ (q - 1)) ((2 : ℝ) ^ (q + 1)) :=
    fun q hq => (Finset.mem_filter.mp hq).2
  have hQcard : Q.card ≤ 3 := (Finset.card_filter_le _ _).trans (by
    simp only [hS₀]
    exact Finset.card_le_three)
  have hcont : ContinuousOn (fun x => binModulus X.extension X.binNode x) (Metric.ball x₀ r) := by
    have hexp : ContinuousOn (fun x => Real.exp (g x).re) (Metric.ball x₀ r) :=
      Real.continuous_exp.comp_continuousOn (Complex.continuous_re.comp_continuousOn hg.continuousOn)
    exact hexp.congr (fun x hx => hmod x hx)
  have hcontOrd : Continuous (complexOrdinaryPart : ComplexSpace (n + k) → ComplexSpace n) :=
    continuous_pi fun j => continuous_apply (Fin.castAdd k j)
  have hopenPlan : IsOpen {x : ComplexSpace (n + k) | complexOrdinaryPart x ∈ X.planRoom array W0} :=
    (X.isOpen_planRoom array W0).preimage hcontOrd
  have hx₀Ext : complexOrdinaryPart x₀ ∈ X.extension.domain := by
    have hbox : complexOrdinaryPart x₀ ∈ X.boxRoom := hord.1
    exact (X.boxRoom_sub hbox).1.1.1.1
  have hopenExt : IsOpen {x : ComplexSpace (n + k) | complexOrdinaryPart x ∈ X.extension.domain} :=
    X.extension.domain_open.preimage hcontOrd
  have hBinOpen : IsOpen (binOpen p₀) := isOpen_Ioo
  have hopenBin : IsOpen (Metric.ball x₀ r ∩ {x | binModulus X.extension X.binNode x ∈ binOpen p₀}) :=
    hcont.isOpen_inter_preimage Metric.isOpen_ball hBinOpen
  have hopenI : ∀ q : ℤ, IsOpen (Metric.ball x₀ r ∩ {x | q ∈ Q ∨
      binModulus X.extension X.binNode x ∉ Set.Icc ((2 : ℝ) ^ (q - 1)) ((2 : ℝ) ^ (q + 1))}) := by
    intro q
    by_cases hq : q ∈ Q
    · have hset : Metric.ball x₀ r ∩ {x | q ∈ Q ∨
          binModulus X.extension X.binNode x ∉ Set.Icc ((2 : ℝ) ^ (q - 1)) ((2 : ℝ) ^ (q + 1))} =
          Metric.ball x₀ r := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_setOf_eq]
        exact ⟨fun h => h.1, fun h => ⟨h, Or.inl hq⟩⟩
      rw [hset]
      exact Metric.isOpen_ball
    · have hclosed : IsOpen ((Set.Icc ((2 : ℝ) ^ (q - 1)) ((2 : ℝ) ^ (q + 1)))ᶜ) :=
        isClosed_Icc.isOpen_compl
      have hset : Metric.ball x₀ r ∩ {x | q ∈ Q ∨
          binModulus X.extension X.binNode x ∉ Set.Icc ((2 : ℝ) ^ (q - 1)) ((2 : ℝ) ^ (q + 1))} =
          Metric.ball x₀ r ∩ (fun x => binModulus X.extension X.binNode x) ⁻¹'
            (Set.Icc ((2 : ℝ) ^ (q - 1)) ((2 : ℝ) ^ (q + 1)))ᶜ := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_preimage, Set.mem_compl_iff, hq, false_or]
      rw [hset]
      exact hcont.isOpen_inter_preimage Metric.isOpen_ball hclosed
  have hCset : x₀ ∈ ⋂ q ∈ S₀, Metric.ball x₀ r ∩ {x : ComplexSpace (n + k) | q ∈ Q ∨
      binModulus X.extension X.binNode x ∉ Set.Icc ((2 : ℝ) ^ (q - 1)) ((2 : ℝ) ^ (q + 1))} := by
    refine Set.mem_iInter₂.mpr fun q hqS => ⟨Metric.mem_ball_self hr, ?_⟩
    by_cases hq : q ∈ Q
    · exact Or.inl hq
    · exact Or.inr fun hI => hq (Finset.mem_filter.mpr ⟨hqS, hI⟩)
  by_cases hbl : t.band.val + 1 < X.binLimit
  · let U := (Metric.ball x₀ r ∩ {x | binModulus X.extension X.binNode x ∈ binOpen p₀}) ∩
      {x | complexOrdinaryPart x ∈ X.extension.domain} ∩
      (⋂ q ∈ S₀, Metric.ball x₀ r ∩ {x | q ∈ Q ∨
        binModulus X.extension X.binNode x ∉ Set.Icc ((2 : ℝ) ^ (q - 1)) ((2 : ℝ) ^ (q + 1))})
    refine ⟨U, ?_, ?_, ?_, Q, hQcard, hQmem, ?_⟩
    · exact ((hopenBin.inter hopenExt).inter (isOpen_biInter_finset fun q _ => hopenI q))
    · exact ⟨⟨⟨Metric.mem_ball_self hr, hp₀⟩, hx₀Ext⟩, hCset⟩
    · intro x hx
      exact hx.1.1.1
    · intro x hx
      have hxAnn : x ∈ X.binAnnulus p₀ := ⟨hx.1.2, hx.1.1.2⟩
      have hxpos : 0 < binModulus X.extension X.binNode x :=
        lt_trans (zpow_pos (by norm_num) _) hx.1.1.2.1
      have hcs : ∀ c : ℝ, 0 ≤ X.charge (Fin.snoc t.prefixValues c) := by
        intro c
        rw [localId_lead_charge_snoc X t hj c]
        exact hν
      have hchild : ∀ c ∈ terms,
          X.rawFun array t.sign (PacketLabel.child t.band t.prefixValues c) x =
            ∑ q ∈ S₀, (X.weight q x : ℂ) *
              (X.pres _ hν (bandStage X.binNode (t.band.val + 1)) q).extract (t.band.val + 1)
                t.band.isLt (Fin.snoc t.prefixValues c) x := by
        intro c hc
        rw [localId_rawFun_child_bin_present X array t hj hbl c (hcs c)
          (localId_terms_children X array R' t ht c hc)]
        rw [X.weightedValue_eq_sum _ (hcs c) _ _ _ _ p₀ hxAnn]
        refine Finset.sum_congr rfl fun q _ => ?_
        congr 1
        rw [localId_rawPres_congr X (hcs c) hν (localId_lead_charge_snoc X t hj c) _ q]
        rfl
      have hparent : X.rawFun array t.sign ⟨t.band.castSucc, t.prefixValues⟩ x =
          ∑ q ∈ S₀, (X.weight q x : ℂ) *
            (X.pres _ hν (bandStage X.binNode t.band.val) q).extract t.band.val
              t.band.isLt.le t.prefixValues x := by
        rw [localId_rawFun_parent_bin X array t hpres hj hν hb]
        exact X.weightedValue_eq_sum _ hν _ _ _ _ p₀ hxAnn
      have htrans : X.transitionFun array t terms x =
          ∑ q ∈ S₀, (X.weight q x : ℂ) *
            (X.sameStageRem array R' t ht hν q x + X.stageDiff array R' t ht hν q x) := by
        unfold MixedWeightedChart.transitionFun
        rw [hparent]
        have hsum : ∑ c ∈ terms,
            Complex.exp (-(c : ℂ) * flagScales X.extension x t.band) *
              X.rawFun array t.sign (PacketLabel.child t.band t.prefixValues c) x =
            ∑ c ∈ terms,
              Complex.exp (-(c : ℂ) * flagScales X.baseExtension x t.band) *
                ∑ q ∈ S₀, (X.weight q x : ℂ) *
                  (X.pres _ hν (bandStage X.binNode (t.band.val + 1)) q).extract (t.band.val + 1)
                    t.band.isLt (Fin.snoc t.prefixValues c) x :=
          Finset.sum_congr rfl fun c hc => by rw [hchild c hc]; rfl
        rw [hsum]
        simp only [X.sameStageRem_add_stageDiff array R' t ht hν, mul_sub,
          Finset.sum_sub_distrib, Finset.mul_sum]
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun q _ => by ring
      rw [htrans]
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun q hqS hqQ => ?_
      have hI := Set.mem_iInter₂.mp hx.2 q hqS
      rcases hI.2 with h | h
      · exact absurd h hqQ
      · have hzero : X.weight q x = 0 := by
          unfold MixedWeightedChart.weight
          apply binWeight_eq_zero_of_not_mem q hxpos
          intro hin
          exact h (Set.Ioo_subset_Icc_self hin)
        simp [hzero]
  · have hbleq : t.band.val + 1 = X.binLimit := by omega
    obtain ⟨hQfinal, hcDom⟩ := hfinal hbleq
    let U := (Metric.ball x₀ r ∩ {x | binModulus X.extension X.binNode x ∈ binOpen p₀}) ∩
      {x | complexOrdinaryPart x ∈ X.planRoom array W0} ∩
      {x | complexOrdinaryPart x ∈ X.extension.domain} ∩
      (⋂ q ∈ Q, (X.pres (X.charge t.prefixValues) hν true q).extractDomain (t.band.val + 1)) ∩
      (⋂ c ∈ terms, (X.pres (X.charge t.prefixValues) hν true
        (X.finalBin (Fin.snoc t.prefixValues c))).extractDomain (t.band.val + 1)) ∩
      (⋂ q ∈ S₀, Metric.ball x₀ r ∩ {x | q ∈ Q ∨
        binModulus X.extension X.binNode x ∉ Set.Icc ((2 : ℝ) ^ (q - 1)) ((2 : ℝ) ^ (q + 1))})
    refine ⟨U, ?_, ?_, ?_, Q, hQcard, hQmem, ?_⟩
    · exact (((((hopenBin.inter hopenPlan).inter hopenExt).inter
        (isOpen_biInter_finset fun q _ => (X.pres _ hν true q).isOpen_extractDomain _)).inter
        (isOpen_biInter_finset fun c _ => (X.pres _ hν true _).isOpen_extractDomain _)).inter
        (isOpen_biInter_finset fun q _ => hopenI q))
    · refine ⟨⟨⟨⟨⟨⟨Metric.mem_ball_self hr, hp₀⟩, hord⟩, hx₀Ext⟩, ?_⟩, ?_⟩, hCset⟩
      · exact Set.mem_iInter₂.mpr fun q hq => (hQfinal q (hQmem q hq)).2
      · exact Set.mem_iInter₂.mpr fun c hc => hcDom c hc
    · intro x hx
      exact hx.1.1.1.1.1.1
    · intro x hx
      have hxAnn : x ∈ X.binAnnulus p₀ := ⟨hx.1.1.1.2, hx.1.1.1.1.1.2⟩
      have hxPlan : complexOrdinaryPart x ∈ X.planRoom array W0 := hx.1.1.1.1.2
      have hxpos : 0 < binModulus X.extension X.binNode x :=
        lt_trans (zpow_pos (by norm_num) _) hx.1.1.1.1.1.2.1
      have hstageTrue : bandStage X.binNode (t.band.val + 1) = true := by
        unfold bandStage
        have : X.binNode.val < t.band.val + 1 := by
          have := X.binNode_lt_binLimit
          omega
        simp [this]
      have hQ' : ∀ q ∈ S₀, q ∉ Q → X.weight q x = 0 := by
        intro q hqS hqQ
        have hI := Set.mem_iInter₂.mp hx.2 q hqS
        rcases hI.2 with h | h
        · exact absurd h hqQ
        · unfold MixedWeightedChart.weight
          apply binWeight_eq_zero_of_not_mem q hxpos
          intro hin
          exact h (Set.Ioo_subset_Icc_self hin)
      have hwSumQ : ∑ q ∈ Q, (X.weight q x : ℂ) = 1 := by
        have hsup : Function.support (fun q : ℤ => X.weight q x) ⊆ S₀ := by
          intro q hq
          simp only [Function.mem_support] at hq
          by_contra hqmem
          have hfar : q < p₀ - 1 ∨ p₀ + 1 < q := by
            simp only [hS₀, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hqmem
            omega
          exact hq (binWeight_eq_zero_of_far hxAnn.2 hfar)
        have hw1 : ∑ q ∈ S₀, X.weight q x = 1 := by
          rw [← finsum_eq_sum_of_support_subset _ hsup]
          exact X.finsum_weight hxpos
        have hcast : (∑ q ∈ S₀, (X.weight q x : ℂ)) = 1 := by
          exact_mod_cast hw1
        rw [← hcast]
        refine Finset.sum_subset (Finset.filter_subset _ _) fun q hqS hqQ => ?_
        simp [hQ' q hqS hqQ]
      have hchild : ∀ c ∈ terms,
          X.rawFun array t.sign (PacketLabel.child t.band t.prefixValues c) x =
            ∑ q ∈ Q, (X.weight q x : ℂ) *
              (X.pres _ hν (bandStage X.binNode (t.band.val + 1)) q).extract (t.band.val + 1)
                t.band.isLt (Fin.snoc t.prefixValues c) x := by
        intro c hc
        rw [localId_rawFun_child_at_binLimit X array harray R' t ht hj hν hbleq c hc x hxPlan]
        have hmul1 : (X.pres (X.charge t.prefixValues) hν true
            (X.finalBin (Fin.snoc t.prefixValues c))).extract
              (t.band.val + 1) t.band.isLt (Fin.snoc t.prefixValues c) x =
            (∑ q ∈ Q, (X.weight q x : ℂ)) *
              (X.pres (X.charge t.prefixValues) hν true
                (X.finalBin (Fin.snoc t.prefixValues c))).extract
                  (t.band.val + 1) t.band.isLt (Fin.snoc t.prefixValues c) x := by
          rw [hwSumQ, one_mul]
        rw [hmul1, Finset.sum_mul]
        refine Finset.sum_congr rfl fun q hq => ?_
        congr 1
        rw [hstageTrue]
        have hqDom : x ∈ (X.pres _ hν true q).extractDomain (t.band.val + 1) :=
          Set.mem_iInter₂.mp hx.1.1.2 q hq
        have hcDom' : x ∈ (X.pres _ hν true
            (X.finalBin (Fin.snoc t.prefixValues c))).extractDomain (t.band.val + 1) :=
          Set.mem_iInter₂.mp hx.1.2 c hc
        have hfb_le : X.finalBin (Fin.snoc t.prefixValues c) ≤ q :=
          (hQfinal q (hQmem q hq)).1 c hc
        exact (X.final_agree _ hν (t.band.val + 1) t.band.isLt (Fin.snoc t.prefixValues c)
          (le_of_eq hbleq.symm) q hfb_le x hqDom hcDom').symm
      have hparent : X.rawFun array t.sign ⟨t.band.castSucc, t.prefixValues⟩ x =
          ∑ q ∈ Q, (X.weight q x : ℂ) *
            (X.pres _ hν (bandStage X.binNode t.band.val) q).extract t.band.val
              t.band.isLt.le t.prefixValues x := by
        rw [localId_rawFun_parent_bin X array t hpres hj hν hb]
        rw [X.weightedValue_eq_sum _ hν _ _ _ _ p₀ hxAnn]
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun q hqS hqQ => ?_
        simp [hQ' q hqS hqQ]
      unfold MixedWeightedChart.transitionFun
      rw [hparent]
      have hsum : ∑ c ∈ terms,
          Complex.exp (-(c : ℂ) * flagScales X.extension x t.band) *
            X.rawFun array t.sign (PacketLabel.child t.band t.prefixValues c) x =
          ∑ c ∈ terms,
            Complex.exp (-(c : ℂ) * flagScales X.baseExtension x t.band) *
              ∑ q ∈ Q, (X.weight q x : ℂ) *
                (X.pres _ hν (bandStage X.binNode (t.band.val + 1)) q).extract (t.band.val + 1)
                  t.band.isLt (Fin.snoc t.prefixValues c) x :=
        Finset.sum_congr rfl fun c hc => by rw [hchild c hc]; rfl
      rw [hsum]
      simp only [X.sameStageRem_add_stageDiff array R' t ht hν, mul_sub,
        Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun q _ => by ring

private theorem localId_background_lipschitz (X : MixedWeightedChart word A)
    (l : Fin m) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ u v : ComplexSpace n,
      u ∈ Metric.ball (fun j => (b j : ℂ)) (2 * X.radius) →
      v ∈ Metric.ball (fun j => (b j : ℂ)) (2 * X.radius) →
      ‖X.baseExtension.background u l - X.baseExtension.background v l‖ ≤ L * ‖u - v‖ := by
  let center : ComplexSpace n := fun j => (b j : ℂ)
  let radius := X.radius
  let f : ComplexSpace n → ℂ := fun w => X.baseExtension.background w l
  have hball4 : Metric.ball center (4 * radius) ⊆ X.baseExtension.domain := by
    intro w hw
    have hw' : w ∈ Metric.ball (fun j => (b j : ℂ)) (4 * X.radius) := by
      have hdist := Metric.mem_ball.mp hw
      change dist w (complexify b) < 4 * X.radius at hdist
      apply Metric.mem_ball.mpr
      change dist w (complexify b) < 4 * X.radius
      exact hdist
    have hdata : w ∈ X.baseData.ordinaryDomain := X.ball_inside hw'
    exact hdata.1.1.1
  have hana : AnalyticOnNhd ℂ f (Metric.ball center (4 * radius)) :=
    (X.baseExtension.background_analytic l).mono hball4
  have hclosed3 : Metric.closedBall center (3 * radius) ⊆ Metric.ball center (4 * radius) := by
    intro w hw
    apply Metric.mem_ball.mpr
    have hdist := Metric.mem_closedBall.mp hw
    have hr : 0 < radius := X.radius_pos
    simpa [dist_eq_norm] using lt_of_le_of_lt hdist (by nlinarith)
  have hcompact : IsCompact (Metric.closedBall center (3 * radius)) :=
    isCompact_closedBall center (3 * radius)
  have hfd := hana.fderiv
  have hfdCont : ContinuousOn (fun w => fderiv ℂ f w) (Metric.closedBall center (3 * radius)) :=
    hfd.continuousOn.mono hclosed3
  obtain ⟨B, hB⟩ := hcompact.exists_bound_of_continuousOn hfdCont
  let L := max B 0
  have hL : 0 ≤ L := le_max_right _ _
  have hclosed2 : Metric.ball center (2 * radius) ⊆ Metric.closedBall center (3 * radius) := by
    intro w hw
    apply Metric.mem_closedBall.mpr
    have hd := Metric.mem_ball.mp hw
    simpa [dist_eq_norm] using le_trans hd.le (by nlinarith [X.radius_pos])
  have hfdBound : ∀ w ∈ Metric.ball center (2 * radius), ‖fderiv ℂ f w‖ ≤ L := by
    intro w hw
    exact (hB w (hclosed2 hw)).trans (le_max_left _ _)
  have hrestrictBound : ∀ w ∈ Metric.ball center (2 * radius),
      ‖fderiv ℝ f w‖ ≤ L := by
    intro w hw
    have hw4 : w ∈ Metric.ball center (4 * radius) :=
      Metric.ball_subset_ball (by nlinarith [X.radius_pos]) hw
    have hA := (hana w hw4).differentiableAt
    rw [hA.fderiv_restrictScalars ℝ]
    refine ContinuousLinearMap.opNorm_le_bound _ hL fun q => ?_
    calc
      ‖(fderiv ℂ f w).restrictScalars ℝ q‖ = ‖(fderiv ℂ f w) q‖ := rfl
      _ ≤ ‖fderiv ℂ f w‖ * ‖q‖ := (fderiv ℂ f w).le_opNorm q
      _ ≤ L * ‖q‖ := mul_le_mul_of_nonneg_right (hfdBound w hw) (norm_nonneg _)
  have hdiff : ∀ w ∈ Metric.ball center (2 * radius), DifferentiableAt ℝ f w := by
    intro w hw
    have hw4 : w ∈ Metric.ball center (4 * radius) :=
      Metric.ball_subset_ball (by nlinarith [X.radius_pos]) hw
    exact (hana w hw4).differentiableAt.restrictScalars ℝ
  have hconv : Convex ℝ (Metric.ball center (2 * radius)) := convex_ball _ _
  refine ⟨L, hL, ?_⟩
  intro u v hu hv
  have hu' : u ∈ Metric.ball center (2 * radius) := by simpa [center, radius] using hu
  have hv' : v ∈ Metric.ball center (2 * radius) := by simpa [center, radius] using hv
  exact hconv.norm_image_sub_le_of_norm_fderiv_le hdiff hrestrictBound hv' hu'

private theorem localId_flagScaleStep_iterate_stable (F : FlagSignature m k) (B : ComplexSpace m)
    (X : ComplexSpace k) :
    ∀ d : ℕ, ∀ i : Fin m, m - d ≤ i.val →
      (flagScaleStep F B X)^[d + 1] 0 i = (flagScaleStep F B X)^[d] 0 i := by
  intro d
  induction d with
  | zero => intro i _; omega
  | succ d ih =>
      intro i _
      let T := flagScaleStep F B X
      have ih' : ∀ j : Fin m, m - d ≤ j.val → (T^[d + 1] 0) j = (T^[d] 0) j := ih
      have hleft : (T^[d + 1 + 1] 0) i = flagScaleStep F B X (T^[d + 1] 0) i :=
        congrFun (Function.iterate_succ_apply' T (d + 1) 0) i
      have hright : (T^[d + 1] 0) i = flagScaleStep F B X (T^[d] 0) i :=
        congrFun (Function.iterate_succ_apply' T d 0) i
      rw [hleft, hright]
      by_cases hfree : i ∈ Set.range F.freeNode
      · simp [flagScaleStep, hfree]
      · simp only [flagScaleStep, dif_neg hfree]
        refine congrArg Complex.exp (congrArg (fun z : ℂ => z + B i) ?_)
        apply Finset.sum_congr rfl
        intro j _
        by_cases hji : j ≤ i
        · simp [F.triangular i j hji]
        · have hval : i.val < j.val := by
            simpa only [Fin.lt_def] using lt_of_not_ge hji
          rw [ih' j (by omega)]

private theorem localId_flagScaleVector_dependent (F : FlagSignature m k) (B : ComplexSpace m)
    (X : ComplexSpace k) {i : Fin m} (hi : i ∉ Set.range F.freeNode) :
    flagScaleVector F B X i =
      Complex.exp (∑ j, (F.coefficient i j : ℂ) * flagScaleVector F B X j + B i) := by
  have hstable : ∀ j : Fin m,
      (flagScaleStep F B X)^[m + 1] 0 j = (flagScaleStep F B X)^[m] 0 j := fun j =>
    localId_flagScaleStep_iterate_stable F B X m j (by simp)
  have hfixed : flagScaleStep F B X (flagScaleVector F B X) = flagScaleVector F B X := by
    funext j
    simpa only [flagScaleVector, Function.iterate_succ_apply'] using hstable j
  have hcoord := congrFun hfixed i
  simpa [flagScaleVector, flagScaleStep, dif_neg hi] using hcoord.symm

private theorem localId_flagScales_dependent {n : ℕ} {b : Space n} {C : RealFlagCoordinates F n b}
    (E : FlagChartExtension C) {i : Fin m} (hi : i ∉ Set.range F.freeNode) (x : ComplexSpace (n + k)) :
    flagScales E x i = Complex.exp (∑ j, (F.coefficient i j : ℂ) * flagScales E x j +
      E.background (complexOrdinaryPart x) i) :=
  localId_flagScaleVector_dependent F _ _ hi

private theorem localId_binLog {n : ℕ} {b : Space n} {D : RealFlagCoordinates F n b}
    (E : FlagChartExtension D) (kb : Fin m) :
    AnalyticOnNhd ℂ (fun x : ComplexSpace (n + k) => ∑ j, (F.coefficient kb j : ℂ) * flagScales E x j +
      E.background (complexOrdinaryPart x) kb) {x | complexOrdinaryPart x ∈ E.domain} := by
  intro x hx
  apply AnalyticAt.add
  · apply Finset.analyticAt_fun_sum
    intro j _
    exact analyticAt_const.mul ((analyticOnNhd_flagScales E j) x hx)
  · exact (analyticOnNhd_comp_complexOrdinaryPart (E.background_analytic kb)) x hx

/-- On balls of radius `r ≤ C₁ / W ^ (m + 1)` around any point `x₀` whose scales from band `j` on
(`j.val < X.binLimit`) are bounded by `W`, the bin modulus has a holomorphic logarithm `g` with
`binModulus = exp (Re g)`, oscillation at most `log 2 ≤ 1`, and `binModulus x ∈ binRange q` on the
entire ball whenever `binModulus x₀ ∈ [2^{q-1}, 2^{q+1}]`. -/
theorem MixedWeightedChart.laterBinLog_radius (X : MixedWeightedChart word A) (j : Fin m)
    (hj : j.val < X.binLimit) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ (W : ℝ), 1 ≤ W → ∀ x₀ : ComplexSpace (n + k),
      complexOrdinaryPart x₀ ∈ Metric.ball (fun i => (b i : ℂ)) X.radius →
      (∀ l : Fin m, j ≤ l → ‖flagScales X.extension x₀ l‖ ≤ W) →
      ∀ r : ℝ, 0 < r → r ≤ C₁ / W ^ (m + 1) →
      ∃ g : ComplexSpace (n + k) → ℂ, AnalyticOnNhd ℂ g (Metric.ball x₀ r) ∧
        (∀ x ∈ Metric.ball x₀ r, binModulus X.extension X.binNode x = Real.exp (g x).re) ∧
        (∀ x ∈ Metric.ball x₀ r, ‖g x - g x₀‖ ≤ 1) ∧
        (∀ q : ℤ, binModulus X.extension X.binNode x₀ ∈ Set.Icc ((2 : ℝ) ^ (q - 1)) ((2 : ℝ) ^ (q + 1)) →
          ∀ x ∈ Metric.ball x₀ r, binModulus X.extension X.binNode x ∈ binRange q) ∧
        (∀ x ∈ Metric.ball x₀ r, ∀ l : Fin m, j ≤ l →
          ‖flagScales X.extension x l - flagScales X.extension x₀ l‖ ≤ 1) := by
  classical
  obtain ⟨Cpm, hCpm1, hpm⟩ := X.point_motion
  obtain ⟨Lb, hLb0, hLb⟩ := localId_background_lipschitz X X.binNode
  set Cc : ℝ := ∑ l : Fin m, |F.coefficient X.binNode l| with hCc
  have hCc0 : 0 ≤ Cc := Finset.sum_nonneg fun l _ => abs_nonneg _
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_le : Real.log 2 ≤ 1 :=
    (Real.log_le_sub_one_of_pos zero_lt_two).trans (by norm_num)
  set δ : ℝ := Real.log 2 / (2 * (Cc + 1)) with hδ
  have hδpos : 0 < δ := by rw [hδ]; positivity
  have hδ1 : δ ≤ 1 := by
    rw [hδ, div_le_one (by positivity)]
    linarith
  have hCcδ : Cc * δ ≤ Real.log 2 / 2 := by
    rw [hδ, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  set C₁ : ℝ := min (min (δ / Cpm ^ (m + 1)) (Real.log 2 / (2 * (Lb + 1)))) 1 with hC₁
  have hC₁pos : 0 < C₁ := by
    rw [hC₁]
    refine lt_min (lt_min (by positivity) (by positivity)) one_pos
  refine ⟨C₁, hC₁pos, ?_⟩
  intro W hW x₀ hx₀ hZ r hr hrC
  have hWpos : 0 < W := lt_of_lt_of_le one_pos hW
  have hkb : X.binNode ∉ Set.range F.freeNode := X.bin_dependent
  have hPow : (1 : ℝ) ≤ W ^ (m + 1) := one_le_pow₀ hW
  have hrδ : r ≤ δ / (Cpm * W) ^ (m + 1) := by
    have h1 : C₁ ≤ δ / Cpm ^ (m + 1) := (min_le_left _ _).trans (min_le_left _ _)
    have h2 : C₁ / W ^ (m + 1) ≤ δ / (Cpm * W) ^ (m + 1) := by
      rw [mul_pow, div_le_div_iff₀ (by positivity) (by positivity)]
      have h3 : C₁ * Cpm ^ (m + 1) ≤ δ := by
        rwa [le_div_iff₀ (by positivity)] at h1
      have hW' : 0 ≤ W ^ (m + 1) := by positivity
      nlinarith [mul_le_mul_of_nonneg_right h3 hW']
    exact hrC.trans h2
  have hr1 : r ≤ Real.log 2 / (2 * (Lb + 1)) := by
    have h1 : C₁ ≤ Real.log 2 / (2 * (Lb + 1)) := (min_le_left _ _).trans (min_le_right _ _)
    have hC0 : 0 ≤ C₁ := hC₁pos.le
    calc r ≤ C₁ / W ^ (m + 1) := hrC
      _ ≤ C₁ := div_le_self hC0 hPow
      _ ≤ Real.log 2 / (2 * (Lb + 1)) := h1
  have hmot : ∀ x ∈ Metric.ball x₀ r, complexOrdinaryPart x ∈ X.baseData.ordinaryDomain ∧
      complexOrdinaryPart x ∈ Metric.ball (fun i => (b i : ℂ)) (2 * X.radius) ∧
      ∀ l : Fin m, j ≤ l → ‖flagScales X.extension x l - flagScales X.extension x₀ l‖ ≤ δ := by
    intro x hx
    have hdist : ‖x - x₀‖ < δ / (Cpm * W) ^ (m + 1) :=
      lt_of_lt_of_le (by simpa [Metric.mem_ball, dist_eq_norm] using hx) hrδ
    have hcore := hpm j W δ hW hδpos hδ1 x₀ x hx₀ hZ hdist
    exact ⟨hcore.1, Metric.ball_subset_ball (by linarith [X.radius_pos]) hcore.2.1,
      fun l hl => hcore.2.2.2.2 l hl⟩
  have hnormOrd : ∀ x y : ComplexSpace (n + k), ‖complexOrdinaryPart x - complexOrdinaryPart y‖ ≤ ‖x - y‖ := by
    intro x y
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_
    exact norm_le_pi_norm (x - y) (Fin.castAdd k i)
  let g : ComplexSpace (n + k) → ℂ := fun x =>
    ∑ l, (F.coefficient X.binNode l : ℂ) * flagScales X.baseExtension x l +
      X.baseExtension.background (complexOrdinaryPart x) X.binNode
  have hmod : ∀ x : ComplexSpace (n + k), binModulus X.extension X.binNode x = Real.exp (g x).re := by
    intro x
    show ‖flagScales X.extension x X.binNode‖ = Real.exp (g x).re
    rw [show flagScales X.extension x X.binNode = flagScales X.baseExtension x X.binNode from rfl,
      localId_flagScales_dependent X.baseExtension hkb x, Complex.norm_exp]
  have hosc_log2 : ∀ x ∈ Metric.ball x₀ r, ‖g x - g x₀‖ ≤ Real.log 2 := by
    intro x hx
    have hxb : ‖x - x₀‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hx
    have hdiff : ∀ l : Fin m, ‖(F.coefficient X.binNode l : ℂ) *
        (flagScales X.baseExtension x l - flagScales X.baseExtension x₀ l)‖ ≤ |F.coefficient X.binNode l| * δ := by
      intro l
      by_cases hc : F.coefficient X.binNode l = 0
      · simp [hc]
      · have hjl : j ≤ l := by
          have hlat : ¬ l.val + 1 < X.binLimit := fun h => hc (X.bin_row_later l h)
          exact Fin.le_def.mpr (by omega)
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left ((hmot x hx).2.2 l hjl) (abs_nonneg _)
    have hsum : ‖∑ l, (F.coefficient X.binNode l : ℂ) *
        (flagScales X.baseExtension x l - flagScales X.baseExtension x₀ l)‖ ≤ Cc * δ := by
      refine (norm_sum_le _ _).trans ?_
      rw [hCc, Finset.sum_mul]
      exact Finset.sum_le_sum fun l _ => hdiff l
    have hBdiff : ‖X.baseExtension.background (complexOrdinaryPart x) X.binNode -
        X.baseExtension.background (complexOrdinaryPart x₀) X.binNode‖ ≤ Lb * r := by
      have hu : complexOrdinaryPart x ∈ Metric.ball (fun i => (b i : ℂ)) (2 * X.radius) :=
        (hmot x hx).2.1
      have hv : complexOrdinaryPart x₀ ∈ Metric.ball (fun i => (b i : ℂ)) (2 * X.radius) :=
        Metric.ball_subset_ball (by linarith [X.radius_pos]) hx₀
      calc _ ≤ Lb * ‖complexOrdinaryPart x - complexOrdinaryPart x₀‖ := hLb _ _ hu hv
        _ ≤ Lb * ‖x - x₀‖ := mul_le_mul_of_nonneg_left (hnormOrd x x₀) hLb0
        _ ≤ Lb * r := mul_le_mul_of_nonneg_left hxb.le hLb0
    have hLr : Lb * r ≤ Real.log 2 / 2 := by
      have h1 : Lb * (Real.log 2 / (2 * (Lb + 1))) ≤ Real.log 2 / 2 := by
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      exact (mul_le_mul_of_nonneg_left hr1 hLb0).trans h1
    have hsplit : g x - g x₀ =
        ∑ l, (F.coefficient X.binNode l : ℂ) * (flagScales X.baseExtension x l - flagScales X.baseExtension x₀ l) +
        (X.baseExtension.background (complexOrdinaryPart x) X.binNode -
          X.baseExtension.background (complexOrdinaryPart x₀) X.binNode) := by
      dsimp only [g]
      simp only [mul_sub, Finset.sum_sub_distrib]
      ring
    rw [hsplit]
    refine (norm_add_le _ _).trans ?_
    linarith
  refine ⟨g, ?_, fun x _ => hmod x, fun x hx => (hosc_log2 x hx).trans hlog2_le, ?_, ?_⟩
  · refine (localId_binLog X.baseExtension X.binNode).mono ?_
    intro x hx
    exact (hmot x hx).1.1.1.1
  · intro q hq x hx
    have hnorm := hosc_log2 x hx
    have hre : |(g x).re - (g x₀).re| ≤ Real.log 2 := by
      have h1 := Complex.abs_re_le_norm (g x - g x₀)
      rw [Complex.sub_re] at h1
      exact h1.trans hnorm
    have hre_bounds := abs_sub_le_iff.mp hre
    have hexp_lo : binModulus X.extension X.binNode x₀ / 2 ≤ binModulus X.extension X.binNode x := by
      rw [hmod x₀, hmod x, ← Real.exp_log zero_lt_two, ← Real.exp_sub]
      exact Real.exp_le_exp.mpr (by linarith [hre_bounds.2])
    have hexp_hi : binModulus X.extension X.binNode x ≤ binModulus X.extension X.binNode x₀ * 2 := by
      rw [hmod x₀, hmod x, ← Real.exp_log zero_lt_two, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith [hre_bounds.1])
    have hq_lo : (2 : ℝ) ^ (q - 2) ≤ binModulus X.extension X.binNode x₀ / 2 := by
      have hpow : (2 : ℝ) ^ (q - 1) = (2 : ℝ) ^ (q - 2) * 2 := by
        have hsub : q - 1 = q - 2 + 1 := by ring
        rw [hsub, zpow_add_one₀ (by norm_num)]
      linarith [hq.1, hpow]
    have hq_hi : binModulus X.extension X.binNode x₀ * 2 ≤ (2 : ℝ) ^ (q + 2) := by
      have hpow : (2 : ℝ) ^ (q + 2) = (2 : ℝ) ^ (q + 1) * 2 := by
        have hadd : q + 2 = q + 1 + 1 := by ring
        rw [hadd, zpow_add_one₀ (by norm_num)]
      linarith [hq.2, hpow]
    exact ⟨hq_lo.trans hexp_lo, hexp_hi.trans hq_hi⟩
  · intro x hx l hl
    exact ((hmot x hx).2.2 l hl).trans hδ1

/-- The bin weight is smooth on a ball where the bin modulus is `exp (Re g)` for a holomorphic `g`. -/
theorem MixedWeightedChart.laterWeight_contDiffOn (X : MixedWeightedChart word A) (q : ℤ)
    (x₀ : ComplexSpace (n + k)) (r : ℝ)
    (g : ComplexSpace (n + k) → ℂ) (hg : AnalyticOnNhd ℂ g (Metric.ball x₀ r))
    (hmod : ∀ x ∈ Metric.ball x₀ r, binModulus X.extension X.binNode x = Real.exp (g x).re) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => (X.weight q x : ℂ)) (Metric.ball x₀ r) := by
  have hsmooth : ContDiff ℝ (⊤ : ℕ∞) binBump := by
    unfold binBump
    exact (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).comp
      (contDiff_id.add contDiff_const) |>.sub (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞)))
  have hgR : ContDiffOn ℝ (⊤ : ℕ∞) g (Metric.ball x₀ r) :=
    ContDiffOn.restrict_scalars ℝ (hg.contDiffOn Metric.isOpen_ball.uniqueDiffOn)
  have hre : ContDiffOn ℝ (⊤ : ℕ∞) (fun x => (g x).re) (Metric.ball x₀ r) :=
    Complex.reCLM.contDiff.comp_contDiffOn hgR
  have hcomp : ContDiffOn ℝ (⊤ : ℕ∞) (fun x => binBump ((g x).re / Real.log 2 - q)) (Metric.ball x₀ r) := by
    refine hsmooth.comp_contDiffOn ?_
    exact (hre.div_const _).sub contDiffOn_const
  refine (Complex.ofRealCLM.contDiff.comp_contDiffOn hcomp).congr ?_
  intro x hx
  simp only [Function.comp, Complex.ofRealCLM_apply]
  congr 1
  unfold MixedWeightedChart.weight binWeight
  rw [hmod x hx, Real.logb, Real.log_exp]

theorem laterJet_eqOn {d : ℕ} {U : Set (ComplexSpace d)} (hU : IsOpen U) {f g : ComplexSpace d → ℂ}
    (hfg : Set.EqOn f g U) : ∀ word : List (ComplexDerivativeSlot d),
    Set.EqOn (complexIndependentJet word f) (complexIndependentJet word g) U := by
  intro word
  induction word generalizing f g with
  | nil => exact hfg
  | cons slot rest ih =>
    obtain ⟨j, im⟩ := slot
    intro y hy
    have hev : complexIndependentJet rest f =ᶠ[nhds y] complexIndependentJet rest g :=
      (ih hfg).eventuallyEq_of_mem (hU.mem_nhds hy)
    show fderiv ℝ (complexIndependentJet rest f) y _ = fderiv ℝ (complexIndependentJet rest g) y _
    rw [hev.fderiv_eq]

theorem laterJet_contDiffOn {d : ℕ} {U : Set (ComplexSpace d)} (hU : IsOpen U) {f : ComplexSpace d → ℂ}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) : ∀ word : List (ComplexDerivativeSlot d),
    ContDiffOn ℝ (⊤ : ℕ∞) (complexIndependentJet word f) U := by
  intro word
  induction word with
  | nil => exact hf
  | cons slot rest ih => exact (ih.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const

theorem laterJet_zero {d : ℕ} (word : List (ComplexDerivativeSlot d)) :
    complexIndependentJet word (fun _ => (0 : ℂ)) = fun _ => 0 := by
  induction word with
  | nil => rfl
  | cons slot rest ih =>
    obtain ⟨j, im⟩ := slot
    funext y
    show fderiv ℝ (complexIndependentJet rest (fun _ => (0 : ℂ))) y _ = 0
    rw [ih]
    simp

theorem laterJet_add {d : ℕ} {U : Set (ComplexSpace d)} (hU : IsOpen U) {f g : ComplexSpace d → ℂ}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) (hg : ContDiffOn ℝ (⊤ : ℕ∞) g U) :
    ∀ word : List (ComplexDerivativeSlot d),
    Set.EqOn (complexIndependentJet word (fun y => f y + g y))
      (fun y => complexIndependentJet word f y + complexIndependentJet word g y) U := by
  intro word
  induction word generalizing f g with
  | nil => intro y _; rfl
  | cons slot rest ih =>
    obtain ⟨j, im⟩ := slot
    intro y hy
    have hev : complexIndependentJet rest (fun y => f y + g y) =ᶠ[nhds y]
        fun y' => complexIndependentJet rest f y' + complexIndependentJet rest g y' :=
      (ih hf hg).eventuallyEq_of_mem (hU.mem_nhds hy)
    have hdf : DifferentiableAt ℝ (complexIndependentJet rest f) y :=
      ((laterJet_contDiffOn hU hf rest) y hy).differentiableWithinAt (by simp) |>.differentiableAt
        (hU.mem_nhds hy)
    have hdg : DifferentiableAt ℝ (complexIndependentJet rest g) y :=
      ((laterJet_contDiffOn hU hg rest) y hy).differentiableWithinAt (by simp) |>.differentiableAt
        (hU.mem_nhds hy)
    show fderiv ℝ (complexIndependentJet rest (fun y => f y + g y)) y _ =
      fderiv ℝ (complexIndependentJet rest f) y _ + fderiv ℝ (complexIndependentJet rest g) y _
    rw [hev.fderiv_eq, fderiv_fun_add hdf hdg]
    rfl

theorem laterJet_finset_sum {d : ℕ} {U : Set (ComplexSpace d)} (hU : IsOpen U) {ι : Type} [DecidableEq ι]
    (S : Finset ι) (F : ι → ComplexSpace d → ℂ) (hF : ∀ p ∈ S, ContDiffOn ℝ (⊤ : ℕ∞) (F p) U)
    (word : List (ComplexDerivativeSlot d)) :
    Set.EqOn (complexIndependentJet word (fun y => ∑ p ∈ S, F p y))
      (fun y => ∑ p ∈ S, complexIndependentJet word (F p) y) U := by
  induction S using Finset.induction_on with
  | empty =>
    intro y _
    simp only [Finset.sum_empty]
    rw [laterJet_zero word]
  | insert a S ha ih =>
    intro y hy
    have hFa : ContDiffOn ℝ (⊤ : ℕ∞) (F a) U := hF a (Finset.mem_insert_self a S)
    have hS : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => ∑ p ∈ S, F p y) U :=
      ContDiffOn.sum (fun p hp => hF p (Finset.mem_insert_of_mem hp))
    have hEq : (fun y : ComplexSpace d => ∑ p ∈ insert a S, F p y) =
        fun y => F a y + ∑ p ∈ S, F p y := by
      funext y
      rw [Finset.sum_insert ha]
    rw [hEq]
    have h1 := laterJet_add hU hFa hS word hy
    rw [h1]
    have h2 := ih (fun p hp => hF p (Finset.mem_insert_of_mem hp)) hy
    have h2' : complexIndependentJet word (fun y => ∑ p ∈ S, F p y) y =
        ∑ p ∈ S, complexIndependentJet word (F p) y := h2
    show complexIndependentJet word (F a) y + complexIndependentJet word (fun y => ∑ p ∈ S, F p y) y =
      ∑ p ∈ insert a S, complexIndependentJet word (F p) y
    rw [h2', Finset.sum_insert ha]

end Hilbert16.MixedLayers
