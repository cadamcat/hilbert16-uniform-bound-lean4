import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.InnerBox
import Hilbert16.MixedLayers.Weighted.Pending.TerminalLeafBall
import Hilbert16.MixedLayers.Weighted.Pending.TerminalRealIdentity
import Hilbert16.MixedLayers.Weighted.Pending.TerminalValue
import Hilbert16.MixedLayers.Weighted.Plan
import Hilbert16.MixedLayers.Weighted.RawJet
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.PlanRoom
import Hilbert16.Retest.FormalArray
/-! # Weighted terminal coefficients on connected plan rooms -/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

/-- An ordinary germ built from a real-analytic function is that function's germ. -/
private theorem terminal_ordinaryGermAt_eq_ofFun {g : Space n → ℂ} (hg : AnalyticAt ℝ g b) :
    ordinaryGermAt b g = ComplexOrdinaryGerm.ofFun g hg := by
  unfold ordinaryGermAt
  exact dif_pos hg

/-- A holomorphic representative of a coefficient germ equal to `ofFun g` agrees with `g` on real
points near the base point. -/
private theorem terminal_eventuallyEq_of_coefficient_germ {c : ComplexOrdinaryGerm b}
    (U : OrdinaryCoefficient n b c) {g : Space n → ℂ} (hg : AnalyticAt ℝ g b)
    (hc : c = ComplexOrdinaryGerm.ofFun g hg) :
    (fun t : Space n => U.value (fun j => ((t j : ℝ) : ℂ))) =ᶠ[nhds b] g := by
  subst hc
  have h2 : ((fun t : Space n => U.value (fun j => ((t j : ℝ) : ℂ))) : Filter.Germ (nhds b) ℂ) =
      ((g : Space n → ℂ) : Filter.Germ (nhds b) ℂ) := U.coefficient_germ
  exact Filter.Germ.coe_eq.mp h2

/-- The chart's terminal germ function is the real restriction of `leafValue`. -/
private theorem terminal_leaf_fun_eq (X : MixedWeightedChart word A) (e : Space m) :
    (fun t : Space n =>
      if hν : 0 ≤ weightedCharge X.lead X.leadCoeff e then
        ((X.basePres _ hν).withRoomValue (X.room _ hν true (X.finalBin e))
          (X.room_open _ hν true (X.finalBin e)) (X.value _ hν true (X.finalBin e))
          (X.value_analytic _ hν true (X.finalBin e))).extract m le_rfl e
            (Fin.append (complexify t) (0 : ComplexSpace k))
      else 0) =
    (fun t : Space n => X.leafValue e (fun j => ((t j : ℝ) : ℂ))) := by
  funext t
  unfold MixedWeightedChart.leafValue MixedWeightedChart.charge MixedWeightedChart.pres complexify
  rfl

/- Proof sketch. Let e = α.terminalExponent h and U be the actual jet coefficient. Membership
in planRoom puts w in the connected component of U.domain ∩ X.boxRoom containing the germ.
Both U.value and X.leafValue e are analytic there; for the latter use leafValue_ball_bound.
Use harray, tree_array, X.leaf and the definition of leafValue to identify their real germs.
The ordinaryGermAt and coefficient_germ transports are the elementary two private arguments in
the charge proof. terminalAnalytic_eventuallyEq_of_real_agree gives complex local equality;
AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq extends it on that same component.
Source: `08-mixed.tex:1381–1405`; `04-calculus.tex:245–277`. -/
/-- On a plan room the actual requested terminal coefficient equals the chart's terminal value.
Source: `08-mixed.tex:1381–1405`; `04-calculus.tex:245–277`. -/
theorem MixedWeightedChart.coefficient_eq_leafValue (X : MixedWeightedChart word A)
    (array : PairedArray m n b) (harray : array = X.array) (W : PacketRequest m n k b)
    (sign : Bool) (α : PacketLabel m) (h : α.1 = Fin.last m) (hα : W.RequestedMainLabel sign α)
    {w : ComplexSpace n} (hw : w ∈ X.planRoom array W) :
    w ∈ ((X.jet array).coefficient sign (α.terminalExponent h)).domain ∧
      ((X.jet array).coefficient sign (α.terminalExponent h)).value w =
        X.leafValue (α.terminalExponent h) w := by
  subst harray
  obtain ⟨-, hwLeaf, -⟩ := hw
  -- the plan room lies in the component of the coefficient domain meeting the box room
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
  have hEx : ∃ r M : ℝ, 0 < r ∧ 0 ≤ M ∧ ∀ w ∈ X.boxRoom,
      AnalyticOnNhd ℂ (X.leafValue e) (Metric.ball w r) ∧
        ∀ w' ∈ Metric.ball w r, ‖X.leafValue e w'‖ ≤ M :=
    X.leafValue_ball_bound e
  rcases hEx with ⟨ρ, _M, hρ, _hM, hleafBall⟩
  have hG : AnalyticOnNhd ℂ (X.leafValue e) V := fun x hx =>
    (hleafBall x (hVsub hx).2).1 x (Metric.mem_ball_self hρ)
  -- the terminal value is real-analytic at the base point, so the leaf germ is an ordinary germ
  have hcoe : AnalyticAt ℝ (fun t : Space n => (fun j => ((t j : ℝ) : ℂ))) b :=
    AnalyticAt.pi fun j => (Complex.ofRealCLM.analyticAt _).comp
      ((ContinuousLinearMap.proj j : Space n →L[ℝ] ℝ).analyticAt _)
  have hG_real : AnalyticAt ℝ (X.leafValue e) (fun j => ((b j : ℝ) : ℂ)) :=
    ((hleafBall _ X.germ_mem_boxRoom).1 _ (Metric.mem_ball_self hρ)).restrictScalars
  have hreal : AnalyticAt ℝ (fun t : Space n => X.leafValue e (fun j => ((t j : ℝ) : ℂ))) b :=
    AnalyticAt.comp (g := X.leafValue e) (f := fun t : Space n => (fun j => ((t j : ℝ) : ℂ)))
      (x := b) hG_real hcoe
  have hc : ((X.jet X.array).tree.array sign).coeff (exponentOfCoordinates m e) =
      ComplexOrdinaryGerm.ofFun (fun t : Space n => X.leafValue e (fun j => ((t j : ℝ) : ℂ))) hreal := by
    rw [(X.jet X.array).tree_array, X.leaf sign e, terminal_leaf_fun_eq X e]
    exact terminal_ordinaryGermAt_eq_ofFun hreal
  have hgerm : (fun t : Space n => U.value (fun j => ((t j : ℝ) : ℂ))) =ᶠ[nhds b]
      (fun t : Space n => X.leafValue e (fun j => ((t j : ℝ) : ℂ))) :=
    terminal_eventuallyEq_of_coefficient_germ U hreal hc
  -- real agreement on a small ball around the base point, inside V
  have hgerm' : ∀ᶠ y in nhds b, U.value (fun j => ((y j : ℝ) : ℂ)) =
      X.leafValue e (fun j => ((y j : ℝ) : ℂ)) := hgerm
  obtain ⟨ε, hε, hεgerm⟩ := Metric.eventually_nhds_iff.mp hgerm'
  obtain ⟨ε₁, hε₁, hballV⟩ := Metric.isOpen_iff.mp hVopen _ hVb
  have hrpos : 0 < min ε₁ ε := lt_min hε₁ hε
  have hsub : Metric.ball (fun j => (b j : ℂ)) (min ε₁ ε) ⊆ V :=
    (Metric.ball_subset_ball (min_le_left _ _)).trans hballV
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
  have hFG := terminalAnalytic_eventuallyEq_of_real_agree (x₀ := b)
    (c := fun j => (b j : ℂ)) (hF.mono hsub) (hG.mono hsub) (Metric.mem_ball_self hrpos) hagree
  have hEq : EqOn U.value (X.leafValue e) V :=
    AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq hF hG hVpre hVb hFG
  exact ⟨(hVsub hwV).1, hEq hwV⟩

end Hilbert16.MixedLayers
