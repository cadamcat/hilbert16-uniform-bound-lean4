import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ChartRoomContinuation.InitialFamilyMixedRealJets
import Hilbert16.FlagPaths.RealCalc
/-! # Divergence of real references, rates and gaps in a selected family -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Filter Set Hilbert16.Blueprint Hilbert16.FlagPaths

/-- On each fixed selected path, the family real floor can be requested
at any target. The thresholds depend on that target and the upper jet
constants are fixed.
Source: `02-flags.tex:338–424` and `04-calculus.tex:46–57,795–817`. -/
theorem initialFamily_real_divergence
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {R : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b R ι) {V : FlagSequence F} (saturated : Saturated V)
    {θ M : ℝ} (θPositive : 0 < θ) (angles : ∀ i j, θ ≤ (A.test i).geometry.epsilon j)
    (backgroundCap : 0 ≤ M) (N : ℕ) (positiveOrder : 1 ≤ N)
    (order : ∀ i, N ≤ (A.test i).geometry.jetOrder)
    (i : ι) (P : FreePath F) (same : P.freeLog = (A.test i).path.freeLog) (rules : FollowsFreeRules P)
    (cut : ℝ) (pathStart : P.start ≤ cut) (oldCut : (A.test i).workingAnchor - R.backstep ≤ cut)
    (background : ∀ u, cut < u → ∀ j a, a ≤ N →
      |iteratedDeriv a (fun v => P.referenceBackground v j) u| ≤ M) :
    (∀ j, Tendsto (P.referenceLog j) atTop atTop) ∧
    (∀ j, Tendsto (P.rate j) atTop atTop) ∧
    ∀ j l, j < l → Tendsto (fun u => P.referenceLog j u - P.referenceLog l u) atTop atTop := by
  obtain ⟨B, p, _, estimates⟩ :=
    initialFamily_mixed_real_jets_exists A saturated θPositive angles backgroundCap N positiveOrder order
  have above (target : ℝ) : ∀ᶠ u in atTop,
      (∀ j, target ≤ P.referenceLog j u ∧ P.referenceLog j u / 2 ≤ P.rate j u) ∧
      ∀ j l, j < l → target ≤ P.referenceLog j u - P.referenceLog l u := by
    obtain ⟨U, h⟩ := estimates target
    filter_upwards [eventually_ge_atTop U, eventually_gt_atTop cut] with u hu cutLate
    obtain ⟨node, gap⟩ := h i P u hu (pathStart.trans_lt cutLate) (oldCut.trans_lt cutLate)
      same rules (background u cutLate)
    exact ⟨fun j => ⟨(le_max_right _ _).trans (node j).1, (node j).2.1⟩,
      fun j l jl => (le_max_right _ _).trans (gap j l jl).1⟩
  refine ⟨?_, ?_, ?_⟩
  · intro j
    apply tendsto_atTop.2
    exact fun goal => (above goal).mono (fun u h => (h.1 j).1)
  · intro j
    apply tendsto_atTop.2
    intro goal
    exact (above (2 * goal)).mono (fun u h => by
      obtain ⟨lower, rate⟩ := h.1 j
      linarith only [lower, rate])
  · intro j l jl
    apply tendsto_atTop.2
    exact fun goal => (above goal).mono (fun u h => h.2 j l jl)

#print axioms initialFamily_real_divergence

end Hilbert16.FramePolynomial.ChartRoomAssembly
