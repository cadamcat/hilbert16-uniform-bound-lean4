import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.FreeRuleAvailability
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagCalculus.SourceRatios.Part1
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagCalculus.WeightedMaximum.Part1
import Hilbert16.Blueprint.FlagCalculus.ZeroTrees
import Hilbert16.Blueprint.FlagCalculus.ZeroUpgrade.Part1
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.NumberChildUpgradeStep
import Hilbert16.CleanRoom.Calculus.NumberExplicitRatios
import Hilbert16.CleanRoom.Calculus.NumberMovedColumns
import Hilbert16.CleanRoom.Calculus.NumberProxyComparison
import Hilbert16.CleanRoom.Calculus.NumberSlopeSourceRatios
import Hilbert16.CleanRoom.Calculus.NumberSpeedPremise
import Hilbert16.CleanRoom.Calculus.NumberUniformTransport
import Hilbert16.CleanRoom.Calculus.NumberWeightedPrecision
import Hilbert16.CleanRoom.Calculus.NumberWeightedUpgradeBound
import Hilbert16.Separation.Pending.UniformShiftWindow
import Hilbert16.Separation.ProxyNarrowingControls
import Hilbert16.Separation.ShiftedCopies
import Hilbert16.Separation.SourceEnvelopePackage
import Hilbert16.Separation.SuccessorFamilies
import Hilbert16.Separation.UniformFamilies
import Hilbert16.ZeroTargets.AnalyticDepth
import Hilbert16.ZeroTargets.PrelimPackage
import Hilbert16.ZeroTargets.SubtreePrelim
/-! # The uniform child upgrade of a step at a side-weight bound

The moved left columns of a uniform prefix family can be built from any quantitative control of its coupling; with a
control whose side-weight bound is `w`, the proxy family of the coupling has comparison `(2 + |w| m)(e + 1)`
(`exists_controlled_coupled_proxy_family_explicit`). So the upgrade of an earlier child on the next prefix family (as
`exists_uniform_child_upgrade_of_step_ge`) has precision at least `weightedUpgradeRate m σ₀ e c N acoef Sall ε₀` with
`c = (2 + |w| m)(e + 1)`, for any upper bound `w` of the side weights of the next source family.
Source: `03-separation.tex:321–433,901–907,1065–1092,1240–1256,1336–1427`. -/

set_option autoImplicit false

open Set Filter Hilbert16.Blueprint Hilbert16.Separation
open scoped Topology BigOperators

namespace Hilbert16.CleanRoom

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/-- The comparison of the proxies for the side-weight bound `w`. -/
noncomputable def weightComparison (m : ℕ) (w : ℝ) : ℝ :=
  (2 + |w| * (m : ℝ)) * (Real.exp 1 + 1)

/-- Moved left columns of a uniform prefix family at a positive depth from a given control of its coupling, with the
constants kept, the comparison of the proxies displayed and an upgrade back of the same precision onto one proxy
family of the coupling whose starts lie within one allowance of the anchors. -/
theorem exists_uniform_moved_columns_of_control {D : PacketData C} {p : Fin m} {ell : Space m}
    (P : UniformPrefixFamily D p ell) (hp : 0 < p.val) (Qc : CoupledQuantitativeControl P.coupling.coupled) :
    ∃ (R₁ : PacketRequest m n k b) (A₁ : ControlledPacketTests F b R₁ ℕ)
      (E₁ : ∀ q, PacketEvaluation C (A₁.test q)) (G₁ : CoupledFamily A₁ E₁ p ell)
      (Q₁ : CoupledQuantitativeControl G₁) (B₁ : CoupledProxyFamily G₁)
      (growth : CoupledProxyGrowth G₁ B₁) (_ : CoupledLeftColumns G₁ B₁ growth)
      (B₀ : CoupledProxyFamily P.coupling.coupled),
      ProxyNarrowingControls B₀ ∧
      (∃ K : ℝ, ∀ q,
        (B₀.narrowing q).geometry.commonStart ≤ (P.source.family.test q).workingAnchor + K) ∧
      (∀ q, (A₁.test q).path = (P.source.family.test q).path) ∧
      ((∀ B' : CoupledProxyFamily P.coupling.coupled, PreliminaryCoupledDecay P.coupling.coupled B') →
        PreliminaryCoupledDecay G₁ B₁) ∧
      G₁.sourcePrecision = P.coupling.coupled.sourcePrecision ∧ Q₁.epsilon = Qc.epsilon ∧
      B₁.comparison = B₀.comparison ∧ B₀.comparison = weightComparison m Qc.sideWeight ∧
      (∀ q j, (A₁.test q).geometry.epsilon j = (P.source.family.test q).geometry.epsilon j) ∧
      (∀ q, (A₁.test q).geometry.commonStart = (P.source.family.test q).geometry.commonStart) ∧
      ∀ upg : PrecedingTransitionUpgrade G₁ B₁,
        ∃ U : PrecedingTransitionUpgrade P.coupling.coupled B₀, U.precision = upg.precision := by
  obtain ⟨S⟩ := Packages.separation_source_envelope_proof P.coupling.coupled Qc
  obtain ⟨B₀, hB₀, hK, hcmp⟩ := exists_controlled_coupled_proxy_family_explicit P.coupling.coupled Qc S hp
  obtain ⟨_, ⟨g₀⟩⟩ := coupled_growth_propagation_proof P.coupling.coupled Qc B₀
  obtain ⟨Bk, ρ, hw⟩ := exists_uniform_shift_window P B₀ g₀
    (hK.imp fun _ h => ⟨0, fun q => (h q).trans (le_max_left _ _)⟩)
  obtain ⟨R₁, A₁, E₁, G₁, Q₁, B₁, growth₁, leftCol₁, hpath, hprelim, hsp, heps, hcomp, hgeps, hgcs, hupgrade⟩ :=
    exists_shifted_columns_explicit Qc hw
  exact ⟨R₁, A₁, E₁, G₁, Q₁, B₁, growth₁, leftCol₁, B₀, hB₀, hK, hpath, fun hdecay => hprelim (hdecay B₀),
    hsp, heps, hcomp, hcmp, hgeps, hgcs, hupgrade⟩

/-- The uniform child upgrade of a step at a precision fixed by numbers and an upper bound `w` of the side weights of
the next source family. -/
theorem exists_uniform_child_upgrade_of_step_weight (D : PacketData C)
    {p : Fin m} {ell : Space m} (P : UniformPrefixFamily D p ell) (c : ℝ) (hp : p.val + 1 < m)
    (below : UniformEarlierUpgrades P c)
    (zero : ZeroSubtree C.tree (PacketLabel.child p (prefixCoefficients ell p) c))
    (P' : UniformPrefixFamily D ⟨p.val + 1, hp⟩ (Function.update ell p c))
    (I : ∀ q, ChildIsolation (P.member q) c (below.upgrades q) hp)
    (hnext : ∀ q, (I q).next = P'.member q)
    (e : ℝ) (he : 0 < e) (heps : ∀ q j, e ≤ (P'.source.family.test q).geometry.epsilon j)
    (w : ℝ) (hw : ∀ q, (P'.source.family.test q).geometry.sideWeight ≤ w)
    (N L₀ : ℝ) (hN : 0 ≤ N) (hspeed : GapSpeedBelow P'.source.family N L₀)
    (acoef : ℝ) (hacoefpos : 0 < acoef)
    (hacoeff : ∀ r child, 0 < F.coefficient r child → acoef ≤ F.coefficient r child)
    (σ₀ ε₀ : ℝ) (hσ₀ : 0 < σ₀) (hσ : σ₀ ≤ P'.coupling.coupled.sourcePrecision)
    (hε : ∑ j, P'.coupling.control.epsilon j ≤ ε₀) :
    ∃ Uchild : UniformChildUpgrade P c,
      weightedUpgradeRate m σ₀ e (weightComparison m w) N acoef (∑ r, ∑ l, |F.coefficient r l|) ε₀ ≤
        Uchild.precision ∧
      Uchild.epsilon = Finset.univ.inf' ⟨p, Finset.mem_univ p⟩ P'.source.geometry.epsilon ∧
      ∀ q, (Uchild.upgrade q).contourHistory = P'.source.history q ∧
        (Uchild.upgrade q).contourLevel = ⟨p.val + 1, hp⟩ := by
  let Qc : CoupledQuantitativeControl P'.coupling.coupled :=
    { P'.coupling.control with sideWeight := w, side_weight_bound := hw }
  have prelim : ∀ B' : CoupledProxyFamily P'.coupling.coupled,
      PreliminaryCoupledDecay P'.coupling.coupled B' :=
    fun B' => Packages.separation_zero_subtree_preliminary_proof D D.pathSupply P'.coupling.coupled
      P'.coupling.selection P'.coupling.control B'
      (ZeroTargets.coupledSubtreeZero_of_child_zero zero)
  obtain ⟨R₁, A, E, G, Q, B, growth, L, B₀, hB₀, hK, hpaths, htransfer, hsp, hepsQ, hcomp, hcmp, hgeps, hgcs,
    hback⟩ := exists_uniform_moved_columns_of_control P' (Nat.succ_pos _) Qc
  let S := (Packages.separation_source_envelope_proof G Q).some
  have heps' : ∀ q j, e ≤ (A.test q).geometry.epsilon j := fun q j => by
    rw [hgeps q j]
    exact heps q j
  have hspeed' : ∀ i (j : Fin m) (hj : j.val + 1 < m) u, (A.test i).geometry.commonStart < u →
      L₀ ≤ (A.test i).path.referenceLog ⟨j.val + 1, hj⟩ u →
      L₀ ≤ (A.test i).path.referenceLog j u - (A.test i).path.referenceLog ⟨j.val + 1, hj⟩ u →
      ((A.test i).path.rate j u - (A.test i).path.rate ⟨j.val + 1, hj⟩ u) /
          ((A.test i).path.referenceLog j u - (A.test i).path.referenceLog ⟨j.val + 1, hj⟩ u) ≤
        N * (A.test i).path.rate ⟨j.val + 1, hj⟩ u := by
    intro i j hj u hu h1 h2
    rw [hpaths i] at h1 h2 ⊢
    rw [hgcs i] at hu
    exact hspeed i j hj u hu h1 h2
  obtain ⟨X, hXc, -, -, -⟩ := exists_explicit_source_ratios G Q S B growth e he heps' N L₀ hN hspeed'
    acoef hacoefpos hacoeff
  obtain ⟨W, hW⟩ := exists_weighted_maximum_precision G Q B growth X.toRatios L (htransfer prelim)
  have path_eq : ∀ {req₁ req₂ : PacketRequest m n k b}
      {t₁ : PacketTest F n b req₁} {t₂ : PacketTest F n b req₂},
      req₁ = req₂ → HEq t₁ t₂ → t₁.path = t₂.path := by
    intro req₁ req₂ t₁ t₂ hreq htests
    cases hreq
    exact congrArg (fun T => T.path) (eq_of_heq htests)
  have hrule : A.PrecedingFreeRules ⟨p.val + 1, hp⟩ := by
    intro q hp' t ht
    obtain ⟨seq, q_node, backstep, tuning, hnode⟩ :=
      (D.pathSupply.free_rules (P'.coupling.selection.selected q).history).exists_freeNodeRule t
    have hpath₁ : (P'.coupling.selection.selected q).test.path = (P'.source.family.test q).path :=
      path_eq (P'.coupling.selection.request q) (P'.coupling.selection.tests q)
    have hpath₂ : (A.test q).path = (P'.coupling.selection.selected q).test.path := by
      rw [hpaths q, ← hpath₁]
    exact ⟨seq, q_node, backstep, tuning, hpath₂ ▸ hnode⟩
  have hσG : σ₀ ≤ G.sourcePrecision := by rw [hsp]; exact hσ
  have hσW : σ₀ ≤ W.precision := by rw [hW]; exact hσG
  have hεQ : ∑ j, Q.epsilon j ≤ ε₀ := by rw [hepsQ]; exact hε
  have hcB : B.comparison ≤ weightComparison m w := (hcomp.trans hcmp).le
  obtain ⟨upgrade, hup⟩ := preceding_upgrade_of_weighted_ge G Q B growth X hXc L W hrule e he heps' N L₀ hN
    hspeed' acoef hacoefpos hacoeff σ₀ (weightComparison m w) ε₀ hσ₀ hσW hσG hcB hεQ
  obtain ⟨up, hupP⟩ := hback upgrade
  obtain ⟨Uchild, hprec, hepsU, hU⟩ :=
    exists_uniform_upgrade_transport_explicit P c hp below P' I hnext B₀ hB₀
      (hK.imp fun _ h => ⟨0, fun q => (h q).trans (le_max_left _ _)⟩) up zero
  refine ⟨Uchild, ?_, hepsU, hU⟩
  rw [hprec, hupP]
  exact hup

#print axioms exists_uniform_moved_columns_of_control
#print axioms exists_uniform_child_upgrade_of_step_weight

end Hilbert16.CleanRoom
