import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.FreeRuleAvailability
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.SourceRatios.Part1
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagCalculus.ZeroTrees
import Hilbert16.Blueprint.FlagCalculus.ZeroUpgrade.Part1
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ClockValues
import Hilbert16.CleanRoom.Calculus.NumberWeightedUpgradeBound
import Hilbert16.CleanRoom.Calculus.TerminalEarlierFold
import Hilbert16.CleanRoom.Calculus.TerminalPrefixReindex
import Hilbert16.CleanRoom.Calculus.TerminalRawGrowthClock
import Hilbert16.CleanRoom.Calculus.TerminalUpgradeOnTail
import Hilbert16.CleanRoom.Calculus.TerminalUpgradeTransport
import Hilbert16.CleanRoom.Tools.JointLawSelectedCofinalFamily
import Hilbert16.Separation.ClockValue
import Hilbert16.Separation.CoupledGrowthPropagation
import Hilbert16.Separation.ProxyNarrowingControls
import Hilbert16.Separation.SuccessorFamilies
import Hilbert16.Separation.UniformFamilies
/-! # The donor of an earlier child along the retained tail

The donor is upgraded on its own sufficiently late family. On the
corresponding tail of the parent it provides the estimate of the same
evaluated coefficient, on its selected contour.
Source: `03-separation.tex:91–112,1065–1116,1211–1287,1335–1427`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Separation Filter Set
open scoped Topology BigOperators

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m} {ell : Space m}

namespace UniformPrefixTail

variable {P Q : UniformPrefixFamily D p ell} {N : ℕ}

/-- Read any request-independent field of a member test on its original index. -/
theorem testField {α : Sort _} (tail : UniformPrefixTail P Q N)
    (read : ∀ {R : PacketRequest m n k b}, PacketTest F n b R → α) (i : ℕ) :
    read (Q.source.family.test i) = read (P.source.family.test (i + N)) := by
  rcases P with ⟨R, S, coupling, window, clock, offset, cert⟩
  rcases Q with ⟨R', S', coupling', window', clock', offset', cert'⟩
  have req := tail.request
  dsimp only at req
  subst R'
  have source := eq_of_heq tail.source
  dsimp only at source ⊢
  rw [source]
  rfl

/-- The selected lift has the same value after restriction. -/
theorem lift (tail : UniformPrefixTail P Q N) (i : ℕ) :
    (Q.source.evaluation i).lift = (P.source.evaluation (i + N)).lift := by
  rcases P with ⟨R, S, coupling, window, clock, offset, cert⟩
  rcases Q with ⟨R', S', coupling', window', clock', offset', cert'⟩
  have req := tail.request
  dsimp only at req
  subst R'
  have source := eq_of_heq tail.source
  dsimp only at source ⊢
  rw [source]
  rfl

end UniformPrefixTail

/-- The selected relative-gap estimate reads the global free rules also
used by the tube of a preceding free node. -/
theorem precedingFreeRules_of_follows {R : PacketRequest m n k b}
    {A : ControlledPacketTests F b R ℕ} (h : ∀ i, FollowsFreeRules (A.test i).path) :
    A.PrecedingFreeRules p := by
  intro i hp t eq
  exact (h i).exists_freeNodeRule t

/-- The fixed comparison clock after reading an upgraded donor on the parent. -/
def selectedDonorClock (old v offset backstep safe rate : ℝ) (depth : ℕ) : ℝ :=
  max old (max (selectedUpgradeClock v safe rate depth + 4)
    (max 0 offset + selectedUpgradeMargin v backstep safe rate depth + 4))

private theorem clockValue_le_of_bound {H : RateThreshold m} {v : ℝ}
    (positive : 0 ≤ v) (cap : ClockValuesAtMost H v) : clockValue H ≤ v := by
  unfold clockValue
  have fold (l : List ℝ) (entries : ∀ a ∈ l, a ≤ v) : l.foldr max 0 ≤ v := by
    induction l with
    | nil => exact positive
    | cons a l ih =>
      exact max_le (entries a List.mem_cons_self) (ih (fun x hx => entries x (List.mem_cons_of_mem _ hx)))
  apply fold
  intro a mem
  obtain ⟨entry, h, rfl⟩ := List.mem_map.mp mem
  exact cap entry (List.mem_filter.mp h).1 (isClock_eq (List.mem_filter.mp h).2)

set_option maxHeartbeats 6000000 in
/-- The weighted donor upgrade supplies the earlier-child estimate on an
exact tail of the parent, with a clock computed before the family. -/
theorem earlierUpgrade_of_selected_donor (P : UniformPrefixFamily D p ell) (c : ℝ)
    (hp : p.val + 1 < m) (P' : UniformPrefixFamily D ⟨p.val + 1, hp⟩ (Function.update ell p c))
    {N : ℕ} (same : ∀ i, SamePacketPath (P.source.family.test (i + N)) (P'.source.family.test i))
    (lifts : ∀ i, (P'.source.evaluation i).lift = (P.source.evaluation (i + N)).lift)
    (exact : P.source.Exact) (exact' : P'.source.Exact)
    (certP : ∀ n : ℕ, D.uniform_forward_anchors.certified P.request
      (P.source.reindexCofinal (fun i => i + n) (tendsto_add_atTop_nat n)))
    (certP' : ∀ n : ℕ, D.uniform_forward_anchors.certified P'.request
      (P'.source.reindexCofinal (fun i => i + n) (tendsto_add_atTop_nat n)))
    (regime : PacketRegimeWitness C) (rules : ∀ i, FollowsFreeRules (P'.source.family.test i).path)
    (zero : ZeroSubtree C.tree (PacketLabel.child p (prefixCoefficients ell p) c))
    (coupledZero : CoupledSubtreeZero C ⟨p.val + 1, hp⟩ (Function.update ell p c))
    {vOld v offset : ℝ} (v0 : 0 ≤ v)
    (anchor : ∀ i, (P'.source.family.test i).workingAnchor ≤ (P'.source.family.test i).path.anchor + offset)
    (parentClock : ClockValuesAtMost P.coupling.control.far.threshold vOld)
    (controlClock : ClockValuesAtMost P'.coupling.control.far.threshold v)
    (boundsClock : ClockValuesAtMost P'.coupling.coupled.bounds.threshold v)
    (innerClock : ∀ h, ClockValuesAtMost (P'.coupling.control.inner_proxies h).far.threshold v)
    (innerOffset : ∀ h, (P'.coupling.control.inner_proxies h).offset = 0)
    {e acoef σ₀ ε₀ : ℝ} (he : 0 < e) (angles : ∀ i j, e ≤ (P'.source.family.test i).geometry.epsilon j)
    (hacoef : 0 < acoef) (coeff : ∀ r child, 0 < F.coefficient r child → acoef ≤ F.coefficient r child)
    (hσ₀ : 0 < σ₀) (hσ : σ₀ ≤ P'.coupling.coupled.sourcePrecision)
    (hε : ∑ j, P'.coupling.control.epsilon j ≤ ε₀) :
    let V := selectedDonorClock vOld v offset P'.request.backstep P'.request.safeIntervalLength
      D.uniform_forward_anchors.rateConstant (p.val + 1)
    let comparison := (2 + |P'.coupling.control.sideWeight| * (m : ℝ)) * (Real.exp 1 + 1)
    ∃ (M : ℕ) (Q : UniformPrefixFamily D p ell) (U : UniformChildUpgrade Q c),
      UniformPrefixTail P Q (M + N) ∧ clockValue U.far ≤ V ∧ e ≤ U.epsilon ∧
      weightedUpgradeRate m σ₀ e comparison 6 acoef (∑ r, ∑ l, |F.coefficient r l|) ε₀ ≤ U.precision := by
  dsimp only
  let rate := D.uniform_forward_anchors.rateConstant
  let V := selectedDonorClock vOld v offset P'.request.backstep P'.request.safeIntervalLength rate (p.val + 1)
  obtain ⟨M, T, B, upgrade, tailT, controls, comparison, precision, length, clock⟩ :=
    exists_selected_upgrade_on_tail P' (Nat.succ_pos p.val) exact' certP' regime coupledZero rules
      (precedingFreeRules_of_follows rules) v0 controlClock boundsClock innerClock innerOffset
      he angles hacoef coeff hσ₀ hσ hε
  obtain ⟨Q, request, source, control, bounds⟩ := exists_uniform_prefix_on_cofinal P exact
    (fun i => i + (M + N)) (tendsto_add_atTop_nat (M + N)) (certP (M + N))
  have tailQ : UniformPrefixTail P Q (M + N) := ⟨request, source, control, bounds⟩
  have path i : SamePacketPath (Q.source.family.test i) (T.source.family.test i) := by
    have pathT := tailT.testField (fun t => t.path) i
    have pathQ := tailQ.testField (fun t => t.path) i
    rcases same (i + M) with ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩
    rw [Nat.add_assoc] at h₁ h₂ h₃ h₄ h₅ h₆
    exact ⟨by rw [pathQ, pathT]; exact h₁, by rw [pathQ, pathT]; exact h₂,
      by rw [pathQ, pathT]; exact h₃, by rw [pathQ, pathT]; exact h₄,
      by rw [pathQ, pathT]; exact h₅, by
        rw [tailQ.testField (fun t => t.ordinary.value), tailT.testField (fun t => t.ordinary.value)]
        exact h₆⟩
  have lift i : (T.source.evaluation i).lift = (Q.source.evaluation i).lift := by
    rw [tailT.lift, tailQ.lift, ← Nat.add_assoc]
    exact lifts (i + M)
  have offsetT i : (T.source.family.test i).workingAnchor ≤ (T.source.family.test i).path.anchor + offset := by
    rw [tailT.testField (fun t => t.workingAnchor), tailT.testField (fun t => t.path)]
    exact anchor (i + M)
  obtain ⟨U, samePrecision, boundsU, eps, _⟩ := exists_uniform_upgrade_transport_on_paths Q c hp T path lift
    B controls upgrade offsetT (control.symm ▸ parentClock) clock zero
  have num : max vOld (max (selectedUpgradeClock v P'.request.safeIntervalLength rate (p.val + 1) + 4)
      (max 0 offset + upgrade.anchorMargin + 4)) ≤ V := by
    exact max_le_max le_rfl (max_le_max le_rfl (add_le_add_left (add_le_add_right length _) _))
  have V0 : 0 ≤ V := by
    dsimp [V, selectedDonorClock, selectedUpgradeMargin, selectedUpgradeClock, rate]
    have ratePos := D.uniform_forward_anchors.rateConstant_positive
    have hlog3 := Real.log_pos (by norm_num : (1 : ℝ) < 3)
    have hlog4 := Real.log_pos (by norm_num : (1 : ℝ) < 4)
    have extra := P'.request.backstep_nonnegative
    exact (by positivity : 0 ≤ max 0 offset + _ + 4).trans ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨M, Q, U, tailQ, clockValue_le_of_bound V0 (boundsU.mono num), ?_, ?_⟩
  · rw [eps]
    apply Finset.le_inf'
    intro j _
    rw [← T.source.controls.epsilon_fixed 0 j, tailT.testField (fun t => t.geometry.epsilon j)]
    exact angles _ _
  · rwa [← comparison, samePrecision]

#print axioms UniformPrefixTail.testField
#print axioms UniformPrefixTail.lift
#print axioms earlierUpgrade_of_selected_donor

end Hilbert16.CleanRoom
