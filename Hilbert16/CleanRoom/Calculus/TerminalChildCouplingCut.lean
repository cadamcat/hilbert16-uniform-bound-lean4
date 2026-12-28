import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagCalculus.ZeroTrees
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ClockValues
import Hilbert16.CleanRoom.Calculus.NumberIsolationRate
import Hilbert16.CleanRoom.Calculus.SelectedChildPieceRate
import Hilbert16.CleanRoom.Calculus.SelectedChildSeamRate
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TerminalChildCouplingClock
import Hilbert16.CleanRoom.Calculus.TerminalChildOldJoinCut
import Hilbert16.CleanRoom.Calculus.TerminalGrowthGeometryClock
import Hilbert16.CleanRoom.Calculus.TerminalInnerInputsClock
import Hilbert16.CleanRoom.Calculus.TerminalNewJoinCut
import Hilbert16.CleanRoom.Calculus.TerminalSeamsClock
import Hilbert16.CleanRoom.Calculus.TerminalUpgradeAtWorkingCut
import Hilbert16.CleanRoom.Calculus.TerminalWorkingPrefix
import Hilbert16.CleanRoom.Calculus.UniformGoodContourPhase
import Hilbert16.PackageProofs.TerminalIsolation.PieceCentral
import Hilbert16.PackageProofs.TerminalIsolation.PieceSmooth
import Hilbert16.PackageProofs.TerminalIsolation.RaisedBounds
import Hilbert16.PackageProofs.TerminalIsolation.SeamOverlap
import Hilbert16.PacketCalculus.ArithmeticCore
import Hilbert16.RootTargets.RootRequest
import Hilbert16.Separation.ChildRequest
import Hilbert16.Separation.ChildRequestAt
import Hilbert16.Separation.ClockValue
import Hilbert16.Separation.CoupledFamilyAssembly
import Hilbert16.Separation.FamilyCoupling
import Hilbert16.Separation.InnerProxyData
import Hilbert16.Separation.Pending.CoupledPieceEvaluation
import Hilbert16.Separation.Pending.GlueSourcesAtOfParts
import Hilbert16.Separation.Pending.StatePacket
import Hilbert16.Separation.Pending.UniformCollarWidths
import Hilbert16.Separation.StateGlue
import Hilbert16.Separation.StateSeams
import Hilbert16.Separation.SuccessorFamilies
import Hilbert16.Separation.UniformFamilies
/-! # The advanced child coupling on the same working windows
Source: `03-separation.tex:91–112,270–294,1065–1116,1335–1392`.
-/

noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Separation
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/-- The source precision of the coupling of the next prefix family: half the source precision `ρs` of the bounds, half
the join rate `β` (at most one), and `β` itself, where `β` is the least of the old-join rate `min σ ρj / 4` and the
isolation rate `ι`. -/
def childCouplingRate (σ ρs ρj ι : ℝ) : ℝ :=
  min (min (ρs / 2) (min (min (min σ ρj / 4) ι / 2) 1)) (min (min σ ρj / 4) ι)

/-- The inherited, reply and earlier-child threshold bounds. -/
def workingChildClockBound (old response own earlier : ℝ) : ℝ :=
  max (max old response) (max own earlier)

/-- The request facts of the successor family at a child request.
Source: 03-separation.tex:270–294,1065–1116. -/
theorem working_child_request_facts {D : PacketData C} {p : Fin m} {ell : Space m}
    (P : TerminalWorkingPrefix D p ell) (a ε : ℝ) (hε : 0 < ε) (hp : p.val + 1 < m)
    {R'' : PacketRequest m n k b} (S' : ControlledHistoryFamily D R'')
    (hrefines : (childRequestAt C P.request p ell a ε hε).Refines R'')
    (hext : LaterRequestExtension P.request R'')
    (hjoins : R''.retainedJoins = insert p P.request.retainedJoins) :
    (∀ sign (j : Fin m), j ≤ ⟨p.val + 1, hp⟩ →
      (sign, ⟨j.castSucc, prefixCoefficients (Function.update ell p a) j⟩) ∈ R''.labels) ∧
    (∀ j, j < (⟨p.val + 1, hp⟩ : Fin m) → j ∈ R''.retainedJoins) ∧
    (∀ j : Fin m, j ≤ ⟨p.val + 1, hp⟩ → ∃ rs : List (NormalizationRequest m),
      (∀ r ∈ rs, r ∈ R''.normalizations ∧ r.band = j) ∧
        ∀ l, (rs.map (fun r => r.exponent l)).sum =
          if j ≤ l ∧ l < ⟨p.val + 1, hp⟩ then Function.update ell p a l else 0) ∧
    [] ∈ R''.derivatives ∧
    (∀ slot : ComplexDerivativeSlot (n + k), [slot] ∈ R''.derivatives) ∧
    2 ≤ R''.taylorOrder ∧ 2 ≤ R''.collarWindowConstant ∧
    RootTargets.leadingSideWeight F ≤ R''.minimumSideWeight ∧
    (∀ q, 2 + (∑ j, |Function.update ell p a j|) ≤ (S'.family.test q).geometry.sideWeight) ∧
    (∀ j ∈ R''.retainedJoins, j < (⟨p.val + 1, hp⟩ : Fin m)) := by
  classical
  let q : Fin m := ⟨p.val + 1, hp⟩
  let ell' : Space m := Function.update ell p a
  have hmember : (D.pathSupply.state (P.member 0).history).request = P.request := by
    change (P.member 0).request = P.request
    exact P.coupling.selection.request 0
  rcases hrefines with
    ⟨hlabels, hretained, hderivatives, _, hweight, _, _, hnormalizations, hjet, htaylor,
      _, _, _⟩
  rcases hext with ⟨_, _, _, _, hwindow, _⟩
  have hprefix (j : Fin m) (hj : j ≤ p) :
      prefixCoefficients ell' j = prefixCoefficients ell j := by
    funext i
    dsimp [prefixCoefficients, ell']
    have hne : (⟨i.val, lt_trans i.isLt j.isLt⟩ : Fin m) ≠ p := by
      intro h
      have hv := congrArg Fin.val h
      simp at hv
      omega
    simp [Function.update_of_ne hne]
  have hchildLabel :
      (⟨q.castSucc, prefixCoefficients ell' q⟩ : PacketLabel m) =
        PacketLabel.child p (prefixCoefficients ell p) a := by
    simpa [q, ell'] using (child_label_next_prefix p ell a hp).symm
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro sign j hj
    by_cases hjp : j ≤ p
    · have hraw := (P.member 0).control.raw_labels sign j hjp
      rw [hmember] at hraw
      have hraw' :
          (sign, (⟨j.castSucc, prefixCoefficients ell' j⟩ : PacketLabel m)) ∈
            (childRequestAt C P.request p ell a ε hε).labels := by
        change (sign, (⟨j.castSucc, prefixCoefficients ell' j⟩ : PacketLabel m)) ∈
          P.request.labels ∪ _
        apply Finset.mem_union.mpr
        left
        simpa [hprefix j hjp] using hraw
      exact hlabels hraw'
    · have hjq : j = q := by
        have hjval : j.val ≤ p.val + 1 := by
          change j.val ≤ p.val + 1 at hj
          exact hj
        have hnot : ¬ j.val ≤ p.val := by
          intro h
          apply hjp
          exact Fin.le_iff_val_le_val.mpr h
        apply Fin.ext
        change j.val = p.val + 1
        omega
      subst j
      have hraw' :
          (sign, (⟨q.castSucc, prefixCoefficients ell' q⟩ : PacketLabel m)) ∈
            (childRequestAt C P.request p ell a ε hε).labels := by
        change (sign, (⟨q.castSucc, prefixCoefficients ell' q⟩ : PacketLabel m)) ∈
          P.request.labels ∪ _
        apply Finset.mem_union.mpr
        right
        apply Finset.mem_union.mpr
        left
        cases sign <;> simp [hchildLabel]
      exact hlabels hraw'
  · intro j hj
    by_cases hjp : j < p
    · have hparent := (P.member 0).control.retained_joins j hjp
      rw [hmember] at hparent
      exact hretained (Finset.mem_insert_of_mem hparent)
    · have hjp' : j = p := by
        have hjval : j.val < p.val + 1 := by
          change j.val < p.val + 1 at hj
          exact hj
        apply Fin.ext
        omega
      subst j
      rw [hjoins]
      exact Finset.mem_insert_self p _
  · intro j hj
    by_cases hjp : j ≤ p
    · obtain ⟨rs, hrs, hsum⟩ := (P.member 0).control.normalizations j hjp
      refine ⟨rs ++ [childNormalization p a j], ?_, ?_⟩
      · intro r hr
        simp only [List.mem_append, List.mem_singleton] at hr
        rcases hr with hr | hr
        · have hr' : r ∈ (childRequestAt C P.request p ell a ε hε).normalizations := by
            change r ∈ P.request.normalizations ∪ _
            have hmem := (hrs r hr).1
            rw [hmember] at hmem
            exact Finset.mem_union.mpr (Or.inl hmem)
          exact ⟨hnormalizations hr', (hrs r hr).2⟩
        · subst r
          have hr' : childNormalization p a j ∈
              (childRequestAt C P.request p ell a ε hε).normalizations := by
            change childNormalization p a j ∈ P.request.normalizations ∪ _
            apply Finset.mem_union.mpr
            right
            apply Finset.mem_image.mpr
            refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjp⟩, rfl⟩
          exact ⟨hnormalizations hr', rfl⟩
      · intro l
        rw [List.map_append, List.map_singleton, List.sum_append, List.sum_singleton,
          hsum l]
        by_cases hlp : l < p
        · have hlnp : l ≠ p := ne_of_lt hlp
          have hlq : l < (⟨p.val + 1, hp⟩ : Fin m) := by
            change l.val < p.val + 1
            change l.val < p.val at hlp
            omega
          simp [childNormalization, hlp, hlnp, hlq]
        · by_cases hleq : l = p
          · subst l
            have hpq : p < (⟨p.val + 1, hp⟩ : Fin m) := by
              change p.val < p.val + 1
              omega
            simp [childNormalization, hjp, hpq]
          · have hple : p < l := lt_of_le_of_ne (le_of_not_gt hlp) (Ne.symm hleq)
            have hlq : ¬ l < (⟨p.val + 1, hp⟩ : Fin m) := by
              intro hlq
              change l.val < p.val + 1 at hlq
              change p.val < l.val at hple
              omega
            simp [childNormalization, hlp, hleq, hlq]
    · have hjq : j = q := by
        have hjval : j.val ≤ p.val + 1 := by
          change j.val ≤ p.val + 1 at hj
          exact hj
        have hnot : ¬ j.val ≤ p.val := by
          intro h
          apply hjp
          exact Fin.le_iff_val_le_val.mpr h
        apply Fin.ext
        change j.val = p.val + 1
        omega
      subst j
      refine ⟨[], ?_, ?_⟩
      · intro r hr
        simp at hr
      · intro l
        change 0 = if q ≤ l ∧ l < q then ell' l else 0
        by_cases hc : q ≤ l ∧ l < q
        · exact (not_lt_of_ge hc.1 hc.2).elim
        · simp [hc]
  · have hzero : [] ∈ P.request.derivatives := by
      have h := (P.member 0).control.zeroth
      rw [hmember] at h
      exact h
    exact hderivatives hzero
  · intro slot
    have hfirst : [slot] ∈ P.request.derivatives := by
      have h := (P.member 0).control.first slot
      rw [hmember] at h
      exact h
    exact hderivatives hfirst
  · exact (le_max_right _ _).trans htaylor
  · exact P.window.trans hwindow
  · have hlead : RootTargets.leadingSideWeight F ≤
        (childRequestAt C P.request p ell a ε hε).minimumSideWeight := by
      change RootTargets.leadingSideWeight F ≤
        max P.request.minimumSideWeight
          (max (RootTargets.leadingSideWeight F)
            (2 + ∑ j, |Function.update ell p a j|))
      exact (le_max_left _ _).trans (le_max_right _ _)
    exact hlead.trans hweight
  · intro r
    have hrequest :
        2 + (∑ j, |Function.update ell p a j|) ≤ R''.minimumSideWeight := by
      have hchild :
          2 + (∑ j, |Function.update ell p a j|) ≤
            (childRequestAt C P.request p ell a ε hε).minimumSideWeight := by
        change 2 + (∑ j, |Function.update ell p a j|) ≤
          max P.request.minimumSideWeight
            (max (RootTargets.leadingSideWeight F)
              (2 + ∑ j, |Function.update ell p a j|))
        exact (le_max_right _ _).trans (le_max_right _ _)
      exact hchild.trans hweight
    exact hrequest.trans (S'.family.test r).side_weight_guard
  · intro j hj
    have hj' : j ∈ insert p P.request.retainedJoins := by
      rw [← hjoins]
      exact hj
    simp only [Finset.mem_insert] at hj'
    rcases hj' with hjp | hjold
    · change j.val < p.val + 1
      have hval : j.val = p.val := congrArg Fin.val hjp
      omega
    · have hjstate : j ∈ (P.member 0).request.retainedJoins := by
        change j ∈ (D.pathSupply.state (P.member 0).history).request.retainedJoins
        rw [hmember]
        exact hjold
      have hbefore := (P.member 0).no_later_joins j hjstate
      change j.val < p.val + 1
      change j.val < p.val at hbefore
      omega

set_option maxHeartbeats 4000000 in
/-- The selected child coupling and its proxy inputs keep a common numerical
clock bound. The source precision is expressed in the rates of the actual replies. -/
theorem exists_working_child_inputs_withRate (D : PacketData C) {p : Fin m} {ell : Space m}
    (P : TerminalWorkingPrefix D p ell) (a : ℝ) (hp : p.val + 1 < m)
    (U : WorkingEarlierUpgrades P a) (ε : ℝ) (hε : 0 < ε)
    (hsmall : ∀ c (hc : c ∈ earlierChildSet C p ell a),
      2 * ε ≤ (U c hc).epsilon ∧ 4 * (a - c) * ε ≤ (U c hc).precision)
    {R'' : PacketRequest m n k b} (S : ControlledHistoryFamily D R'')
    {requestAngle : ℝ} (requestAnglePos : 0 < requestAngle)
    (hrefines : (childRequestAt C P.request p ell a requestAngle requestAnglePos).Refines R'')
    (hext : LaterRequestExtension P.request R'')
    (hjoins : R''.retainedJoins = insert p P.request.retainedJoins)
    (epsilon : S.geometry.epsilon p ≤ ε)
    {shift : ℝ} (hrel : P.source.Successor shift S)
    (backstep : R''.backstep ≤ P.request.backstep + shift)
    (advance : ∀ c (hc : c ∈ earlierChildSet C p ell a), R''.backstep + (U c hc).lead ≤ shift)
    (hexpr : ExpressionsKept P.source.family S.family) (phase : UniformGoodContourPhase S.family)
    {vOld vNew vOwn earlier : ℝ}
    (oldClock : ClockValuesAtMost P.coupling.control.far.threshold vOld)
    (parentClock : ClockValuesAtMost P.coupling.coupled.bounds.threshold vOld)
    (newClock : ClockValuesAtMost S.bounds.threshold vNew)
    (ownClock : ClockValuesAtMost S.family.threshold vOwn)
    (earlierClock : ∀ c (hc : c ∈ earlierChildSet C p ell a), ClockValuesAtMost (U c hc).far earlier)
    (losses : NumericalSourceLossesOn S.evaluation S.bounds)
    (δ : ℝ) (hδ : 0 < δ)
    (hδtree : ∀ sign t, t ∈ C.tree.children sign p (prefixCoefficients ell p) → a < t →
      t < max 0 (childBudget a) + 1 → a + δ ≤ t)
    (κ : ℝ) (hκ : 0 < κ)
    (hκU : ∀ c (hc : c ∈ earlierChildSet C p ell a), κ ≤ (5 / 8) * (U c hc).precision) :
    ∃ (G : CoupledFamily S.family S.evaluation ⟨p.val + 1, hp⟩ (Function.update ell p a)) (I : InnerProxyInputs G),
      let cap := workingChildClockBound vOld vNew vOwn earlier
      ClockValuesAtMost I.far.threshold cap ∧ ClockValuesAtMost G.bounds.threshold cap ∧
      G.sourcePrecision = childCouplingRate P.coupling.coupled.sourcePrecision S.bounds.sourcePrecision
        S.bounds.joinPrecision (isolationRate a (S.geometry.epsilon p) δ κ) := by
  let child : Fin m := ⟨p.val + 1, hp⟩
  let ell' := Function.update ell p a
  rcases working_child_request_facts P a requestAngle requestAnglePos hp S hrefines hext hjoins with
    ⟨hraw, hjoins_lt, hnorm, hzeroth, hfirst, htaylor, hwindow, hleading, hdominance, _hno_later⟩

  let input : ∀ q sign (j : Fin m), j ≤ child →
      FormulaEvaluation (S.evaluation q) (coupledFormula sign j child ell')
        (((S.family.test q).geometry.room sign j).domain ∩
          (S.evaluation q).domain sign ⟨j.castSucc, prefixCoefficients ell' j⟩) :=
    fun q sign j hj => Classical.choice
      (exists_coupled_piece_evaluation (S.evaluation q) sign j child ell' (hraw sign j hj))
  let piece := fun q =>
    Hilbert16.PackageProofs.TerminalIsolation.rootAlignedPieces (S.evaluation q) ell' (input q)
  obtain ⟨Hσ, gateσ, withinσ, L, seams⟩ :=
    exists_uniform_seams_clockWithin S child (uniform_good_slope_on_contours S phase) (exists_uniform_collar_widths S)
  obtain ⟨H_o, gate_o, clock_o, K₀, c₀, hK₀, hc₀, oldRate, inherited⟩ :=
    exists_working_old_join_errors P a hp S hrel hexpr backstep oldClock newClock parentClock hraw piece
  obtain ⟨H_n, gate_n, clock_n, K₁, c₁, hK₁, hc₁, newRate, isolated⟩ :=
    exists_new_join_error_atWorkingCut P a hp U ε hε hsmall S requestAnglePos hrefines epsilon
      earlierClock newClock ownClock hrel hexpr advance δ hδ hδtree κ hκ hκU
  obtain ⟨H_s, gate_s, clock_s, N, c_s, K_s, hc_s, hK_s, pieceRate, h_piece_sources⟩ :=
    exists_uniform_piece_sources_clockWithin_withRate S.bounds child ell' hraw hzeroth losses newClock hnorm
  let K_o := max K₀ K₁
  let c_o := min c₀ c₁
  have hK_o : 0 < K_o := hK₀.trans_le (le_max_left _ _)
  have hc_o : 0 < c_o := lt_min hc₀ hc₁
  obtain ⟨H_j, gate_j, free_j, c_j, K_j, hc_j, hK_j, seamRate, h_join_sources⟩ :=
    exists_uniform_seam_join_sources_clockFree_withRate S.family L K_o c_o hK_o hc_o
  let v := workingChildClockBound vOld vNew vOwn earlier
  let H : RateThreshold m := ⟨H_o.comparisons ++ Hσ.comparisons ++ H_s.comparisons ++ H_j.comparisons ++ H_n.comparisons⟩
  have gate : familyGate S.family H := gate_append (gate_append (gate_append (gate_append gate_o gateσ) gate_s) gate_j) gate_n
  have oldLe : max vOld vNew ≤ v := le_max_left _ _
  have newLe : vNew ≤ v := (le_max_right _ _).trans oldLe
  have ownLe : vOwn ≤ v := (le_max_left _ _).trans (le_max_right _ _)
  have nextLe : max (max vOwn vNew) earlier ≤ v :=
    max_le (max_le ownLe newLe) ((le_max_right _ _).trans (le_max_right _ _))
  have clock_H : ClockValuesAtMost H v :=
    clockValuesAtMost_append_same
      (clockValuesAtMost_append_same
        (clockValuesAtMost_append_same
          (clockValuesAtMost_append_same (clock_o.mono oldLe)
            ((clockValuesAtMost_of_clockWithin ownClock withinσ).mono ownLe))
          (clock_s.mono newLe))
        (clockValuesAtMost_of_clockFree free_j v))
      (clock_n.mono nextLe)
  let B' := Hilbert16.PackageProofs.TerminalIsolation.raisedBounds S.bounds gate
  have clock_B : ClockValuesAtMost B'.threshold v :=
    clockValuesAtMost_append_same (newClock.mono newLe) clock_H
  have hBbase : ThresholdAbove S.family B'.threshold S.bounds.threshold :=
    fun _ _ ready e he => ready e (List.mem_append_left _ he)
  have hBH : ThresholdAbove S.family B'.threshold H :=
    fun _ _ ready e he => ready e (List.mem_append_right _ he)
  have hHo : ThresholdAbove S.family B'.threshold H_o :=
    fun q u ready e he => hBH q u ready e (by simp [H, he])
  have hHσ : ThresholdAbove S.family B'.threshold Hσ :=
    fun q u ready e he => hBH q u ready e (by simp [H, he])
  have hHs : ThresholdAbove S.family B'.threshold H_s :=
    fun q u ready e he => hBH q u ready e (by simp [H, he])
  have hHj : ThresholdAbove S.family B'.threshold H_j :=
    fun q u ready e he => hBH q u ready e (by simp [H, he])
  have hHn : ThresholdAbove S.family B'.threshold H_n :=
    fun q u ready e he => hBH q u ready e (by simp [H, he])
  obtain ⟨σ, hσ_loss⟩ := seams B'.threshold hHσ

  have hdomain : ∀ q sign (j : Fin m), j ≤ child →
      ∀ z ∈ (S.family.test q).admittedRegion B'.threshold sign j .band,
      (j < child → signedHeight sign z < ((S.family.test q).geometry.room sign j).good z.re +
        ((S.family.test q).geometry.room sign j).collarWidth z.re) →
      z ∈ (S.evaluation q).domain sign ⟨j.castSucc, prefixCoefficients ell' j⟩ :=
    fun q sign j hj z hz _ => (B'.coverage q z hz.2).1 sign _
      (Or.inl ⟨j, _, rfl, hraw sign j hj, hz.1⟩)
  have hsmooth : ∀ q sign j (hj : j ≤ child),
      ContDiffOn ℝ 1 ((piece q sign j hj).jet [])
        (((S.family.test q).geometry.room sign j).domain ∩
          (S.evaluation q).domain sign ⟨j.castSucc, prefixCoefficients ell' j⟩) := by
    intro q sign j hj
    exact Hilbert16.PackageProofs.TerminalIsolation.coupledPiece_jet_contDiffOn (S.evaluation q) sign j child ell' (piece q sign j hj)
  have hroot : C.firstBand ≤ child := by
    change C.firstBand.val ≤ child.val
    rw [C.firstBand_zero]
    exact Nat.zero_le _
  have hcentral : ∀ q sign (hr : C.firstBand ≤ child),
      AnalyticOnNhd ℂ ((piece q sign C.firstBand hr).jet [])
        (((S.family.test q).geometry.room sign C.firstBand).domain ∩
          (S.evaluation q).domain sign ⟨C.firstBand.castSucc, prefixCoefficients ell' C.firstBand⟩) := by
    intro q sign hr
    exact Hilbert16.PackageProofs.TerminalIsolation.coupledPiece_root_analytic (S.evaluation q) sign child ell' (piece q sign C.firstBand hr)

  have hPieces : ∀ q sign j (hj : j ≤ child),
      ∃ X : PieceSourcesAt (S.evaluation q) B'.threshold sign j
        ((piece q sign j hj).jet []),
        X.count ≤ N ∧ ∀ i, sourceWithin (X.source i) c_s K_s := by
    intro q sign j hj
    exact h_piece_sources B'.threshold hHs hBbase q sign j hj (piece q sign j hj)
  choose Psrc hPcount hPwithin using hPieces

  let J : ∀ q sign, PieceJoinErrors (piece q sign) B'.threshold := fun q sign => {
    joinConstant := K_o
    joinConstant_positive := hK_o
    joinPrecision := c_o
    joinPrecision_positive := hc_o
    join_error := by
      intro j hj z hz hu
      have costNonneg : 0 ≤ (S.family.test q).path.joinCost j z.re :=
        div_nonneg (Real.exp_pos _).le ((S.family.test q).geometry.rates_positive sign j z.re hz.1.1).le
      by_cases lastJoin : j = p
      · subst j
        refine (isolated B'.threshold hHn q sign (piece q sign) z hz hu).trans ?_
        exact mul_le_mul (le_max_right _ _) (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right _ _)) costNonneg))
          (Real.exp_pos _).le hK_o.le
      · have early : j < p := by
          change j.val < child.val at hj
          change j.val < p.val
          have ne : j.val ≠ p.val := fun same => lastJoin (Fin.ext same)
          dsimp [child] at hj
          omega
        refine (inherited B'.threshold hHo q sign j early z hz hu.2).trans ?_
        exact mul_le_mul (le_max_left _ _) (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) costNonneg))
          (Real.exp_pos _).le hK_o.le
  }

  have hQexists : ∀ q sign j (hj : j < child),
      ∃ X : SeamJoinSourceAt (S.evaluation q) sign (σ q)
        ((piece q sign j hj.le).jet [])
        ((piece q sign ⟨j.val + 1, lt_of_le_of_lt (Nat.succ_le_of_lt hj) child.isLt⟩
          (by change j.val + 1 ≤ child.val; exact Nat.succ_le_of_lt hj)).jet []) j hj,
        sourceWithin X.source c_j K_j := by
    intro q sign j hj
    exact h_join_sources B'.threshold hHj q (S.evaluation q) sign (σ q) (hσ_loss q)
      (piece q sign) (J q sign) le_rfl le_rfl j hj
  choose Q hQwithin using hQexists

  let c : ℝ := min (min c_s c_j) c_o
  let K : ℝ := max (max K_s K_j) K_o
  have hc : 0 < c := by
    dsimp [c]
    exact lt_min (lt_min hc_s hc_j) hc_o
  have hK : 0 < K := by
    dsimp [K]
    exact lt_of_lt_of_le hK_s ((le_max_left _ _).trans (le_max_left _ _))
  have hc_cs : c ≤ c_s := by
    dsimp [c]
    exact (min_le_left _ _).trans (min_le_left _ _)
  have hc_cj : c ≤ c_j := by
    dsimp [c]
    exact (min_le_left _ _).trans (min_le_right _ _)
  have hc_co : c ≤ c_o := by
    dsimp [c]
    exact min_le_right _ _
  have hKsK : K_s ≤ K := by
    dsimp [K]
    exact (le_max_left _ _).trans (le_max_left _ _)
  have hKjK : K_j ≤ K := by
    dsimp [K]
    exact (le_max_right _ _).trans (le_max_left _ _)
  have hKoK : K_o ≤ K := by
    dsimp [K]
    exact le_max_right _ _

  have hGlue : ∀ q sign, ∃ X : GlueSources (S.evaluation q) sign child B'.threshold
        ((σ q).glue sign (pieceJets (piece q sign))),
      X.sourceCount ≤ m * N + m ∧ ∀ i, sourceWithin (X.source i) c K := by
    intro q sign
    have hcount : ∀ j (hj : j ≤ child), (Psrc q sign j hj).count ≤ N :=
      fun j hj => hPcount q sign j hj
    have hP : ∀ j (hj : j ≤ child) (i : Fin (Psrc q sign j hj).count),
        sourceWithin ((Psrc q sign j hj).source i) c K := by
      intro j hj i
      rcases hPwithin q sign j hj i with ⟨hprec, hpref, hcost⟩
      exact ⟨hc_cs.trans hprec, hpref.trans hKsK, hc_cs.trans hcost⟩
    have hQ : ∀ j (hj : j < child), sourceWithin (Q q sign j hj).source c K := by
      intro j hj
      rcases hQwithin q sign j hj with ⟨hprec, hpref, hcost⟩
      exact ⟨hc_cj.trans hprec, hpref.trans hKjK, hc_cj.trans hcost⟩
    obtain ⟨X, hcountX, hsrcX⟩ := glueSourcesAt_of_parts sign (σ q) (piece q sign) (hdomain q sign)
      (Psrc q sign) (Q q sign) (N := N) (c := c) (K := K) hcount hP hQ
    exact ⟨X, hcountX, hsrcX⟩
  let Src : ∀ q sign, GlueSources (S.evaluation q) sign child B'.threshold
      ((σ q).glue sign (pieceJets (piece q sign))) := fun q sign => Classical.choose (hGlue q sign)
  have hGlueSpec q sign := Classical.choose_spec (hGlue q sign)
  have hSrcCount : ∀ q sign, (Src q sign).sourceCount ≤ m * N + m :=
    fun q sign => (hGlueSpec q sign).1
  have hSrcWithin : ∀ q sign i, sourceWithin ((Src q sign).source i) c K :=
    fun q sign i => (hGlueSpec q sign).2 i

  let packet : ∀ q sign, CoupledPacket (S.evaluation q) sign child ell' B'.threshold :=
    fun q sign => coupledPacketOfSeams (σ q) (hdominance q) (piece q sign) (hdomain q sign) (hsmooth q sign)
      (hcentral q sign) (J q sign) (Src q sign)
  let G : CoupledFamily S.family S.evaluation child ell' :=
    coupledFamilyOfPackets B' packet (m * N + m) c K hc hK hSrcCount
      (fun q sign i => (hSrcWithin q sign i).1)
      (fun q sign i => (hSrcWithin q sign i).2.1)
      (fun q sign i => (hSrcWithin q sign i).2.2)
      (fun q sign => hc_co) (fun q sign => hKoK)

  obtain ⟨I, equal⟩ := exists_uniform_inner_inputs_at_bounds S B' L σ hσ_loss hdominance
      piece hsmooth hcentral hdomain
      (fun q sign hr _ hz => Hilbert16.PackageProofs.TerminalIsolation.rootAlignedPieces_root_jet
        (S.evaluation q) ell' (input q) sign hr hz) J Src
      (m * N + m) c K hc hK hSrcCount hSrcWithin
      (fun q sign => hKoK) (fun q sign => hc_co)
      hraw hjoins_lt hnorm hzeroth hfirst htaylor (fun _ => hwindow) hleading
  refine ⟨G, I, equal.symm ▸ clock_B, clock_B, ?_⟩
  change c = _
  dsimp only [c, childCouplingRate]
  rw [pieceRate, seamRate]
  dsimp only [c_o]
  rw [oldRate, newRate]

/-- The original preparation forgets the exact source precision. -/
theorem exists_working_child_inputs (D : PacketData C) {p : Fin m} {ell : Space m}
    (P : TerminalWorkingPrefix D p ell) (a : ℝ) (hp : p.val + 1 < m)
    (U : WorkingEarlierUpgrades P a) (ε : ℝ) (hε : 0 < ε)
    (hsmall : ∀ c (hc : c ∈ earlierChildSet C p ell a),
      2 * ε ≤ (U c hc).epsilon ∧ 4 * (a - c) * ε ≤ (U c hc).precision)
    {R'' : PacketRequest m n k b} (S : ControlledHistoryFamily D R'')
    {requestAngle : ℝ} (requestAnglePos : 0 < requestAngle)
    (hrefines : (childRequestAt C P.request p ell a requestAngle requestAnglePos).Refines R'')
    (hext : LaterRequestExtension P.request R'')
    (hjoins : R''.retainedJoins = insert p P.request.retainedJoins)
    (epsilon : S.geometry.epsilon p ≤ ε)
    {shift : ℝ} (hrel : P.source.Successor shift S)
    (backstep : R''.backstep ≤ P.request.backstep + shift)
    (advance : ∀ c (hc : c ∈ earlierChildSet C p ell a), R''.backstep + (U c hc).lead ≤ shift)
    (hexpr : ExpressionsKept P.source.family S.family) (phase : UniformHorizontalPhase S.family)
    {vOld vNew vOwn earlier : ℝ}
    (oldClock : ClockValuesAtMost P.coupling.control.far.threshold vOld)
    (parentClock : ClockValuesAtMost P.coupling.coupled.bounds.threshold vOld)
    (newClock : ClockValuesAtMost S.bounds.threshold vNew)
    (ownClock : ClockValuesAtMost S.family.threshold vOwn)
    (earlierClock : ∀ c (hc : c ∈ earlierChildSet C p ell a), ClockValuesAtMost (U c hc).far earlier)
    (losses : NumericalSourceLossesOn S.evaluation S.bounds)
    (δ : ℝ) (hδ : 0 < δ)
    (hδtree : ∀ sign t, t ∈ C.tree.children sign p (prefixCoefficients ell p) → a < t →
      t < max 0 (childBudget a) + 1 → a + δ ≤ t)
    (κ : ℝ) (hκ : 0 < κ)
    (hκU : ∀ c (hc : c ∈ earlierChildSet C p ell a), κ ≤ (5 / 8) * (U c hc).precision) :
    ∃ (G : CoupledFamily S.family S.evaluation ⟨p.val + 1, hp⟩ (Function.update ell p a)) (I : InnerProxyInputs G),
      let cap := workingChildClockBound vOld vNew vOwn earlier
      ClockValuesAtMost I.far.threshold cap ∧ ClockValuesAtMost G.bounds.threshold cap := by
  obtain ⟨G, I, clock, bounds, _⟩ :=
    exists_working_child_inputs_withRate D P a hp U ε hε hsmall S requestAnglePos hrefines hext hjoins epsilon
      hrel backstep advance hexpr (UniformHorizontalPhase.on_goodContours phase) oldClock parentClock newClock ownClock earlierClock
      losses δ hδ hδtree κ hκ hκU
  exact ⟨G, I, clock, bounds⟩

#print axioms exists_working_child_inputs_withRate
#print axioms exists_working_child_inputs

end Hilbert16.CleanRoom
