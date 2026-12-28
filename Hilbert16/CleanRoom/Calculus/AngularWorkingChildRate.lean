import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularChildDemandAtContours
import Hilbert16.CleanRoom.Calculus.AngularGlueSourceOrigins
import Hilbert16.CleanRoom.Calculus.AngularIsolationWithRemainder
import Hilbert16.CleanRoom.Calculus.AngularRetainedPieceSources
import Hilbert16.CleanRoom.Calculus.AngularWorkingOldJoinCharge
import Hilbert16.CleanRoom.Calculus.ClockValues
import Hilbert16.CleanRoom.Calculus.NumberIsolationRate
import Hilbert16.CleanRoom.Calculus.SelectedChildPieceRate
import Hilbert16.CleanRoom.Calculus.SelectedChildSeamRate
import Hilbert16.CleanRoom.Calculus.TargetEstimatesFrom
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TerminalChildCouplingCut
import Hilbert16.CleanRoom.Calculus.TerminalGrowthGeometryClock
import Hilbert16.CleanRoom.Calculus.TerminalInnerInputsClock
import Hilbert16.CleanRoom.Calculus.TerminalNewJoinCut
import Hilbert16.CleanRoom.Calculus.TerminalRecouplingClock
import Hilbert16.CleanRoom.Calculus.TerminalSeamsClock
import Hilbert16.CleanRoom.Calculus.TerminalUpgradeAtWorkingCut
import Hilbert16.CleanRoom.Calculus.TerminalWorkingPrefix
import Hilbert16.CleanRoom.Calculus.UniformGoodContourPhase
import Hilbert16.PackageProofs.TerminalIsolation.PieceCentral
import Hilbert16.PackageProofs.TerminalIsolation.PieceSmooth
import Hilbert16.PackageProofs.TerminalIsolation.RaisedBounds
import Hilbert16.PackageProofs.TerminalIsolation.SeamOverlap
import Hilbert16.RootTargets.RootRequest
import Hilbert16.Separation.ChildRequest
import Hilbert16.Separation.ChildRequestAt
import Hilbert16.Separation.ClockValue
import Hilbert16.Separation.CoupledFamilyAssembly
import Hilbert16.Separation.FamilyCoupling
import Hilbert16.Separation.InnerProxyData
import Hilbert16.Separation.Pending.CoupledPieceEvaluation
import Hilbert16.Separation.Pending.StatePacket
import Hilbert16.Separation.Pending.UniformCollarWidths
import Hilbert16.Separation.StateGlue
import Hilbert16.Separation.StateSeams
import Hilbert16.Separation.SuccessorFamilies
import Hilbert16.Separation.UniformFamilies
/-! # The selected child on the working cut with precision

Source: 03-separation.tex:91–112,1236–1287,1335–1427;
04-calculus.tex:46–77,504–537. -/


noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Separation
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}


set_option maxHeartbeats 4000000 in
/-- The selected child coupling and its proxy inputs keep a common numerical
clock bound. The source precision is expressed in the rates of the actual
replies, whose geometry is supplied at the selected contours. -/
theorem exists_working_child_inputs_withEnteringSeam_atNamedContours (D : PacketData C) {p : Fin m} {ell : Space m}
    (P : TerminalWorkingPrefix D p ell) (a : ℝ) (hp : p.val + 1 < m)
    {parentRate : ℝ} (parentRate0 : 0 < parentRate)
    (parentJoined : ∀ q sign, parentRate ≤ (P.coupling.coupled.packet q sign).joinPrecision)
    {R'' : PacketRequest m n k b} (S : ControlledHistoryFamily D R'')
    {requestAngle : ℝ} (requestAnglePos : 0 < requestAngle)
    (hrefines : (childRequestAtNamed C P.request p ell a requestAngle requestAnglePos).RefinesExceptAngles R'')
    (window : P.request.collarWindowConstant ≤ R''.collarWindowConstant)
    (hjoins : R''.retainedJoins = insert p P.request.retainedJoins)
    {shift : ℝ} (hrel : P.source.Successor shift S)
    (backstep : R''.backstep ≤ P.request.backstep + shift)
    (hexpr : ExpressionsKept P.source.family S.family) (phase : UniformGoodContourPhase S.family)
    {vOld vNew vOwn earlier : ℝ}
    (oldClock : ClockValuesAtMost P.coupling.control.far.threshold vOld)
    (parentClock : ClockValuesAtMost P.coupling.coupled.bounds.threshold vOld)
    (newClock : ClockValuesAtMost S.bounds.threshold vNew)
    (ownClock : ClockValuesAtMost S.family.threshold vOwn)
    (losses : NumericalSourceLossesOn S.evaluation S.bounds)
    (δ κ : ℝ)
    (newJoin : WorkingCutNewJoinError S p ell a hp δ κ (max (max vOwn vNew) earlier)) :
    ∃ (G : CoupledFamily S.family S.evaluation ⟨p.val + 1, hp⟩ (Function.update ell p a)) (I : InnerProxyInputs G),
      let cap := workingChildClockBound vOld vNew vOwn earlier
      ClockValuesAtMost I.far.threshold cap ∧ ClockValuesAtMost G.bounds.threshold cap ∧
      (let rate := isolationRate a (S.geometry.epsilon p) δ κ
       let joinRate := min (min parentRate S.bounds.joinPrecision / 4) rate
       G.sourcePrecision = childCouplingRate parentRate S.bounds.sourcePrecision S.bounds.joinPrecision rate ∧
       (∀ q sign, (G.packet q sign).joinPrecision = joinRate) ∧
       ∀ q sign i, PieceSourceOrigin S.bounds q sign ((G.packet q sign).sourceBand i)
           ⟨((G.packet q sign).sourceBand i).castSucc,
             prefixCoefficients (Function.update ell p a) ((G.packet q sign).sourceBand i)⟩
           ((G.packet q sign).source i) ∨
         ((min (joinRate / 2) 1) ^ 2 ≤ ((G.packet q sign).source i).precision *
           ((G.packet q sign).source i).costLower) ∧
         (((G.packet q sign).source i).mechanism.joinIndex = some p →
           (min (rate / 2) 1) ^ 2 ≤ ((G.packet q sign).source i).precision *
           ((G.packet q sign).source i).costLower)) := by
  let child : Fin m := ⟨p.val + 1, hp⟩
  let ell' := Function.update ell p a
  rcases working_child_request_facts_atNamedContours P a requestAngle requestAnglePos hp S hrefines window hjoins with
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
    exists_working_old_join_errors_withRate P a hp S parentRate0 parentJoined hrel hexpr backstep oldClock newClock parentClock hraw piece
  obtain ⟨H_n, gate_n, clock_n, K₁, c₁, hK₁, hc₁, newRate, isolated⟩ := newJoin
  obtain ⟨H_s, gate_s, clock_s, N, c_s, K_s, hc_s, hK_s, pieceRate, h_piece_sources⟩ :=
    exists_uniform_piece_sources_with_origins_clockWithin S.bounds child ell' hraw hzeroth losses newClock hnorm
  let K_o := max K₀ K₁
  let c_o := min c₀ c₁
  have hK_o : 0 < K_o := hK₀.trans_le (le_max_left _ _)
  have hc_o : 0 < c_o := lt_min hc₀ hc₁
  obtain ⟨H_j, gate_j, free_j, c_j, K_j, hc_j, hK_j, seamRate, h_join_sources⟩ :=
    exists_uniform_seam_join_sources_clockFree_withRate S.family L K_o c_o hK_o hc_o
  obtain ⟨H_f, gate_f, free_f, c_f, K_f, hc_f, _, freshRate, freshSources⟩ :=
    exists_uniform_seam_join_sources_clockFree_atRate (C := C) S.family L K₁ c₁ hK₁ hc₁
  have inherited_le_fresh : c_j ≤ c_f := by
    rw [seamRate, freshRate]
    exact min_le_min (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)) le_rfl
  let seamConstant := max K_j K_f
  let v := workingChildClockBound vOld vNew vOwn earlier
  let H : RateThreshold m := ⟨H_o.comparisons ++ Hσ.comparisons ++ H_s.comparisons ++ H_j.comparisons ++ H_f.comparisons ++ H_n.comparisons⟩
  have gate : familyGate S.family H := gate_append (gate_append (gate_append (gate_append (gate_append gate_o gateσ) gate_s) gate_j) gate_f) gate_n
  have oldLe : max vOld vNew ≤ v := le_max_left _ _
  have newLe : vNew ≤ v := (le_max_right _ _).trans oldLe
  have ownLe : vOwn ≤ v := (le_max_left _ _).trans (le_max_right _ _)
  have nextLe : max (max vOwn vNew) earlier ≤ v :=
    max_le (max_le ownLe newLe) ((le_max_right _ _).trans (le_max_right _ _))
  have clock_H : ClockValuesAtMost H v :=
    clockValuesAtMost_append_same
      (clockValuesAtMost_append_same
        (clockValuesAtMost_append_same
          (clockValuesAtMost_append_same
            (clockValuesAtMost_append_same (clock_o.mono oldLe)
              ((clockValuesAtMost_of_clockWithin ownClock withinσ).mono ownLe))
            (clock_s.mono newLe))
          (clockValuesAtMost_of_clockFree free_j v))
        (clockValuesAtMost_of_clockFree free_f v))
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
  have hHf : ThresholdAbove S.family B'.threshold H_f :=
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
        X.count ≤ N ∧ (∀ i, sourceWithin (X.source i) c_s K_s) ∧
          ∀ i, PieceSourceOrigin S.bounds q sign j ⟨j.castSucc, prefixCoefficients ell' j⟩ (X.source i) := by
    intro q sign j hj
    exact h_piece_sources B'.threshold hHs hBbase q sign j hj (piece q sign j hj)
  choose Psrc hPcount hPwithin hPorigin using hPieces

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
        sourceWithin X.source c_j seamConstant ∧
        (j = p → sourceWithin X.source c_f seamConstant) := by
    intro q sign j hj
    by_cases isFresh : j = p
    · subst j
      obtain ⟨X, measured⟩ := freshSources B'.threshold hHf q (S.evaluation q) sign (σ q) (hσ_loss q)
        (piece q sign) p hj (fun z hz ready => isolated B'.threshold hHn q sign (piece q sign) z hz ready)
      exact ⟨X, ⟨inherited_le_fresh.trans measured.1, measured.2.1.trans (le_max_right _ _),
        inherited_le_fresh.trans measured.2.2⟩,
        fun _ => ⟨measured.1, measured.2.1.trans (le_max_right _ _), measured.2.2⟩⟩
    · obtain ⟨X, measured⟩ := h_join_sources B'.threshold hHj q (S.evaluation q) sign (σ q) (hσ_loss q)
        (piece q sign) (J q sign) le_rfl le_rfl j hj
      exact ⟨X, ⟨measured.1, measured.2.1.trans (le_max_left _ _), measured.2.2⟩,
        fun equal => (isFresh equal).elim⟩
  choose Q hQwithin using hQexists

  let c : ℝ := min (min c_s c_j) c_o
  let K : ℝ := max (max K_s seamConstant) K_o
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
  have hKjK : seamConstant ≤ K := by
    dsimp [K]
    exact (le_max_right _ _).trans (le_max_left _ _)
  have hKoK : K_o ≤ K := by
    dsimp [K]
    exact le_max_right _ _

  let hGlue (q : ℕ) (sign : Bool) :=
    have hcount : ∀ j (hj : j ≤ child), (Psrc q sign j hj).count ≤ N :=
      fun j hj => hPcount q sign j hj
    have hP : ∀ j (hj : j ≤ child) (i : Fin (Psrc q sign j hj).count),
        sourceWithin ((Psrc q sign j hj).source i) c K := by
      intro j hj i
      rcases hPwithin q sign j hj i with ⟨hprec, hpref, hcost⟩
      exact ⟨hc_cs.trans hprec, hpref.trans hKsK, hc_cs.trans hcost⟩
    have hQ : ∀ j (hj : j < child), sourceWithin (Q q sign j hj).source c K := by
      intro j hj
      rcases (hQwithin q sign j hj).1 with ⟨hprec, hpref, hcost⟩
      exact ⟨hc_cj.trans hprec, hpref.trans hKjK, hc_cj.trans hcost⟩
    glueSourcesAt_of_parts_with_origins sign (σ q) (piece q sign) (hdomain q sign)
      (Psrc q sign) (Q q sign) (N := N) (c := c) (K := K) hcount hP hQ
  let Src : ∀ q sign, GlueSources (S.evaluation q) sign child B'.threshold
      ((σ q).glue sign (pieceJets (piece q sign))) := fun q sign => Classical.choose (hGlue q sign)
  have hGlueSpec q sign := Classical.choose_spec (hGlue q sign)
  have hSrcCount : ∀ q sign, (Src q sign).sourceCount ≤ m * N + m :=
    fun q sign => (hGlueSpec q sign).1
  have hSrcWithin : ∀ q sign i, sourceWithin ((Src q sign).source i) c K :=
    fun q sign i => (hGlueSpec q sign).2.1 i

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
  refine ⟨G, I, equal.symm ▸ clock_B, clock_B, ?_, ?_, ?_⟩
  · change c = _
    dsimp only [c, childCouplingRate]
    rw [pieceRate, seamRate]
    dsimp only [c_o]
    rw [oldRate, newRate]
  · intro q sign
    change c_o = _
    dsimp only [c_o]
    rw [oldRate, newRate]
  · intro q sign i
    let j := (Src q sign).sourceBand i
    let term := (Src q sign).source i
    change PieceSourceOrigin S.bounds q sign j ⟨j.castSucc, prefixCoefficients ell' j⟩ term ∨
      (min (min (min parentRate S.bounds.joinPrecision / 4)
        (isolationRate a (S.geometry.epsilon p) δ κ) / 2) 1) ^ 2 ≤ term.precision * term.costLower ∧
      (term.mechanism.joinIndex = some p →
        (min (isolationRate a (S.geometry.epsilon p) δ κ / 2) 1) ^ 2 ≤ term.precision * term.costLower)
    rcases (hGlueSpec q sign).2.2 i with ⟨hj, l, mechanism, cost, precision, lower, active⟩ |
      ⟨j₀, hj, _, precision, lower, index⟩
    · left
      obtain ⟨original, hi, hs, hb, atom, word, dir, hm, hc, hp, hl, act⟩ := hPorigin q sign j hj l
      exact ⟨original, hi, hs, hb, atom, word, dir, (heq_of_eq mechanism).trans hm, cost.trans hc,
        precision.trans hp, lower.trans hl, fun z hz => act z (active z hz)⟩
    · right
      have rate_eq : c_j = min (min (min parentRate S.bounds.joinPrecision / 4)
          (isolationRate a (S.geometry.epsilon p) δ κ) / 2) 1 := by
        rw [seamRate]
        dsimp only [c_o]
        rw [oldRate, newRate]
      constructor
      · rw [← rate_eq, precision, lower, pow_two]
        have lo := (hQwithin q sign j₀ hj).1
        exact mul_le_mul lo.1 lo.2.2 hc_j.le (hc_j.le.trans lo.1)
      · intro entering
        have atP : j₀ = p := Option.some.inj (index.symm.trans entering)
        rw [← newRate, ← freshRate, precision, lower, pow_two]
        have lo := (hQwithin q sign j₀ hj).2 atP
        exact mul_le_mul lo.1 lo.2.2 hc_f.le (hc_f.le.trans lo.1)

/-- The selected coupling records each inherited piece source or its seam
floor, keeping the common comparison clock. -/
theorem exists_working_child_inputs_withOrigins_atNamedContours (D : PacketData C) {p : Fin m} {ell : Space m}
    (P : TerminalWorkingPrefix D p ell) (a : ℝ) (hp : p.val + 1 < m)
    {parentRate : ℝ} (parentRate0 : 0 < parentRate)
    (parentJoined : ∀ q sign, parentRate ≤ (P.coupling.coupled.packet q sign).joinPrecision)
    {R'' : PacketRequest m n k b} (S : ControlledHistoryFamily D R'')
    {requestAngle : ℝ} (requestAnglePos : 0 < requestAngle)
    (hrefines : (childRequestAtNamed C P.request p ell a requestAngle requestAnglePos).RefinesExceptAngles R'')
    (window : P.request.collarWindowConstant ≤ R''.collarWindowConstant)
    (hjoins : R''.retainedJoins = insert p P.request.retainedJoins)
    {shift : ℝ} (hrel : P.source.Successor shift S)
    (backstep : R''.backstep ≤ P.request.backstep + shift)
    (hexpr : ExpressionsKept P.source.family S.family) (phase : UniformGoodContourPhase S.family)
    {vOld vNew vOwn earlier : ℝ}
    (oldClock : ClockValuesAtMost P.coupling.control.far.threshold vOld)
    (parentClock : ClockValuesAtMost P.coupling.coupled.bounds.threshold vOld)
    (newClock : ClockValuesAtMost S.bounds.threshold vNew)
    (ownClock : ClockValuesAtMost S.family.threshold vOwn)
    (losses : NumericalSourceLossesOn S.evaluation S.bounds)
    (δ κ : ℝ)
    (newJoin : WorkingCutNewJoinError S p ell a hp δ κ (max (max vOwn vNew) earlier)) :
    ∃ (G : CoupledFamily S.family S.evaluation ⟨p.val + 1, hp⟩ (Function.update ell p a)) (I : InnerProxyInputs G),
      let cap := workingChildClockBound vOld vNew vOwn earlier
      ClockValuesAtMost I.far.threshold cap ∧ ClockValuesAtMost G.bounds.threshold cap ∧
      (let rate := isolationRate a (S.geometry.epsilon p) δ κ
       let joinRate := min (min parentRate S.bounds.joinPrecision / 4) rate
       G.sourcePrecision = childCouplingRate parentRate S.bounds.sourcePrecision S.bounds.joinPrecision rate ∧
       (∀ q sign, (G.packet q sign).joinPrecision = joinRate) ∧
       ∀ q sign i, PieceSourceOrigin S.bounds q sign ((G.packet q sign).sourceBand i)
           ⟨((G.packet q sign).sourceBand i).castSucc,
             prefixCoefficients (Function.update ell p a) ((G.packet q sign).sourceBand i)⟩
           ((G.packet q sign).source i) ∨
         (min (joinRate / 2) 1) ^ 2 ≤ ((G.packet q sign).source i).precision *
           ((G.packet q sign).source i).costLower) := by
  obtain ⟨G, I, control, bounds, rate, join, origins⟩ :=
    exists_working_child_inputs_withEnteringSeam_atNamedContours D P a hp parentRate0 parentJoined S
      requestAnglePos hrefines window hjoins hrel backstep hexpr phase oldClock parentClock newClock
      ownClock losses δ κ newJoin
  exact ⟨G, I, control, bounds, rate, join, fun q sign i => (origins q sign i).imp id And.left⟩

#print axioms exists_working_child_inputs_withEnteringSeam_atNamedContours

/- The usual later request supplies the same facts, including the inherited collar window. -/
theorem exists_working_child_inputs_withOrigins_of_newJoin (D : PacketData C) {p : Fin m} {ell : Space m}
    (P : TerminalWorkingPrefix D p ell) (a : ℝ) (hp : p.val + 1 < m)
    {parentRate : ℝ} (parentRate0 : 0 < parentRate)
    (parentJoined : ∀ q sign, parentRate ≤ (P.coupling.coupled.packet q sign).joinPrecision)
    {R'' : PacketRequest m n k b} (S : ControlledHistoryFamily D R'')
    {requestAngle : ℝ} (requestAnglePos : 0 < requestAngle)
    (hrefines : (childRequestAt C P.request p ell a requestAngle requestAnglePos).Refines R'')
    (hext : LaterRequestExtension P.request R'')
    (hjoins : R''.retainedJoins = insert p P.request.retainedJoins)
    {shift : ℝ} (hrel : P.source.Successor shift S)
    (backstep : R''.backstep ≤ P.request.backstep + shift)
    (hexpr : ExpressionsKept P.source.family S.family) (phase : UniformGoodContourPhase S.family)
    {vOld vNew vOwn earlier : ℝ}
    (oldClock : ClockValuesAtMost P.coupling.control.far.threshold vOld)
    (parentClock : ClockValuesAtMost P.coupling.coupled.bounds.threshold vOld)
    (newClock : ClockValuesAtMost S.bounds.threshold vNew)
    (ownClock : ClockValuesAtMost S.family.threshold vOwn)
    (losses : NumericalSourceLossesOn S.evaluation S.bounds)
    (δ κ : ℝ)
    (newJoin : WorkingCutNewJoinError S p ell a hp δ κ (max (max vOwn vNew) earlier)) :
    ∃ (G : CoupledFamily S.family S.evaluation ⟨p.val + 1, hp⟩ (Function.update ell p a)) (I : InnerProxyInputs G),
      let cap := workingChildClockBound vOld vNew vOwn earlier
      ClockValuesAtMost I.far.threshold cap ∧ ClockValuesAtMost G.bounds.threshold cap ∧
      (let rate := isolationRate a (S.geometry.epsilon p) δ κ
       let joinRate := min (min parentRate S.bounds.joinPrecision / 4) rate
       G.sourcePrecision = childCouplingRate parentRate S.bounds.sourcePrecision S.bounds.joinPrecision rate ∧
       (∀ q sign, (G.packet q sign).joinPrecision = joinRate) ∧
       ∀ q sign i, PieceSourceOrigin S.bounds q sign ((G.packet q sign).sourceBand i)
           ⟨((G.packet q sign).sourceBand i).castSucc,
             prefixCoefficients (Function.update ell p a) ((G.packet q sign).sourceBand i)⟩
           ((G.packet q sign).source i) ∨
         (min (joinRate / 2) 1) ^ 2 ≤ ((G.packet q sign).source i).precision *
           ((G.packet q sign).source i).costLower) :=
  exists_working_child_inputs_withOrigins_atNamedContours D P a hp parentRate0 parentJoined S requestAnglePos
    (childRequestAtNamed_refinesExceptAngles hrefines.exceptAngles) hext.2.2.2.2.1 hjoins hrel backstep hexpr phase oldClock parentClock newClock ownClock losses
    δ κ newJoin

/-- The selected child coupling and its proxy inputs keep a common numerical
clock bound. The source precision is expressed in the rates of the actual replies. -/
theorem exists_working_child_inputs_withOrigins (D : PacketData C) {p : Fin m} {ell : Space m}
    (P : TerminalWorkingPrefix D p ell) (a : ℝ) (hp : p.val + 1 < m)
    {parentRate : ℝ} (parentRate0 : 0 < parentRate)
    (parentJoined : ∀ q sign, parentRate ≤ (P.coupling.coupled.packet q sign).joinPrecision)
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
      (let rate := isolationRate a (S.geometry.epsilon p) δ κ
       let joinRate := min (min parentRate S.bounds.joinPrecision / 4) rate
       G.sourcePrecision = childCouplingRate parentRate S.bounds.sourcePrecision S.bounds.joinPrecision rate ∧
       (∀ q sign, (G.packet q sign).joinPrecision = joinRate) ∧
       ∀ q sign i, PieceSourceOrigin S.bounds q sign ((G.packet q sign).sourceBand i)
           ⟨((G.packet q sign).sourceBand i).castSucc,
             prefixCoefficients (Function.update ell p a) ((G.packet q sign).sourceBand i)⟩
           ((G.packet q sign).source i) ∨
         (min (joinRate / 2) 1) ^ 2 ≤ ((G.packet q sign).source i).precision *
           ((G.packet q sign).source i).costLower) := by
  exact exists_working_child_inputs_withOrigins_of_newJoin D P a hp parentRate0 parentJoined S
    requestAnglePos hrefines hext hjoins hrel backstep hexpr phase oldClock parentClock newClock ownClock losses δ κ
    (exists_new_join_error_atWorkingCut P a hp U ε hε hsmall S requestAnglePos hrefines epsilon
      earlierClock newClock ownClock hrel hexpr advance δ hδ hδtree κ hκ hκU)

#print axioms exists_working_child_inputs_withOrigins_atNamedContours
#print axioms exists_working_child_inputs_withOrigins

end Hilbert16.CleanRoom
