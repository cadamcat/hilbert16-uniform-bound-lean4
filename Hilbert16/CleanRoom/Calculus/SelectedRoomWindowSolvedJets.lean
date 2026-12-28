import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.ComplexRootJets.ComplexVectorJet
import Hilbert16.Blueprint.FlagCalculus.LiftedGraphFunctions
import Hilbert16.Blueprint.FlagCalculus.LiftedGraphPullback
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealOrdinaryGraphInput
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.BranchReads
import Hilbert16.CleanRoom.Calculus.BranchScheme
import Hilbert16.CleanRoom.Calculus.BranchWindowJets
import Hilbert16.CleanRoom.Calculus.ComparisonGraph
import Hilbert16.CleanRoom.Calculus.CoreSquare
import Hilbert16.CleanRoom.Calculus.FirstBandRoots
import Hilbert16.CleanRoom.Calculus.GraphGrowth
import Hilbert16.CleanRoom.Calculus.HigherJetTargetStrips
import Hilbert16.CleanRoom.Calculus.LevelThreshold
import Hilbert16.CleanRoom.Calculus.PatchedDetermination
import Hilbert16.CleanRoom.Calculus.PreparedBeforeData
import Hilbert16.CleanRoom.Calculus.PulledTagValue
import Hilbert16.CleanRoom.Calculus.RealPacketRoom
import Hilbert16.CleanRoom.Calculus.RecordedGraph
import Hilbert16.CleanRoom.Calculus.RoomFamily
import Hilbert16.CleanRoom.Calculus.RoomFamilySheets
import Hilbert16.CleanRoom.Calculus.RoomSolvedJets
import Hilbert16.CleanRoom.Calculus.RoomTaylorClause
import Hilbert16.CleanRoom.Calculus.RoomWindowGaps
import Hilbert16.CleanRoom.Calculus.SelectedRoomWindowReads
import Hilbert16.CleanRoom.Calculus.SheetGraph
import Hilbert16.CleanRoom.Calculus.SheetPoints
import Hilbert16.CleanRoom.Calculus.SheetReads
import Hilbert16.CleanRoom.Calculus.SheetRules
import Hilbert16.CleanRoom.Calculus.SheetSeams
import Hilbert16.CleanRoom.Calculus.SolvedBandJets
import Hilbert16.CleanRoom.Calculus.TagValue
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TaylorJetGap
import Hilbert16.CleanRoom.Calculus.TestSheets
import Hilbert16.CleanRoom.Calculus.TubeRootWith
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.Calculus.WideSquare
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.ExponentialMonomial.SeriesTail
import Hilbert16.FlagPaths.DerivBounds
import Hilbert16.OneRateLayers.PathSupply.Pending.JetCongr
import Hilbert16.PacketCalculus.TriangularAnalytic
/-! # Vertical jets of solved determinations on the selected sheet family -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology ContDiff

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P} {W : WideChart S.context}
  {X : WideSquare S W} {L : OrdinaryImplicitLimit P} {weight : ℝ}
variable {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag}

namespace SheetGraph

variable (G : SheetGraph X L weight)

/-- The selected recorded sheets give the solved jets on their own family.
Source: `04-calculus.tex:46–77,95–127,663–709,795–869,927–1004`. -/
theorem roomWindowJetRead_of_sheets (σ : G.SheetRoom)
    (Qold : PacketRequest m (n + q) k (Fin.append b u)) (keep K : ℕ)
    {broad N : ℕ} (hbroad : broad = G.order + 3)
    (hN : N = higherOrder keep K + 3 + broad + G.centre.broad + K + 1)
    {V₁ V₂ : Set (Space n)} {ρ lead₁ lead₂ : ℝ} {side₂ : ℝ} {jets₂ : ℕ}
    (branchJets : BranchWindowJetsIn X G.room G.wide G.old G.power Qold keep K V₂ side₂ jets₂ lead₂)
    {Q : PacketRequest m n k b} {ι : Type} (A : ControlledPacketTests F b Q ι)
    (sideQ : side₂ ≤ Q.minimumSideWeight) (joinOld : ∀ j, 4 * Q.maximumJoinEpsilon j ≤ Qold.maximumJoinEpsilon j)
    (jetQ : jets₂ ≤ Q.jetOrder) (taylorQ : jets₂ ≤ Q.taylorOrder) (jetN : N ≤ Q.jetOrder)
    (taylorN : N ≤ Q.taylorOrder) (shorter : Q.backstep < Qold.backstep)
    (fam : G.RoomFamily σ A)
    (explicit : ∀ i, ExplicitPath (A.test i).path ((A.test i).workingAnchor - Q.backstep))
    (floor : FloorAfterStarts A) (fit : RoomBox σ Q (V₁ ∩ V₂))
    {broadRadius C p₀ : ℝ} (C0 : 0 < C)
    (sheets : RoomFamilySheets S σ.realDomain W.chart G.room G.wide G.centre G.old G.tag V₁ A
      weight G.sidePower N broad N ρ broadRadius C p₀ lead₁) :
    G.WindowJetRead σ Qold keep K (V₁ ∩ V₂) A (max lead₁ lead₂) := by
  classical
  let anchors := S.contextData.regime
  set J := higherOrder keep K with hJ
  have hJK : J = higherPower keep K + K := by rw [hJ]; rfl
  have lowPower : 2 ≤ G.sidePower := (G.outer_large.trans G.outer_side).le
  intro ordinaryJets
  have fit₁ : RoomBox σ Q V₁ := fun x hx => ⟨(fit x hx).1.1, (fit x hx).2⟩
  obtain ⟨D, far₂, D0, common₂, clause⟩ := fam.taylorClause fit₁ sheets C0 (r := K) (by omega) le_rfl
    jetN taylorN
  obtain ⟨far₃, common₃, root⟩ := sheets.root
  obtain ⟨farS, commonS, boundsAt⟩ := sheets.bounds 0 1 one_pos
  -- the heights of the band points are at most one from a clock on
  let c₀ := A.commonBound
  have shrink : Tendsto (fun t : ℝ => c₀ ^ 2 * Real.exp (-t)) atTop (𝓝 0) := by
    simpa using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul (c₀ ^ 2)
  obtain ⟨U, low⟩ := eventually_atTop.mp (shrink.eventually (eventually_le_nhds one_pos))
  obtain ⟨farU, commonU, late⟩ := exists_commonFar_clock A U
  -- the constant of the closeness of the sheets to the Taylor polynomials of the branch
  let gapC : ℝ := ((N - 1 - J : ℕ) : ℝ) * C
  have gapC0 : 0 ≤ gapC := by positivity
  let E : ℝ := D + gapC
  have E0 : 0 ≤ E := by positivity
  obtain ⟨far₄, bound, Kg, common₄, Kg0, jetsAt⟩ := branchJets A sideQ joinOld
    jetQ taylorQ shorter fam.angular fam.tuned explicit fam.taylor floor G.outer
    G.outer_power fam.powers
    ordinaryJets E E0
  let far : RateThreshold m :=
    ⟨far₂.comparisons ++ (far₃.comparisons ++ (far₄.comparisons ++ (farU.comparisons ++ farS.comparisons)))⟩
  have common : CommonFar A far := common₂.append (common₃.append (common₄.append (commonU.append commonS)))
  refine ⟨far, bound, Kg * (1 + 2 * C * (n + k)), common, by positivity,
    fun i sign j z usable upward target farther column inside => ?_⟩
  have farther₂ : (A.test i).workingAnchor - Q.backstep + lead₁ ≤ z.re :=
    (add_le_add le_rfl (le_max_left _ _)).trans farther
  have farther₄ : (A.test i).workingAnchor - Q.backstep + lead₂ ≤ z.re :=
    (add_le_add le_rfl (le_max_right _ _)).trans farther
  have farther₃ : (A.test i).workingAnchor - Q.backstep + lead₁ ≤ z.re := farther₂
  have fartherS : (A.test i).workingAnchor - Q.backstep + lead₁ ≤ z.re := farther₂
  have ready := target.1.2.2
  obtain ⟨ready₂, ready'⟩ := (RateThreshold.ready_append far₂
    ⟨far₃.comparisons ++ (far₄.comparisons ++ (farU.comparisons ++ farS.comparisons))⟩).mp ready
  obtain ⟨ready₃, ready''⟩ := (RateThreshold.ready_append far₃
    ⟨far₄.comparisons ++ (farU.comparisons ++ farS.comparisons)⟩).mp ready'
  obtain ⟨ready₄, ready'''⟩ := (RateThreshold.ready_append far₄ ⟨farU.comparisons ++ farS.comparisons⟩).mp ready''
  obtain ⟨readyU, readyS⟩ := (RateThreshold.ready_append farU farS).mp ready'''
  have target₂ : ChartTarget σ.oldFree A far₂ i z :=
    chartTarget_weaken target fun e he => List.mem_append_left _ he
  have column₁ : BranchColumn W.chart G.room G.wide V₁ (A.test i) z.re :=
    ⟨column.near.1, column.source, column.frame⟩
  have column₂ : BranchColumn W.chart G.room G.wide V₂ (A.test i) z.re :=
    ⟨column.near.2, column.source, column.frame⟩
  have point : RoomSheetPoint σ.realDomain W.chart G.room G.wide V₁ A far₃ lead₁ i sign j z :=
    ⟨usable, upward, ready₃, farther₃, column₁, inside⟩
  obtain ⟨-, branchBound, sheet, selected, -⟩ := root i sign j z point
  -- the graph representative at the mark of the member
  obtain ⟨rep, repValue⟩ := recordedGraph_representative (unique := G.scheme.unique) (R := G.actual)
    (B := G.branch) (L := L) (products := G.products) (real := G.real) sheet selected
  have cut : (A.test i).workingAnchor - Q.backstep < z.re := (A.test i).cut_lt_re_of_mem_room usable.1
  have height : |z.im| ≤ 1 := (roomHeight_le A usable.1).trans (low _ (late i z.re cut readyU))
  have ordinaryAt : z ∈ (A.test i).ordinary.domain := ((A.test i).room_ordinary_range usable.1).1
  have pathAt : z ∈ (A.test i).path.domain := (A.test i).geometry.path_domain sign j usable.1
  let levels := G.graph.atDepth sign j.castSucc
  let φ : ℂ → ComplexSpace q := fun w => levels.value rep.representative ((A.test i).input w)
  have line : ContDiff ℝ (⊤ : ℕ∞) (fun w : ℝ => (z.re : ℂ) + Complex.I * (w : ℂ)) :=
    contDiff_const.add (contDiff_const.mul Complex.ofRealCLM.contDiff)
  have lineAt : (z.re : ℂ) + Complex.I * (z.im : ℂ) = z := vertical_line_eq z
  have inputAt : ContDiffAt ℝ (⊤ : ℕ∞) (A.test i).input z :=
    ((Hilbert16.PacketCalculus.PacketTest.input_analyticAt (A.test i) ordinaryAt pathAt).contDiffAt).restrict_scalars ℝ
  have repAt : ContDiffAt ℝ (⊤ : ℕ∞) (levels.value rep.representative) ((A.test i).input z) :=
    (levels.smooth rep.representative _ rep.contains).contDiffAt
      ((levels.domain_open rep.representative).mem_nhds rep.contains)
  have φAt : ContDiffAt ℝ (⊤ : ℕ∞) φ z := repAt.comp z inputAt
  have φLine : ContDiffAt ℝ (⊤ : ℕ∞) (fun w : ℝ => φ ((z.re : ℂ) + Complex.I * (w : ℂ))) z.im := by
    have h : ContDiffAt ℝ (⊤ : ℕ∞) φ ((z.re : ℂ) + Complex.I * (z.im : ℂ)) := by
      rw [lineAt]
      exact φAt
    exact ContDiffAt.comp (g := φ) (f := fun w : ℝ => (z.re : ℂ) + Complex.I * (w : ℂ)) z.im h line.contDiffAt
  -- the vertical closeness of the sheet to the Taylor polynomials of the branch
  have branchSame : (fun s => (G.wide.value (packetRealSourcePath (A.test i) s) : Space q)) =ᶠ[𝓝 z.re]
      fun s => G.wide.value (packetRealSourcePath (A.test i) s) := Eventually.of_forall fun _ => rfl
  have coord (l : Fin q) : (fun s => (G.wide.value (packetRealSourcePath (A.test i) s) l : ℂ)) =ᶠ[𝓝 z.re]
      fun s => (G.wide.value (packetRealSourcePath (A.test i) s) l : ℂ) := by
    filter_upwards [branchSame] with s hs
    rw [hs]
  have taylorSame (M : ℕ) (l : Fin q) :
      realTaylor M (fun s => (G.wide.value (packetRealSourcePath (A.test i) s) l : ℂ)) z.re =
        realTaylor M (fun s => (G.wide.value (packetRealSourcePath (A.test i) s) l : ℂ)) z.re :=
    realTaylor_congr_nhds (coord l) M
  have clauseAt (a : ℕ) (ha : a ≤ K) (l : Fin q) :
      ‖realJet a (fun w : ℝ => φ ((z.re : ℂ) + Complex.I * (w : ℂ)) l) z.im -
        realJet a (realTaylor (N - 1) (fun s => (G.wide.value (packetRealSourcePath (A.test i) s) l : ℂ)) z.re) z.im‖ ≤
        D * |z.im| ^ (N - a) := by
    have h := clause i sign j z usable upward target₂ farther₂ rep a ha l
    have left : (fun s : ℝ => sheetCoordinate rep l ((A.test i).input ((z.re : ℂ) + (s : ℂ) * Complex.I))) =
        fun w : ℝ => φ ((z.re : ℂ) + Complex.I * (w : ℂ)) l := by
      funext w
      rw [mul_comm]
      rfl
    have right : (fun s : ℝ => branchTaylor G.wide.value (A.test i) (N - 1) ((z.re : ℂ) + (s : ℂ) * Complex.I) l) =
        realTaylor (N - 1) (fun s => (G.wide.value (packetRealSourcePath (A.test i) s) l : ℂ)) z.re := by
      funext w
      rw [mul_comm, branchTaylor_vertical, taylorSame]
    rw [← left, ← right, Hilbert16.FlagPaths.realJet_eq_iteratedDeriv, Hilbert16.FlagPaths.realJet_eq_iteratedDeriv]
    exact h
  have wideJets (l : Fin q) (e : ℕ) (he : e ≤ N) :
      ‖realJet e (fun s => (G.wide.value (packetRealSourcePath (A.test i) s) l : ℂ)) z.re‖ ≤ C := by
    have h := branchBound e he l
    rwa [Hilbert16.OneRateLayers.PathSupply.realJet_congr_nhds (coord l) e] at h
  have orderGap (l : Fin q) (a lo : ℕ) (ha : a ≤ lo) (hlo : lo ≤ N - 1) :
      ‖realJet a (realTaylor (N - 1) (fun s => (G.wide.value (packetRealSourcePath (A.test i) s) l : ℂ)) z.re) z.im -
        realJet a (realTaylor lo (fun s => (G.wide.value (packetRealSourcePath (A.test i) s) l : ℂ)) z.re) z.im‖ ≤
        ((N - 1 - lo : ℕ) : ℝ) * C * |z.im| ^ (lo + 1 - a) :=
    realJet_realTaylor_gap _ z.re ha hlo height C0.le fun e _ high => wideJets l e (by omega)
  have countLe (lo : ℕ) (hlo : J ≤ lo) : ((N - 1 - lo : ℕ) : ℝ) * C ≤ gapC := by
    refine mul_le_mul_of_nonneg_right ?_ C0.le
    exact_mod_cast (by omega : N - 1 - lo ≤ N - 1 - J)
  have powLe {x y : ℕ} (hxy : y ≤ x) : |z.im| ^ x ≤ |z.im| ^ y := pow_le_pow_of_le_one (abs_nonneg _) height hxy
  have valueClose : ‖φ z - branchTaylor G.wide.value (A.test i) (J + 2) z‖ ≤ E * |z.im| ^ (J + 3) := by
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg E0 (pow_nonneg (abs_nonneg _) _))).mpr fun l => ?_
    have h₀ := clauseAt 0 (Nat.zero_le _) l
    have g₀ := orderGap l 0 (J + 2) (Nat.zero_le _) (by omega)
    have atPoint : φ z l = realJet 0 (fun w : ℝ => φ ((z.re : ℂ) + Complex.I * (w : ℂ)) l) z.im := by
      simp only [realJet, Function.iterate_zero, id]
      rw [lineAt]
    have taylorPoint : branchTaylor G.wide.value (A.test i) (J + 2) z l =
        realJet 0 (realTaylor (J + 2) (fun s => (G.wide.value (packetRealSourcePath (A.test i) s) l : ℂ)) z.re) z.im := by
      simp only [realJet, Function.iterate_zero, id]
      rw [← branchTaylor_vertical G.wide.value (A.test i) (J + 2) z.re z.im l, lineAt]
    rw [Pi.sub_apply, atPoint, taylorPoint]
    have via : ∀ a b c : ℂ, a - c = (a - b) + (b - c) := fun a b c => by ring
    rw [via _ (realJet 0 (realTaylor (N - 1) (fun s => (G.wide.value (packetRealSourcePath (A.test i) s) l : ℂ)) z.re)
      z.im)]
    refine (norm_add_le _ _).trans ?_
    have first : D * |z.im| ^ (N - 0) ≤ D * |z.im| ^ (J + 3) := mul_le_mul_of_nonneg_left (powLe (by omega)) D0.le
    have second : ((N - 1 - (J + 2) : ℕ) : ℝ) * C * |z.im| ^ (J + 2 + 1 - 0) ≤ gapC * |z.im| ^ (J + 3) :=
      mul_le_mul (countLe (J + 2) (by omega)) (le_of_eq (by rw [show J + 2 + 1 - 0 = J + 3 by omega]))
        (by positivity) gapC0
    calc _ ≤ D * |z.im| ^ (N - 0) + ((N - 1 - (J + 2) : ℕ) : ℝ) * C * |z.im| ^ (J + 2 + 1 - 0) :=
          add_le_add h₀ g₀
      _ ≤ D * |z.im| ^ (J + 3) + gapC * |z.im| ^ (J + 3) := add_le_add first second
      _ = E * |z.im| ^ (J + 3) := by ring
  have jetsClose : ∀ e, 0 < e → e ≤ K → ∀ l, ‖realJet e (fun w : ℝ => φ ((z.re : ℂ) + Complex.I * w) l) z.im -
      realJet e (fun w : ℝ => branchTaylor G.wide.value (A.test i) J ((z.re : ℂ) + Complex.I * w) l) z.im‖ ≤
        E * |z.im| ^ (higherPower keep K + 1) := by
    intro e _ eK l
    have h₁ := clauseAt e eK l
    have g₁ := orderGap l e J (by omega) (by omega)
    have vertical : (fun w : ℝ => branchTaylor G.wide.value (A.test i) J ((z.re : ℂ) + Complex.I * w) l) =
        realTaylor J (fun s => (G.wide.value (packetRealSourcePath (A.test i) s) l : ℂ)) z.re := by
      funext w
      exact branchTaylor_vertical _ (A.test i) J z.re w l
    rw [vertical]
    have via : ∀ a b c : ℂ, a - c = (a - b) + (b - c) := fun a b c => by ring
    rw [via _ (realJet e (realTaylor (N - 1) (fun s => (G.wide.value (packetRealSourcePath (A.test i) s) l : ℂ)) z.re)
      z.im)]
    refine (norm_add_le _ _).trans ?_
    have first : D * |z.im| ^ (N - e) ≤ D * |z.im| ^ (higherPower keep K + 1) :=
      mul_le_mul_of_nonneg_left (powLe (by omega)) D0.le
    have second : ((N - 1 - J : ℕ) : ℝ) * C * |z.im| ^ (J + 1 - e) ≤ gapC * |z.im| ^ (higherPower keep K + 1) :=
      mul_le_mul (countLe J le_rfl) (powLe (by omega)) (by positivity) gapC0
    calc _ ≤ D * |z.im| ^ (N - e) + ((N - 1 - J : ℕ) : ℝ) * C * |z.im| ^ (J + 1 - e) := add_le_add h₁ g₁
      _ ≤ D * |z.im| ^ (higherPower keep K + 1) + gapC * |z.im| ^ (higherPower keep K + 1) :=
          add_le_add first second
      _ = E * |z.im| ^ (higherPower keep K + 1) := by ring
  have φLineK : ContDiffAt ℝ K (fun w : ℝ => φ ((z.re : ℂ) + Complex.I * w) ) z.im :=
    φLine.of_le (by exact_mod_cast le_top)
  have jetsAll := jetsAt i sign j z usable upward ready₄ farther₄ column₂ φ φLineK valueClose jetsClose
  have reads := jetsAll.2.2.1
  have logPart := jetsAll.2.2.2
  -- the solved determination at the point
  have each (l : Fin m) : ∃ r : (W.chart.background sign j l).Representative,
      (W.chart.background sign j l).tag r = G.old (A.test i).path.freeLog sign j ∧
      ordinaryGraphInput ((A.test i).input z) (φ z) ∈ (W.chart.background sign j l).domain r ∧
      ∀ p ≤ min K Qold.taylorOrder,
        ‖realJet p (fun w : ℝ => (W.chart.background sign j l).value r
            (ordinaryGraphInput ((A.test i).input ((z.re : ℂ) + Complex.I * w)) (φ ((z.re : ℂ) + Complex.I * w)))) z.im -
          realJet p (realTaylor Qold.taylorOrder (fun t => ((A.test i).path.referenceBackground t l : ℂ)) z.re) z.im‖ ≤
          bound * |z.im| ^ (Qold.taylorOrder + 1 - p) := reads l
  choose r tagged covered close using each
  have mark : G.graph.erase (pathMark G.old S.context.firstBand (A.test i).path.freeLog sign j) = G.old (A.test i).path.freeLog sign j :=
    rfl
  have pulled (l : Fin m) := pullback_tagValue_eventually levels G.graph.erase (W.chart.background sign j l)
    rep.same_lift ((tagged l).trans mark.symm) rep.contains (covered l)
  have solvedIn : z ∈ (solvedDetermination G (A.test i) sign j).domain := by
    show z ∈ ((A.test i).ordinary.domain ∩ (A.test i).path.domain) ∩ (A.test i).input ⁻¹'
      (⋂ l, liftedTagDomain (solvedBackgrounds G sign j l)
        (pathMark G.old S.context.firstBand (A.test i).path.freeLog sign j))
    exact ⟨⟨ordinaryAt, pathAt⟩, mem_iInter.mpr fun l => (pulled l).1⟩
  -- the growth of the solved logarithm at the input
  have pointS : RoomSheetPoint σ.realDomain W.chart G.room G.wide V₁ A farS lead₁ i sign j z :=
    ⟨usable, upward, readyS, fartherS, column₁, inside⟩
  have sb := (boundsAt i sign j z pointS sheet selected).1
  have growthSolved : ∀ r : RepresentativeAt (solvedLogarithms G sign j j)
      (pathMark G.old S.context.firstBand (A.test i).path.freeLog sign j) ((A.test i).input z),
      GrowthAt F ((solvedLogarithms G sign j j).value r.representative) ((A.test i).input z) j
        (Kg * (1 + 2 * C * (n + k))) ((A.test i).path.referenceLog j z.re) := by
    intro r
    let g := r.representative.graph
    let sc := r.representative.scalar
    have gtag : levels.tag g = pathMark G.old S.context.firstBand (A.test i).path.freeLog sign j := r.same_lift
    have inG : (A.test i).input z ∈ levels.domain g := r.contains.1
    have inS : levels.graphInput g ((A.test i).input z) ∈ (W.chart.logarithm sign j j).domain sc := r.contains.2
    have nearSheet : levels.value g =ᶠ[𝓝 ((A.test i).input z)] sheet.graph := by
      have tags : levels.tag g = levels.tag rep.representative := gtag.trans rep.same_lift.symm
      filter_upwards [(levels.domain_open g).mem_nhds inG,
        (levels.domain_open rep.representative).mem_nhds rep.contains] with y hg hr
      rw [levels.overlap g rep.representative tags ⟨hg, hr⟩]
      exact congrFun repValue y
    have atZ : levels.value g ((A.test i).input z) = φ z :=
      nearSheet.self_of_nhds.trans (congrFun repValue _).symm
    have inS' : ordinaryGraphInput ((A.test i).input z) (φ z) ∈ (W.chart.logarithm sign j j).domain sc := by
      rw [← atZ]
      exact inS
    have old := jetsAll.1 ⟨sc, inS', r.representative.same_lift.trans (congrArg G.graph.erase gtag)⟩
    have old' : GrowthAt F ((W.chart.logarithm sign j j).value sc)
        (ordinaryGraphInput ((A.test i).input z) (levels.value g ((A.test i).input z))) j Kg
        ((A.test i).path.referenceLog j z.re) := by
      rw [atZ]
      exact old
    have hφ : DifferentiableAt ℝ (levels.value g) ((A.test i).input z) :=
      ((levels.smooth g _ inG).contDiffAt ((levels.domain_open g).mem_nhds inG)).differentiableAt (by simp)
    have single (c : Fin (n + k)) (imaginary : Bool) :
        complexVectorJet [(c, imaginary)] (levels.value g) ((A.test i).input z) =
          complexVectorJet [(c, imaginary)] sheet.graph ((A.test i).input z) := by
      funext l
      have e : (fun x => levels.value g x l) =ᶠ[𝓝 ((A.test i).input z)] fun x => sheet.graph x l :=
        nearSheet.mono fun x hx => congrFun hx l
      simp only [complexVectorJet, complexIndependentJet]
      rw [e.fderiv_eq]
    have f0 : 0 ≤ (A.test i).path.referenceLog j z.re :=
      zero_le_one.trans ((A.test i).geometry.reference_positive sign j j z.re usable.1.1).le
    exact old'.graph Kg0.le f0 C0.le hφ
      (fun c imaginary => by rw [single]; exact sb.jets _ (by simp; omega))
      (fun l imaginary hl => by
        rw [single]
        exact sb.early _ (by simp; omega) l ⟨(Fin.natAdd n l, imaginary), List.mem_singleton_self _, rfl⟩ hl)
  refine ⟨solvedIn, fun zero => ?_, fun l p hp => ?_, fun l => ?_, fun zero s₁ => ?_, growthSolved⟩
  · refine ⟨G.roomColumn_mem σ fit (A.test i) cut inside zero ⟨(jetsAll.2.1 zero).1, (jetsAll.2.1 zero).2.1⟩,
      fun s₁ s₂ => ?_, G.roomColumn_logs σ fit (A.test i) cut inside zero (jetsAll.2.1 zero)⟩
    have fb : W.chart.firstBand = S.context.firstBand :=
      Fin.ext (W.chart.firstBand_zero.trans S.context.firstBand_zero.symm)
    rw [← fb]
    exact ((jetsAll.2.1 zero).1 s₁).trans ((jetsAll.2.1 zero).1 s₂).symm
  rotate_left
  · obtain ⟨P', D, free', inD, bgEq, logEq⟩ := logPart
    obtain ⟨r', tag', mem', val'⟩ := logEq l
    have pulledLog := pullback_tagValue_eventually levels G.graph.erase (W.chart.logarithm sign j l)
      rep.same_lift (tag'.trans mark.symm) rep.contains mem'
    refine ⟨pulledLog.1, ?_⟩
    have sameBg : ∀ i', l ≤ i' → D.background z i' = (solvedDetermination G (A.test i) sign j).background z i' := by
      intro i' _
      rw [← bgEq i' (r i') (tagged i') (covered i')]
      exact ((pulled i').2.self_of_nhds).symm
    have logs := logarithm_eq_of_background inD solvedIn (congrFun free' z) sameBg l le_rfl
    exact (pulledLog.2.self_of_nhds).trans (val'.trans logs)
  · have fbW : W.chart.firstBand = S.context.firstBand :=
      Fin.ext (W.chart.firstBand_zero.trans S.context.firstBand_zero.symm)
    rw [← fbW, (jetsAll.2.1 zero).1 s₁]
    exact σ.tagged _ inside
  have continuous : ContinuousAt (fun w : ℝ => (A.test i).input ((z.re : ℂ) + Complex.I * (w : ℂ))) z.im := by
    have h : ContinuousAt (A.test i).input ((z.re : ℂ) + Complex.I * (z.im : ℂ)) := by
      rw [lineAt]
      exact inputAt.continuousAt
    exact ContinuousAt.comp (g := (A.test i).input) (f := fun w : ℝ => (z.re : ℂ) + Complex.I * (w : ℂ)) (x := z.im)
      h line.continuous.continuousAt
  have germ : (fun w : ℝ => (solvedDetermination G (A.test i) sign j).background ((z.re : ℂ) + Complex.I * w) l) =ᶠ[𝓝 z.im]
      fun w : ℝ => (W.chart.background sign j l).value (r l)
        (ordinaryGraphInput ((A.test i).input ((z.re : ℂ) + Complex.I * w)) (φ ((z.re : ℂ) + Complex.I * w))) := by
    have h : liftedTagValue (solvedBackgrounds G sign j l)
        (pathMark G.old S.context.firstBand (A.test i).path.freeLog sign j) =ᶠ[𝓝 ((A.test i).input
          ((z.re : ℂ) + Complex.I * (z.im : ℂ)))]
        fun y' => (W.chart.background sign j l).value (r l) (levels.graphInput rep.representative y') := by
      rw [lineAt]
      exact (pulled l).2
    filter_upwards [continuous.preimage_mem_nhds h] with w hw
    exact hw
  rw [Hilbert16.OneRateLayers.PathSupply.realJet_congr_nhds germ p]
  exact close l p hp

end SheetGraph

#print axioms SheetGraph.roomWindowJetRead_of_sheets

end Hilbert16.CleanRoom
