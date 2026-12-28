import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.OrdinaryDerivativeTaylorData
import Hilbert16.Blueprint.FlagCalculus.OrdinaryDerivativeTaylorForwardStrip
import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.AngularControlsDomainRestriction
import Hilbert16.Blueprint.Pending.GlobalFreeRuleTransport
import Hilbert16.Blueprint.Pending.OrdinaryRoomDriftVertical
import Hilbert16.Blueprint.Pending.OrdinaryRoomGrowthBound
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.FlagContours.Buffered
import Hilbert16.FlagContours.Geometry
import Hilbert16.FlagContours.Nesting
import Hilbert16.FlagContours.Regime
import Hilbert16.FlagContours.Room
import Hilbert16.FlagContours.RoomEst
import Hilbert16.FlagContours.Rooms
import Hilbert16.FlagContours.Slice
import Hilbert16.FlagPaths.FamilyCapControl
import Hilbert16.OneRateLayers.ChartDispersalDefs
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains
import Hilbert16.OneRateLayers.PathSupply.ChartContextData
import Hilbert16.OneRateLayers.PathSupply.ChartEvaluation
import Hilbert16.OneRateLayers.PathSupply.ChartLogs
import Hilbert16.OneRateLayers.PathSupply.ChartRooms
import Hilbert16.OneRateLayers.PathSupply.Context
import Hilbert16.OneRateLayers.PathSupply.Continuation
import Hilbert16.OneRateLayers.PathSupply.FamilyStarts
import Hilbert16.OneRateLayers.PathSupply.FreeRuleStateData
import Hilbert16.OneRateLayers.PathSupply.Pending.KindDiverges
import Hilbert16.OneRateLayers.PathSupply.Pending.SeedSupplyFreeRules
import Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedFreeContinueFamily.BackgroundLowerOrder
import Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedFreeContinueFamily.ChartHorizontalPhase
import Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedFreeContinueFamily.CommonGapModulus
import Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedFreeContinueFamily.ControlledFamily
import Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedFreeContinueFamily.CutInside
import Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedFreeContinueFamily.ExpDominates
import Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedFreeContinueFamily.GoodCompare
import Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedFreeContinueFamily.JetAgree
import Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedFreeContinueFamily.OrdinaryRaise
import Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedFreeContinueFamily.SideCompare
import Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedFreeContinueFamily.UniformReady
import Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedStateContinueRetained
import Hilbert16.RawPackets.Pending.JointChartFramePacket.IndexedControlledFamily
/-! # Continuation of a controlled family of selected chart states -/

noncomputable section

namespace Hilbert16.OneRateLayers.ChartDispersal

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers.PathSupply
open scoped Topology

variable {a m n k : ℕ} {K : ScalarKernel a} {F : FlagSignature m k} {b : Space n}
  {model : PrimitiveCertificate K} {C : RealFlagCoordinates F n b}
  {A : PrimitiveFlagMap model C} {word : List (Fin a)} {array : PairedArray m n b}
  {E : FlagChartExtension C}

/-! ### The geometry of a continued member -/

open Hilbert16.FlagContours in
/-- A later angular geometry of a member: the contour setup of the later-order path estimates, cut
inside the member's old geometry. Its rooms lie in the old rooms and in the broad range of the
estimates, it keeps the old good contours and collars where the margins agree, and it carries the
chart cut. -/
private theorem exists_memberGeometry {P : FreePath F} {D₀ : BandDetermination P} {N : ℕ}
    {width S₀ : ℝ} (H : PathEstimates P (fun _ _ => D₀) N width S₀) (G₀ : AngularGeometry P)
    (hd : ∀ sign j, G₀.determination sign j = D₀)
    (Cc : ℝ) (Pw : ℕ) (w : ℝ) (ε : Fin m → ℝ) (Er : VanishingModulus) (C' : ℝ) (b' : ℕ) (s : ℝ)
    (hC : H.constant ≤ Cc) (hP : H.polylogPower ≤ Pw) (hwidth : 4 ≤ width)
    (hwd : dominanceWeight F ≤ w) (hw₀ : G₀.sideWeight ≤ w)
    (hεpos : ∀ j, 0 < ε j) (hεh : ∀ j, ε j ≤ 1 / 2) (hε₀ : ∀ j, ε j ≤ G₀.epsilon j)
    (hS₀ : S₀ ≤ s - 1) (hPs : P.start ≤ s) (hs₀ : G₀.commonStart ≤ s)
    (hreg : ∀ u, s - 1 < u → Regime H Cc Pw w (posMin ε) u)
    (hEa : ∀ u, s - 1 < u → H.error.value u ≤ Er.value u)
    (hEx : ∀ u, s - 1 < u → (H.exceptional_error 8).value u ≤ Er.value u)
    (hEg : ∀ u, s - 1 < u → ∀ i l : Fin m, i < l →
      gapRatio Cc Pw (P.referenceLog i u - P.referenceLog l u) ≤ Er.value u)
    (he₀ : ∀ u, s < u → G₀.error.value u ≤ 1 / 100)
    (hlarge : ∀ u, s < u → ∀ j, 400 * G₀.constant * (1 + P.referenceLog j u) ^ G₀.bufferPower ≤
      Real.exp (P.referenceLog j u))
    (hC' : 2 * (Cc + width + 100) ≤ C') (hC₀ : 4 * G₀.constant ≤ C') (hb8 : 8 ≤ b')
    (hb₀ : G₀.bufferPower ≤ b') :
    ∃ G : AngularGeometry P, G.commonStart = s ∧ (∀ sign j, G.determination sign j = D₀) ∧
      G.sideWeight = w ∧ G.sidePower = G₀.sidePower ∧ G.epsilon = ε ∧ G.constant = C' ∧
      G.error = Er ∧ G.jetOrder = N ∧ G.polylogPower = Pw ∧ G.bufferPower = b' ∧
      (∀ sign j z, z ∈ (G.room sign j).domain → z ∈ (G₀.room sign j).domain ∧
        z ∈ angularRange P j width S₀ ∧ |z.im| < 1 ∧ 50 ≤ P.rate j z.re) ∧
      (∀ sign j u, s < u →
        (G.room sign j).upper u ≤ (G.room sign j).side u + 2 * (G.room sign j).sideWidth u ∧
        (G.room sign j).sideWidth u ≤ 2 / (C' * P.rate j u * (1 + P.referenceLog j u) ^ b') ∧
        (G₀.room sign j).lower u ≤ (G.room sign j).lower u) ∧
      (∀ sign j, ε j = G₀.epsilon j → ∀ u, s < u →
        (G.room sign j).good u = (G₀.room sign j).good u) ∧
      (∀ sign j, ε j = G₀.epsilon j → ∀ z ∈ (G.room sign j).collar,
        z ∈ (G₀.room sign j).collar) := by
  classical
  obtain ⟨hεm, hεmh, hεml⟩ := posMin_spec hεpos
  have hw2 : 2 ≤ w := (dominanceWeight_ge F).trans hwd
  let T : Setup H :=
    { C := Cc, Pw := Pw, w := w, K := G₀.sidePower, ε := ε, εmin := posMin ε, S0 := s - 1,
      hC := hC, hP := hP, hw := hwidth, hwt := hw2, hK2 := G₀.sidePower_lower,
      hK4 := G₀.sidePower_upper, hεmin := hεm, hεh := hεmh, hε := fun j => ⟨hεml j, hεh j⟩,
      hS0 := hS₀, regime := hreg }
  have hc : BandCompatible H T.S0 := by
    intro σ j h u hu t ht0 _
    have hj : j < ⟨j.val + 1, h⟩ := by simp [Fin.lt_def]
    have hu' : S₀ < u := lt_of_le_of_lt hS₀ hu
    have hgap := H.rate_order j ⟨j.val + 1, h⟩ u hj hu'
    have hnn : 0 ≤ t * (P.rate j u - P.rate ⟨j.val + 1, h⟩ u) / 4 := by
      have := sub_pos.mpr hgap; positivity
    dsimp only
    linarith
  have hS : T.S0 < s := by show s - 1 < s; linarith
  have hdom : ∀ r j, 0 < F.coefficient r j → (∀ l, l < j → F.coefficient r l = 0) →
      2 + (∑ l, |F.coefficient r l|) / F.coefficient r j ≤ T.w := fun r j hpos _ =>
    (dominanceWeight_dom F r j hpos).trans hwd
  have hE : ErrorControl T Er := ⟨fun u hu => hEa u hu, fun u hu => hEx u hu,
    fun u hu i l hil => hEg u hu i l hil⟩
  let G1 : AngularGeometry P := T.geometry hc hS hPs hdom Er hE
  have hG1room : ∀ sign j, G1.room sign j = T.room hc hS sign j := fun _ _ => rfl
  have hG1start : G1.commonStart = s := rfl
  -- the comparisons with the old geometry
  have hgoodcmp : ∀ sign j u, s < u → (G₀.room sign j).good u ≤ T.good sign j u ∧
      (ε j = G₀.epsilon j → (G₀.room sign j).good u = T.good sign j u) := by
    intro sign j u hu
    exact good_old_le_setup T G₀ hd sign j (show s - 1 < u by linarith)
      (lt_of_le_of_lt hs₀ hu) ((he₀ u hu).trans (by norm_num)) (hε₀ j)
  have hgoodeq : ∀ sign j u, s < u → (G1.room sign j).good u = T.good sign j u :=
    fun sign j u hu => (Setup.room_eq hc hS (σ := sign) (j := j) hu.le).2.1
  have hsideeq : ∀ sign j u, s < u → (G1.room sign j).side u = T.side sign j u :=
    fun sign j u hu => (Setup.room_eq hc hS (σ := sign) (j := j) hu.le).2.2.1
  obtain ⟨G, hGs, hGd, hGw, hGp, hGe, hGc, hGerr, hGj, hGpl, hGb, hGroom, hGcut⟩ :=
    AngularGeometry.exists_cutInside G1 G₀ C' b' (by rw [hG1start]; exact hs₀)
      (fun j => hε₀ j)
      (by
        change T.Cg ≤ C'
        have := (Setup.Cg_ge T).1
        have h1 : T.Cg = Cc + width + 100 := rfl
        linarith)
      hC₀ (by change 8 ≤ b'; exact hb8) hb₀
      (fun sign j u hu => by
        rw [hgoodeq sign j u hu]; exact (hgoodcmp sign j u hu).1)
      (fun sign j u hu => by
        rw [hsideeq sign j u hu]
        exact setup_side_lt_old T G₀ hd hw₀ rfl sign j (show s - 1 < u by linarith)
          (lt_of_le_of_lt hs₀ hu) (he₀ u hu) (hlarge u hu j))
      (fun sign j u hu => by
        have hu1 : T.S0 < u := lt_trans hS hu
        have hΛ : 0 < P.rate j u := (T.reg hu1).rate_pos' j
        have hf : 100 ≤ P.referenceLog j u := (T.reg hu1).f_ge j
        change 2 / (C' * P.rate j u * (1 + P.referenceLog j u) ^ b') ≤
          1 / (T.Cg * P.rate j u * (1 + P.referenceLog j u) ^ 8)
        have hCg : T.Cg = Cc + width + 100 := rfl
        have hCg0 : 0 < T.Cg := by linarith [(Setup.Cg_ge T).1]
        have hbase : 1 ≤ 1 + P.referenceLog j u := by linarith
        have hpow : (1 + P.referenceLog j u) ^ 8 ≤ (1 + P.referenceLog j u) ^ b' :=
          pow_le_pow_right₀ hbase hb8
        have hpos8 : 0 < (1 + P.referenceLog j u) ^ 8 := by positivity
        have hkey : 2 * (T.Cg * P.rate j u * (1 + P.referenceLog j u) ^ 8) ≤
            C' * P.rate j u * (1 + P.referenceLog j u) ^ b' := by
          have h1 : 2 * T.Cg ≤ C' := by rw [hCg]; exact hC'
          have h2 : 0 ≤ P.rate j u := hΛ.le
          calc 2 * (T.Cg * P.rate j u * (1 + P.referenceLog j u) ^ 8)
              = (2 * T.Cg) * P.rate j u * (1 + P.referenceLog j u) ^ 8 := by ring
            _ ≤ C' * P.rate j u * (1 + P.referenceLog j u) ^ 8 := by gcongr
            _ ≤ C' * P.rate j u * (1 + P.referenceLog j u) ^ b' := by
                have : 0 ≤ C' * P.rate j u := by
                  have : 0 < C' := by linarith
                  positivity
                exact mul_le_mul_of_nonneg_left hpow this
        have hd0 : 0 < T.Cg * P.rate j u * (1 + P.referenceLog j u) ^ 8 := by positivity
        rw [div_le_div_iff₀ (by linarith) hd0]
        linarith)
  refine ⟨G, by rw [hGs]; rfl, fun sign j => by rw [hGd]; rfl, by rw [hGw]; rfl, by rw [hGp]; rfl,
    hGe, hGc, hGerr,
    hGj, hGpl, hGb, ?_, ?_, ?_, ?_⟩
  · intro sign j z hz
    have hz1 : z ∈ (G1.room sign j).domain := (hGroom sign j).2.1 hz
    have hz0 : z ∈ (G₀.room sign j).domain := (hGroom sign j).2.2 hz
    obtain ⟨-, hu0, hta, hr⟩ := Setup.room_point hc hS (σ := sign) (j := j) hz1
    have h50 := T.rate_ge_50 hu0 j
    have him : |z.im| = |signedHeight sign z| := by
      rw [signedHeight, abs_mul, abs_lateralSign, one_mul]
    refine ⟨hz0, hr, ?_, h50⟩
    rw [him]
    calc |signedHeight sign z| ≤ 2 / P.rate j z.re := hta
      _ ≤ 2 / 50 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) h50
      _ < 1 := by norm_num
  · intro sign j u hu
    have h := hGcut sign j u (by rw [hGs]; exact hu)
    exact ⟨h.2.2.1, h.2.2.2, h.2.1⟩
  · intro sign j hj u hu
    rw [(hGroom sign j).1, hgoodeq sign j u hu]
    exact ((hgoodcmp sign j u hu).2 hj).symm
  · intro sign j hj z hz
    obtain ⟨hzd, hzc⟩ := hz
    have hz0 : z ∈ (G₀.room sign j).domain := (hGroom sign j).2.2 hzd
    have hzs : s < z.re := by
      have h := hzd.1
      rw [G.common_start sign j, hGs] at h
      exact h
    have hcw := (hGcut sign j z.re (by rw [hGs]; exact hzs)).1
    have hg1 : (G1.room sign j).good z.re = (G₀.room sign j).good z.re := by
      rw [hgoodeq sign j z.re hzs]; exact ((hgoodcmp sign j z.re hzs).2 hj).symm
    have hgG : (G.room sign j).good z.re = (G₀.room sign j).good z.re := by
      rw [(hGroom sign j).1, hg1]
    refine ⟨hz0, ?_⟩
    rw [hg1, sub_self, add_zero] at hcw
    rw [← hgG]
    exact lt_of_lt_of_le hzc hcw

/-! ### Members, uniform largeness and transported chart controls -/

private theorem suppliedTest_of_heq {R₁ R₂ : PacketRequest m n k b} (h : R₁ = R₂)
    {T₁ : PacketTest F n b R₁} {T₂ : PacketTest F n b R₂} (hT : HEq T₁ T₂)
    {L : Bool → Fin m → FlagLift F} (hs : SuppliedTest E T₁ L ∧ ChartTestRooms E T₁) :
    SuppliedTest E T₂ L ∧ ChartTestRooms E T₂ := by
  subst h
  cases eq_of_heq hT
  exact hs

/-- Every member of a selected family of an availability of chart states with rooms is a selected
chart test with the chart rooms. -/
private theorem member_supplied (X : ChartDispersal A word array E)
    {V : PacketAvailability X.core X.plan} (hV : ∀ h, PlannedFreeStateWithRooms X (V.state h))
    {R : PacketRequest m n k b} (S : SelectedHistoryFamily V 2 R) (q : ℕ) :
    SuppliedTest E (S.family.test q) (S.evaluation q).lift ∧ ChartTestRooms E (S.family.test q) := by
  obtain ⟨⟨⟨⟨-, hST⟩, -⟩, -⟩, hrooms⟩ := hV (S.history q)
  rw [S.lifts q] at hST
  exact suppliedTest_of_heq (S.request q) (S.tests q) ⟨hST, hrooms⟩

/-- On a controlled family with uniform clock-free thresholds, every reference logarithm and every
gap is large beyond one common time, on every member from the backstep before its anchor. -/
private theorem uniform_large {R : PacketRequest m n k b} (A : ControlledPacketTests F b R ℕ)
    (hA : A.UniformClockFreeThresholds) (L : ℝ) :
    ∃ U : ℝ, ∀ q u, (A.test q).workingAnchor - R.backstep ≤ u → U ≤ u →
      (∀ i, L ≤ (A.test q).path.referenceLog i u) ∧
      ∀ i l : Fin m, i < l →
        L ≤ (A.test q).path.referenceLog i u - (A.test q).path.referenceLog l u := by
  classical
  let gapE : Fin m → Fin m → RateExpression m := fun i l =>
    .add (.logarithm i) (.mul (.constant (-1)) (.logarithm l))
  let Hb : RateThreshold m := ⟨(List.finRange m).map (fun j => (RateExpression.logarithm j, L)) ++
    (List.finRange m).flatMap (fun i => ((List.finRange m).filter (fun l => decide (i < l))).map
      (fun l => (gapE i l, L)))⟩
  have hlogmem : ∀ j, (RateExpression.logarithm j, L) ∈ Hb.comparisons := fun j =>
    List.mem_append_left _ (List.mem_map.2 ⟨j, List.mem_finRange j, rfl⟩)
  have hgapmem : ∀ i l, i < l → (gapE i l, L) ∈ Hb.comparisons := fun i l hil =>
    List.mem_append_right _ (List.mem_flatMap.2 ⟨i, List.mem_finRange i,
      List.mem_map.2 ⟨l, List.mem_filter.2 ⟨List.mem_finRange l, by simpa using hil⟩, rfl⟩⟩)
  have hmem : ∀ e ∈ Hb.comparisons, (∃ j, e = (RateExpression.logarithm j, L)) ∨
      ∃ i l, i < l ∧ e = (gapE i l, L) := by
    intro e he
    rcases List.mem_append.1 he with he | he
    · obtain ⟨j, -, hj⟩ := List.mem_map.1 he
      exact Or.inl ⟨j, hj.symm⟩
    · obtain ⟨i, -, hi⟩ := List.mem_flatMap.1 he
      obtain ⟨l, hl, hle⟩ := List.mem_map.1 hi
      have hil : i < l := by simpa using (List.mem_filter.1 hl).2
      exact Or.inr ⟨i, l, hil, hle.symm⟩
  have hcf : Hb.ClockFree := by
    intro e he
    rcases hmem e he with ⟨j, rfl⟩ | ⟨i, l, -, rfl⟩
    · simp [RateExpression.ClockFree]
    · simp [gapE, RateExpression.ClockFree]
  have hex : ∀ e ∈ Hb.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1 := by
    intro e he
    rcases hmem e he with ⟨j, rfl⟩ | ⟨i, l, hil, rfl⟩
    · obtain ⟨t, ht, hte⟩ := A.logarithm_comparisons j
      exact ⟨t, ht, hte.symm⟩
    · obtain ⟨t, ht, hte⟩ := A.gap_comparisons i l hil
      exact ⟨t, ht, hte.symm⟩
  obtain ⟨U, hU⟩ := ControlledPacketTests.exists_uniformReady A hA Hb hcf hex
  refine ⟨U, fun q u h1 h2 => ⟨fun i => ?_, fun i l hil => ?_⟩⟩
  · have := hU q u h1 h2 _ (hlogmem i)
    simpa [RateExpression.eval] using this
  · have := hU q u h1 h2 _ (hgapmem i l hil)
    simp only [gapE, RateExpression.eval] at this
    linarith

/-- The chart controls of a test serve every test on the same path with the same ordinary function
and the same band determinations. -/
private theorem chartPathControlFrom_of_same {R₁ R₂ : PacketRequest m n k b}
    (t : PacketTest F n b R₁) (t' : PacketTest F n b R₂) (hp : t'.path = t.path)
    (hv : t'.ordinary.value = t.ordinary.value)
    (hd : ∀ sign j, HEq (t'.geometry.determination sign j) (t.geometry.determination sign j))
    {N J : ℕ} {width constant : ℝ} {polylogPower : ℕ} {error : VanishingModulus}
    {exceptional : ℕ → VanishingModulus} {jetModulus : VanishingModulus} {S₀ : ℝ}
    (h : ChartPathControlFrom E t N J width constant polylogPower error exceptional jetModulus S₀) :
    ChartPathControlFrom E t' N J width constant polylogPower error exceptional jetModulus S₀ := by
  obtain ⟨path, ordinary, wa, hwa, geometry, h1, h2, h3, h4, h5, h6, h7⟩ := t'
  dsimp only at hp hv hd ⊢
  subst hp
  have hd' : ∀ sign j, geometry.determination sign j = t.geometry.determination sign j :=
    fun sign j => eq_of_heq (hd sign j)
  obtain ⟨Cx, hdet, hH, hbg, ⟨O, hOv, hO⟩, hder⟩ := h
  obtain ⟨Cx', hCx'⟩ := Cx.congr hv.symm
  have hD : chartDetermination E t.path t.ordinary.value Cx.region Cx.region_open Cx.analytic =
      chartDetermination E t.path ordinary.value Cx'.region Cx'.region_open Cx'.analytic :=
    chartDetermination_congr E t.path hv.symm hCx'.symm _ _ _ _
  refine ⟨Cx', fun sign j => ?_, ?_, ?_, ⟨O, ?_⟩, ?_⟩
  · rw [hd' sign j, hdet sign j, hD]
  · rw [← hD]
    exact hH
  · intro j l
    obtain ⟨c, hc1, hc2, hc3, hc4⟩ := hbg j l
    refine ⟨c, hc1, ?_, hc3, hc4⟩
    rw [hv]
    exact hc2
  · obtain ⟨hO1, hO2, hO3, hO4⟩ := hO
    refine ⟨hOv.trans hv.symm, hO1, hO2, ?_, hO4⟩
    rw [hCx']
    exact hO3
  · intro j z hz
    rw [hv]
    exact hder j z hz

/-! ### The continued family -/

set_option maxHeartbeats 800000 in
open Hilbert16.FlagContours in
/-- Continue the selected chart family with the side weight and cosine
margins of its later planned request.
Source: 02-flags.tex:581–633; 03-separation.tex:91–112,1065–1116. -/
theorem suppliedFree_continueFamily_with_margins (X : ChartDispersal A word array E)
    (V : PacketAvailability X.core X.plan) (hV : ∀ h, PlannedFreeStateWithRooms X (V.state h))
    (hall : ∀ s, PlannedFreeStateWithRooms X s → ∃ h, V.state h = s)
    {R : PacketRequest m n k b} (S : SelectedHistoryFamily V 2 R)
    (R' : PacketRequest m n k b) (hext : LaterRequestExtension R R')
    (hval : ∀ q sign (j : Fin m) z, z ∈ ((S.family.test q).geometry.room sign j).domain →
      (S.family.test q).ordinary.value z ∈ R'.ordinary.larger)
    (hkeep : (X.plan R').working.ordinary = R'.ordinary)
    (hstarts : ChartFamilyStarts E S.family.test) :
    ∃ minShift : ℝ, 0 ≤ minShift ∧ (X.plan R').working.backstep ≤ R.backstep + minShift ∧
      ∀ shift : ℝ, minShift ≤ shift →
      ∃ S' : SelectedHistoryFamily V 2 (X.plan R').working,
        S'.Exact ∧ S'.StartFloor ∧ S.Successor shift S' ∧ ExpressionsKept S.family S'.family ∧
        (∃ t ∈ S'.family.threshold.comparisons, t.1 = RateExpression.sinceAnchor) ∧
        UniformHorizontalPhase S'.family ∧ ChartFamilyStarts E S'.family.test ∧
        (∀ i sign j,
          ((S'.family.test i).geometry.room sign j).domain ⊆
            ((S.family.test i).geometry.room sign j).domain) ∧
        (∀ i, (S'.family.test i).geometry.sidePower = (S.family.test i).geometry.sidePower) ∧
        FamilyRebaseMargins S S' := by
  classical
  obtain ⟨stripOffset, stripBound, _, stripNonnegative, stripControls⟩ := hstarts.2
  have hlater : LaterRequestExtension R (X.plan R').working := X.plan_later R R' hext
  have hmem := member_supplied X hV S
  have hRb := R.backstep_nonnegative
  -- the controls of the later order from the base start `a_q + M`
  obtain ⟨J, M, width, Cst, p, err, exc, jm, hJ, hM, hwidth, hctrl⟩ :=
    hstarts.1 ((X.plan R').working.jetOrder + (X.plan R').working.taylorOrder)
  have hctrl0 : ∀ q, ChartPathControlFrom E (S.family.test q)
      ((X.plan R').working.jetOrder + (X.plan R').working.taylorOrder) J width Cst p err exc jm
      ((S.family.test q).workingAnchor + M) := fun q => hctrl q _ le_rfl
  unfold ChartPathControlFrom at hctrl0
  choose Cx hdet hHex hbg hOex hder using hctrl0
  choose H hH using hHex
  choose cbg hcbg using hbg
  choose O1 hO1 using hOex
  have hCst : 0 < Cst := lt_of_lt_of_le (H 0).constant_positive (hH 0).1
  -- the common margins
  have hεc : ∀ j, S.controls.epsilon j ≤ 1 / 2 := fun j => by
    rw [← S.controls.epsilon_fixed 0 j]
    exact (hmem 0).1.2.1 j
  obtain ⟨ε', hε'⟩ : ∃ ε' : Fin m → ℝ, ε' = fun j => if j ∈ R.retainedJoins then
      S.controls.epsilon j else min ((X.plan R').working.maximumJoinEpsilon j)
        (S.controls.epsilon j) := ⟨_, rfl⟩
  have hε'pos : ∀ j, 0 < ε' j := fun j => by
    rw [hε']
    dsimp only
    split_ifs
    · exact S.controls.epsilon_positive j
    · exact lt_min ((X.plan R').working.maximumJoinEpsilon_positive j)
        (S.controls.epsilon_positive j)
  have hε'le : ∀ j, ε' j ≤ S.controls.epsilon j := fun j => by
    rw [hε']
    dsimp only
    split_ifs
    · exact le_rfl
    · exact min_le_right _ _
  have hε'h : ∀ j, ε' j ≤ 1 / 2 := fun j => (hε'le j).trans (hεc j)
  have hε'0 : ∀ q j, ε' j ≤ (S.family.test q).geometry.epsilon j := fun q j => by
    rw [S.controls.epsilon_fixed q j]
    exact hε'le j
  have hε'ret : ∀ q j, j ∈ R.retainedJoins → ε' j = (S.family.test q).geometry.epsilon j :=
    fun q j hj => by
      rw [S.controls.epsilon_fixed q j, hε']
      dsimp only
      rw [if_pos hj]
  have hε'R : ∀ j, ε' j ≤ (X.plan R').working.maximumJoinEpsilon j := fun j => by
    by_cases hj : j ∈ R.retainedJoins
    · rw [hε'ret 0 j hj]
      exact ((S.family.test 0).join_epsilon_guard j).trans (hlater.2.1 j hj)
    · rw [hε']
      dsimp only
      rw [if_neg hj]
      exact min_le_left _ _
  have hεm := (posMin_spec hε'pos).1
  -- the common side weight, constants and powers
  obtain ⟨w, hw⟩ : ∃ w : ℝ, w = max (max (X.plan R').working.minimumSideWeight
      S.controls.sideWeight) (dominanceWeight F) := ⟨_, rfl⟩
  have hwd : dominanceWeight F ≤ w := by rw [hw]; exact le_max_right _ _
  have hwR : (X.plan R').working.minimumSideWeight ≤ w := by
    rw [hw]; exact (le_max_left _ _).trans (le_max_left _ _)
  have hw0 : ∀ q, (S.family.test q).geometry.sideWeight ≤ w := fun q => by
    rw [hw]
    exact (S.controls.side_weight_bound q).trans ((le_max_right _ _).trans (le_max_left _ _))
  have hwpos : 0 < w := lt_of_lt_of_le (by norm_num) ((dominanceWeight_ge F).trans hwd)
  obtain ⟨C', hC'⟩ : ∃ C' : ℝ, C' = max (2 * (Cst + width + 100))
      (4 * S.family.commonBound) := ⟨_, rfl⟩
  have hC'1 : 2 * (Cst + width + 100) ≤ C' := by rw [hC']; exact le_max_left _ _
  have hC'2 : ∀ q, 4 * (S.family.test q).geometry.constant ≤ C' := fun q => by
    rw [hC']
    exact (mul_le_mul_of_nonneg_left (S.family.geometry_bound q) (by norm_num)).trans
      (le_max_right _ _)
  obtain ⟨b', hb'⟩ : ∃ b' : ℕ, b' = max 8 S.controls.bufferPower := ⟨_, rfl⟩
  have hb'8 : 8 ≤ b' := by rw [hb']; exact le_max_left _ _
  have hb'0 : ∀ q, (S.family.test q).geometry.bufferPower ≤ b' := fun q => by
    rw [hb']; exact (S.controls.buffer_bound q).trans (le_max_right _ _)
  -- uniform largeness of the reference logarithms and gaps
  obtain ⟨Lf, hLf⟩ := eventually_atTop.1 (eventually_Qf m (w := w) hCst.le hεm p)
  obtain ⟨Lg, hLg⟩ := eventually_atTop.1 (eventually_Qg m hCst.le hwpos hεm p)
  obtain ⟨Le, hLe⟩ := exists_exp_dominates (400 * S.family.commonBound) S.controls.bufferPower
  obtain ⟨Ub, hUb⟩ := uniform_large S.family S.forward (max (max Lf Lg) (max Le 1))
  have hLbig : Lf ≤ max (max Lf Lg) (max Le 1) ∧ Lg ≤ max (max Lf Lg) (max Le 1) ∧
      Le ≤ max (max Lf Lg) (max Le 1) ∧ 1 ≤ max (max Lf Lg) (max Le 1) := by
    simp only [le_max_iff, le_refl, true_or, or_true, and_self]
  -- the common gap modulus and error modulus
  obtain ⟨Gm, hGm⟩ := exists_commonGapModulus (fun q => (S.family.test q).path)
    (fun q => max ((S.family.test q).workingAnchor + M) Ub) Cst p hCst.le
    (fun q u hu i l hil => by
      have h1 := (le_max_left _ _).trans_lt hu
      have h2 := (le_max_right _ _).trans_lt hu
      have := (hUb q u (by linarith) h2.le).2 i l hil
      linarith [hLbig.2.2.2])
    (fun c => by
      obtain ⟨U, hU⟩ := uniform_large S.family S.forward c
      exact ⟨U, fun q u hu hUu i l hil => (hU q u (by
        have h1 := (le_max_left _ _).trans_lt hu
        linarith) hUu).2 i l hil⟩)
  obtain ⟨Er, hEr⟩ : ∃ Er : VanishingModulus,
      ∀ u, Er.value u = err.value u + (exc 8).value u + Gm.value u :=
    ⟨{ value := fun u => err.value u + (exc 8).value u + Gm.value u
       nonnegative := fun u => by
         have := err.nonnegative u; have := (exc 8).nonnegative u; have := Gm.nonnegative u
         linarith
       tends_zero := by simpa using (err.tends_zero.add (exc 8).tends_zero).add Gm.tends_zero },
      fun _ => rfl⟩
  -- the remaining common times
  obtain ⟨Ue, hUe⟩ := eventually_atTop.1
    (err.tends_zero.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 100)))
  obtain ⟨Ug, hUg⟩ := eventually_atTop.1
    (S.family.geometry_error.tends_zero.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 100)))
  obtain ⟨UE, hUE⟩ := eventually_atTop.1
    (Er.tends_zero.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8)))
  obtain ⟨Uj, hUj⟩ := eventually_atTop.1
    (jm.tends_zero.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1)))
  obtain ⟨Ua, hUa⟩ : ∃ U : ℝ, Ub ≤ U ∧ Ub ≤ U ∧ Ue ≤ U ∧ Ug ≤ U ∧ UE ≤ U ∧ Uj ≤ U :=
    ⟨max (max (max Ub Ub) (max Ue Ug)) (max UE Uj), by
      simp only [le_max_iff, le_refl, true_or, or_true, and_self]⟩
  -- the common shift threshold
  let oldFloor := max (max 0 ((X.plan R').working.backstep - R.backstep + 3))
    (max (M + (X.plan R').working.backstep + 5)
      (Ua + S.family.anchorFloor + (X.plan R').working.backstep + 5))
  let stripFloor := max (stripOffset + (X.plan R').working.backstep + 1)
    (Real.log (2 * width) + S.family.anchorFloor + (X.plan R').working.backstep)
  let ms := max oldFloor stripFloor
  have old_le_ms : oldFloor ≤ ms := le_max_left _ _
  have strip_le_ms : stripFloor ≤ ms := le_max_right _ _
  have hms0 : 0 ≤ ms := (le_max_left _ _).trans ((le_max_left _ _).trans old_le_ms)
  have hms1 : (X.plan R').working.backstep - R.backstep + 3 ≤ ms :=
    (le_max_right _ _).trans ((le_max_left _ _).trans old_le_ms)
  have hms2 : M + (X.plan R').working.backstep + 5 ≤ ms :=
    (le_max_left _ _).trans ((le_max_right _ _).trans old_le_ms)
  have hms3 : Ua + S.family.anchorFloor + (X.plan R').working.backstep + 5 ≤ ms :=
    (le_max_right _ _).trans ((le_max_right _ _).trans old_le_ms)
  -- basic inequalities of the members
  have hanchor : ∀ q, -S.family.anchorFloor ≤ (S.family.test q).workingAnchor := fun q =>
    (S.family.anchor_floor q).trans (S.family.test q).working_anchor_after_tuning
  have hold : ∀ q, (S.family.test q).geometry.commonStart ≤
      (S.family.test q).workingAnchor - R.backstep := fun q =>
    le_of_eq (S.family.test q).geometry_backstep
  -- every point beyond the moved floor minus one is past every common time
  let ShiftMember : Type := {shift : ℝ // ms ≤ shift} × ℕ
  have hfar : ∀ (q : ShiftMember) u, (S.family.test q.2).workingAnchor + q.1.val - (X.plan R').working.backstep - 3 < u →
      (S.family.test q.2).workingAnchor - R.backstep < u ∧ Ua + 2 < u ∧
        (S.family.test q.2).workingAnchor + M + 2 < u := by
    intro q u hu
    have hshift : ms ≤ q.1.val := q.1.property
    have := hanchor q.2
    refine ⟨by linarith [q.1.property], by linarith [q.1.property], by linarith [q.1.property]⟩
  -- the regime of the later-order estimates
  have hreg : ∀ (q : ShiftMember) u, (S.family.test q.2).workingAnchor + q.1.val - (X.plan R').working.backstep - 3 < u →
      Regime (H q.2) Cst p w (posMin ε') u := by
    intro q u hu
    obtain ⟨hu1, hu2, hu3⟩ := hfar q u hu
    obtain ⟨hf, hg⟩ := hUb q.2 u hu1.le (by linarith [hUa.1, q.1.property])
    exact ⟨by linarith [q.1.property], ((hH q.2).2.2.1 u).trans (hUe u (by linarith [hUa.2.2.1, q.1.property])),
      fun i => hLf _ (hLbig.1.trans (hf i)), fun i l hil => hLg _ (hLbig.2.1.trans (hg i l hil))⟩
  -- the later geometries
  have hgeom := fun (q : ShiftMember) => exists_memberGeometry (H q.2) (S.family.test q.2).geometry (hdet q.2) Cst p w ε'
    Er C' b' ((S.family.test q.2).workingAnchor + q.1.val - (X.plan R').working.backstep)
    (hH q.2).1 (hH q.2).2.1 hwidth hwd (hw0 q.2) hε'pos hε'h (hε'0 q.2)
    (by linarith [q.1.property]) (by linarith [(S.family.test q.2).path_backstep, q.1.property]) (by linarith [hold q.2, q.1.property])
    (fun u hu => hreg q u (by linarith [q.1.property]))
    (fun u _ => by
      rw [hEr]
      have := (hH q.2).2.2.1 u; have := (exc 8).nonnegative u; have := Gm.nonnegative u
      linarith [q.1.property])
    (fun u _ => by
      rw [hEr]
      have := (hH q.2).2.2.2 8 u; have := err.nonnegative u; have := Gm.nonnegative u
      linarith [q.1.property])
    (fun u hu i l hil => by
      rw [hEr]
      obtain ⟨-, hu2, hu3⟩ := hfar q u (by linarith [q.1.property])
      have h1 := gapRatio_le_gapSum Cst p (S.family.test q.2).path u hil
      have h2 := hGm q.2 u (max_lt (by linarith [q.1.property]) (by linarith [hUa.1, q.1.property]))
      have := err.nonnegative u; have := (exc 8).nonnegative u
      linarith [q.1.property])
    (fun u hu => by
      obtain ⟨hu1, hu2, -⟩ := hfar q u (by linarith [q.1.property])
      exact (S.family.geometry_error_bound q.2 u hu1.le).trans (hUg u (by linarith [hUa.2.2.2.1, q.1.property])))
    (fun u hu j => by
      obtain ⟨hu1, hu2, -⟩ := hfar q u (by linarith [q.1.property])
      have hfj := (hUb q.2 u hu1.le (by linarith [hUa.1, q.1.property])).1 j
      have hLej : Le ≤ (S.family.test q.2).path.referenceLog j u := hLbig.2.2.1.trans hfj
      have h1 : (1 : ℝ) ≤ 1 + (S.family.test q.2).path.referenceLog j u := by
        linarith [hLbig.2.2.2, q.1.property]
      have hpow : (1 + (S.family.test q.2).path.referenceLog j u) ^
          (S.family.test q.2).geometry.bufferPower ≤
          (1 + (S.family.test q.2).path.referenceLog j u) ^ S.controls.bufferPower :=
        pow_le_pow_right₀ h1 (S.controls.buffer_bound q.2)
      have hc0 := (S.family.test q.2).geometry.constant_positive
      have hcb := S.family.geometry_bound q.2
      have hp0 : 0 ≤ (1 + (S.family.test q.2).path.referenceLog j u) ^
          (S.family.test q.2).geometry.bufferPower := by positivity
      calc 400 * (S.family.test q.2).geometry.constant *
            (1 + (S.family.test q.2).path.referenceLog j u) ^ (S.family.test q.2).geometry.bufferPower
          ≤ 400 * S.family.commonBound *
            (1 + (S.family.test q.2).path.referenceLog j u) ^ S.controls.bufferPower := by
            apply mul_le_mul (by linarith [q.1.property]) hpow hp0 (by linarith [q.1.property])
        _ ≤ Real.exp ((S.family.test q.2).path.referenceLog j u) := hLe _ hLej)
    hC'1 (hC'2 q.2) hb'8 (hb'0 q.2)
  choose G hGs hGd hGw hGp hGe hGc hGerr hGj hGpl hGb hGroom hGcut hGgood hGcol using hgeom

  -- the old ordinary tests, read at the later order beyond the moved floor minus one
  have hjet : ∀ (q : ShiftMember) j (r : ℕ), 0 < r → r ≤ (X.plan R').working.jetOrder → ∀ u : ℝ,
      (S.family.test q.2).workingAnchor + q.1.val - (X.plan R').working.backstep - 1 < u →
      ‖realJet r (fun v => ((S.family.test q.2).ordinary.real_reference v j : ℂ)) u‖ ≤
        jm.value u := by
    intro q j r hr hrN u hu
    obtain ⟨hu1, -, hu3⟩ := hfar q u (by linarith [q.1.property])
    have hO0s : (S.family.test q.2).ordinary.start < u := by
      have := (S.family.test q.2).backstep_room; linarith [q.1.property]
    have hO1s : (O1 q.2).start < u := by have := (hO1 q.2).2.2.1; linarith [q.1.property]
    rw [OrdinaryTest.realJet_eq_of_value_eq (S.family.test q.2).ordinary (O1 q.2) (hO1 q.2).1 u hO0s
      hO1s j r]
    exact (hO1 q.2).2.2.2.2 j r hr (hrN.trans (Nat.le_add_right _ _)) u
      ((O1 q.2).forward_domain u (by simpa using hO1s) (by simpa using (O1 q.2).halfWidth_positive))
  have hraise := fun (q : ShiftMember) => OrdinaryTest.exists_raise (S.family.test q.2).ordinary
    (X.plan R').working.jetOrder
    ((S.family.test q.2).workingAnchor + q.1.val - (X.plan R').working.backstep - 1)
    (by have := (S.family.test q.2).backstep_room; linarith [q.1.property]) jm (hjet q)
  choose O' hO'd hO'v hO's hO'h hO'r using hraise
  -- the continued member tests
  let t' : ShiftMember → PacketTest F n b (X.plan R').working := fun (q : ShiftMember) =>
    { path := (S.family.test q.2).path
      ordinary := O' q
      workingAnchor := (S.family.test q.2).workingAnchor + q.1.val
      working_anchor_after_tuning := by
        have := (S.family.test q.2).working_anchor_after_tuning; linarith [q.1.property]
      geometry := G q
      geometry_order := by rw [hGj q]
      side_weight_guard := by rw [hGw q]; exact hwR
      join_epsilon_guard := fun j => by rw [hGe q]; exact hε'R j
      full_ordinary_range := fun sign j z hz _ => by
        have hz0 := (hGroom q sign j z hz).1
        have hzs : (S.family.test q.2).workingAnchor + q.1.val - (X.plan R').working.backstep <
            z.re := by
          have h := hz.1
          rwa [(G q).common_start sign j, hGs q] at h
        refine ⟨?_, ?_⟩
        · rw [hO'd q]
          exact ⟨((S.family.test q.2).room_ordinary_range hz0).1,
            show _ < z.re by linarith [q.1.property]⟩
        · rw [hO'v q, hkeep]
          exact hval q.2 sign j z hz0
      backstep_room := by rw [hO's q]; linarith [q.1.property]
      path_backstep := by have := (S.family.test q.2).path_backstep; linarith [q.1.property]
      geometry_backstep := hGs q }
  have hroomstart : ∀ (q : ShiftMember) sign j z, z ∈ (((t' q).geometry.room sign j).domain) →
      (S.family.test q.2).workingAnchor + q.1.val - (X.plan R').working.backstep < z.re :=
    fun q sign j z hz => by
      have h := hz.1
      change ((G q).room sign j).start < z.re at h
      rwa [(G q).common_start sign j, hGs q] at h
  -- the chart rooms of the continued tests
  have hrooms : ∀ (q : ShiftMember), ChartTestRooms E (t' q) := by
    intro q
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro sign j z _ l
      change ((G q).determination sign j).background z l = E.background ((O' q).value z) l
      rw [hGd q sign j, hO'v q]
      rfl
    · intro sign j u hu
      change ((G q).room sign j).start < u at hu
      rw [(G q).common_start sign j, hGs q] at hu
      have h := hGcut q sign j u hu
      change ((G q).room sign j).upper u ≤ ((G q).room sign j).side u +
          2 * ((G q).room sign j).sideWidth u ∧ ((G q).room sign j).sideWidth u ≤
        2 / ((G q).constant * (S.family.test q.2).path.rate j u *
          (1 + (S.family.test q.2).path.referenceLog j u) ^ (G q).bufferPower)
      rw [hGc q, hGb q]
      exact ⟨h.1, h.2.1⟩
    · change (G q).sidePower + 2 ≤ ((G q).bufferPower : ℝ)
      rw [hGp q, hGb q]
      have h4 := (S.family.test q.2).geometry.sidePower_upper
      have h8 : (8 : ℝ) ≤ (b' : ℝ) := by exact_mod_cast hb'8
      linarith [q.1.property]
    · intro sign j hj u hu
      change ((G q).room sign j).start < u at hu
      rw [(G q).common_start sign j, hGs q] at hu
      have hold' : ((S.family.test q.2).geometry.room sign j).start < u := by
        rw [(S.family.test q.2).geometry.common_start sign j]
        linarith [hold q.2, q.1.property]
      exact (((hmem q.2).2.2.2.2 sign j hj u hold').trans (hGcut q sign j u hu).2.2)
  -- the chart evaluations of the continued tests
  have hf : ∀ (q : ShiftMember), AnalyticOnNhd ℂ (t' q).ordinary.value (Cx q.2).region := fun (q : ShiftMember) => by
    change AnalyticOnNhd ℂ (O' q).value _
    rw [hO'v q]
    exact (Cx q.2).analytic
  have hdet' : ∀ (q : ShiftMember) sign j, (t' q).geometry.determination sign j =
      chartDetermination E (t' q).path (t' q).ordinary.value (Cx q.2).region (Cx q.2).region_open
        (hf q) := fun q sign j => by
    change (G q).determination sign j = _
    rw [hGd q sign j]
    exact chartDetermination_congr E _ (hO'v q).symm rfl _ _ _ _
  have hlog : ∀ (q : ShiftMember) sign j z, z ∈ ((t' q).geometry.room sign j).domain →
      ChartLogRegion (t' q).path j z := by
    intro q sign j z hz
    have hlow : ∀ sign (j : Fin m), j.val = 0 → ∀ u, (G q).commonStart < u →
        -(1 / (S.family.test q.2).path.rate j u) ≤ ((G q).room sign j).lower u := by
      intro sign j hj u hu
      have h := (hrooms q).2.2.2 sign j hj u (by
        change ((G q).room sign j).start < u
        rwa [(G q).common_start sign j])
      exact h
    refine chartRooms_logRegion_of (G q) (hGd q) hlow
      ((S.family.test q.2).workingAnchor + q.1.val - (X.plan R').working.backstep)
      (fun u hu => ⟨⟨?_, fun j => ?_⟩, by rw [hGs q]; exact hu⟩) sign j z hz (hroomstart q sign j z hz)
    · rw [hGerr q]
      obtain ⟨-, hu2, -⟩ := hfar q u (by linarith [q.1.property])
      have := hUE u (by linarith [hUa.2.2.2.2.1, q.1.property])
      linarith [q.1.property]
    · have hR := hreg q u (by linarith [q.1.property])
      have h1 := hR.rate_lower j
      have h2 := hR.f_ge j
      linarith [q.1.property]
  -- the ordinary jets of the continued tests
  have hMo : ∀ (q : ShiftMember) j (r : ℕ), r ≤ (X.plan R').working.jetOrder → ∀ u : ℝ,
      (u : ℂ) ∈ (t' q).ordinary.domain →
      ‖realJet r (fun v => ((t' q).ordinary.real_reference v j : ℂ)) u‖ ≤
        max S.family.commonBound 1 := by
    intro q j r hr u hu
    change (u : ℂ) ∈ (O' q).domain at hu
    change ‖realJet r (fun v => ((O' q).real_reference v j : ℂ)) u‖ ≤ _
    rw [hO'r q]
    rw [hO'd q] at hu
    obtain ⟨hu1, hu2⟩ := hu
    have hu2' : (S.family.test q.2).workingAnchor + q.1.val - (X.plan R').working.backstep - 1 <
        u := by simpa using hu2
    rcases Nat.eq_zero_or_pos r with rfl | hr0
    · exact (S.family.ordinary_jet_bound q.2 j 0 (Nat.zero_le _) u hu1
        (hfar q u (by linarith [q.1.property])).1.le).trans (le_max_left _ _)
    · obtain ⟨-, hu3, -⟩ := hfar q u (by linarith [q.1.property])
      exact (hjet q j r hr0 hr u hu2').trans
        ((hUj u (by linarith [hUa.2.2.2.2.2, q.1.property])).trans (le_max_right _ _))
  have hμ : ∀ (q : ShiftMember) j (r : ℕ), 0 < r → r ≤ (X.plan R').working.jetOrder → ∀ u : ℝ,
      (u : ℂ) ∈ (t' q).ordinary.domain →
      ‖realJet r (fun v => ((t' q).ordinary.real_reference v j : ℂ)) u‖ ≤ jm.value u := by
    intro q j r hr0 hr u hu
    change (u : ℂ) ∈ (O' q).domain at hu
    change ‖realJet r (fun v => ((O' q).real_reference v j : ℂ)) u‖ ≤ _
    rw [hO'r q]
    rw [hO'd q] at hu
    exact hjet q j r hr0 hr u (by simpa using hu.2)
  -- the backgrounds of the later Taylor order
  have hlowc := fun (q : ShiftMember) (j l : Fin m) => ControlledBackground.exists_lowerOrder (cbg q.2 j l)
    (X.plan R').working.taylorOrder (by omega) 1 one_pos
  choose cl hcld hclv hclr hclc using hlowc
  -- the threshold of the continued family: the old expressions and the anchor clock
  let Tn : RateThreshold m :=
    ⟨S.family.threshold.comparisons ++ [(RateExpression.sinceAnchor, (0 : ℝ))]⟩
  have hTn_old : ∀ e ∈ S.family.threshold.comparisons, e ∈ Tn.comparisons :=
    fun e he => List.mem_append_left _ he
  have hTn_clock : (RateExpression.sinceAnchor, (0 : ℝ)) ∈ Tn.comparisons :=
    List.mem_append_right _ (List.mem_singleton.2 rfl)
  have hTn_mem : ∀ e ∈ Tn.comparisons,
      e ∈ S.family.threshold.comparisons ∨ e = (RateExpression.sinceAnchor, (0 : ℝ)) := by
    intro e he
    rcases List.mem_append.1 he with h | h
    · exact Or.inl h
    · exact Or.inr (List.mem_singleton.1 h)
  have caps : FamilyCapControl t' :=
    S.family.cap_control.reindex (fun q : ShiftMember => q.2) (fun _ => rfl) (fun q => by
      change (S.family.test q.2).workingAnchor - R.backstep ≤
        (S.family.test q.2).workingAnchor + q.1.val - (X.plan R').working.backstep
      linarith only [q.1.property, hms1])
  let original := fun i : ℕ => (S.family.test i).ordinary
  let rooms := fun (q : ShiftMember) sign j => ((G q).room sign j).domain
  have stripTaylor := OrdinaryDerivativeTaylor.of_forwardUnitStrip original
    (fun q : ShiftMember => q.2) rooms (fun i => (S.family.test i).workingAnchor + stripOffset)
    (X.plan R').working.taylorOrder stripNonnegative
    (fun i z front thin => (stripControls i z front thin).1)
    (fun i z front thin => (stripControls i z front thin).2) (by
      intro q sign j z inside
      have front := hroomstart q sign j z inside
      have start : (G q).commonStart < z.re := by rwa [hGs q]
      have chooseStart : stripOffset + (X.plan R').working.backstep + 1 ≤ q.1.val :=
        (le_max_left _ _).trans (strip_le_ms.trans q.1.property)
      have chooseWidth : Real.log (2 * width) + S.family.anchorFloor + (X.plan R').working.backstep ≤
          q.1.val := (le_max_right _ _).trans (strip_le_ms.trans q.1.property)
      have log_le : Real.log (2 * width) ≤ z.re := by linarith [hanchor q.2]
      have rate := exp_le_rate (G q) sign j start
      have ratePositive := (Real.exp_pos _).trans_le rate
      have widthPositive : 0 < 2 * width := by linarith
      have boundWidth : 2 * width ≤ (S.family.test q.2).path.rate j z.re := by
        rw [← Real.exp_log widthPositive]
        exact (Real.exp_le_exp.mpr log_le).trans rate
      have half : width / (S.family.test q.2).path.rate j z.re ≤ 1 / 2 :=
        (div_le_iff₀ ratePositive).mpr (by linarith)
      exact ⟨by linarith, (hGroom q sign j z inside).2.1.2.le.trans half⟩)
  have ordinaryTaylor : OrdinaryDerivativeTaylor (fun q => (t' q).ordinary) rooms
      (X.plan R').working.taylorOrder :=
    stripTaylor.restrict id hO'v hO'r (fun _ _ _ => Set.Subset.rfl) le_rfl
  obtain ⟨Tall, hTall, hTAll⟩ := Hilbert16.RawPackets.FramePathSupply.exists_indexedControlledFamily t' (fun (q : ShiftMember) => S.family.free_rules q.2) Tn caps
    (fun j => by
      obtain ⟨e, he, h⟩ := S.family.logarithm_comparisons j
      exact ⟨e, hTn_old e he, h⟩)
    (fun j => by
      obtain ⟨e, he, h⟩ := S.family.speed_comparisons j
      exact ⟨e, hTn_old e he, h⟩)
    (fun i j hij => by
      obtain ⟨e, he, h⟩ := S.family.gap_comparisons i j hij
      exact ⟨e, hTn_old e he, h⟩)
    (fun i j hij => by
      obtain ⟨e, he, h⟩ := S.family.speed_gap_comparisons i j hij
      exact ⟨e, hTn_old e he, h⟩)
    (fun q e he => by
      rcases hTn_mem e he with h | rfl
      · exact S.family.comparisons_diverge q.2 e h
      · change Tendsto (fun u => u - (S.family.test q.2).path.anchor) atTop atTop
        simpa [sub_eq_add_neg] using
          tendsto_atTop_add_const_right atTop (-(S.family.test q.2).path.anchor) tendsto_id)
    (max S.family.commonBound 1) hMo jm hμ (fun q _ j l => cl q j l)
    (((J : ℝ) + 2) * Cst * (1 + 1) ^ (J + 1))
    (fun q _ j l => by
      rw [hclc q j l]
      have hc := (hcbg q.2 j l).2.2.2
      have h2 : (0 : ℝ) ≤ (1 + 1) ^ (J + 1) := by positivity
      have hJ0 : (0 : ℝ) ≤ (J : ℝ) + 2 := by positivity
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc hJ0) h2)
    (fun q sign j l z hz => by
      rw [hcld q j l]
      have hr := hGroom q sign j z hz
      exact ⟨(hcbg q.2 j l).1 hr.2.1, show |z.im| < 1 from hr.2.2.1⟩)
    (fun q sign j l z hz => by
      rw [hclv q j l, (hcbg q.2 j l).2.1 (hGroom q sign j z hz).2.1]
      change _ = ((G q).determination sign j).background z l
      rw [hGd q sign j]
      rfl)
    (fun q _ j l u => by rw [hclr q j l]; exact (hcbg q.2 j l).2.2.1 u)
    (fun q z hz hw => by
      change (G q).commonStart < z.re at hz
      change |z.im| < (O' q).halfWidth at hw
      change z ∈ (O' q).domain
      rw [hGs q] at hz
      rw [hO'h q] at hw
      rw [hO'd q]
      exact ⟨S.family.ordinary_forward_strip q.2 z (by linarith [hold q.2, q.1.property])
        (by linarith [hold q.2, q.1.property, (S.family.test q.2).geometry_backstep]) hw,
        show _ < z.re by linarith [q.1.property]⟩)
    (fun q sign j z hz => by
      change |z.im| < (O' q).halfWidth
      rw [hO'h q]
      exact S.family.ordinary_room_width q.2 sign j z (hGroom q sign j z hz).1)
    C' (fun (q : ShiftMember) => by change (G q).constant ≤ C'; rw [hGc q])
    Er (fun q u => by change (G q).error.value u ≤ Er.value u; rw [hGerr q])
    ((X.plan R').working.backstep + 2)
    (fun q sign j _ => by
      change (S.family.test q.2).path.anchor - _ ≤ ((G q).room sign j).start
      rw [(G q).common_start sign j, hGs q]
      have := (S.family.test q.2).working_anchor_after_tuning
      linarith [q.1.property])
    S.family.anchorFloor (fun (q : ShiftMember) => S.family.anchor_floor q.2)
    p (fun (q : ShiftMember) => by change (G q).polylogPower ≤ p; rw [hGpl q])
    b' (fun (q : ShiftMember) => by change (G q).bufferPower ≤ b'; rw [hGb q])
    (OrdinaryRoomGrowth.of_deriv_bound t' Tn b'
      (fun (q : ShiftMember) => by change (G q).bufferPower ≤ b'; rw [hGb q]) Cst
      (fun q sign j z hz _ _ => by
        -- room growth of the continued tests (04-calculus.tex:46–62): the continued rooms lie in
        -- the members' angular ranges, where the common derivative clause bounds the derivatives
        change ‖deriv (O' q).value z‖ ≤ Cst
        rw [hO'v q]
        exact hder q.2 j z (hGroom q sign j z hz).2.1))
    (by
      -- Vertical drift of the continued tests (04-calculus.tex:49–52,780–783), with the common
      -- constant `Cst` of the growth argument above: a continued room point `z` lies in the member's
      -- angular range of width `width` (`(hGroom q sign j z hz).2.1`), and the vertical segment
      -- `w = z.re + (s * z.im) * I`, `s ∈ [0, 1]`, stays in that range (`angularRange` bounds `|Im|`
      -- by a function of the real part, which the segment keeps) and in the ordinary domain of
      -- `O' q` (its `forward_domain`, the room heights being below its half-width, as in the strip
      -- argument of the continued tests); `hder q.2 j w` bounds `‖deriv (O' q).value w‖` by `Cst` there (rewrite with `hO'v q`).
      -- Then `OrdinaryRoomDrift.of_vertical_deriv t' Cst` concludes, one constant for the family on
      -- the whole continued rooms.
      refine OrdinaryRoomDrift.of_vertical_deriv t' Cst (fun q sign j z hz _ _ r hr => ?_)
      have hre : ((z.re : ℂ) + ((r * z.im : ℝ) : ℂ) * Complex.I).re = z.re := by simp
      have him : ((z.re : ℂ) + ((r * z.im : ℝ) : ℂ) * Complex.I).im = r * z.im := by simp
      have hle : |r * z.im| ≤ |z.im| := by
        rw [abs_mul, abs_of_nonneg hr.1]
        exact mul_le_of_le_one_left (abs_nonneg _) hr.2
      obtain ⟨hzr1, hzr2⟩ := (hGroom q sign j z hz).2.1
      refine ⟨(O' q).forward_domain _ ?_ ?_, ?_⟩
      · rw [hre, hO's q]
        linarith [hroomstart q sign j z hz, q.1.property]
      · rw [him, hO'h q]
        exact lt_of_le_of_lt hle (S.family.ordinary_room_width q.2 sign j z (hGroom q sign j z hz).1)
      · change ‖deriv (O' q).value _‖ ≤ Cst
        rw [hO'v q]
        refine hder q.2 j _ ?_
        simp only [angularRange, Set.mem_ofPred_eq, hre, him]
        exact ⟨hzr1, lt_of_le_of_lt hle hzr2⟩) ordinaryTaylor
  -- Fix every admissible shift before choosing the family coverage threshold.
  have hroomsAll : ∀ i, ChartTestRooms E (Tall.test i) := fun i => by
    rw [hTall]
    exact hrooms i
  obtain ⟨Hc, hHc_cmp, hcoverAll⟩ := X.family_coverage R' Tall hroomsAll
  have hHccf : Hc.ClockFree := fun e he => by
    rcases hHc_cmp e he with ⟨j, hj⟩ | ⟨i, j, -, hj⟩ <;> rw [hj] <;>
      simp [RateExpression.ClockFree]
  have hHcex : ∀ e ∈ Hc.comparisons, ∃ t ∈ S.family.threshold.comparisons, e.1 = t.1 := by
    intro e he
    rcases hHc_cmp e he with ⟨j, hj⟩ | ⟨i, j, hij, hj⟩
    · obtain ⟨t, ht, hte⟩ := S.family.logarithm_comparisons j
      exact ⟨t, ht, hj.trans hte.symm⟩
    · obtain ⟨t, ht, hte⟩ := S.family.gap_comparisons i j hij
      exact ⟨t, ht, hj.trans hte.symm⟩
  obtain ⟨Uc, hUc⟩ := ControlledPacketTests.exists_uniformReady S.family S.forward Hc hHccf hHcex
  let finalMin : ℝ := max ms (Uc + S.family.anchorFloor + (X.plan R').working.backstep + 5)
  have hfinal0 : 0 ≤ finalMin := hms0.trans (le_max_left _ _)
  have hfinal1 : (X.plan R').working.backstep ≤ R.backstep + finalMin := by
    have := le_max_left ms (Uc + S.family.anchorFloor + (X.plan R').working.backstep + 5)
    change ms ≤ finalMin at this
    linarith
  refine ⟨finalMin, hfinal0, hfinal1, fun shift hshift => ?_⟩
  have hbaseShift : ms ≤ shift := (le_max_left _ _).trans hshift
  have hcovShift : Uc + S.family.anchorFloor + (X.plan R').working.backstep + 5 ≤ shift :=
    (le_max_right _ _).trans hshift
  let index : ℕ → ShiftMember := fun q => (⟨shift, hbaseShift⟩, q)
  let Tf : ControlledPacketTests F b (X.plan R').working ℕ := Tall.reindex index
  have hTf : Tf.test = fun q => t' (index q) := by
    funext q
    exact congrFun hTall (index q)
  have hTT : Tf.threshold = Tn := hTAll
  have hready : ∀ q sign j z, z ∈ ((t' (index q)).geometry.room sign j).domain →
      Hc.Ready (t' (index q)).path z.re := by
    intro q sign j z hz
    have hzs := hroomstart (index q) sign j z hz
    change (S.family.test q).workingAnchor + shift - (X.plan R').working.backstep < z.re at hzs
    have hlow := hanchor q
    have hu : (S.family.test q).workingAnchor - R.backstep ≤ z.re := by
      have := (hfar (index q) z.re (by linarith)).1
      exact this.le
    exact hUc q z.re hu (by linarith)
  have hcov : ∀ q, ChartCovered X.toFlagRawJet (t' (index q)) Hc := by
    intro q
    have h := hcoverAll (index q)
    rw [hTall] at h
    exact h
  have hEv0 : ∀ q, ∃ Ev : PacketEvaluation X.core (t' (index q)),
      Ev.lift = (fun _ j => flagBandLift (t' (index q)).path j) ∧
        ChartBackgroundEvaluation X.toFlagRawJet X.nodes_pos Ev := fun q =>
    exists_chartEvaluation X (X.ordinary_chart R') (t' (index q)) (Cx q).region_open (hf (index q))
      (Cx q).smallest_free (hdet' (index q)) (hlog (index q)) Hc (hcov q) (hready q)

  -- evaluations and certificates of the family members
  have hEv : ∀ q, ∃ Ev : PacketEvaluation X.core (Tf.test q),
      Ev.lift = (fun _ j => flagBandLift (Tf.test q).path j) ∧
        ChartBackgroundEvaluation X.toFlagRawJet X.nodes_pos Ev := by
    intro q
    rw [hTf]
    exact hEv0 q
  choose Ev hEvl hEvc using hEv
  have hpath : ∀ q, (Tf.test q).path = (S.family.test q).path := fun q => by rw [hTf]
  have hroomsTf : ∀ q, ChartTestRooms E (Tf.test q) := fun q => by rw [hTf]; exact hrooms (index q)
  have hSTf : ∀ q, SuppliedTest E (Tf.test q) (Ev q).lift := by
    intro q
    rw [hEvl q, hTf]
    obtain ⟨Cx', hCx'⟩ := (Cx q).congr (hO'v (index q)).symm
    refine ⟨rfl, fun j => ?_, Cx', fun sign j => ?_⟩
    · change (G (index q)).epsilon j ≤ 1 / 2
      rw [hGe (index q)]
      exact hε'h j
    · change (G (index q)).determination sign j = _
      rw [hGd (index q) sign j]
      exact chartDetermination_congr E _ (hO'v (index q)).symm hCx'.symm _ _ _ _
  have hcovTf : Tf.Covers (X.plan R').comparisons := by
    intro e he
    rw [X.plan_comparisons R'] at he
    cases he
  obtain ⟨Ev', ⟨B⟩, hEv'l, hEv'c⟩ := X.chart_bounds R' ℕ Tf hcovTf hroomsTf Ev hEvc
  have hmemberS : ∀ q, PlannedFreeStateWithRooms X (chartMemberState Tf Ev' B q) := by
    intro q
    refine ⟨⟨⟨⟨hEv'c q, ?_⟩, ?_⟩, R', rfl⟩, ?_⟩
    · change SuppliedTest E (Tf.test q) (Ev' q).lift
      rw [hEv'l q]
      exact hSTf q
    · change FollowsFreeRules (Tf.test q).path
      exact Tf.free_rules q
    · change ChartTestRooms E (Tf.test q)
      exact hroomsTf q
  choose hist hhist using fun q => hall _ (hmemberS q)
  -- the uniform data of the continued family
  have hfwd : Tf.UniformClockFreeThresholds := by
    intro H' hH' hH'e backstep hbs
    have hH'e' : ∀ e ∈ H'.comparisons, ∃ t ∈ S.family.threshold.comparisons, e.1 = t.1 := by
      intro e he
      obtain ⟨t, ht, hte⟩ := hH'e e he
      rw [hTT] at ht
      rcases hTn_mem t ht with ht | rfl
      · exact ⟨t, ht, hte⟩
      · exfalso
        have h := hH' e he
        rw [hte] at h
        simp [RateExpression.ClockFree] at h
    obtain ⟨N₀, hN₀⟩ := S.forward H' hH' hH'e' (backstep - shift) (by linarith)
    refine ⟨N₀, fun q hq u hu => ?_⟩
    rw [hTf] at hu ⊢
    exact hN₀ q hq u (by
      change (S.family.test q).workingAnchor + shift - backstep ≤ u at hu
      linarith)
  have hclock : ∀ e ∈ Tf.threshold.comparisons,
      e.1.ClockFree ∨ e.1 = RateExpression.sinceAnchor := by
    intro e he
    rw [hTT] at he
    rcases hTn_mem e he with h | rfl
    · exact S.clock_split e h
    · exact Or.inr rfl
  let controls : UniformFamilyControls Tf := by
    refine
      { start := 0
        start_bound := fun q => ?_
        path_bound := fun q => ?_
        polylogPower := p
        polylog_bound := fun q => ?_
        bufferPower := b'
        buffer_bound := fun q => ?_
        sideWeight := w
        side_weight_bound := fun q => ?_
        epsilon := ε'
        epsilon_positive := hε'pos
        epsilon_fixed := fun q j => ?_ } <;> rw [hTf]
    · change (G (index q)).commonStart ≤ max (max (S.family.test q).path.start
        ((S.family.test q).workingAnchor + shift - (X.plan R').working.backstep)) 0
      rw [hGs (index q)]
      exact (le_max_right _ _).trans (le_max_left _ _)
    · change (S.family.test q).path.start ≤
        max ((S.family.test q).workingAnchor + shift - (X.plan R').working.backstep) 0
      have := (S.family.test q).path_backstep
      exact le_max_of_le_left (by linarith)
    · change (G (index q)).polylogPower ≤ p
      rw [hGpl (index q)]
    · change (G (index q)).bufferPower ≤ b'
      rw [hGb (index q)]
    · change (G (index q)).sideWeight ≤ w
      rw [hGw (index q)]
    · change (G (index q)).epsilon j = ε' j
      rw [hGe (index q)]
  have hanch : Tendsto (fun q => (Tf.test q).workingAnchor) atTop atTop := by
    rw [hTf]
    exact tendsto_atTop_add_const_right atTop shift S.anchors_far
  have hrate : ∀ q (i : Fin m) (u : ℝ), (Tf.test q).geometry.commonStart < u →
      (Tf.test q).path.referenceLog i u ≤ 2 * (Tf.test q).path.rate i u := by
    intro q i u hu
    rw [hTf] at hu ⊢
    change (G (index q)).commonStart < u at hu
    rw [hGs (index q)] at hu
    exact S.rate q i u (by linarith [hold q])
  -- the continued selected family
  let S' : SelectedHistoryFamily V 2 (X.plan R').working :=
    { family := Tf
      evaluation := Ev'
      bounds := B
      history := hist
      request := fun q => by rw [hhist q]; rfl
      tests := fun q => by rw [hhist q]; exact HEq.rfl
      lifts := fun q => by rw [hhist q]; rfl
      forward := hfwd
      clock_split := hclock
      controls := controls
      anchors_far := hanch
      rate := hrate }
  have htest : ∀ q, S'.family.test q = t' (index q) := fun q => congrFun hTf q
  have hlift' : ∀ q, (S'.evaluation q).lift = (S.evaluation q).lift := fun q => by
    change (Ev' q).lift = _
    rw [hEv'l q, hEvl q, hpath q, (hmem q).1.1]
  refine ⟨S', fun q => ⟨_, hhist q⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- the moved floor
    refine Filter.Eventually.of_forall fun q => ?_
    rw [htest q]
    change (S.family.test q).workingAnchor + shift - (X.plan R').working.backstep - 2 ≤
      (G (index q)).commonStart
    rw [hGs (index q)]
    linarith
  · -- the successor clauses
    intro q
    refine ⟨?_, ?_, hlift' q, fun sign j hj => ⟨?_, ?_, ?_⟩⟩
    · rw [htest q]
      exact ⟨rfl, rfl, rfl, rfl, rfl, (hO'v (index q)).symm⟩
    · rw [htest q]
    · rw [htest q]
      change (G (index q)).epsilon j = _
      rw [hGe (index q)]
      exact hε'ret q j hj
    · rw [htest q]
      intro u hu _
      change ((G (index q)).room sign j).start < u at hu
      rw [(G (index q)).common_start sign j, hGs (index q)] at hu
      exact hGgood (index q) sign j (hε'ret q j hj) u hu
    · rw [htest q]
      intro z hz _
      exact hGcol (index q) sign j (hε'ret q j hj) z hz
  · -- the old expressions are kept
    intro e he
    refine ⟨e, ?_, rfl⟩
    change e ∈ Tf.threshold.comparisons
    rw [hTT]
    exact hTn_old e he
  · -- the anchor clock is listed
    refine ⟨(RateExpression.sinceAnchor, (0 : ℝ)), ?_, rfl⟩
    change _ ∈ Tf.threshold.comparisons
    rw [hTT]
    exact hTn_clock
  · -- one horizontal phase bound
    refine ⟨Cst * 2 ^ p + p + 1, Ua, fun q sign j z hz hzU => ?_⟩
    rw [htest q] at hz ⊢
    change |fderiv ℝ (fun x => (((G (index q)).determination sign j).logarithm j x).im) z 1| ≤
      Real.exp ((Cst * 2 ^ p + p + 1) * (S.family.test q).path.referenceLog j z.re)
    rw [hGd (index q) sign j]
    exact chartDetermination_horizontal_phase_le E _ (Cx q).region_open (Cx q).analytic (H q)
      (hH q).1 (hH q).2.1 j z (hGroom (index q) sign j z hz).2.1
      (((hH q).2.2.1 z.re).trans ((hUe z.re (by linarith [hUa.2.2.1])).trans (by norm_num)))
  · -- the later-order chart controls from common starts
    refine ⟨?_, hstarts.2.restrictForward id ?_ ?_ ?_⟩
    · intro N'
      obtain ⟨J', M', width', C'', p', err', exc', jm', h1, h2, h3, hc'⟩ := hstarts.1 N'
      refine ⟨J', M', width', C'', p', err', exc', jm', h1, h2, h3, fun i S₀ hS₀ => ?_⟩
      rw [htest i] at hS₀ ⊢
      exact chartPathControlFrom_of_same (S.family.test i) (t' (index i)) rfl (hO'v (index i))
        (fun sign j => heq_of_eq ((hGd (index i) sign j).trans (hdet i sign j).symm))
        (hc' i S₀ (by
          change (S.family.test i).workingAnchor + shift + M' ≤ S₀ at hS₀
          linarith))
    · intro i
      rw [htest i]
      exact hO'v (index i)
    · intro i
      rw [htest i]
      change (S.family.test i).workingAnchor ≤ (S.family.test i).workingAnchor + shift
      linarith
    · intro i z front inside
      rw [htest i] at front ⊢
      change z ∈ (O' (index i)).domain
      rw [hO'd (index i)]
      refine ⟨inside, ?_⟩
      change (S.family.test i).workingAnchor + shift - (X.plan R').working.backstep - 1 < z.re
      change (S.family.test i).workingAnchor + shift ≤ z.re at front
      linarith [(X.plan R').working.backstep_positive]

  · -- the same continued rooms remain inside the original rooms
    intro q sign j z hz
    rw [htest q] at hz
    exact (hGroom (index q) sign j z hz).1
  · intro q
    rw [htest q]
    exact hGp (index q)
  · refine ⟨?_, fun j => ?_⟩
    · change w = _
      exact hw
    · change ε' j = _
      exact congrFun hε' j

/- Proof sketch (`V` has exactly the selected chart states at planned requests with explicit
free-node paths and chart rooms, `PlannedFreeStateWithRooms X`, as states).
`R` is planned: the state of the history `S.history 0` lies at `R` (`S.request 0`) and is a
`PlannedFreeStateWithRooms`, so `R = (X.plan R₀).working`. Write `R'' := (X.plan R').working`: it
refines `R'` (`(X.plan R').refines`), extends `R` (`X.plan_later`), keeps the joins
(`X.plan_joins`) and the collar window (`(X.plan R').collar_window`), and has the room of `R'`
(`hkeep`); it is fixed before the shift.
Members. Continue each member state to `R'` on its path (`suppliedState_continue_retained`,
`continuationClosed_with_freeRules`): the continued state lies at `R''`, on the same path, with the
same lifts, the retained `ε` and good contours, and its test carries the chart rooms
`ChartTestRooms E`. The old ordinary tests take their values in `R''.ordinary.larger` on the rooms
(`hval` and `hkeep`), so no member waits for a return to a smaller room. Reanchor the member tests
at `a_q + shift` (`PacketTest.reanchor` keeps the path), restrict the geometries to begin at
`max (old start) (a_q + shift − R''.backstep − 2)` (`StartFloor`; every backstep clause of the
moved member holds for every `q`, because `a_q − R.backstep ≤ a_q + shift − R''.backstep` by
`R''.backstep ≤ R.backstep + minShift ≤ R.backstep + shift`, and the old member satisfies them at
`R`; beyond the old start the retained collars are the old ones, as
`CompatiblePacketEnlargement.collars`), and list the clock `sinceAnchor` in the threshold (it
diverges on every path, and listing an expression keeps every bound and gating; the other
expressions are the old family's, so `clock_split` holds and the expressions are kept).
Reanchoring and a later start keep the chart rooms (every clause of `ChartTestRooms` is read on the
room domains or beyond the room starts; the room functions, powers and determinations are
unchanged).
Later rooms inside the old rooms. Domains are only narrowed (03-separation.tex:93–94; an inward side
keeps the later rooms as subsets, 03-separation.tex:413–433, `Separation/InwardNarrowing.lean`):
beyond the old start, the later room of a member is the room of its later contours (built on the
old determination `(S.family.test q).geometry.determination`, with the retained good contours and
the collar widths cut to the old ones) cut by the old room's lower and upper boundaries. A larger
side weight moves the side inward (`BandDetermination.barrier`, `side_equation`), and a smaller
margin at a join that is not retained moves its good contour up towards the side
(`good_equation`: `cos (Im L_j) = ε_j / Λ_j` with the phase in `(0, π/2)`), so the cut room is
ordered. Hence the ordinary values on the later rooms lie in `R''.ordinary.larger` (`hval`,
`hkeep`), the later rooms lie in the old ordinary strips (`ordinary_room_width` at `R`), and in the
angular ranges of the order-`N` path estimates below (`ContourConstruction.broad_range`).
Later ordinary tests. The later ordinary test of a member is its old one, read at order
`R''.jetOrder` and cut to start at `s_q := a_q + shift − R''.backstep − 3` (domain cut by
`s_q < re`; same value and half width). Every real `u > s_q` lies in the domain of the order-`N`
ordinary witness of `hstarts N` at `S₀ := u − 2` (it starts in `[u − 2, u − 1]`, and its real
reference agrees with the old one near `u`), so the real jets of positive order `≤ N` at `u` are
at most the common `jetModulus`; order `0` and the positive orders `≤ R.jetOrder` keep the old
family's common bounds. With `s_q` beyond a point `U₀` after which `jetModulus ≤ 1`, these give the
common jet bound and small-jet modulus of the later family; the slow jets of order `R''.jetOrder`
follow from `jetModulus → 0`. The start `s_q` lies after the old start, before the later rooms
(they begin at or after `a_q + shift − R''.backstep − 2`) and at `a_q + shift − R''.backstep − 3`
(`backstep_room`).
Family. Family bounds by `X.chart_bounds R'` on the whole ℕ-family with these chart rooms; the member
states are the `chartMemberState`s of it (Exact; planned at `R''`); the clock-free thresholds are
ready from `a_q + shift − R''.backstep` on a tail by the uniform path estimates (as for the seed
family: `standardKind_diverges` and the path estimates on forward rays); common controls; rate
constant `2` as for the seed family.
Horizontal phase. The chart logarithms are complex analytic on the chart domain
(`chartLogIterate_analyticAt`, Pending/ChartLogSmooth.lean), so `∂_u Im L_j = −∂_v Re L_j` on the
later rooms. These lie in the angular ranges of the order-`N` path estimates `H_q` of `hstarts N`,
whose constant, polylog power and error are at most the common `C`, `p` and `error`; so
`vertical_real_speed`, `positive` and `first_bounds` give
`|∂_u Im L_j| ≤ Λ_j ≤ C f_j (1 + log f_j)^p ≤ exp ((C 2^p + p + 1) f_j)` beyond the point where the
common error is below one: the computation of `PathEstimatesBase.horizontal_phase_of_logarithm_defect`
(Blueprint/Pending/PathHorizontalOfDefect.lean) with zero defect and the common constants. This is
`UniformHorizontalPhase S'.family` (02-flags.tex:352–364,389–407).
Common shift threshold. The later order is `N := R''.jetOrder + R''.taylorOrder`. `hstarts N` gives
a control order `J ≥ N + 2`, an offset `M ≥ 0`, a width and common constants such that every member
has the order-`N` path estimates, the order-`J` chart backgrounds and an order-`N` ordinary test
starting within one unit after `S₀`, from every start `S₀ ≥ a_q + M` (`ChartPathControlFrom`).
Continue the members with these controls in place of the per-member choices of
`suppliedState_continue_retained` (`Cx.estimates`, `Cx.backgrounds`, `Cx.ordinary` at `N`): the
contours (`flag_retained_contours_of_compatible`), the chart cut and the chart log region are built
from the common constants. First choose a shift floor using only these controls and the
old family's uniform readiness. Assemble the preliminary controlled family over all pairs
`(shift,q)` above that floor; all its constants, bounds, moduli and threshold are independent
of the shift. Only then apply `X.family_coverage R'` to this fixed family. Its finite clock-free
comparisons are old-family logarithms and gaps, so old-family uniform readiness gives one
additional time. Increase `minShift` so the exact moved floor lies past that time for every
member, using the old anchor floor. For each requested shift select exactly `(shift,q)`;
the working anchor remains `a_q + shift` and the geometry starts exactly at its moved floor. The return to a smaller ordinary neighbourhood is not needed (`hval`,
`hkeep`) and stays individual (03-separation.tex:106–112).
Certificate of the successor family. Its members are on the same paths with later starts and the
same ordinary functions, their working anchors are `a_q + shift ≥ a_q`, and their chart contexts are
the retained ones; so for every order the witnesses of `hstarts` serve `S'` with the same offset.
Source: 02-flags.tex:288–336,352–364; 03-separation.tex:91–112,1131–1166,1211–1299;
04-calculus.tex:46–77. -/
/-- A controlled family of selected chart states whose members have the later-order chart controls
from common starts continues to the plan of a later request whose room contains the family's
ordinary values and is kept by that plan: with one common shift threshold, and then for every larger
common shift of the working anchors, by an exact family on the same paths whose geometries start at
the moved floor, which keeps the old threshold expressions, lists the anchor clock, has one
horizontal phase bound and again has the later-order chart controls from common starts, at the rate
constant `2`.
Source: 02-flags.tex:288–336,352–407; 03-separation.tex:91–112,1131–1166,1211–1299. -/
theorem suppliedFree_continueFamily (X : ChartDispersal A word array E)
    (V : PacketAvailability X.core X.plan) (hV : ∀ h, PlannedFreeStateWithRooms X (V.state h))
    (hall : ∀ s, PlannedFreeStateWithRooms X s → ∃ h, V.state h = s)
    {R : PacketRequest m n k b} (S : SelectedHistoryFamily V 2 R)
    (R' : PacketRequest m n k b) (hext : LaterRequestExtension R R')
    (hval : ∀ q sign (j : Fin m) z, z ∈ ((S.family.test q).geometry.room sign j).domain →
      (S.family.test q).ordinary.value z ∈ R'.ordinary.larger)
    (hkeep : (X.plan R').working.ordinary = R'.ordinary)
    (hstarts : ChartFamilyStarts E S.family.test) :
    ∃ minShift : ℝ, 0 ≤ minShift ∧ (X.plan R').working.backstep ≤ R.backstep + minShift ∧
      ∀ shift : ℝ, minShift ≤ shift →
      ∃ S' : SelectedHistoryFamily V 2 (X.plan R').working,
        S'.Exact ∧ S'.StartFloor ∧ S.Successor shift S' ∧ ExpressionsKept S.family S'.family ∧
        (∃ t ∈ S'.family.threshold.comparisons, t.1 = RateExpression.sinceAnchor) ∧
        UniformHorizontalPhase S'.family ∧ ChartFamilyStarts E S'.family.test :=
  by
    obtain ⟨σ, hσ0, hσb, hfam⟩ :=
      suppliedFree_continueFamily_with_margins X V hV hall S R' hext hval hkeep hstarts
    refine ⟨σ, hσ0, hσb, fun shift hs => ?_⟩
    obtain ⟨S', hex, hfl, hsucc, hkept, hclock, hphase, hstarts', _⟩ := hfam shift hs
    exact ⟨S', hex, hfl, hsucc, hkept, hclock, hphase, hstarts'⟩

/-- The continued family's angular rooms are contained in the corresponding
original rooms, for the same selected histories and every allowed shift.
Source: 03-separation.tex:91–112,413–433; 04-calculus.tex:46–77. -/
theorem suppliedFree_continueFamily_with_domains (X : ChartDispersal A word array E)
    (V : PacketAvailability X.core X.plan) (hV : ∀ h, PlannedFreeStateWithRooms X (V.state h))
    (hall : ∀ s, PlannedFreeStateWithRooms X s → ∃ h, V.state h = s)
    {R : PacketRequest m n k b} (S : SelectedHistoryFamily V 2 R)
    (R' : PacketRequest m n k b) (hext : LaterRequestExtension R R')
    (hval : ∀ q sign (j : Fin m) z, z ∈ ((S.family.test q).geometry.room sign j).domain →
      (S.family.test q).ordinary.value z ∈ R'.ordinary.larger)
    (hkeep : (X.plan R').working.ordinary = R'.ordinary)
    (hstarts : ChartFamilyStarts E S.family.test) :
    ∃ minShift : ℝ, 0 ≤ minShift ∧ (X.plan R').working.backstep ≤ R.backstep + minShift ∧
      ∀ shift : ℝ, minShift ≤ shift →
      ∃ S' : SelectedHistoryFamily V 2 (X.plan R').working,
        S'.Exact ∧ S'.StartFloor ∧ S.Successor shift S' ∧ ExpressionsKept S.family S'.family ∧
        (∃ t ∈ S'.family.threshold.comparisons, t.1 = RateExpression.sinceAnchor) ∧
        UniformHorizontalPhase S'.family ∧ ChartFamilyStarts E S'.family.test ∧
        (∀ i sign j,
          ((S'.family.test i).geometry.room sign j).domain ⊆
            ((S.family.test i).geometry.room sign j).domain) := by
  obtain ⟨σ, hσ0, hσb, hfam⟩ :=
    suppliedFree_continueFamily_with_margins X V hV hall S R' hext hval hkeep hstarts
  refine ⟨σ, hσ0, hσb, fun shift hs => ?_⟩
  obtain ⟨S', hex, hfl, hsucc, hkept, hclock, hphase, hstarts', hdomains, _⟩ := hfam shift hs
  exact ⟨S', hex, hfl, hsucc, hkept, hclock, hphase, hstarts', hdomains⟩

/-- The continued family retains each member's side power as well as the
inclusions of its angular rooms. Source: 03-separation.tex:91–112,413–433. -/
theorem suppliedFree_continueFamily_with_sidePower (X : ChartDispersal A word array E)
    (V : PacketAvailability X.core X.plan) (hV : ∀ h, PlannedFreeStateWithRooms X (V.state h))
    (hall : ∀ s, PlannedFreeStateWithRooms X s → ∃ h, V.state h = s)
    {R : PacketRequest m n k b} (S : SelectedHistoryFamily V 2 R)
    (R' : PacketRequest m n k b) (hext : LaterRequestExtension R R')
    (hval : ∀ q sign (j : Fin m) z, z ∈ ((S.family.test q).geometry.room sign j).domain →
      (S.family.test q).ordinary.value z ∈ R'.ordinary.larger)
    (hkeep : (X.plan R').working.ordinary = R'.ordinary)
    (hstarts : ChartFamilyStarts E S.family.test) :
    ∃ minShift : ℝ, 0 ≤ minShift ∧ (X.plan R').working.backstep ≤ R.backstep + minShift ∧
      ∀ shift : ℝ, minShift ≤ shift →
      ∃ S' : SelectedHistoryFamily V 2 (X.plan R').working,
        S'.Exact ∧ S'.StartFloor ∧ S.Successor shift S' ∧ ExpressionsKept S.family S'.family ∧
        (∃ t ∈ S'.family.threshold.comparisons, t.1 = RateExpression.sinceAnchor) ∧
        UniformHorizontalPhase S'.family ∧ ChartFamilyStarts E S'.family.test ∧
        (∀ i sign j,
          ((S'.family.test i).geometry.room sign j).domain ⊆
            ((S.family.test i).geometry.room sign j).domain) ∧
        (∀ i, (S'.family.test i).geometry.sidePower = (S.family.test i).geometry.sidePower) :=
  by
    obtain ⟨σ, hσ0, hσb, hfam⟩ :=
      suppliedFree_continueFamily_with_margins X V hV hall S R' hext hval hkeep hstarts
    refine ⟨σ, hσ0, hσb, fun shift hs => ?_⟩
    obtain ⟨S', hex, hfl, hsucc, hkept, hclock, hphase, hstarts', hdomains, hpowers, _⟩ :=
      hfam shift hs
    exact ⟨S', hex, hfl, hsucc, hkept, hclock, hphase, hstarts', hdomains, hpowers⟩

end Hilbert16.OneRateLayers.ChartDispersal
