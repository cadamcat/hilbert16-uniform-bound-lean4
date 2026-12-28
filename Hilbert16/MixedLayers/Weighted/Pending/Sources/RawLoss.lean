import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.Pending.Sources.AllRoomScales
import Hilbert16.MixedLayers.Weighted.Pending.Sources.CurrentCost
import Hilbert16.MixedLayers.Weighted.Pending.Sources.EnteringAffine
import Hilbert16.MixedLayers.Weighted.Pending.Sources.RawJet
import Hilbert16.MixedLayers.Weighted.Pending.Sources.TerminalLoss
import Hilbert16.MixedLayers.Weighted.Plan
import Hilbert16.MixedLayers.Weighted.RawJet
import Hilbert16.OneRateLayers.ChartResponse
import Hilbert16.OneRateLayers.FlagChart
/-! # Cross-label raw losses at a fixed cutoff cost -/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

namespace MixedWeightedChart.SourceFactory

/-- The same cutoff cost pays every requested raw jet on its own numerical loss domain,
including the terminal evaluation domains. -/
theorem raw_loss_at_cost (X : MixedWeightedChart word A) (array : PairedArray m n b)
    (harray : array = X.array) (R : PacketRequest m n k b) {ι : Type}
    (T : ControlledPacketTests F b (X.plan array R).working ι)
    (hrooms : ∀ i, ChartTestRooms X.extension (T.test i))
    (seed E : ∀ i, PacketEvaluation ((X.jet array).toCore X.nodes_pos) (T.test i))
    (hE : ∀ i, ChartReevaluation (X.jet array) X.nodes_pos (T.test i) (seed i) (E i))
    (r : Fin m) (hr : r ∉ Set.range F.freeNode) (ε : ℝ) (hε : 0 < ε) :
    EventuallyInThreshold T fun K H => ∀ i sign (j : Fin m) z,
      r < j → (∀ l, l < j → F.coefficient r l = 0) →
      z ∈ ((T.test i).geometry.room sign j).domain → H.Ready (T.test i).path z.re →
      ∀ cos : Option (Fin m), (∀ l, cos = some l → j ≤ l) →
      ∀ sign' (α' : PacketLabel m), (X.plan array R).working.RequestedMainLabel sign' α' →
      ∀ wd ∈ (X.plan array R).working.derivatives, z ∈ (E i).lossDomain sign' α' →
        logPlusNorm (((E i).raw sign' α').jet wd z) ≤
          ε * mechanismCost X.extension r cos ((T.test i).input z) + K := by
  obtain ⟨Kr, Hr, hKr, hHr, hraw⟩ := nonterminal_raw_bound X array R T hrooms seed E hE
  obtain ⟨Ce, hCe, henter⟩ := entering_affine_of_scales T
  obtain ⟨Kt, hKt, hterm⟩ := terminal_loss_bound X array harray R T E
  let a : ℝ := Kr * (Ce + 1)
  have ha : 0 ≤ a := mul_nonneg hKr (by linarith)
  let η : ℝ := ε / (a + 1)
  have hη : 0 < η := div_pos hε (by linarith)
  have hcoef : a * η ≤ ε := by
    have h : (a + 1) * η = ε := by dsimp [η]; field_simp
    nlinarith [hη.le]
  obtain ⟨Ks, Hs, hHs, hsc⟩ := all_room_scale_loss X.extension T hrooms r hr η hη
  let L : ℝ := max 0 Ks
  have hL : Ks ≤ L := le_max_right _ _
  have hL0 : 0 ≤ L := le_max_left _ _
  let base : ℝ := Kr * ((Ce + 1) * L + Ce) + Kr
  have hbase : 0 ≤ base := by dsimp [base]; positivity
  refine ⟨base + Kt, ⟨Hs.comparisons ++ Hr.comparisons⟩, ?_, ?_⟩
  · intro e he
    rcases List.mem_append.mp he with he | he
    · exact hHs e he
    · exact hHr e he
  · intro K H hK hH i sign j z hrj hbefore hz hready cos hc sign' α' hα' wd hwd hzloss
    let cost : ℝ := mechanismCost X.extension r cos ((T.test i).input z)
    have hcost : 0 ≤ cost :=
      (mechanismCost_positive X.extension (T.test i) (hrooms i) hz r cos hc).le
    have hkeep : ∀ e ∈ Hs.comparisons, e ∈ H.comparisons :=
      fun e he => hH e (List.mem_append_left _ he)
    have hall : ∀ sg (jj l : Fin m), jj ≤ l →
        z ∈ ((T.test i).geometry.room sg jj).domain →
        |(((T.test i).geometry.determination sg jj).scale l z).re| +
          logPlusNorm (((T.test i).geometry.determination sg jj).scale l z) ≤ η * cost + L := by
      intro sg jj l hjjl hz'
      exact hsc L H hL hkeep i sign j z hrj hbefore hz hready cos hc sg jj l hjjl hz'
    let s : ℝ := η * cost + L
    have hs : 0 ≤ s := add_nonneg (mul_nonneg hη.le hcost) hL0
    let V : ℝ := (Ce + 1) * s + Ce
    have hV : 0 ≤ V := by dsimp [V]; positivity
    have hsV : s ≤ V := by dsimp [V]; nlinarith
    have hreadyr : Hr.Ready (T.test i).path z.re :=
      fun e he => hready e (hH e (List.mem_append_right _ he))
    rcases α' with ⟨q, β⟩
    revert β
    refine Fin.lastCases ?_ (fun j' => ?_) q
    · intro β hα' hzloss
      have hb := hterm i sign j z hz sign' ⟨Fin.last m, β⟩ rfl hα' wd hwd hzloss
      have hKtK : Kt ≤ K := by linarith
      have hεcost : 0 ≤ ε * cost := mul_nonneg hε.le hcost
      dsimp only [cost] at hεcost
      linarith
    · intro β hα' hzloss
      rw [(E i).lossDomain_castSucc sign' j' β] at hzloss
      have hz' : z ∈ ((T.test i).geometry.room sign' j').domain := hzloss.1.1
      have hbudget : ∀ l, j' ≤ l →
          |(((T.test i).geometry.determination sign' j').scale l z).re| +
            logPlusNorm (((T.test i).geometry.determination sign' j').scale l z) ≤ V :=
        fun l hl => (hall sign' j' l hl hz').trans hsV
      have hguard : z ∈ ((T.test i).geometry.room sign' j').belowSide →
          z ∉ ((T.test i).geometry.room sign' j').fringe →
          (T.test i).path.enteringExceptional j' ≤ V := by
        intro hb hf
        have he := henter i sign j r hrj hr hbefore z hz
          (lt_of_eq_of_lt (T.test i).geometry_backstep.symm
            ((T.test i).geometry.commonStart_lt_of_mem_room hz)).le s hs
          (fun l hl => hall sign j l hl hz) sign' j' hb hf
        dsimp [V]
        nlinarith
      have hval := hraw sign' j' β hα' i z V hV hz' hzloss.2 hreadyr hbudget hguard wd hwd
      have hpay : (a * η) * cost ≤ ε * cost := mul_le_mul_of_nonneg_right hcoef hcost
      calc _ ≤ Kr * V + Kr := hval
        _ = (a * η) * cost + base := by dsimp [V, s, a, base]; ring
        _ ≤ ε * cost + K := add_le_add hpay (by linarith)

end MixedWeightedChart.SourceFactory

end Hilbert16.MixedLayers
