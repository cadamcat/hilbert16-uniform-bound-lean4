import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.ChartResponse
noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint

/-- The real part of a band's scale is positive on its below-side room. -/
private theorem determination_scale_pos_of_belowSide
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {R : PacketRequest m n k b} (T : PacketTest F n b R)
    (sign : Bool) (j : Fin m) {z : ℂ}
    (hz : z ∈ (T.geometry.room sign j).belowSide) :
    0 < ((T.geometry.determination sign j).scale j z).re := by
  have hdom := BandRoom.belowSide_subset_domain _ hz
  have hlog := T.geometry.reference_positive sign j j z.re hdom.1
  have hden : 0 < 1 + T.path.referenceLog j z.re := by linarith
  have hleft : 0 < T.path.scale j z.re /
      (1 + T.path.referenceLog j z.re) ^ T.geometry.bufferPower := by
    apply div_pos
    · unfold FreePath.scale
      exact Real.exp_pos _
    · exact pow_pos hden _
  exact lt_of_lt_of_le hleft
    (T.geometry.retained_buffer sign j j z le_rfl hdom)

/-- The preceding collar lies below the next band's side. -/
private theorem entering_collar_subset_belowSide
    {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    (G : AngularGeometry P) (sign : Bool) (j : Fin m) (hj : 0 < j.val)
    {z : ℂ} (hzprev : z ∈ (G.room sign ⟨j.val - 1, by omega⟩).collar)
    (hz : z ∈ (G.room sign j).domain) :
    z ∈ (G.room sign j).belowSide := by
  let j' : Fin m := ⟨j.val - 1, by omega⟩
  have hzprev' : z ∈ (G.room sign j').collar := by simpa [j'] using hzprev
  have hprevdom : z ∈ (G.room sign j').domain := hzprev'.1
  have hcommon : G.commonStart < z.re := by
    calc
      G.commonStart = (G.room sign j).start := (G.common_start sign j).symm
      _ < z.re := hz.1
  have hprevStart : (G.room sign j').start < z.re := by
    rw [G.common_start sign j']
    exact hcommon
  have hcurStart : (G.room sign j).start < z.re := hz.1
  have hprevOrd := (G.room sign j').ordered z.re hprevStart
  have hcurOrd := (G.room sign j).ordered z.re hcurStart
  have hj'next : j'.val + 1 < m := by dsimp [j']; omega
  have hidx : (⟨j'.val + 1, hj'next⟩ : Fin m) = j := by
    apply Fin.ext
    dsimp [j']
    omega
  have hnest0 := G.contours_nested sign j' hj'next z.re hcommon
  have hnest : (G.room sign j').side z.re + (G.room sign j').sideWidth z.re <
      (G.room sign j).good z.re - (G.room sign j).collarWidth z.re := by
    simpa only [hidx] using hnest0
  have hprevWidth : 0 < (G.room sign j').sideWidth z.re :=
    (G.room sign j').side_positive z.re hprevStart
  have hcurCollar : 0 < (G.room sign j).collarWidth z.re :=
    (G.room sign j).collar_positive z.re hcurStart
  have hcurSideWidth : 0 < (G.room sign j).sideWidth z.re :=
    (G.room sign j).side_positive z.re hcurStart
  have hheight : signedHeight sign z <
      (G.room sign j').good z.re + (G.room sign j').collarWidth z.re := by
    have hnear := (abs_lt.mp hzprev'.2).2
    linarith
  have hsep : (G.room sign j').good z.re + (G.room sign j').collarWidth z.re <
      (G.room sign j).good z.re - (G.room sign j).collarWidth z.re := by
    calc
      _ < (G.room sign j').side z.re - (G.room sign j').sideWidth z.re := hprevOrd.2.1
      _ < (G.room sign j').side z.re + (G.room sign j').sideWidth z.re := by linarith
      _ < (G.room sign j).good z.re - (G.room sign j).collarWidth z.re := hnest
  have hgood : (G.room sign j).good z.re < (G.room sign j).side z.re := by
    linarith [hcurOrd.2.1, hcurCollar, hcurSideWidth]
  have hheight' : signedHeight sign z < (G.room sign j).side z.re := by
    calc
      signedHeight sign z < (G.room sign j').good z.re + (G.room sign j').collarWidth z.re := hheight
      _ < (G.room sign j).good z.re - (G.room sign j).collarWidth z.re := hsep
      _ < (G.room sign j).good z.re := by linarith
      _ < (G.room sign j).side z.re := hgood
  exact ⟨hz, hheight'.le⟩

/-- The path-specific entering exceptional value is nonnegative. -/
private theorem enteringExceptional_nonneg
    {m k : ℕ} {F : FlagSignature m k} (P : FreePath F) (j : Fin m) :
    0 ≤ P.enteringExceptional j := by
  by_cases hj : 0 < j.val
  · simpa [FreePath.enteringExceptional, hj] using
      (show 0 ≤ P.exceptional ⟨j.val - 1, by omega⟩ from by
        unfold FreePath.exceptional
        cases h : P.uncappedAnchor ⟨j.val - 1, by omega⟩ with
        | none => norm_num
        | some x =>
          have hx := P.uncapped_positive ⟨j.val - 1, by omega⟩ x h
          exact Real.log_nonneg (by linarith))
  · simp [FreePath.enteringExceptional, hj]

/-- Source: `07-regular.tex:528–533; 03-separation.tex:149–172`.

Use the proof route of eventualGrowth_of_roomGrowth, retaining the predicate P at every requested-label quantifier. No-D belowSide growth implies the allowed D-loss growth and fringe growth; the entering-collar argument gives safety on every column for P. Choose each window left endpoint to obtain its P-window clause. Keep the comparison expressions of the original controlled family and a common starting constant.
Constants: one-rate/no-D improvement ONLY for labels in P; no assumption about other labels. -/
theorem eventualWindowGrowth_of_roomGrowthOn {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
    (T : ControlledPacketTests F b R ι) (E : ∀ i, PacketEvaluation C (T.test i))
    (P : Bool → (j : Fin m) → Space j.val → Prop) (hP : RawRoomGrowthOn T E P) :
    EventuallyInThreshold T (fun K H => RawWindowBoundsOn T E P K H ∧
      ∀ i u, (T.test i).path.start < u → H.Ready (T.test i).path u →
        RawSafeColumnOn (E i) H K P u) := by
  obtain ⟨K₀, H₀, hK₀, hH₀, hgrowth⟩ := hP
  refine ⟨K₀, H₀, hH₀, ?_⟩
  intro K H hK hH
  have hready0 (i : ι) (u : ℝ) (hu : H.Ready (T.test i).path u) :
      H₀.Ready (T.test i).path u := by
    intro e he
    exact hu e (hH e he)
  have hsafe (i : ι) (u : ℝ) (hstart : (T.test i).path.start < u)
      (hu : H.Ready (T.test i).path u) : RawSafeColumnOn (E i) H K P u := by
    refine ⟨?_, ?_⟩
    · intro sign j α hlabel hP' word hw z hz admitted hzu hready
      have hbase := hgrowth i sign j α hlabel hP' word hw z hz admitted (hready0 i z.re hready)
      have hscale := determination_scale_pos_of_belowSide (T.test i) sign j hz
      exact hbase.trans (mul_le_mul_of_nonneg_right hK hscale.le)
    · intro sign j hj α hlabel hP' _ word hw z hzprev hz admitted hready _
      have hzbelow := entering_collar_subset_belowSide (T.test i).geometry sign j hj hzprev hz
      have hbase := hgrowth i sign j α hlabel hP' word hw z hzbelow admitted (hready0 i z.re hready)
      have hscale := determination_scale_pos_of_belowSide (T.test i) sign j hzbelow
      exact hbase.trans (mul_le_mul_of_nonneg_right hK hscale.le)
  refine ⟨?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro i sign j α hlabel hP' word hw z hz admitted hready
      have hbase := hgrowth i sign j α hlabel hP' word hw z hz admitted (hready0 i z.re hready)
      have hscale := determination_scale_pos_of_belowSide (T.test i) sign j hz
      have hmonotone := mul_le_mul_of_nonneg_right hK hscale.le
      have hex := mul_nonneg (le_trans hK₀ hK) (enteringExceptional_nonneg (T.test i).path j)
      calc
        logPlusNorm (((E i).raw sign ⟨j.castSucc, α⟩).jet word z) ≤
            K₀ * (((T.test i).geometry.determination sign j).scale j z).re := hbase
        _ ≤ K * (((T.test i).geometry.determination sign j).scale j z).re := hmonotone
        _ ≤ K * (((T.test i).geometry.determination sign j).scale j z).re +
            K * (T.test i).path.enteringExceptional j := le_add_of_nonneg_right hex
    · intro i sign j α hlabel hP' word hw z hz admitted hready
      have hzbelow := BandRoom.fringe_subset_belowSide _ hz
      have hbase := hgrowth i sign j α hlabel hP' word hw z hzbelow admitted (hready0 i z.re hready)
      have hscale := determination_scale_pos_of_belowSide (T.test i) sign j hzbelow
      exact hbase.trans (mul_le_mul_of_nonneg_right hK hscale.le)
    · intro i a hstart hready
      have ha : a ∈ Set.Icc a (a + R.safeIntervalLength) := by
        constructor
        · exact le_rfl
        · have hlen := R.safeIntervalLength_positive
          linarith
      exact ⟨a, ha, hsafe i a (lt_of_le_of_lt (T.test i).geometry.path_start hstart) (hready a ha)⟩
  · intro i u hstart hready
    exact hsafe i u hstart hready

end Hilbert16.OneRateLayers
