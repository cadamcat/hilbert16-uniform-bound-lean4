import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.ChartResponse
/-!
# Eventual raw growth from raw growth on whole rooms
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Hilbert16.Blueprint

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The own band scale has nonnegative real part on its room, by the retained buffer. -/
private theorem scale_re_nonneg_on_room {P : FreePath F} (G : AngularGeometry P) {sign : Bool}
    {j : Fin m} {z : ℂ} (hz : z ∈ (G.room sign j).domain) :
    0 ≤ ((G.determination sign j).scale j z).re := by
  have href := G.reference_positive sign j j z.re hz.1
  have hpos : 0 < P.scale j z.re / (1 + P.referenceLog j z.re) ^ G.bufferPower :=
    div_pos (Real.exp_pos _) (pow_pos (by linarith) _)
  exact (hpos.trans_le (G.retained_buffer sign j j z le_rfl hz)).le

/-- Uncapped exceptional constants are nonnegative. -/
private theorem exceptional_nonnegative_local {P : FreePath F} (i : Fin m) :
    0 ≤ P.exceptional i := by
  cases h : P.uncappedAnchor i with
  | none => simp only [FreePath.exceptional, h]; norm_num
  | some x =>
    simp only [FreePath.exceptional, h]
    change 0 ≤ Real.log (2 + x)
    apply Real.log_nonneg
    have hx := P.uncapped_positive i x h
    linarith

/-- The entering exceptional constant of a band is nonnegative. -/
private theorem entering_exceptional_nonnegative {P : FreePath F} (j : Fin m) :
    0 ≤ P.enteringExceptional j := by
  unfold FreePath.enteringExceptional
  split_ifs with h
  · exact exceptional_nonnegative_local _
  · exact le_rfl

/-- The entering collar of an angular room lies below the side of the next room. The
collar of the lower room is below its good contour, the sides and good contours are nested
in the band order, and all widths are positive. -/
private theorem collar_belowSide_of_adjacent {P : FreePath F} (G : AngularGeometry P)
    {sign : Bool} {a b : Fin m} (hab : a.val + 1 = b.val) {z : ℂ}
    (hzc : z ∈ (G.room sign a).collar) (hzd : z ∈ (G.room sign b).domain) :
    z ∈ (G.room sign b).belowSide := by
  have hb : a.val + 1 < m := by rw [hab]; exact b.isLt
  have hbe : (⟨a.val + 1, hb⟩ : Fin m) = b := Fin.ext hab
  have hsb : (G.room sign b).start < z.re := hzd.1
  have hcs : G.commonStart < z.re := by rw [← G.common_start sign b]; exact hsb
  have hsa : (G.room sign a).start < z.re := by rw [G.common_start sign a]; exact hcs
  have c := G.contours_nested sign a hb z.re hcs
  rw [hbe] at c
  have hlow := (abs_lt.mp hzc.2).2
  have o1 := ((G.room sign a).ordered z.re hsa).2.1
  have o2 := ((G.room sign b).ordered z.re hsb).2.1
  have hswa := (G.room sign a).side_positive z.re hsa
  have hcwb := (G.room sign b).collar_positive z.re hsb
  have hswb := (G.room sign b).side_positive z.re hsb
  refine ⟨hzd, ?_⟩
  linarith

/- Proof sketch. Take `⟨K₀, H₀, hK₀, hH₀, hg⟩ := h` and use `K₀, H₀, hH₀` for `EventuallyInThreshold`. For `K ≥ K₀` and `H ⊇ H₀`, readiness for `H` gives readiness for `H₀` (`RateThreshold.Ready`: every comparison of `H₀` is one of `H`). Each bound `logPlusNorm … ≤ K₀ * Re Z_j` is raised to `K * Re Z_j` since `0 ≤ Re Z_j`: `(T.test i).geometry.retained_buffer sign j j z le_rfl hz` with a positive left side (`FreePath.scale = Real.exp _`, `reference_positive`, `pow_pos`). Then: (1) the room bound on belowSide, plus `K * enteringExceptional j ≥ 0` (`K ≥ K₀ ≥ 0`; `FreePath.enteringExceptional`, `FreePath.exceptional` are `0`, `1` or `Real.log (2 + x)` with `x > 0` by `uncapped_positive`, all `≥ 0`); (2) `fringe ⊆ belowSide` (`BandRoom.fringe_subset_belowSide`); (3) `RawSafeColumn`: `growth` from the belowSide case; `entering`: the point `z ∈ (room sign j').collar ∩ (room sign j).domain` (`j' = j - 1`) lies below the side of band `j`: `signedHeight < good_j' + collar_j' < side_j' - sideWidth_j' < good_j - collar_j < side_j` (`BandRoom.collar` with `abs_lt`, `ordered`, `contours_nested sign j'` with `j'.val + 1 = j.val`, `Fin.ext`), so the room bound applies. Note `0 ≤ Re Z_j` on belowSide: `retained_buffer` needs only the domain (`belowSide_subset_domain`). -/
/-- Raw growth on whole bands below their sides gives raw growth below the sides, growth on the fringes and safe raw columns, from one constant and threshold on. -/
theorem eventualGrowth_of_roomGrowth {Tag : Type} {C : PacketCore Tag F n b} {R : PacketRequest m n k b}
    {ι : Type} (T : ControlledPacketTests F b R ι) (E : ∀ i, PacketEvaluation C (T.test i))
    (h : RawRoomGrowth T E) :
    EventuallyInThreshold T fun K H =>
      (∀ i sign (j : Fin m) (α : Space j.val), R.RequestedMainLabel sign ⟨j.castSucc, α⟩ →
        ∀ word' ∈ R.derivatives, ∀ z,
          z ∈ ((T.test i).geometry.room sign j).belowSide →
        z ∈ (E i).domain sign ⟨j.castSucc, α⟩ → H.Ready (T.test i).path z.re →
          logPlusNorm (((E i).raw sign ⟨j.castSucc, α⟩).jet word' z) ≤
            K * (((T.test i).geometry.determination sign j).scale j z).re +
              K * (T.test i).path.enteringExceptional j) ∧
      (∀ i sign (j : Fin m) (α : Space j.val), R.RequestedMainLabel sign ⟨j.castSucc, α⟩ →
        ∀ word' ∈ R.derivatives, ∀ z,
          z ∈ ((T.test i).geometry.room sign j).fringe →
        z ∈ (E i).domain sign ⟨j.castSucc, α⟩ → H.Ready (T.test i).path z.re →
          logPlusNorm (((E i).raw sign ⟨j.castSucc, α⟩).jet word' z) ≤
            K * (((T.test i).geometry.determination sign j).scale j z).re) ∧
      ∀ i u, (T.test i).path.start < u → H.Ready (T.test i).path u →
        RawSafeColumn (E i) H K u := by
  unfold RawRoomGrowth at h
  obtain ⟨K₀, H₀, hK₀, hH₀, hg⟩ := h
  unfold EventuallyInThreshold
  refine ⟨K₀, H₀, hH₀, ?_⟩
  intro K H hKK hHH
  have hK : 0 ≤ K := hK₀.trans hKK
  -- readiness for the larger threshold `H` gives readiness for the threshold `H₀`
  have hReady : ∀ i u, H.Ready (T.test i).path u → H₀.Ready (T.test i).path u := by
    intro i u hr e he
    exact hr e (hHH e he)
  -- the room bound below the side, with the constant raised from `K₀` to `K`
  have hbelow : ∀ i sign (j : Fin m) (α : Space j.val), R.RequestedMainLabel sign ⟨j.castSucc, α⟩ →
      ∀ word ∈ R.derivatives, ∀ z, z ∈ ((T.test i).geometry.room sign j).belowSide →
        z ∈ (E i).domain sign ⟨j.castSucc, α⟩ →
        H.Ready (T.test i).path z.re →
        logPlusNorm (((E i).raw sign ⟨j.castSucc, α⟩).jet word z) ≤
          K * (((T.test i).geometry.determination sign j).scale j z).re := by
    intro i sign j α hlab word hw z hz admitted hr
    have hre : 0 ≤ (((T.test i).geometry.determination sign j).scale j z).re :=
      scale_re_nonneg_on_room (T.test i).geometry (BandRoom.belowSide_subset_domain _ hz)
    exact (hg i sign j α hlab word hw z hz admitted (hReady i z.re hr)).trans
      (mul_le_mul_of_nonneg_right hKK hre)
  refine ⟨?_, ?_, ?_⟩
  · intro i sign j α hlab word hw z hz admitted hr
    exact (hbelow i sign j α hlab word hw z hz admitted hr).trans
      (le_add_of_nonneg_right (mul_nonneg hK (entering_exceptional_nonnegative (P := (T.test i).path) j)))
  · intro i sign j α hlab word hw z hz admitted hr
    exact hbelow i sign j α hlab word hw z (BandRoom.fringe_subset_belowSide _ hz) admitted hr
  · intro i u _ _
    refine ⟨?_, ?_⟩
    · intro sign j α hlab word hw z hz admitted _ hr
      exact hbelow i sign j α hlab word hw z hz admitted hr
    · intro sign j hj α hlab _ word hw z hcollar hdom admitted hr _
      exact hbelow i sign j α hlab word hw z
        (collar_belowSide_of_adjacent (T.test i).geometry (a := ⟨j.val - 1, by omega⟩) (b := j)
          (by show j.val - 1 + 1 = j.val; omega) hcollar hdom) admitted hr

end Hilbert16.OneRateLayers

#print axioms Hilbert16.OneRateLayers.eventualGrowth_of_roomGrowth
