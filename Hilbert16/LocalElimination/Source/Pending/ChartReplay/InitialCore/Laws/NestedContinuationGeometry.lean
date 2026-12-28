import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.FlagContours.Buffered
import Hilbert16.FlagContours.Geometry
import Hilbert16.FlagContours.Nesting
import Hilbert16.FlagContours.Regime
import Hilbert16.FlagContours.Room
import Hilbert16.FlagContours.RoomEst
import Hilbert16.FlagContours.Rooms
import Hilbert16.FlagContours.Slice
import Hilbert16.OneRateLayers.PathSupply.Pending.BandCompatibleConst
import Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedFreeContinueFamily.CutInside
import Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedFreeContinueFamily.ExpDominates
import Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedFreeContinueFamily.GoodCompare
import Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedFreeContinueFamily.SideCompare
/-! # Later angular rooms stopped inside the original chart bands -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.LocalElimination

open Set Filter Hilbert16.Blueprint Hilbert16.FlagContours Hilbert16.OneRateLayers.PathSupply
open scoped Topology

/-- For the same path and determination, later-order estimates give angular
rooms inside every original band. Retained joins keep their good contour
and their new collars fit inside the old collars.
Source: 03-separation.tex:106–147; 04-calculus.tex:108–122,663–694. -/
theorem initialChart_nestedContinuationGeometry {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {R W : PacketRequest m n k b} (t : PacketTest F n b R)
    {D : BandDetermination t.path} {width start : ℝ}
    (H : PathEstimates t.path (fun _ _ => D) (W.jetOrder + W.taylorOrder) width start)
    (hwidth : 4 ≤ width) (hd : ∀ sign j, t.geometry.determination sign j = D)
    (heps : ∀ j, t.geometry.epsilon j ≤ 1 / 2)
    (hlater : LaterRequestExtension R W) (floor : ℝ) :
    ∃ G : AngularGeometry t.path,
      floor ≤ G.commonStart ∧ t.geometry.commonStart ≤ G.commonStart ∧
      t.geometry.constant ≤ G.constant ∧
      (∀ sign j, G.determination sign j = D) ∧
      G.jetOrder = W.jetOrder + W.taylorOrder ∧ W.minimumSideWeight ≤ G.sideWeight ∧
      G.sidePower + 2 ≤ (G.bufferPower : ℝ) ∧
      (∀ j, G.epsilon j ≤ W.maximumJoinEpsilon j ∧ G.epsilon j ≤ 1 / 2) ∧
      (∀ sign j z, z ∈ (G.room sign j).domain →
        z ∈ (t.geometry.room sign j).domain ∧ z ∈ angularRange t.path j width start ∧
        |z.im| ≤ 2 / t.path.rate j z.re) ∧
      (∀ sign j u, G.commonStart < u →
        (t.geometry.room sign j).lower u ≤ (G.room sign j).lower u ∧
        (G.room sign j).upper u ≤ (G.room sign j).side u + 2 * (G.room sign j).sideWidth u ∧
        (G.room sign j).sideWidth u ≤
          2 / (G.constant * t.path.rate j u * (1 + t.path.referenceLog j u) ^ G.bufferPower)) ∧
      (∀ j ∈ R.retainedJoins, G.epsilon j = t.geometry.epsilon j) ∧
      (∀ sign j, j ∈ R.retainedJoins → ∀ u, G.commonStart < u →
        (G.room sign j).good u = (t.geometry.room sign j).good u) ∧
      (∀ sign j, j ∈ R.retainedJoins → (G.room sign j).collar ⊆ (t.geometry.room sign j).collar) := by
  classical
  let G₀ := t.geometry
  let ε j := if j ∈ R.retainedJoins then G₀.epsilon j else min (G₀.epsilon j) (W.maximumJoinEpsilon j)
  have hεpos (j : Fin m) : 0 < ε j := by
    dsimp only [ε]
    split
    · exact G₀.epsilon_positive j
    · exact lt_min (G₀.epsilon_positive j) (W.maximumJoinEpsilon_positive j)
  have hεold (j : Fin m) : ε j ≤ G₀.epsilon j := by
    dsimp only [ε]
    split
    · exact le_rfl
    · exact min_le_left _ _
  have hεnew (j : Fin m) : ε j ≤ W.maximumJoinEpsilon j := by
    dsimp only [ε]
    split
    · next hj => exact (t.join_epsilon_guard j).trans (hlater.2.1 j hj)
    · exact min_le_right _ _
  have hεkeep (j : Fin m) (hj : j ∈ R.retainedJoins) : ε j = G₀.epsilon j := by simp [ε, hj]
  obtain ⟨hmin0, hminh, hminle⟩ := posMin_spec hεpos
  let w := max W.minimumSideWeight (max G₀.sideWeight (dominanceWeight F))
  have hwDom : dominanceWeight F ≤ w := (le_max_right _ _).trans (le_max_right _ _)
  have hwOld : G₀.sideWeight ≤ w := (le_max_left _ _).trans (le_max_right _ _)
  have hw2 := (dominanceWeight_ge F).trans hwDom
  have hC0 : 0 ≤ H.constant := H.constant_positive.le
  obtain ⟨L, hL⟩ := exists_exp_dominates (400 * G₀.constant) G₀.bufferPower
  have tailReg := eventually_regime H (w := w) hC0 (by linarith) hmin0 H.polylogPower
  have tailSmall : ∀ᶠ u : ℝ in atTop, G₀.error.value u ≤ 1 / 100 :=
    G₀.error.tends_zero.eventually (ge_mem_nhds (by norm_num))
  have tailLarge : ∀ᶠ u : ℝ in atTop, ∀ j, L ≤ t.path.referenceLog j u :=
    eventually_all.2 fun j => (H.diverges j).eventually_ge_atTop L
  obtain ⟨s₀, hs₀⟩ := eventually_atTop.1 (tailReg.and (tailSmall.and tailLarge))
  let s := max (max s₀ start) (max G₀.commonStart floor)
  have hs₀s : s₀ ≤ s := (le_max_left _ _).trans (le_max_left _ _)
  have hstart : start ≤ s := (le_max_right _ _).trans (le_max_left _ _)
  have hsOld : G₀.commonStart ≤ s := (le_max_left _ _).trans (le_max_right _ _)
  have hsFloor : floor ≤ s := (le_max_right _ _).trans (le_max_right _ _)
  let S := max s t.path.start + 1
  have hsS : s < S := lt_add_of_le_of_pos (le_max_left _ _) zero_lt_one
  have hpath : t.path.start ≤ S :=
    (le_max_right s t.path.start).trans (le_add_of_nonneg_right zero_le_one)
  let T : Setup H :=
    { C := H.constant, Pw := H.polylogPower, w := w, K := G₀.sidePower,
      ε := ε, εmin := posMin ε, S0 := s, hC := le_rfl, hP := le_rfl,
      hw := hwidth, hwt := hw2, hK2 := G₀.sidePower_lower, hK4 := G₀.sidePower_upper,
      hεmin := hmin0, hεh := hminh, hε := fun j => ⟨hminle j, (hεold j).trans (heps j)⟩,
      hS0 := hstart, regime := fun u hu => (hs₀ u (hs₀s.trans hu.le)).1 }
  have compatible : BandCompatible H T.S0 :=
    fun sign j hj u hu => bandCompatible_of_const H sign j hj u (hstart.trans_lt hu)
  let E := requestError H H.constant H.polylogPower hC0
  have errorControl : ErrorControl T E := by
    constructor
    · intro u _
      change H.error.value u ≤ H.error.value u + (H.exceptional_error 8).value u +
        gapSum H.constant H.polylogPower t.path u
      linarith [(H.exceptional_error 8).nonnegative u, gapSum_nonneg H.constant H.polylogPower t.path u]
    · intro u _
      change (H.exceptional_error 8).value u ≤ H.error.value u + (H.exceptional_error 8).value u +
        gapSum H.constant H.polylogPower t.path u
      linarith [H.error.nonnegative u, gapSum_nonneg H.constant H.polylogPower t.path u]
    · intro u _ i l hil
      change gapRatio H.constant H.polylogPower (t.path.referenceLog i u - t.path.referenceLog l u) ≤
        H.error.value u + (H.exceptional_error 8).value u + gapSum H.constant H.polylogPower t.path u
      linarith [H.error.nonnegative u, (H.exceptional_error 8).nonnegative u,
        gapRatio_le_gapSum H.constant H.polylogPower t.path u hil]
  let wide : AngularGeometry t.path := T.geometry compatible hsS hpath
    (fun r j hpos _ => (dominanceWeight_dom F r j hpos).trans hwDom) E errorControl
  have wideRoom (sign : Bool) (j : Fin m) :
      wide.room sign j = T.room compatible hsS sign j := rfl
  let c := max (2 * T.Cg) (4 * G₀.constant)
  let p := max 8 G₀.bufferPower
  have hc₂ : 2 * T.Cg ≤ c := le_max_left _ _
  have hc₀ : 4 * G₀.constant ≤ c := le_max_right _ _
  have hCg : 0 < T.Cg := lt_of_lt_of_le (by norm_num) T.Cg_ge.1
  have hCwide : wide.constant ≤ c := by change T.Cg ≤ c; linarith
  have hgood (sign : Bool) (j : Fin m) (u : ℝ) (hu : S < u) :
      (G₀.room sign j).good u ≤ (wide.room sign j).good u ∧
      (ε j = G₀.epsilon j → (G₀.room sign j).good u = (wide.room sign j).good u) := by
    rw [wideRoom sign j, (Setup.room_eq compatible hsS (σ := sign) (j := j) hu.le).2.1]
    have htail := (hs₀ u (hs₀s.trans (hsS.trans hu).le)).2.1
    exact good_old_le_setup T G₀ hd sign j (hsS.trans hu)
      (hsOld.trans_lt (hsS.trans hu)) (htail.trans (by norm_num)) (hεold j)
  have hside (sign : Bool) (j : Fin m) (u : ℝ) (hu : S < u) :
      (wide.room sign j).side u < (G₀.room sign j).side u + (G₀.room sign j).sideWidth u / 2 := by
    rw [wideRoom sign j, (Setup.room_eq compatible hsS (σ := sign) (j := j) hu.le).2.2.1]
    have htail := (hs₀ u (hs₀s.trans (hsS.trans hu).le)).2
    exact setup_side_lt_old T G₀ hd hwOld rfl sign j (hsS.trans hu)
      (hsOld.trans_lt (hsS.trans hu)) htail.1 (hL _ (htail.2 j))
  have hsw (sign : Bool) (j : Fin m) (u : ℝ) (hu : S < u) :
      2 / (c * t.path.rate j u * (1 + t.path.referenceLog j u) ^ p) ≤ (wide.room sign j).sideWidth u := by
    change _ ≤ 1 / (T.Cg * t.path.rate j u * (1 + t.path.referenceLog j u) ^ 8)
    have hr := (T.reg (hsS.trans hu)).rate_pos' j
    have hf : 1 ≤ 1 + t.path.referenceLog j u := by linarith [(T.reg (hsS.trans hu)).f_ge j]
    have hc : 0 < c := by linarith
    have hd₁ : 0 < c * t.path.rate j u * (1 + t.path.referenceLog j u) ^ p := by positivity
    have hd₂ : 0 < T.Cg * t.path.rate j u * (1 + t.path.referenceLog j u) ^ 8 := by positivity
    rw [div_le_div_iff₀ hd₁ hd₂, one_mul]
    calc
      2 * (T.Cg * t.path.rate j u * (1 + t.path.referenceLog j u) ^ 8) =
          (2 * T.Cg) * t.path.rate j u * (1 + t.path.referenceLog j u) ^ 8 := by ring
      _ ≤ c * t.path.rate j u * (1 + t.path.referenceLog j u) ^ 8 := by gcongr
      _ ≤ c * t.path.rate j u * (1 + t.path.referenceLog j u) ^ p :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hf (le_max_left _ _)) (by positivity)
  obtain ⟨G, hGs, hGd, hGw, hGp, hGe, hGc, _, hGj, _, hGb, hGroom, hGcut⟩ :=
    AngularGeometry.exists_cutInside wide G₀ c p (hsOld.trans hsS.le) hεold hCwide hc₀
      (le_max_left _ _) (le_max_right _ _) (fun sign j u hu => (hgood sign j u hu).1) hside hsw
  have hGS : G.commonStart = S := hGs
  refine ⟨G, hGS.symm ▸ (hsFloor.trans hsS.le), hGS.symm ▸ (hsOld.trans hsS.le),
    ?_, ?_, hGj, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hGc]
    linarith [G₀.constant_positive]
  · intro sign j
    rw [hGd]
    rfl
  · rw [hGw]
    exact le_max_left _ _
  · have hp : (8 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (le_max_left 8 G₀.bufferPower)
    rw [hGp, hGb]
    change G₀.sidePower + 2 ≤ (p : ℝ)
    linarith [G₀.sidePower_upper]
  · intro j
    rw [hGe]
    exact ⟨hεnew j, (hεold j).trans (heps j)⟩
  · intro sign j z hz
    obtain ⟨_, _, height, angular⟩ := Setup.room_point compatible hsS ((hGroom sign j).2.1 hz)
    refine ⟨(hGroom sign j).2.2 hz, angular, ?_⟩
    simpa only [signedHeight, abs_mul, abs_lateralSign, one_mul] using height
  · intro sign j u hu
    rw [hGc, hGb]
    exact (hGcut sign j u hu).2
  · intro j hj
    rw [hGe]
    exact hεkeep j hj
  · intro sign j hj u hu
    rw [(hGroom sign j).1]
    exact ((hgood sign j u (hGS ▸ hu)).2 (hεkeep j hj)).symm
  · intro sign j hj z hz
    have hzS : G.commonStart < z.re := by
      have hs := hz.1.1
      rwa [G.common_start] at hs
    have sameGood := ((hgood sign j z.re (hGS ▸ hzS)).2 (hεkeep j hj)).symm
    have width := (hGcut sign j z.re hzS).1
    rw [sameGood, sub_self, add_zero] at width
    refine ⟨(hGroom sign j).2.2 hz.1, ?_⟩
    have height := hz.2
    rw [(hGroom sign j).1, sameGood] at height
    exact height.trans_le width

end Hilbert16.LocalElimination
