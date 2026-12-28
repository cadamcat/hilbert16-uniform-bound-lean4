import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedWeakening
import Hilbert16.Blueprint.FlagCalculus.UnitSourceBounds
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OverlayRefinesRight
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.DisplayedFamilyGrowth
import Hilbert16.OrdinaryPacketPackages.Coordinate.Core
import Hilbert16.OrdinaryPacketPackages.Coordinate.Evaluate
import Hilbert16.OrdinaryPacketPackages.Coordinate.Overlay
import Hilbert16.OrdinaryPacketPackages.Coordinate.Requests
import Hilbert16.OrdinaryPacketPackages.Coordinate.Values
import Hilbert16.OrdinaryPacketPackages.Pending.CoordinateRawJets
import Hilbert16.OrdinaryPacketPackages.Pending.CoordinateValueFacts
import Hilbert16.OrdinaryPacketPackages.RequestRooms
import Hilbert16.PackageProofs.HolomorphicProxies.Top.FirstBandAnalytic
/-! # Request-level growth of the coordinate leaf -/

noncomputable section

namespace Hilbert16.OrdinaryPacketPackages

open Set Filter
open scoped Topology
open Hilbert16.Blueprint
open Hilbert16.Blueprint.Elimination
open Hilbert16.ExponentialMonomial

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Independent jets of the zero function vanish. -/
private theorem coordinateGrowth_jet_const_zero {d : ℕ}
    (word : List (ComplexDerivativeSlot d)) :
    complexIndependentJet word (fun _ : ComplexSpace d => (0 : ℂ)) = 0 := by
  induction word with
  | nil => rfl
  | cons slot rest ih =>
    funext x
    change fderiv ℝ (complexIndependentJet rest (fun _ : ComplexSpace d => (0 : ℂ))) x _ = 0
    rw [ih]
    change fderiv ℝ (fun _ : ComplexSpace d => (0 : ℂ)) x _ = 0
    rw [fderiv_const_apply]
    rfl

/-- A first derivative of a coordinate projection is a constant of norm at most one. -/
private theorem coordinateGrowth_first_jet {d : ℕ} (j : Fin d) (slot : ComplexDerivativeSlot d) :
    ∃ v : ℂ, complexIndependentJet [slot] (fun x : ComplexSpace d => x j) = (fun _ => v) ∧
      ‖v‖ ≤ 1 := by
  let L := (ContinuousLinearMap.proj j : ComplexSpace d →L[ℂ] ℂ).restrictScalars ℝ
  refine ⟨L (Pi.single slot.1 (if slot.2 then Complex.I else 1)), ?_, ?_⟩
  · funext x
    change fderiv ℝ L x _ = _
    rw [L.fderiv]
  · change ‖((Pi.single slot.1 (if slot.2 then Complex.I else (1 : ℂ)) : ComplexSpace d) j)‖ ≤ 1
    classical
    by_cases h : slot.1 = j
    · subst j
      simp only [Pi.single_eq_same]
      cases slot.2 <;> simp
    · simp only [Pi.single_eq_of_ne (Ne.symm h), norm_zero, zero_le_one]

/-- Every nonempty independent jet of a coordinate projection is constant, of norm at most one. -/
private theorem coordinateGrowth_nonempty_jet {d : ℕ} (j : Fin d)
    (word : List (ComplexDerivativeSlot d)) (nonempty : word ≠ []) :
    ∃ v : ℂ, complexIndependentJet word (fun x : ComplexSpace d => x j) = (fun _ => v) ∧
      ‖v‖ ≤ 1 := by
  induction word with
  | nil => exact (nonempty rfl).elim
  | cons slot rest ih =>
    cases rest with
    | nil => exact coordinateGrowth_first_jet j slot
    | cons next tail =>
      obtain ⟨v, hv, _⟩ := ih (by simp)
      refine ⟨0, ?_, by simp⟩
      funext x
      change fderiv ℝ (complexIndependentJet (next :: tail) (fun x : ComplexSpace d => x j)) x _ = 0
      rw [hv, fderiv_const_apply]
      rfl

/-- Coordinate jets are bounded by any upper bound of the value that is at least one. -/
private theorem coordinateGrowth_jet_bound {d : ℕ} (j : Fin d)
    (word : List (ComplexDerivativeSlot d)) (x : ComplexSpace d) (M : ℝ)
    (hM : 1 ≤ M) (hx : ‖x j‖ ≤ M) :
    ‖complexIndependentJet word (fun y : ComplexSpace d => y j) x‖ ≤ M := by
  by_cases hword : word = []
  · simpa only [hword, complexIndependentJet] using hx
  · obtain ⟨v, hv, hnorm⟩ := coordinateGrowth_nonempty_jet j word hword
    rw [hv]
    exact hnorm.trans hM

/-- On a room of a test whose request is refined by a coordinate preparation, the
ordinary input lies in the ball of radius two about the germ, so the coordinate
has modulus at most `|b j| + 2`. -/
private theorem coordinateGrowth_input_coord_le
    {R O : PacketRequest m n k b} (hPO : (coordinatePrepare R).Refines O)
    (T : PacketTest F n b O) {sign : Bool} {i : Fin m} {z : ℂ}
    (hz : z ∈ (T.geometry.room sign i).domain) (j : Fin n) :
    ‖(T.input z) (Fin.castAdd k j)‖ ≤ |b j| + 2 := by
  rcases hPO with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hlarge, _⟩
  have hmem : T.ordinary.value z ∈ (coordinatePrepare R).ordinary.larger :=
    hlarge (T.room_ordinary_range hz).2
  have hball : T.ordinary.value z ∈ Metric.ball (fun t => (b t : ℂ)) (2 * 1) := hmem.2
  have hdist : dist (T.ordinary.value z) (fun t => (b t : ℂ)) < 2 * 1 :=
    Metric.mem_ball.mp hball
  have hcoord : (T.input z) (Fin.castAdd k j) = (T.ordinary.value z) j := by
    simp [PacketTest.input, Fin.append_left]
  rw [hcoord]
  have hdiff : ‖(T.ordinary.value z) j - (b j : ℂ)‖ ≤
      dist (T.ordinary.value z) (fun t => (b t : ℂ)) := by
    rw [dist_eq_norm]
    simpa [Pi.sub_apply] using
      norm_le_pi_norm (T.ordinary.value z - fun t => (b t : ℂ)) j
  have hstrict : ‖(T.ordinary.value z) j‖ < |b j| + 2 := by
    calc ‖(T.ordinary.value z) j‖
        = ‖(b j : ℂ) + ((T.ordinary.value z) j - (b j : ℂ))‖ := by rw [add_sub_cancel]
      _ ≤ ‖(b j : ℂ)‖ + ‖(T.ordinary.value z) j - (b j : ℂ)‖ := norm_add_le _ _
      _ < |b j| + 2 := by
          rw [Complex.norm_real, Real.norm_eq_abs]
          linarith [hdiff.trans_lt hdist]
  exact hstrict.le

/-- Every jet of a coordinate raw, at a room point of a prepared test, has
logarithmic size at most `coordinateGrowthConst b j = log(|b j| + 3)`. -/
private theorem coordinateGrowth_raw_logPlusNorm_le (P : RealPacketField Tag F n b) (j : Fin n)
    {R O : PacketRequest m n k b} (hPO : (coordinatePrepare R).Refines O)
    {T : PacketTest F n b O} (E : PacketEvaluation P.core T)
    (sign : Bool) (α : PacketLabel m) (word : List (ComplexDerivativeSlot (n + k)))
    {sign' : Bool} {i : Fin m} {z : ℂ} (hz : z ∈ (T.geometry.room sign' i).domain) :
    logPlusNorm (((coordinateOverlayEvaluation P j hPO E).raw sign α).jet word z) ≤
      coordinateGrowthConst b j := by
  have hjet : ((coordinateOverlayEvaluation P j hPO E).raw sign α).jet word z =
      complexIndependentJet word (coordinateValue k j α) (T.input z) := rfl
  rw [hjet]
  have hx := coordinateGrowth_input_coord_le hPO T hz j
  have hnorm : ‖complexIndependentJet word (coordinateValue k j α) (T.input z)‖ ≤ |b j| + 2 := by
    by_cases hα : α.2 = 0
    · have hfun : coordinateValue k j α = fun y => y (Fin.castAdd k j) := by
        funext y
        rw [coordinateValue, ite_eq_left hα]
      rw [hfun]
      exact coordinateGrowth_jet_bound (Fin.castAdd k j) word (T.input z) (|b j| + 2)
        (by linarith [abs_nonneg (b j)]) hx
    · have hfun : coordinateValue k j α = fun _ => 0 := by
        funext y
        rw [coordinateValue, ite_eq_right hα]
      rw [hfun, coordinateGrowth_jet_const_zero, Pi.zero_apply, norm_zero]
      exact add_nonneg (abs_nonneg (b j)) (by norm_num)
  unfold logPlusNorm coordinateGrowthConst
  refine Real.log_le_log (lt_max_of_lt_left one_pos) ?_
  exact max_le (by linarith [abs_nonneg (b j)]) (hnorm.trans (by linarith))

/-- A requested background label of `L` is requested by `coordinatePrepare L`:
preparation only appends the transition uses of the coordinate tree. -/
private theorem coordinateGrowth_background_requested {L : PacketRequest m n k b}
    {sign : Bool} {j : Fin m} {α : Space j.val} {l : Fin m}
    (h : RequestedBackgroundLabel L sign j α l) :
    RequestedBackgroundLabel (coordinatePrepare L) sign j α l := by
  rcases h with ⟨u, hu, hs, hn, hl⟩
  exact ⟨u, List.mem_append_left _ hu, hs, hn, hl⟩

/-- Growth transport of the coordinate leaf: on a base family whose prepared
labels grow at `K`, the coordinate raws grow at `coordinateGrowthConst b j`
(their jets are bounded by `|b j| + 2`, and `Re Z_j ≥ 1` past the family's
growth threshold below the side) and the requested background raws at `K`
(they are the base background raws), so all grow at `|K| + coordinateGrowthConst b j`.
Source: 03-separation.tex:93–103; 04-calculus.tex:210–285,288–304. -/
theorem coordinate_growthOfBase (P : RealPacketField Tag F n b) (j : Fin n) :
    PreparedGrowthTransport coordinatePrepare coordinateRefines
      (coordinateOverlayEvaluate P j)
      (fun _ K => |K| + coordinateGrowthConst b j) := by
  intro ι R O hPO A_base E_base L K _ hG
  obtain ⟨H_G, hH_G, g⟩ := hG
  set c : ℝ := coordinateGrowthConst b j
  have hc0 : 0 ≤ c := by
    change 0 ≤ Real.log (|b j| + 3)
    exact Real.log_nonneg (by linarith [abs_nonneg (b j)])
  let A := A_base.weaken
    (PacketRequest.overlay_refines_right ((coordinateRefines R).trans hPO)) rfl
  let H : RateThreshold m := ⟨H_G.comparisons ++ (displayedGrowthThreshold A).comparisons⟩
  have rG : ∀ {Pth : FreePath F} {u : ℝ}, H.Ready Pth u → H_G.Ready Pth u :=
    fun h e he => h e (List.mem_append_left _ he)
  have rD : ∀ {Pth : FreePath F} {u : ℝ}, H.Ready Pth u →
      (displayedGrowthThreshold A).Ready Pth u :=
    fun h e he => h e (List.mem_append_right _ he)
  have hKc : c ≤ |K| + c := le_add_of_nonneg_left (abs_nonneg K)
  have hKc0 : 0 ≤ |K| + c := by linarith [abs_nonneg K, hc0]
  refine ⟨H, ?_, ⟨?_, ?_, ?_, ?_⟩⟩
  · intro e he
    rcases List.mem_append.mp he with he | he
    · exact hH_G e he
    · exact displayedGrowthThreshold_expressions A e he
  · intro i sign band α word _hw z paid
    obtain ⟨⟨hz, _, hr⟩, _⟩ := paid
    have hent := (A.test i).path.enteringExceptional_nonnegative band
    have hone := (displayedGrowth_point A i hz (rD hr)).1
    set S := (((A.test i).geometry.determination sign band).scale band z).re
    have hlog := coordinateGrowth_raw_logPlusNorm_le P j hPO (E_base i) sign
      ⟨band.castSucc, α⟩ word ((A_base.test i).weaken_domain_subset (PacketRequest.overlay_refines_right ((coordinateRefines R).trans hPO)) hz.1)
    refine hlog.trans ?_
    calc c
        ≤ c * S := by nlinarith [hone, hc0]
      _ ≤ (|K| + c) * S := mul_le_mul_of_nonneg_right hKc (by linarith)
      _ ≤ (|K| + c) * S + (|K| + c) * (A.test i).path.enteringExceptional band := by
          linarith [mul_nonneg hKc0 hent]
  · intro i sign band α word _hw z paid _
    obtain ⟨hz, _, hr⟩ := paid
    have hzb := BandRoom.fringe_subset_belowSide _ hz
    have hone := (displayedGrowth_point A i hzb (rD hr)).1
    set S := (((A.test i).geometry.determination sign band).scale band z).re
    have hlog := coordinateGrowth_raw_logPlusNorm_le P j hPO (E_base i) sign
      ⟨band.castSucc, α⟩ word ((A_base.test i).weaken_domain_subset (PacketRequest.overlay_refines_right ((coordinateRefines R).trans hPO)) hz.1)
    refine hlog.trans ?_
    calc c
        ≤ c * S := by nlinarith [hone, hc0]
      _ ≤ (|K| + c) * S := mul_le_mul_of_nonneg_right hKc (by linarith)
  · intro i sign band α l hreq word hw z hz hr demand
    obtain ⟨v, hv, hs, hb, he, ho, hvz⟩ := demand
    have hS := (A.test i).geometry.scale_re_positive le_rfl hz.1
    have hent := (A.test i).path.enteringExceptional_nonnegative band
    have hbase := g.background_raw_growth i sign band α l
      (coordinateGrowth_background_requested hreq) word hw z
      (by change z ∈ (((A_base.test i).weaken (PacketRequest.overlay_refines_right ((coordinateRefines R).trans hPO))).geometry.room sign band).belowSide at hz
          rw [(A_base.test i).weaken_room_of_backstep (PacketRequest.overlay_refines_right ((coordinateRefines R).trans hPO)) rfl] at hz; exact hz) ⟨hr.1,rG hr.2⟩
      ⟨v, List.mem_append_left _ hv, hs, hb, he, ho,
        (A_base.test i).ownerRegion_weaken_subset
          (PacketRequest.overlay_refines_right ((coordinateRefines R).trans hPO)) _ _ _ hvz⟩
    refine hbase.trans ?_
    set S := (((A.test i).geometry.determination sign band).scale band z).re
    calc K * S + K * (A.test i).path.enteringExceptional band
        ≤ |K| * S + |K| * (A.test i).path.enteringExceptional band := by
          exact add_le_add (mul_le_mul_of_nonneg_right (le_abs_self K) hS.le)
            (mul_le_mul_of_nonneg_right (le_abs_self K) hent)
      _ ≤ (|K| + c) * S + (|K| + c) * (A.test i).path.enteringExceptional band := by
          exact add_le_add (mul_le_mul_of_nonneg_right (by linarith [hc0]) hS.le)
            (mul_le_mul_of_nonneg_right (by linarith [hc0]) hent)
  · intro i sign band α l hreq word hw z hz hr demand
    obtain ⟨v, hv, hs, hb, he, ho, hvz⟩ := demand
    have hS := (A.test i).geometry.scale_re_positive le_rfl hz.1
    have hbase := g.background_raw_side i sign band α l
      (coordinateGrowth_background_requested hreq) word hw z
      (by change z ∈ (((A_base.test i).weaken (PacketRequest.overlay_refines_right ((coordinateRefines R).trans hPO))).geometry.room sign band).fringe at hz
          rw [(A_base.test i).weaken_room_of_backstep (PacketRequest.overlay_refines_right ((coordinateRefines R).trans hPO)) rfl] at hz; exact hz) ⟨hr.1,rG hr.2⟩
      ⟨v, List.mem_append_left _ hv, hs, hb, he, ho,
        (A_base.test i).ownerRegion_weaken_subset
          (PacketRequest.overlay_refines_right ((coordinateRefines R).trans hPO)) _ _ _ hvz⟩
    refine hbase.trans ?_
    set S := (((A.test i).geometry.determination sign band).scale band z).re
    calc K * S ≤ |K| * S := mul_le_mul_of_nonneg_right (le_abs_self K) hS.le
      _ ≤ (|K| + c) * S := mul_le_mul_of_nonneg_right (by linarith [hc0]) hS.le

end Hilbert16.OrdinaryPacketPackages
