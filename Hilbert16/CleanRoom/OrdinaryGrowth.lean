import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSelect
import Hilbert16.CleanRoom.JetNeighborhood
import Hilbert16.CleanRoom.JetPrefix
import Hilbert16.CleanRoom.JetsAlong
import Hilbert16.CleanRoom.LimitsAlong
import Hilbert16.CleanRoom.PrefixNear
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.RegionDeriv
import Hilbert16.CleanRoom.RegionSelect
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.TrackGrowth
import Hilbert16.CleanRoom.TrackedRegime
import Hilbert16.CleanRoom.TrackingChange
/-! # Growth of the ordinary part of a prefix map

At tracking points the images approach the earlier anchors, whose
ordinary coordinates converge. Thus the positive derivative bounds for
the prefix map extend to order zero on its ordinary part. The free inputs
are excluded from the value bound.
Source: `05-elimination.tex:96–98,120–131,319–332,495–506`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Endpoint

open Filter Set Metric
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m k n : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {J U : Endpoint source}

theorem Earlier.grow_ordinary (h : J.Earlier U)
    {t : ℕ → Space (U.n + U.k)} {s : ℕ → ℕ} (track : Tracks U.anchors.point U.b t s)
    {ρ : ℕ → ℝ} {pw : ℕ} {slice : ℕ → Set (Space (U.n + U.k))}
    (room : RoomIn t ρ pw slice U.field.core.realDomain)
    (unit : ∀ᶠ i in atTop, 0 ≤ ρ i ∧ ρ i ≤ 1) (order : ℕ) (l : Fin J.n) :
    GrowIn t ρ pw slice order 0 (fun _ x => J.inputAt U h x (Fin.castAdd J.k l)) := by
  obtain ⟨c, K, hc, hK, bound⟩ := growDIn_of_tracking track.2.1
    (fun _ _ tr dom => (h.jets_along (track.trans tr) dom order).apply (Fin.castAdd J.k l)) room unit
  obtain ⟨d, hd, domain⟩ := room
  obtain ⟨r, hr, near⟩ := h.near_anchors (ε := 1) one_pos
  let c' := min c (min d (r / 2))
  have hc' : 0 < c' := lt_min hc (lt_min hd (half_pos hr))
  have close : ∀ᶠ i in atTop, dist (t i) (U.anchors.point (s i)) < r / 2 := by
    have e := (track.tendsto_sub U.anchors.ordinary_converges).norm
    rw [norm_zero] at e
    simpa only [dist_eq_norm] using e.eventually (gt_mem_nhds (half_pos hr))
  have lim := (tendsto_pi_nhds.mp J.anchors.ordinary_converges l).comp
    ((indexAt_strictMono h).tendsto_atTop.comp track.1)
  have anchor := Metric.tendsto_nhds.mp lim 1 one_pos
  refine ⟨c', max K (|J.b l| + 2), hc', hK.trans_le (le_max_left _ _), ?_⟩
  filter_upwards [bound, domain, unit, close, track.1.eventually near, anchor]
    with i hi hd' hu ht hn ha x hx
  have pow := pow_nonneg hu.1 pw
  obtain ⟨smooth, jets⟩ := hi _ (mem_region_of_le pow (min_le_left _ _) hx)
  refine ⟨smooth, fun j hj => ?_⟩
  rcases Nat.eq_zero_or_pos j with rfl | pos
  · have mem := hd' (mem_region_of_le pow ((min_le_right _ _).trans (min_le_left _ _)) hx)
    have small : dist x (t i) < r / 2 :=
      calc dist x (t i) < c' * ρ i ^ pw := hx.1
        _ ≤ c' := mul_le_of_le_one_right hc'.le (pow_le_one₀ hu.1 hu.2)
        _ ≤ r / 2 := (min_le_right _ _).trans (min_le_right _ _)
    have dx : dist x (U.anchors.point (s i)) < r :=
      (dist_triangle x (t i) _).trans_lt ((add_lt_add small ht).trans_eq (add_halves r))
    have dy := (dist_le_pi_dist _ _ (Fin.castAdd J.k l)).trans_lt (hn x mem dx)
    have val := (dist_triangle _ _ _).trans_lt (add_lt_add dy ha)
    rw [norm_iteratedFDeriv_zero, pow_zero, mul_one, Real.norm_eq_abs]
    refine le_trans ?_ (le_max_right _ _)
    rw [Real.dist_eq] at val
    have diff := abs_sub_abs_le_abs_sub (J.inputAt U h x (Fin.castAdd J.k l)) (J.b l)
    change |J.inputAt U h x (Fin.castAdd J.k l) - J.b l| < 1 + 1 at val
    linarith
  · exact (jets j pos hj).trans (le_max_left _ _)

theorem Earlier.grow_selected_ordinary (h : J.Earlier U)
    {N K : ℕ} {σ : Fin U.n → Fin N} {τ : Fin U.k → Fin K}
    (hσ : Function.Injective σ) (hτ : Function.Injective τ)
    {k' : ℕ} (freeU : Fin k' → Fin U.k) (freeW : Fin k' → Fin K)
    (same : ∀ j, τ (freeU j) = freeW j)
    {a : ℕ → Space (N + K)} {s : ℕ → ℕ}
    (track : Tracks U.anchors.point U.b (fun i => select σ τ (a i)) s)
    {ρ : ℕ → ℝ} {pw : ℕ}
    (room : RoomIn a ρ pw (frozenSlice freeW a) (select σ τ ⁻¹' U.field.core.realDomain))
    (unit : ∀ᶠ i in atTop, 0 < ρ i ∧ ρ i ≤ 1) (order : ℕ) (l : Fin J.n) :
    GrowIn a ρ pw (frozenSlice freeW a) order 0
      (fun _ x => J.inputAt U h (select σ τ x) (Fin.castAdd J.k l)) := by
  have eq : ∀ᶠ i in atTop, select σ τ (a i) = select σ τ (a i) :=
    Eventually.of_forall fun _ => rfl
  have roomU := RoomIn.of_select hσ hτ freeU freeW same eq room
  have grow := h.grow_ordinary track roomU (unit.mono fun _ hi => ⟨hi.1.le, hi.2⟩) order l
  exact GrowIn.comp_right_d (Φ := fun _ => select σ τ) grow
    (fun j => GrowDIn.of_clm ((ContinuousLinearMap.proj j).comp (select σ τ)))
    (MapsRegions.select_frozen freeU freeW same eq) unit

#print axioms Earlier.grow_ordinary
#print axioms Earlier.grow_selected_ordinary

end Hilbert16.CleanRoom.Endpoint
