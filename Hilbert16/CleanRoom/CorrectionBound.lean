import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaResult
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HistoryGrowth
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.LowerTransfer
import Hilbert16.CleanRoom.ReciprocalGrowth
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.RegionInside
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.RoomRestrict
import Hilbert16.CleanRoom.RoomSlices
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.TrackGrowth
import Hilbert16.CleanRoom.TrackingPartials
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # A corrected divisor on the independent balls

The unit has constant limiting germ one and bounded derivatives
on a smaller room. It stays separated from zero on every sufficiently
small cut power ball. Its product with a current monomial therefore
inherits the lower estimate at a cost of one power.
Source: `05-elimination.tex:264–281,283–317,319–332`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m k n pw B cnt : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {E : Endpoint source}
  {G : PacketFormula (E.d + 1) E.n E.m E.k}
  {ρ : ℕ → ℝ} {free : Fin cnt → Fin E.k}

theorem Correction.tendsto_one (test : Correction E (some G)) :
    Tendsto (E.history.value G ∘ E.anchors.point) atTop (𝓝 1) := by
  obtain ⟨g, eq, _, ok, pos, one⟩ := test
  obtain rfl := eq_of_heq eq
  refine E.history.tendsto_coefficient_tracking g ok pos (L := fun _ => 1) analyticAt_const ?_
    (Tracks.self tendsto_id E.anchors.ordinary_converges)
    (Eventually.of_forall E.anchors.admissible)
  rw [one]
  apply Subtype.ext
  apply Germ.coe_eq.mpr
  exact Eventually.of_forall fun _ => Complex.ofReal_one.symm

theorem Correction.room_bound (test : Correction E (some G)) (power : 1 ≤ pw)
    (lim : Tendsto ρ atTop (𝓝 0)) (units : ∀ᶠ i in atTop, 0 < ρ i ∧ ρ i ≤ 1)
    (room : RoomIn E.anchors.point ρ pw (frozenSlice free E.anchors.point) E.field.core.realDomain) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in atTop, ∀ x ∈ region E.anchors.point ρ pw
      (frozenSlice free E.anchors.point) c i, 1 / 2 ≤ E.history.value G x ∧ E.history.value G x ≤ 2 := by
  have limit := test.tendsto_one
  obtain ⟨g, eq, _, ok, pos, _⟩ := test
  obtain rfl := eq_of_heq eq
  have cut := (E.history.packet_result g (Option.some_get ok).symm).1
  have sub := RoomIn.of_restriction cut E.anchors room (units.mono fun _ h => ⟨h.1.le, h.2⟩)
  have grow := E.history.growIn_value g ok pos 1 lim (units.mono fun _ h => h.1)
    (frozenSlice free E.anchors.point) sub
  let Φ := fun (_ : ℕ) (x : Space (E.n + E.k)) (_ : Fin 1) => E.history.value g x
  have lim' : Tendsto (fun i => Φ i (E.anchors.point i)) atTop (𝓝 fun _ => (1 : ℝ)) :=
    tendsto_pi_nhds.mpr fun _ => limit
  obtain ⟨c, hc, bound⟩ := ball_of_limit (Φ := Φ) (fun _ => grow) (frozenSlice_convex _ _)
    (Eventually.of_forall (frozenSlice_anchor _ _)) lim' power lim units (by norm_num : (0 : ℝ) < 1 / 2)
  refine ⟨c, hc, ?_⟩
  filter_upwards [bound] with i hi x hx
  have h := (dist_le_pi_dist _ _ (0 : Fin 1)).trans_lt (mem_ball.mp (hi x hx))
  rw [Real.dist_eq, abs_lt] at h
  change -(1 / 2 : ℝ) < E.history.value g x - 1 ∧ E.history.value g x - 1 < 1 / 2 at h
  constructor <;> linarith

theorem Correction.lower (test : Correction E (some G)) (power : 1 ≤ pw)
    (lim : Tendsto ρ atTop (𝓝 0)) (units : ∀ᶠ i in atTop, 0 < ρ i ∧ ρ i ≤ 1)
    (room : RoomIn E.anchors.point ρ pw (frozenSlice free E.anchors.point) E.field.core.realDomain)
    {f d : Space (E.n + E.k) → ℝ}
    (low : LowerIn E.anchors.point ρ pw (frozenSlice free E.anchors.point) B (fun _ => d))
    (eq : ∀ x ∈ E.field.core.realDomain, E.history.value G x = f x / d x) :
    LowerIn E.anchors.point ρ pw (frozenSlice free E.anchors.point) (B + 1) (fun _ => f) := by
  obtain ⟨c, hc, bound⟩ := test.room_bound power lim units room
  obtain ⟨u, hu, inside⟩ := room
  obtain ⟨v, hv, lower⟩ := low
  refine ⟨min c (min u v), lt_min hc (lt_min hu hv), ?_⟩
  filter_upwards [units, bound, inside, lower,
    lim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with i hi hb hd hl hs x hx
  have scale := pow_nonneg hi.1.le pw
  have h₁ := (hb _ (mem_region_of_le scale (min_le_left _ _) hx)).1
  have sub := mem_region_of_le scale (min_le_right _ _) hx
  have h₂ := hl x (mem_region_of_le scale (min_le_right _ _) sub)
  have nz := abs_pos.mp ((pow_pos hi.1 B).trans_le h₂)
  have he := eq x (hd (mem_region_of_le scale (min_le_left _ _) sub))
  have read : f x = d x * E.history.value G x := by rw [he, mul_div_cancel₀ _ nz]
  rw [pow_succ, read, abs_mul]
  exact mul_le_mul h₂ (hs.le.trans (h₁.trans (le_abs_self _))) hi.1.le (abs_nonneg _)

#print axioms Correction.tendsto_one
#print axioms Correction.room_bound
#print axioms Correction.lower

end Hilbert16.CleanRoom
