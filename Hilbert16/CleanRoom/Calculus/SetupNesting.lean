import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.CleanRoom.Calculus.BandEstimates
import Hilbert16.CleanRoom.Calculus.ColumnContours
import Hilbert16.CleanRoom.Calculus.NestedContours
import Hilbert16.PackageProofs.RetainedContours.Construction.Geometry
import Hilbert16.PackageProofs.RetainedContours.Construction.GeometryPrelude
import Hilbert16.PackageProofs.RetainedContours.Construction.Nesting
import Hilbert16.PackageProofs.RetainedContours.Construction.Regime
import Hilbert16.PackageProofs.RetainedContours.Construction.RoomEstPart1
import Hilbert16.PackageProofs.RetainedContours.Construction.RoomPart1
import Hilbert16.PackageProofs.RetainedContours.Construction.Rooms
/-! # The rooms of a contour setup inside those of a wider geometry

A setup with smaller join angles and a smaller side power has its working room of a column inside the room of a wider
geometry, with the previous good contour below and the side above, when the determinations are close there.
Source: `02-flags.tex:581–634,659–697,729–774`; `03-separation.tex:114–147`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.PackageProofs.RetainedContours
open scoped Topology

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}

/-- The same request with other join angles and another side power. -/
def ContourSettings.widen (c : ContourSettings m) (join : Fin m → ℝ) (power : ℝ) (low : 2 ≤ power) (high : power ≤ 4)
    (joins : ∀ j, c.least ≤ join j ∧ 4 * join j * c.least ≤ 1) : ContourSettings m where
  constant := c.constant
  polylog := c.polylog
  weight := c.weight
  power := power
  join := join
  least := c.least
  weight_large := c.weight_large
  power_lower := low
  power_upper := high
  least_positive := c.least_positive
  least_small := c.least_small
  joins := joins

/-- The working room of a setup at a far column lies between the previous good contour and the side of a wider geometry.
Source: `02-flags.tex:581–634,659–697,729–774`; `03-separation.tex:114–147`. -/
theorem setup_nested {D : Bool → Fin m → BandDetermination P} {N : ℕ} {start : ℝ} {H : PathEstimates P D N 4 start}
    (T : Setup H) (compatible : BandCompatible H T.S0) (pathStart : P.start ≤ T.S0)
    (dominance : ∀ r j, 0 < F.coefficient r j → (∀ l, l < j → F.coefficient r l = 0) →
      2 + (∑ l, |F.coefficient r l|) / F.coefficient r j ≤ T.w)
    (E : VanishingModulus) (control : ErrorControl T E) (G : AngularGeometry P) {u : ℝ} (hu : T.S0 < u)
    (lateG : G.commonStart < u) (errE : E.value u ≤ 1 / 100) (errG : G.error.value u ≤ 1 / 100)
    (weight : T.w = G.sideWeight) {upper : ℝ} (power : upper ≤ G.sidePower) (less : T.K < upper)
    (large : ∀ l, sideFloor m T.w T.K upper ≤ P.referenceLog l u) (join : ∀ p, 2 * T.ε p ≤ G.epsilon p)
    (closeSide : ∀ s l i, l ≤ i → ‖(D s l).logarithm i (atHeight s u ((G.room s l).side u)) -
      (G.determination s l).logarithm i (atHeight s u ((G.room s l).side u))‖ ≤
        sideTolerance m T.w / (1 + P.referenceLog l u) ^ 6)
    (closeGood : ∀ s p, ‖(D s p).logarithm p (atHeight s u ((G.room s p).good u)) -
      (G.determination s p).logarithm p (atHeight s u ((G.room s p).good u))‖ ≤ G.epsilon p / (8 * P.rate p u)) :
    (∀ s p, (G.room s p).good u ≤ T.good s p u - T.cw p u) ∧
      ∀ s p, T.side s p u + 2 * T.sw p u ≤ (G.room s p).side u := by
  refine ⟨fun s p => good_nested G T lateG hu errG s p (join p) (closeGood s p), ?_⟩
  have reach : T.S0 < (T.S0 + u) / 2 ∧ (T.S0 + u) / 2 < u := by constructor <;> linarith
  let Q : AngularGeometry P := T.geometry compatible reach.1 (pathStart.trans reach.1.le) dominance E control
  have value (s : Bool) (l : Fin m) := T.room_eq compatible reach.1 (σ := s) (j := l) reach.2.le
  have side (s : Bool) (l : Fin m) : (Q.room s l).side u = T.side s l u := (value s l).2.2.1
  have top (s : Bool) (l : Fin m) : (Q.room s l).upper u = T.upr s l u := (value s l).2.2.2
  have w0 : 0 ≤ T.w := by linarith [T.hwt]
  have h := AngularGeometry.sides_nested G Q (w := T.w) (lower := T.K) (upper := upper) lateG reach.2 errG errE w0
    weight weight.ge rfl power less (by change 1 ≤ T.Cg; linarith [T.Cg_ge4]) rfl
    (fun s l => by
      change T.sw l u ≤ 2 / (T.Cg * P.rate l u * (1 + P.referenceLog l u) ^ 8)
      have rate := (T.reg hu).rate_pos' l
      have log := (T.reg hu).f_ge l
      have constant := T.Cg_ge4
      exact div_le_div_of_nonneg_right (by norm_num) (by positivity))
    (fun s l => by
      rw [side, top]
      change T.side s l u + 2 * T.sw l u < T.upr s l u
      have h₁ := setup_upper_room T s l hu
      have h₂ := (T.side_spec s l hu).2.1
      linarith)
    large (fun l r hr => (T.reg hu).ref_le hr) closeSide
  intro s p
  have h' := h s p
  rwa [side] at h'

/-- The part of a band of a geometry which is used for the sheets of the band. The first band reaches down to the side of
its counterpart on the other side of the real ray. Source: `02-flags.tex:581–634`; `03-separation.tex:114–147,276–277`. -/
def bandLow (G : AngularGeometry P) (sign : Bool) (j : Fin m) (u : ℝ) : ℝ :=
  if j.val = 0 then -(G.room (!sign) j).side u else (G.room sign j).lower u

theorem bandLow_continuous (G : AngularGeometry P) (sign : Bool) (j : Fin m) : Continuous (bandLow G sign j) := by
  unfold bandLow
  by_cases h : j.val = 0
  · simp only [h, if_true]
    exact (G.room (!sign) j).continuous_side.neg
  · simp only [h, if_false]
    exact (G.room sign j).continuous_lower

/-- The points of a band beyond a start. -/
def bandRegion (G : AngularGeometry P) (start : ℝ) (sign : Bool) (j : Fin m) : Set ℂ :=
  {z | start < z.re ∧ bandLow G sign j z.re < signedHeight sign z ∧ signedHeight sign z < (G.room sign j).side z.re}

theorem signedHeight_continuous (sign : Bool) : Continuous (signedHeight sign) :=
  continuous_const.mul Complex.continuous_im

theorem bandRegion_open (G : AngularGeometry P) (start : ℝ) (sign : Bool) (j : Fin m) :
    IsOpen (bandRegion G start sign j) :=
  (isOpen_lt continuous_const Complex.continuous_re).inter
    ((isOpen_lt ((bandLow_continuous G sign j).comp Complex.continuous_re) (signedHeight_continuous sign)).inter
      (isOpen_lt (signedHeight_continuous sign) ((G.room sign j).continuous_side.comp Complex.continuous_re)))

/-- The points of a band on or above the real ray lie in its room. -/
theorem bandRegion_room {G : AngularGeometry P} {start : ℝ} (late : G.commonStart ≤ start) {sign : Bool} {j : Fin m} {z : ℂ}
    (hz : z ∈ bandRegion G start sign j) (up : 0 ≤ signedHeight sign z) : z ∈ (G.room sign j).domain := by
  obtain ⟨past, low, high⟩ := hz
  have started : (G.room sign j).start < z.re := by rw [G.common_start]; exact late.trans_lt past
  have order := (G.room sign j).ordered z.re started
  have width := (G.room sign j).side_positive z.re started
  refine ⟨started, ?_, by linarith [order.2.2]⟩
  by_cases h : j.val = 0
  · have ray := (G.root_ray j h sign z.re started).2.1
    have zero : signedHeight sign ((z.re : ℝ) : ℂ) = 0 := by simp [signedHeight]
    rw [zero, Complex.ofReal_re] at ray
    exact ray.trans_le up
  · simpa only [bandLow, h, if_false] using low

/-- The restriction of a determination to a smaller open set. -/
def BandDetermination.cutTo (S : BandDetermination P) {U : Set ℂ} (opened : IsOpen U) : BandDetermination P where
  domain := S.domain ∩ U
  domain_open := S.domain_open.inter opened
  background := S.background
  background_smooth := S.background_smooth.mono inter_subset_left
  logarithm := S.logarithm
  logarithm_smooth i := (S.logarithm_smooth i).mono inter_subset_left
  free_identity z hz := S.free_identity z hz.1
  dependency_identity z hz := S.dependency_identity z hz.1

#print axioms setup_nested
#print axioms bandRegion_room

end Hilbert16.CleanRoom
