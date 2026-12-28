import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.UnitSourceBounds
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.CostLoss
import Hilbert16.CleanRoom.Calculus.CutoffLosses
import Hilbert16.CleanRoom.Calculus.OwnSize
import Hilbert16.CleanRoom.Calculus.PaidBounds
import Hilbert16.CleanRoom.Calculus.PointBounds
import Hilbert16.CleanRoom.Calculus.ScaleLoss
import Hilbert16.CleanRoom.Calculus.ServedTransitions
import Hilbert16.CleanRoom.Calculus.SolvedJoins
import Hilbert16.CleanRoom.Calculus.Targets
/-! # The estimates of a solved member of a list

On one controlled family let the sheets of the graph be read on the bands, and let two adjacent sheets of the graph serve the
requested transitions on the owning fringes, with one more transition of every background at a small budget. Then the solved member
has all estimates at points which its differentiated bounds ask, up to the safe columns, and its transitions with the canonical
truncations.
Source: `03-separation.tex:78–205`; `04-calculus.tex:46–158,280–306,905–1105`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.ScaleLoss

open Filter Set Hilbert16.Blueprint Hilbert16.CleanRoom.JointGrowth Hilbert16.CleanRoom.Series

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {ι : Type}
  {K : PacketCore Tag F n b} {R : PacketRequest m n k b} {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation K (A.test i)}

/-- The pointwise estimates of a scalar, with the collar precision at its
chosen contour. Source: `03-separation.tex:91–205`; `04-calculus.tex:90–158,417–429`. -/
structure MemberBounds (E : ∀ i, PacketEvaluation K (A.test i)) (H : RateThreshold m) (c p : ℝ)
    (joinPrecision : ℝ := p) : Prop where
  coverage : ∀ i (z : ℂ), (A.test i).InWindow H z.re → (A.test i).CoverAt (E i).domain (E i).backgroundRawDomain z
  raw : ∀ i sign (j : Fin m) (α : Space j.val), ∀ z ∈ (A.test i).admittedRegion H sign j .band,
    (A.test i).MainDemandAt R sign ⟨j.castSucc, α⟩ z → PointBound R ((E i).raw sign ⟨j.castSucc, α⟩) z
      (Real.exp (c * ownSize (A.test i) sign j z)) (c * defectSize ((A.test i).geometry.determination sign j) j p z)
  label : ∀ i sign (j : Fin m) (α : Space j.val) l, ∀ z ∈ (A.test i).admittedRegion H sign j .band,
    (A.test i).BackgroundDemandAt R l sign ⟨j.castSucc, α⟩ z → PointBound R ((E i).backgroundRaw l sign ⟨j.castSucc, α⟩) z
      (Real.exp (c * ownSize (A.test i) sign j z)) (c * defectSize ((A.test i).geometry.determination sign j) j p z)
  background : ∀ i sign (j l : Fin m), ∀ z ∈ (A.test i).admittedRegion H sign j .band,
    PointBound R ((E i).background sign j l) z c (c * defectSize ((A.test i).geometry.determination sign j) j p z)
  backgrounds : BackgroundsBounded E H c
  join : ∀ i sign (j : Fin m) (h : j.val + 1 < m) l, ∀ z ∈ ((A.test i).geometry.room sign j).collar,
    H.Ready (A.test i).path z.re → ∀ w : List (ComplexDerivativeSlot (n + k)), w = [] ∨ w ∈ R.derivatives →
      ‖((E i).background sign j l).jet w z - ((E i).background sign ⟨j.val + 1, h⟩ l).jet w z‖ ≤
        c * Real.exp (-joinPrecision * (A.test i).path.joinCost j z.re)
  fringe : ∀ i sign (j : Fin m) (h : j.val + 1 < m) l, ∀ z ∈ ((A.test i).geometry.room sign j).fringe,
    H.Ready (A.test i).path z.re → ‖((E i).background sign j l).jet [] z - ((E i).background sign ⟨j.val + 1, h⟩ l).jet [] z‖ ≤
      c * Real.exp (-p * (((A.test i).geometry.determination sign j).scale j z).re)
  terminal : TerminalBounded E c

theorem PointBound.mono {g : LiftedFunction Tag (n + k)} {D : Set ℂ} {input : ℂ → ComplexSpace (n + k)} {V : LiftedEvaluation g D input}
    {z : ℂ} {size size' mass mass' : ℝ} (h : PointBound R V z size mass) (hs : size ≤ size') (hm : mass ≤ mass') :
    PointBound R V z size' mass' := fun w hw => ⟨(h w hw).1.trans hs, fun e => ((h w hw).2 e).trans hm⟩

theorem defectSize_anti {T : PacketTest F n b R} {sign : Bool} {j : Fin m} {z : ℂ} (hz : z ∈ (T.geometry.room sign j).domain) {p p' : ℝ}
    (le : p' ≤ p) : defectSize (T.geometry.determination sign j) j p z ≤ defectSize (T.geometry.determination sign j) j p' z := by
  refine Finset.sum_le_sum fun x hx => Real.exp_le_exp.mpr ?_
  have := cutoffCost_nonneg T.geometry hz x.1 (mem_admissible.mp hx).cosine
  nlinarith

/-- The estimates hold beyond every stronger threshold, at larger constants and smaller precisions. -/
theorem MemberBounds.monoWithPrecisions {H H' : RateThreshold m} {c c' p p' join join' : ℝ}
    (h : MemberBounds E H c p join) (weaker : ∀ i u, H'.Ready (A.test i).path u → H.Ready (A.test i).path u)
    (c0 : 0 ≤ c) (hc : c ≤ c') (hp : p' ≤ p) (hj : join' ≤ join) : MemberBounds E H' c' p' join' := by
  have move {i : ι} {sign : Bool} {j : Fin m} {z : ℂ} (hz : z ∈ (A.test i).admittedRegion H' sign j .band) :
      z ∈ (A.test i).admittedRegion H sign j .band := ⟨hz.1, hz.2.1, weaker i _ hz.2.2⟩
  have own {i : ι} {sign : Bool} {j : Fin m} {z : ℂ} (hz : z ∈ ((A.test i).geometry.room sign j).domain) : 0 ≤ ownSize (A.test i) sign j z :=
    ((A.test i).geometry.scale_re_positive le_rfl hz).le.trans (scale_le_ownSize _ _ _ _)
  have size {i : ι} {sign : Bool} {j : Fin m} {z : ℂ} (hz : z ∈ ((A.test i).geometry.room sign j).domain) :
      Real.exp (c * ownSize (A.test i) sign j z) ≤ Real.exp (c' * ownSize (A.test i) sign j z) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hc (own hz))
  have mass {i : ι} {sign : Bool} {j : Fin m} {z : ℂ} (hz : z ∈ ((A.test i).geometry.room sign j).domain) :
      c * defectSize ((A.test i).geometry.determination sign j) j p z ≤ c' * defectSize ((A.test i).geometry.determination sign j) j p' z :=
    mul_le_mul hc (defectSize_anti hz hp) (defectSize_nonneg _ _ _ _) (c0.trans hc)
  have decay {rate rate' x : ℝ} (rateLe : rate' ≤ rate) (x0 : 0 ≤ x) :
      c * Real.exp (-rate * x) ≤ c' * Real.exp (-rate' * x) := by
    rw [neg_mul, neg_mul]
    exact mul_le_mul hc (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right rateLe x0)))
      (Real.exp_pos _).le (c0.trans hc)
  exact
  { coverage := fun i z hz => h.coverage i z ⟨hz.1, weaker i _ hz.2⟩
    raw := fun i sign j α z hz demand => (h.raw i sign j α z (move hz) demand).mono (size hz.1.1) (mass hz.1.1)
    label := fun i sign j α l z hz demand => (h.label i sign j α l z (move hz) demand).mono (size hz.1.1) (mass hz.1.1)
    background := fun i sign j l z hz => (h.background i sign j l z (move hz)).mono hc (mass hz.1.1)
    backgrounds := fun i sign j l z hz ready w hw => (h.backgrounds i sign j l z hz (weaker i _ ready) w hw).trans hc
    join := fun i sign j next l z hz ready w hw => (h.join i sign j next l z hz (weaker i _ ready) w hw).trans
      (decay hj (div_nonneg (Real.exp_pos _).le ((A.test i).geometry.rates_positive sign j z.re hz.1.1).le))
    fringe := fun i sign j next l z hz ready => (h.fringe i sign j next l z hz (weaker i _ ready)).trans
      (decay hp ((A.test i).geometry.scale_re_positive le_rfl hz.1).le)
    terminal := fun i sign α top asked sign' j' z room here w hw => (h.terminal i sign α top asked sign' j' z room here w hw).trans hc }

theorem MemberBounds.mono {H H' : RateThreshold m} {c c' p p' : ℝ} (h : MemberBounds E H c p)
    (weaker : ∀ i u, H'.Ready (A.test i).path u → H.Ready (A.test i).path u) (c0 : 0 ≤ c) (hc : c ≤ c') (hp : p' ≤ p) :
    MemberBounds E H' c' p' :=
  h.monoWithPrecisions weaker c0 hc hp hp

/-- With safe columns these are the estimates at points. Source: `03-separation.tex:91–205`; `04-calculus.tex:90–158`. -/
theorem MemberBounds.points {H : RateThreshold m} {c p join : ℝ} (h : MemberBounds E H c p join)
    (common : CommonFar A H) (c0 : 0 < c) (p0 : 0 < p)
    (columns : ∀ i a, (A.test i).geometry.commonStart < a →
      (∀ u ∈ Icc a (a + R.safeIntervalLength), H.Ready (A.test i).path u) →
        ∃ u ∈ Icc a (a + R.safeIntervalLength), SafeColumn (E i) H c u) : PointEstimates A E H c p join where
  common := common
  positive := c0
  precision := p0
  coverage := h.coverage
  raw i sign j α z hz := (h.raw i sign j α z hz.1 hz.2).mono (Real.exp_le_exp.mpr (ownSize_le _ _ _ _ c0.le)) le_rfl
  raw_side i sign j α w hw z hz demand := by
    have := ((h.raw i sign j α z ⟨BandRoom.fringe_subset_belowSide _ hz.1, hz.2⟩ demand) w hw).1
    rwa [ownSize_fringe (A.test i) hz.1] at this
  label i sign j α l z hz demand := (h.label i sign j α l z hz demand).mono (Real.exp_le_exp.mpr (ownSize_le _ _ _ _ c0.le)) le_rfl
  label_side i sign j α l w hw z hz demand := by
    have := ((h.label i sign j α l z ⟨BandRoom.fringe_subset_belowSide _ hz.1, hz.2⟩ demand) w hw).1
    rwa [ownSize_fringe (A.test i) hz.1] at this
  background := h.background
  backgrounds := h.backgrounds
  join := h.join
  fringe := h.fringe
  terminal := h.terminal
  columns := columns

#print axioms MemberBounds.monoWithPrecisions
#print axioms MemberBounds.points

end Hilbert16.CleanRoom.ScaleLoss
