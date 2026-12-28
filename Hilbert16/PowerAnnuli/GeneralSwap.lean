import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Cases.ScalarSubarc
import Hilbert16.Blueprint.Terminal.Cases.TerminalPieceCatalog
import Hilbert16.Blueprint.Terminal.Presentations
import Hilbert16.Blueprint.Terminal.Smallness.FitsFrame
import Hilbert16.Blueprint.Terminal.Smallness.TerminalAnalyticFrame
import Hilbert16.Challenge
import Hilbert16.Preparation.Statements
import Hilbert16.TerminalAnnuli.AnnulusData
import Hilbert16.TerminalAnnuli.L3Cell
import Hilbert16.TerminalAnnuli.SwapData
import Hilbert16.TerminalAnnuli.SwapPiece
/-!
# Exchanging clock and state of an annulus with an integral time power

On a piece whose scalar field does not vanish, the state moves strictly
monotonically along every trajectory, so the same region with the two chart
coordinates exchanged is again a prepared scalar piece. Its clock is the old
state, its state the old clock, and its scalar field is the product of the
two coordinates over the old scalar field.

For annulus data `Du = A τ^k u^m F(X)` with an integral time power `k`, the
exchanged piece carries annulus data `Dτ = A⁻¹ u^(1-m) τ^(1-k) F(X)⁻¹`: the
profiles keep their values with exchanged powers and the inverse factor has
local rooms around the actual ordinary centers.
Source: 10-terminal.tex:404–406,424–428 (inverting the transverse field).
-/

noncomputable section

namespace Hilbert16.PowerAnnuli

open Set Metric Hilbert16.Blueprint Hilbert16.TerminalAnnuli

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

section Piece

variable (P : ScalarIdentityPiece A)

/-- The state velocity of a piece: clock velocity times scalar over clock. -/
def stateVelocity (x : Space (a + 2)) : ℝ :=
  P.clockVelocity x * P.scalar (fun j => x (Fin.castAdd 2 j)) (P.coordinate x) /
    (P.coordinate x).1

/-- The scalar field of the exchanged piece. -/
def exchangedScalar (p : Space a) (w : Plane) : ℝ :=
  w.1 * w.2 / P.scalar p (w.2, w.1)

theorem fin_append_param (p : Space a) (z : Plane) :
    (fun j => (Fin.append p (planeCoordinates z) : Space (a + 2)) (Fin.castAdd 2 j)) = p := by
  funext j; simp

/-- The state derivative along the field is the state velocity. -/
theorem stateVelocity_eq (p : Space a) (z : Plane)
    (hx : Fin.append p (planeCoordinates z) ∈ P.region) :
    stateVelocity P (Fin.append p (planeCoordinates z)) =
      fderiv ℝ (fun w : Plane => (P.coordinate (Fin.append p (planeCoordinates w))).2) z
        ((A.field p).toFun z) := by
  have hτ : 0 < (P.coordinate (Fin.append p (planeCoordinates z))).1 :=
    P.positive_clock _ hx
  have hfi := P.field_identity p z hx
  simp only at hfi
  unfold stateVelocity
  rw [fin_append_param, div_eq_iff hτ.ne']
  linear_combination -hfi

/-- The piece with clock and state exchanged, for a nonvanishing scalar field. -/
def exchangedPiece
    (hne : ∀ x ∈ P.region, P.scalar (fun j => x (Fin.castAdd 2 j)) (P.coordinate x) ≠ 0)
    (hpos : ∀ x ∈ P.region, 0 < (P.coordinate x).2) : ScalarIdentityPiece A where
  region := P.region
  region_fiber_open := P.region_fiber_open
  region_definable := P.region_definable
  coordinate := fun x => ((P.coordinate x).2, (P.coordinate x).1)
  coordinate_analytic := by
    intro p z hz
    have h := P.coordinate_analytic p z hz
    exact (analyticAt_snd.comp h).prod (analyticAt_fst.comp h)
  coordinate_definable := by
    intro j
    fin_cases j
    · have h := P.coordinate_definable 1
      simp only [Fin.isValue, one_ne_zero, ite_false] at h
      simpa using h
    · have h := P.coordinate_definable 0
      simp only [Fin.isValue, ite_true] at h
      simpa using h
  chart_regular := by
    intro p z hz
    have hg := (P.coordinate_analytic p z hz).differentiableAt.hasFDerivAt
    have hcomp := planeSwapL.hasFDerivAt.comp z hg
    have e : (fun w : Plane => ((P.coordinate (Fin.append p (planeCoordinates w))).2,
        (P.coordinate (Fin.append p (planeCoordinates w))).1)) =
        planeSwapL ∘ (fun w : Plane => P.coordinate (Fin.append p (planeCoordinates w))) := by
      funext w; rfl
    rw [e, hcomp.fderiv]
    exact planeSwapL_bijective.comp (P.chart_regular p z hz)
  chart_injective := by
    intro p z hz z' hz' h
    apply P.chart_injective p hz hz'
    simp only [Prod.mk.injEq] at h
    exact Prod.ext h.2 h.1
  positive_clock := hpos
  scalar := exchangedScalar P
  clockVelocity := stateVelocity P
  clock_velocity := fun p z hx => stateVelocity_eq P p z hx
  clock_nonzero := by
    intro x hx
    unfold stateVelocity
    exact div_ne_zero (mul_ne_zero (P.clock_nonzero x hx) (hne x hx))
      (P.positive_clock x hx).ne'
  field_identity := by
    intro p z hx
    simp only
    rw [← P.clock_velocity p z hx]
    have h1 := hne _ hx
    rw [fin_append_param] at h1
    have h5 := (P.positive_clock _ hx).ne'
    unfold stateVelocity exchangedScalar
    rw [fin_append_param]
    field_simp

theorem exchangedPiece_region
    (hne : ∀ x ∈ P.region, P.scalar (fun j => x (Fin.castAdd 2 j)) (P.coordinate x) ≠ 0)
    (hpos : ∀ x ∈ P.region, 0 < (P.coordinate x).2) :
    (exchangedPiece P hne hpos).region = P.region := rfl

theorem exchangedPiece_coordinate
    (hne : ∀ x ∈ P.region, P.scalar (fun j => x (Fin.castAdd 2 j)) (P.coordinate x) ≠ 0)
    (hpos : ∀ x ∈ P.region, 0 < (P.coordinate x).2) (x : Space (a + 2)) :
    (exchangedPiece P hne hpos).coordinate x = ((P.coordinate x).2, (P.coordinate x).1) := rfl

end Piece

section Data

variable {P : ScalarIdentityPiece A} {ε : ℝ}

/-- The scalar field of annulus data does not vanish (for a tolerance at most
one half). -/
theorem data_scalar_ne (N : AnnulusData P ε) (hε : ε ≤ 1 / 2) (x : Space (a + 2))
    (hx : x ∈ P.region) :
    P.scalar (fun j => x (Fin.castAdd 2 j)) (P.coordinate x) ≠ 0 := by
  have hid := N.identity x hx
  simp only at hid
  rw [Prod.mk.eta] at hid
  rw [hid]
  have hA := N.amplitude_nonzero x hx
  have hτ := P.positive_clock x hx
  have hu := N.positive_state x hx
  have hF := actualFactor_pos N hε x hx
  unfold actualFactor at hF
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero hA ?_) ?_) (by linarith)
  · exact (Real.rpow_pos_of_pos hτ _).ne'
  · exact (zpow_pos hu _).ne'

/-- The exchanged piece of annulus data. -/
def dataSwapPiece (N : AnnulusData P ε) (hε : ε ≤ 1 / 2) : ScalarIdentityPiece A :=
  exchangedPiece P (data_scalar_ne N hε) N.positive_state

/-- Algebra of the exchanged scalar field. -/
theorem swap_alg (A τ u Fv : ℝ) (k m : ℤ) (hA : A ≠ 0) (hτ : 0 < τ) (hu : 0 < u)
    (hF : 0 < Fv) :
    u * τ / (A * τ ^ k * u ^ m * Fv) = A⁻¹ * u ^ (1 - m) * τ ^ (1 - k) * Fv⁻¹ := by
  have hτk : τ ^ k ≠ 0 := (zpow_pos hτ _).ne'
  have hum : u ^ m ≠ 0 := (zpow_pos hu _).ne'
  have z1 : τ ^ (1 - k) * τ ^ k = τ := by
    rw [← zpow_add₀ hτ.ne']; simp
  have z2 : u ^ (1 - m) * u ^ m = u := by
    rw [← zpow_add₀ hu.ne']; simp
  calc u * τ / (A * τ ^ k * u ^ m * Fv)
      = (u ^ (1 - m) * u ^ m) * (τ ^ (1 - k) * τ ^ k) / (A * τ ^ k * u ^ m * Fv) := by
        rw [z1, z2]
    _ = A⁻¹ * u ^ (1 - m) * τ ^ (1 - k) * Fv⁻¹ := by
        field_simp

set_option maxHeartbeats 1000000 in
/-- Annulus data with an integral time power `k`, after exchanging clock and
state: time power `1 - m`, state power `1 - k`, inverted amplitude and
factor, exchanged profile powers. -/
def dataSwap (N : AnnulusData P ε) (k : ℤ) (hk : N.clockPower = k) (hε : ε ≤ 1 / 2)
    (hερ : ε < swapRadius N) :
    AnnulusData (dataSwapPiece N hε) (2 * ε) where
  profiles := swapProfiles N.profiles
  factor := swapFactor N
  amplitude := fun p => (N.amplitude p)⁻¹
  clockPower := ((1 - N.statePower : ℤ) : ℚ)
  statePower := 1 - k
  amplitude_nonzero := fun x hx => inv_ne_zero (N.amplitude_nonzero x hx)
  positive_state := fun x hx => P.positive_clock x hx
  normalized := by
    intro x hx
    show ((N.factor.field.value (complexify (Fin.append (Fin.append
      (N.factor.ordinary (fun j => x (Fin.castAdd 2 j))) (0 : Space N.profiles.count))
        (fun _ : Fin 1 => (0 : ℝ)))))⁻¹).re = 1
    have h := center_value_one N x hx
    unfold cellCenter at h
    rw [h, inv_one, Complex.one_re]
  room := by
    intro x hx w hw
    have hR := N.factor.radius_positive
    have hρ1 : swapRadius N ≤ N.factor.radius / 4 := min_le_left _ _
    refine ⟨N.room x hx ?_, ?_⟩
    · have hw' : dist w (cellCenter (r := N.profiles.count)
          (N.factor.ordinary (fun j => x (Fin.castAdd 2 j)))) < 2 * swapRadius N := hw
      exact Metric.mem_ball.mpr (lt_of_lt_of_le hw' (by linarith))
    · show N.factor.field.value w ∈ ball (1 : ℂ) (1 / 2)
      exact Metric.mem_ball.mpr (by rw [dist_eq_norm]; exact near_center N x hx w hw)
  ordinary_bound := N.ordinary_bound
  bounds := by
    intro x hx
    obtain ⟨hX, -, h3⟩ := N.bounds x hx
    have hε0 : 0 ≤ ε := by
      have h4 := abs_nonneg (actualFactor N x - 1)
      unfold actualFactor at h4
      linarith
    have hval : (swapProfiles N.profiles).value (fun j => x (Fin.castAdd 2 j))
        ((dataSwapPiece N hε).coordinate x).1 ((dataSwapPiece N hε).coordinate x).2 =
        N.profiles.value (fun j => x (Fin.castAdd 2 j)) (P.coordinate x).1
          (P.coordinate x).2 :=
      swapProfiles_value N.profiles _ _ _
    refine ⟨?_, ?_, ?_⟩
    · intro j
      show |(swapProfiles N.profiles).value (fun j => x (Fin.castAdd 2 j))
        ((dataSwapPiece N hε).coordinate x).1 ((dataSwapPiece N hε).coordinate x).2 j| <
          2 * ε
      rw [hval]
      have := hX j
      linarith [abs_nonneg (N.profiles.value (fun j => x (Fin.castAdd 2 j))
        (P.coordinate x).1 (P.coordinate x).2 j)]
    · show complexify ((swapFactor N).arguments (fun j => x (Fin.castAdd 2 j))
        ((swapProfiles N.profiles).value (fun j => x (Fin.castAdd 2 j))
          ((dataSwapPiece N hε).coordinate x).1 ((dataSwapPiece N hε).coordinate x).2) 0) ∈
        ball (cellCenter (r := N.profiles.count) (N.factor.ordinary
          (fun j => x (Fin.castAdd 2 j)))) (swapRadius N)
      rw [hval]
      exact Metric.mem_ball.mpr
        (lt_of_le_of_lt (args_near_center _ _ ε hε0 fun j => (hX j).le) hερ)
    · show |((N.factor.field.value (complexify ((swapFactor N).arguments
          (fun j => x (Fin.castAdd 2 j))
        ((swapProfiles N.profiles).value (fun j => x (Fin.castAdd 2 j))
          ((dataSwapPiece N hε).coordinate x).1
            ((dataSwapPiece N hε).coordinate x).2) 0)))⁻¹).re - 1| < 2 * ε
      rw [hval]
      have hreal := actual_value_real N x hx
      have hpos := actualFactor_pos N hε x hx
      have e : (N.factor.field.value (complexify ((swapFactor N).arguments
          (fun j => x (Fin.castAdd 2 j))
          (N.profiles.value (fun j => x (Fin.castAdd 2 j)) (P.coordinate x).1
            (P.coordinate x).2) 0)))⁻¹.re = (actualFactor N x)⁻¹ := by
        have : (swapFactor N).arguments (fun j => x (Fin.castAdd 2 j))
            (N.profiles.value (fun j => x (Fin.castAdd 2 j)) (P.coordinate x).1
              (P.coordinate x).2) 0 = N.factor.arguments (fun j => x (Fin.castAdd 2 j))
            (N.profiles.value (fun j => x (Fin.castAdd 2 j)) (P.coordinate x).1
              (P.coordinate x).2) 0 := rfl
        rw [this, hreal, ← Complex.ofReal_inv, Complex.ofReal_re]
      rw [e]
      have h3' : |actualFactor N x - 1| < ε := h3
      have hne : actualFactor N x ≠ 0 := by linarith
      have e2 : (actualFactor N x)⁻¹ - 1 = (1 - actualFactor N x) / actualFactor N x := by
        field_simp
      rw [e2, abs_div, abs_of_pos (show (0 : ℝ) < actualFactor N x by linarith), abs_sub_comm,
        div_lt_iff₀ (by linarith)]
      have := abs_nonneg (actualFactor N x - 1)
      nlinarith
  identity := by
    intro x hx
    show exchangedScalar P (fun j => x (Fin.castAdd 2 j))
        ((P.coordinate x).2, (P.coordinate x).1) =
      (N.amplitude (fun j => x (Fin.castAdd 2 j)))⁻¹ *
        Real.rpow (P.coordinate x).2 ((((1 - N.statePower : ℤ) : ℚ)) : ℝ) *
        (P.coordinate x).1 ^ (1 - k) *
        ((N.factor.field.value (complexify ((swapFactor N).arguments
          (fun j => x (Fin.castAdd 2 j))
          ((swapProfiles N.profiles).value (fun j => x (Fin.castAdd 2 j))
            (P.coordinate x).2 (P.coordinate x).1) 0)))⁻¹).re
    rw [swapProfiles_value]
    have hreal := actual_value_real N x hx
    have hpos := actualFactor_pos N hε x hx
    have e : (N.factor.field.value (complexify ((swapFactor N).arguments
        (fun j => x (Fin.castAdd 2 j))
        (N.profiles.value (fun j => x (Fin.castAdd 2 j)) (P.coordinate x).1
          (P.coordinate x).2) 0)))⁻¹.re = (actualFactor N x)⁻¹ := by
      have : (swapFactor N).arguments (fun j => x (Fin.castAdd 2 j))
          (N.profiles.value (fun j => x (Fin.castAdd 2 j)) (P.coordinate x).1
            (P.coordinate x).2) 0 = N.factor.arguments (fun j => x (Fin.castAdd 2 j))
          (N.profiles.value (fun j => x (Fin.castAdd 2 j)) (P.coordinate x).1
            (P.coordinate x).2) 0 := rfl
      rw [this, hreal, ← Complex.ofReal_inv, Complex.ofReal_re]
    rw [e]
    unfold exchangedScalar
    have hid := N.identity x hx
    simp only at hid
    rw [Prod.mk.eta] at hid
    simp only
    rw [hid, hk]
    have hτ := P.positive_clock x hx
    have hu := N.positive_state x hx
    have e1 : Real.rpow (P.coordinate x).1 (((k : ℚ)) : ℝ) = (P.coordinate x).1 ^ k := by
      rw [Rat.cast_intCast]; exact Real.rpow_intCast _ k
    have e2 : Real.rpow (P.coordinate x).2 ((((1 - N.statePower : ℤ) : ℚ)) : ℝ) =
        (P.coordinate x).2 ^ (1 - N.statePower) := by
      rw [Rat.cast_intCast]; exact Real.rpow_intCast _ _
    rw [e1, e2]
    exact swap_alg _ _ _ _ k N.statePower (N.amplitude_nonzero x hx) hτ hu
      (by have h := actualFactor_pos N hε x hx; unfold actualFactor at h; linarith)

/-- The frame of exchanged data with integral time power `k`. -/
def dataSwapFrame (F : TerminalAnalyticFrame) (k : ℤ) : TerminalAnalyticFrame where
  clockPowers := F.statePowers.image (fun m => (((1 - m : ℤ)) : ℚ))
  statePowers := {1 - k}
  profilePowers := F.profilePowers.image Prod.swap
  profileCountBound := F.profileCountBound
  argumentCountBound := F.argumentCountBound
  analyticBound := 2
  analyticBound_positive := two_pos
  room := min (F.room / 4) (F.room / (8 * F.analyticBound))
  room_positive := by
    have := F.room_positive
    have := F.analyticBound_positive
    exact lt_min (by positivity) (by positivity)
  regularMargin := F.regularMargin
  regularMargin_positive := F.regularMargin_positive
  rateMargin := F.rateMargin
  rateMargin_positive := F.rateMargin_positive

/-- The inverse-factor room of data fitting a frame is at least the room of
the exchanged frame. -/
theorem dataSwapFrame_room_le (N : AnnulusData P ε) (F : TerminalAnalyticFrame) (k : ℤ)
    (hfit : N.FitsFrame F) : (dataSwapFrame F k).room ≤ swapRadius N := by
  obtain ⟨-, ⟨-, h2b, h2c⟩, -, -⟩ := hfit
  show min (F.room / 4) (F.room / (8 * F.analyticBound)) ≤ swapRadius N
  have hB := N.factor.field.bound_positive
  unfold swapRadius
  refine min_le_min (by linarith) ?_
  exact div_le_div₀ (by linarith [N.factor.radius_positive]) h2c (by positivity) (by linarith)

/-- Exchanged data fit the exchanged frame. -/
theorem dataSwap_fits (N : AnnulusData P ε) (k : ℤ) (hk : N.clockPower = k) (hε : ε ≤ 1 / 2)
    (hερ : ε < swapRadius N) (F : TerminalAnalyticFrame) (hfit : N.FitsFrame F) :
    (dataSwap N k hk hε hερ).FitsFrame (dataSwapFrame F k) := by
  have hroom := dataSwapFrame_room_le N F k hfit
  obtain ⟨⟨h1a, h1b⟩, ⟨h2a, -, -⟩, -, h4⟩ := hfit
  refine ⟨⟨h1a, fun j => ?_⟩, ⟨h2a, ?_, hroom⟩, ?_, Finset.mem_singleton_self _⟩
  · exact Finset.mem_image.mpr ⟨_, h1b j, rfl⟩
  · show (2 : ℝ) ≤ 2
    exact le_rfl
  · exact Finset.mem_image.mpr ⟨_, h4, rfl⟩

end Data

/-- Pieces with the same region have the same subarcs, hence the same
catalogs. -/
def catalogOfRegionEq {P Q : ScalarIdentityPiece A} (h : Q.region = P.region)
    (C : TerminalPieceCatalog Q) : TerminalPieceCatalog P where
  count := C.count
  letter := C.letter
  complete V curve start finish hs :=
    C.complete V curve start finish
      ⟨hs.degree, hs.solution, hs.ordered, fun t ht => h ▸ hs.admissible t ht⟩

theorem catalog_of_region_eq {P Q : ScalarIdentityPiece A} (h : Q.region = P.region)
    (hQ : Nonempty (TerminalPieceCatalog Q)) : Nonempty (TerminalPieceCatalog P) :=
  hQ.map (catalogOfRegionEq h)

end Hilbert16.PowerAnnuli

#print axioms Hilbert16.PowerAnnuli.dataSwap
#print axioms Hilbert16.PowerAnnuli.dataSwap_fits
#print axioms Hilbert16.PowerAnnuli.catalog_of_region_eq
