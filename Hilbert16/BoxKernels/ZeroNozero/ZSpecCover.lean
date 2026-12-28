import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.BoxKernels.BaseLayer.BaseKernel
import Hilbert16.BoxKernels.BaseLayer.BaseRoom
import Hilbert16.BoxKernels.PowerNozero.LongPres
import Hilbert16.BoxKernels.PowerNozero.Pending.RatWeight
import Hilbert16.BoxKernels.PowerNozero.SpecCover
import Hilbert16.BoxKernels.ZeroNozero.Pending.ZRooms
import Hilbert16.BoxKernels.ZeroNozero.ZLayerSpec
/-!
# Zero-exponent layer specs at centers and their library rooms

The profile rates of a nozero box have a common denominator `D`, which turns
their absolute values into positive integer weights. At every state center
and extended ordinary center (ordinary block within the factor room radius
of the factor center, both prefactors below a fixed small bound) the
zero-exponent spec has fixed radii; each spec carries a small-base library
room above the library threshold. The centers form a compact set.
Source: 10-terminal.tex:159-178; 07-regular.tex:24-40.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Hilbert16.TerminalAnnuli Set Filter Metric
open scoped Topology

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A} {ε : ℝ}
variable (N : TerminalBoxForm P ε)

theorem profileRate_ne (j : Fin N.profiles.count) : (N.profiles.clockPower j : ℝ) ≠ 0 := by
  rcases N.profiles.nonconstant j with h | h
  · exact_mod_cast h
  · exact absurd (N.pure_time j) h

/-- The integer weight of a profile. -/
def zWeight (j : Fin N.profiles.count) : ℕ :=
  (N.profiles.clockPower j).num.natAbs * (monoDen N / (N.profiles.clockPower j).den)

theorem zWeight_spec (j : Fin N.profiles.count) :
    0 < zWeight N j ∧ (zWeight N j : ℝ) = (monoDen N : ℝ) * |(N.profiles.clockPower j : ℝ)| := by
  have hne : N.profiles.clockPower j ≠ 0 := by
    intro h; apply profileRate_ne N j; rw [h, Rat.cast_zero]
  have hdvd : (N.profiles.clockPower j).den ∣ monoDen N := by
    have := monoDen_dvd N j.succ
    simpa [monoRateQ] using this
  exact rat_weight _ hne (monoDen N) (monoDen_pos N) hdvd

/-- Extended centers: a state center and an ordinary center within the room
radius of the factor center, both prefactors bounded by `β`. -/
def zCenterSet (β : ℝ) : Set (ℝ × Space (N.factor.ordinaryCount + 2)) :=
  {c | ‖(c.1 : ℂ) - N.factor.center (Fin.last _)‖ ≤ N.factor.radius ∧
    (∀ l, ‖(c.2 (Fin.castAdd 2 l) : ℂ) - centerO N l‖ ≤ N.factor.radius) ∧
    |c.2 (Fin.natAdd _ 0)| ≤ β ∧ |c.2 (Fin.natAdd _ 1)| ≤ β}

theorem zCenterSet_isCompact (β : ℝ) : IsCompact (zCenterSet N β) := by
  set R := N.factor.radius + ‖N.factor.center‖ + |β|
  have hclosed : IsClosed (zCenterSet N β) := by
    have h1 : IsClosed {c : ℝ × Space (N.factor.ordinaryCount + 2) |
        ‖(c.1 : ℂ) - N.factor.center (Fin.last _)‖ ≤ N.factor.radius} :=
      isClosed_le ((Complex.continuous_ofReal.comp continuous_fst).sub continuous_const).norm
        continuous_const
    have h2 : IsClosed {c : ℝ × Space (N.factor.ordinaryCount + 2) |
        ∀ l, ‖(c.2 (Fin.castAdd 2 l) : ℂ) - centerO N l‖ ≤ N.factor.radius} := by
      simp only [setOf_forall]
      exact isClosed_iInter fun l => isClosed_le ((Complex.continuous_ofReal.comp
        ((continuous_apply _).comp continuous_snd)).sub continuous_const).norm continuous_const
    have h3 : IsClosed {c : ℝ × Space (N.factor.ordinaryCount + 2) |
        |c.2 (Fin.natAdd _ 0)| ≤ β} :=
      isClosed_le ((continuous_apply _).comp continuous_snd).abs continuous_const
    have h4 : IsClosed {c : ℝ × Space (N.factor.ordinaryCount + 2) |
        |c.2 (Fin.natAdd _ 1)| ≤ β} :=
      isClosed_le ((continuous_apply _).comp continuous_snd).abs continuous_const
    have e : zCenterSet N β = {c : ℝ × Space (N.factor.ordinaryCount + 2) |
          ‖(c.1 : ℂ) - N.factor.center (Fin.last _)‖ ≤ N.factor.radius} ∩
        {c | ∀ l, ‖(c.2 (Fin.castAdd 2 l) : ℂ) - centerO N l‖ ≤ N.factor.radius} ∩
        {c | |c.2 (Fin.natAdd _ 0)| ≤ β} ∩ {c | |c.2 (Fin.natAdd _ 1)| ≤ β} := by
      ext c; simp only [zCenterSet, mem_inter_iff, mem_setOf_eq]; tauto
    rw [e]
    exact ((h1.inter h2).inter h3).inter h4
  refine Metric.isCompact_of_isClosed_isBounded hclosed ?_
  refine (Metric.isBounded_iff_subset_closedBall 0).mpr ⟨R, fun c hc => ?_⟩
  have hcn : ∀ i, ‖N.factor.center i‖ ≤ ‖N.factor.center‖ := fun i => norm_le_pi_norm _ i
  have hR0 : 0 ≤ R := by have := N.factor.radius_positive; positivity
  have hβ := abs_nonneg β
  have hr := N.factor.radius_positive
  have hc0 := norm_nonneg N.factor.center
  rw [mem_closedBall, dist_zero_right, Prod.norm_def]
  refine max_le ?_ ?_
  · have h1 := hc.1
    have : ‖c.1‖ = ‖(c.1 : ℂ)‖ := by simp
    rw [this]
    calc ‖(c.1 : ℂ)‖ ≤ ‖(c.1 : ℂ) - N.factor.center (Fin.last _)‖ +
          ‖N.factor.center (Fin.last _)‖ := norm_le_norm_sub_add _ _
      _ ≤ N.factor.radius + ‖N.factor.center‖ := add_le_add h1 (hcn _)
      _ ≤ R := by linarith
  · refine (pi_norm_le_iff_of_nonneg hR0).mpr fun i => ?_
    refine Fin.addCases (fun l => ?_) (fun m => ?_) i
    · have h2 := hc.2.1 l
      have : ‖c.2 (Fin.castAdd 2 l)‖ = ‖(c.2 (Fin.castAdd 2 l) : ℂ)‖ := by simp
      rw [this]
      calc ‖(c.2 (Fin.castAdd 2 l) : ℂ)‖ ≤ ‖(c.2 (Fin.castAdd 2 l) : ℂ) - centerO N l‖ +
            ‖centerO N l‖ := norm_le_norm_sub_add _ _
        _ ≤ N.factor.radius + ‖N.factor.center‖ := add_le_add h2 (hcn _)
        _ ≤ R := by linarith
    · rw [Real.norm_eq_abs]
      fin_cases m
      · have := hc.2.2.1
        have h : |c.2 (Fin.natAdd _ 0)| ≤ |β| := this.trans (le_abs_self β)
        simp only [Fin.zero_eta, Fin.isValue] at h ⊢
        linarith
      · have := hc.2.2.2
        have h : |c.2 (Fin.natAdd _ 1)| ≤ |β| := this.trans (le_abs_self β)
        simp only [Fin.mk_one, Fin.isValue] at h ⊢
        linarith

/-- The base prefactor bound, the parameter radius and the center prefactor
bound of the zero-exponent specs. -/
def zbmax : ℝ := N.factor.radius / (32 * N.factor.field.bound)
def zpr : ℝ := min (N.factor.radius / 8) (N.factor.radius / (128 * N.factor.field.bound))
def zβ : ℝ := N.factor.radius / (64 * N.factor.field.bound)

theorem zbmax_pos : 0 < zbmax N := by
  have := N.factor.radius_positive; have := N.factor.field.bound_positive
  unfold zbmax; positivity

theorem zpr_pos : 0 < zpr N := by
  have := N.factor.radius_positive; have := N.factor.field.bound_positive
  unfold zpr; exact lt_min (by positivity) (by positivity)

theorem zβ_pos : 0 < zβ N := by
  have := N.factor.radius_positive; have := N.factor.field.bound_positive
  unfold zβ; positivity

theorem zβ_add_zpr : zβ N + zpr N ≤ zbmax N := by
  have hr := N.factor.radius_positive
  have hB := N.factor.field.bound_positive
  have h1 : zpr N ≤ N.factor.radius / (128 * N.factor.field.bound) := min_le_right _ _
  have e1 : zβ N = N.factor.radius / (128 * N.factor.field.bound) * 2 := by
    unfold zβ; field_simp; ring
  have e2 : zbmax N = N.factor.radius / (128 * N.factor.field.bound) * 4 := by
    unfold zbmax; field_simp; ring
  have h0 : 0 < N.factor.radius / (128 * N.factor.field.bound) := by positivity
  rw [e1, e2]
  linarith

theorem zbmax_bound : zbmax N * N.factor.field.bound = N.factor.radius / 32 := by
  have := N.factor.field.bound_positive
  unfold zbmax; field_simp

/-- The zero-exponent layer data at an extended center. -/
def zLayerAt (c : ℝ × Space (N.factor.ordinaryCount + 2)) (hc : c ∈ zCenterSet N (zβ N))
    (hX : ∀ j, ‖centerX N j‖ < 3 / 2 * N.factor.radius) :
    ZLayerData N.profiles.count N.factor.ordinaryCount where
  weight := zWeight N
  weight_pos := fun j => (zWeight_spec N j).1
  κ := (monoDen N : ℝ)
  factor := N.factor.field
  bmax := zbmax N
  bmax_pos := zbmax_pos N
  Bmax := zβ N + N.factor.radius
  Bmax_pos := by have := zβ_pos N; have := N.factor.radius_positive; linarith
  stateCenter := c.1
  stateRadius := N.factor.radius / 8
  stateRadius_pos := by have := N.factor.radius_positive; positivity
  stateBound := N.factor.radius / 2
  slack := N.factor.radius / 8
  slack_pos := by have := N.factor.radius_positive; positivity
  parameterCenter := c.2
  parameterRadius := zpr N
  parameterRadius_pos := zpr_pos N
  profileRadius := N.factor.radius / 4
  profileRadius_pos := by have := N.factor.radius_positive; positivity
  small := by
    show N.factor.radius / 8 + 6 * (zbmax N * N.factor.field.bound) + N.factor.radius / 8 <
      N.factor.radius / 2
    rw [zbmax_bound]
    have := N.factor.radius_positive
    linarith
  base_room := fun t z η _ hz hη =>
    zbase_room N.factor.field N.factor.center N.factor.radius N.factor.radius_positive
      N.factor.larger_room _ _ c.1 c.2 (zpr N) (min_le_left _ _) hc.1 hc.2.1
      (by linarith [hc.2.2.1, zβ_add_zpr N]) hX t z η hz hη
  layer_room := fun t z E H η _ hE hH hz hη =>
    zlayer_room N.factor.field N.factor.center N.factor.radius N.factor.radius_positive
      N.factor.larger_room _ _ _ c.1 c.2 (zpr N) (min_le_left _ _) hc.1 hc.2.1
      (by
        have h1 := hc.2.2.2
        have h2 : zpr N ≤ N.factor.radius / 8 := min_le_left _ _
        have h3 := N.factor.radius_positive
        linarith)
      hX t z E H η hE hH hz hη

/-- Every zero-exponent spec with a small base carries a library room above the
library threshold. -/
theorem exists_zroom_lib {r k : ℕ} (L : ZLayerData r k)
    (hBb : L.bmax * L.factor.bound < (L.stateBound - L.stateRadius / 2) / 8) :
    ∃ (M : BaseRoom L.spec) (hthr : 0 < M.thr), 1 < M.thr ∧
      Nonempty (RetestablePrimitiveLibrary (.layer L.spec (M.certificate hthr))) := by
  obtain ⟨θ, a', i', p', hθ, ha, hi, hp, hlib⟩ := base_room_library L.spec
  have hsR : (0 : ℝ) < L.stateRadius / 2 := half_pos L.stateRadius_pos
  have hpR : (0 : ℝ) < L.parameterRadius / 2 := half_pos L.parameterRadius_pos
  have hBb' : L.spec.base.field.bound < (L.spec.base.stateBound -
      min i' (L.stateRadius / 2)) / 8 := by
    show L.bmax * L.factor.bound < (L.stateBound - min i' (L.stateRadius / 2)) / 8
    have : min i' (L.stateRadius / 2) ≤ L.stateRadius / 2 := min_le_right _ _
    linarith
  obtain ⟨M, hMt, hMa, hMi, hMp⟩ := BaseRoom.exists_le L.spec θ a'
    (min i' (L.stateRadius / 2)) (min p' (L.parameterRadius / 2)) (by linarith) ha
    (lt_min hi hsR) (lt_of_le_of_lt (min_le_right _ _) (half_lt_self L.stateRadius_pos))
    (lt_min hp hpR) (lt_of_le_of_lt (min_le_right _ _) (half_lt_self L.parameterRadius_pos)) hBb'
  have hthr : 0 < M.thr := by rw [hMt]; linarith
  refine ⟨M, hthr, by rw [hMt]; exact hθ, ?_⟩
  exact hlib M hthr (le_of_eq hMt.symm) hMa (by rw [hMi]; exact min_le_left _ _)
    (by rw [hMp]; exact min_le_left _ _)

theorem zLayerAt_small (c : ℝ × Space (N.factor.ordinaryCount + 2))
    (hc : c ∈ zCenterSet N (zβ N)) (hX : ∀ j, ‖centerX N j‖ < 3 / 2 * N.factor.radius) :
    (zLayerAt N c hc hX).bmax * (zLayerAt N c hc hX).factor.bound <
      ((zLayerAt N c hc hX).stateBound - (zLayerAt N c hc hX).stateRadius / 2) / 8 := by
  show zbmax N * N.factor.field.bound < (N.factor.radius / 2 - N.factor.radius / 8 / 2) / 8
  rw [zbmax_bound]
  have := N.factor.radius_positive
  linarith

#print axioms zLayerAt
#print axioms exists_zroom_lib

end Hilbert16.BoxKernels
