import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.BoxKernels.PowerNozero.LayerSpec
import Hilbert16.BoxKernels.PowerNozero.LongPres
import Hilbert16.BoxKernels.PowerNozero.MainPath
import Hilbert16.BoxKernels.PowerNozero.Pending.BoxLayerRoom
import Hilbert16.BoxKernels.PowerNozero.Pending.RatWeight
import Hilbert16.TerminalAnnuli.LayerKernel
import Hilbert16.TerminalAnnuli.LayerRoom
/-!
# Box layer specs at centers and their library rooms

The monomial rates of a nozero box have a common denominator, which turns
their absolute values into positive integer weights. At every state and
ordinary center within the factor room radius of the factor center, both
orientations give a box layer spec with fixed radii; each spec carries a
library room above the library threshold. The centers form a compact set.
Source: 10-terminal.tex:179-194; 07-regular.tex:24-40.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Hilbert16.TerminalAnnuli Set Filter Metric
open scoped Topology

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A} {ε : ℝ}
variable (N : TerminalBoxForm P ε)

/-- A common denominator of the monomial rates. -/
def monoDen : ℕ := N.clockPower.den * ∏ j, (N.profiles.clockPower j).den

theorem monoDen_pos : 0 < monoDen N :=
  Nat.mul_pos N.clockPower.den_pos (Finset.prod_pos fun j _ => (N.profiles.clockPower j).den_pos)

theorem monoDen_dvd (i : Fin (N.profiles.count + 1)) :
    (monoRateQ N.clockPower N.profiles.clockPower i).den ∣ monoDen N := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [monoRateQ, Fin.cons_zero, monoDen]
    exact Dvd.intro _ rfl
  · simp only [monoRateQ, Fin.cons_succ, monoDen]
    exact Dvd.dvd.mul_left (Finset.dvd_prod_of_mem _ (Finset.mem_univ j)) _

theorem monoRate_ne (hlam : N.clockPower ≠ 0) (i : Fin (N.profiles.count + 1)) :
    monoRate N i ≠ 0 := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [monoRate, Fin.cons_zero]; exact_mod_cast hlam
  · simp only [monoRate, Fin.cons_succ]
    rcases N.profiles.nonconstant j with h | h
    · exact_mod_cast h
    · exact absurd (N.pure_time j) h

theorem monoRateQ_ne (hlam : N.clockPower ≠ 0) (i : Fin (N.profiles.count + 1)) :
    monoRateQ N.clockPower N.profiles.clockPower i ≠ 0 := by
  intro h
  apply monoRate_ne N hlam i
  rw [← monoRateQ_cast, h, Rat.cast_zero]

/-- The integer weight of a monomial. -/
def monoWeight (i : Fin (N.profiles.count + 1)) : ℕ :=
  (monoRateQ N.clockPower N.profiles.clockPower i).num.natAbs *
    (monoDen N / (monoRateQ N.clockPower N.profiles.clockPower i).den)

theorem monoWeight_spec (hlam : N.clockPower ≠ 0) (i : Fin (N.profiles.count + 1)) :
    0 < monoWeight N i ∧ (monoWeight N i : ℝ) = (monoDen N : ℝ) * |monoRate N i| := by
  have h := rat_weight _ (monoRateQ_ne N hlam i) (monoDen N) (monoDen_pos N) (monoDen_dvd N i)
  refine ⟨h.1, ?_⟩
  rw [monoWeight, h.2, monoRateQ_cast]

/-- The profile part of the factor center. -/
def centerX (j : Fin N.profiles.count) : ℂ :=
  N.factor.center (Fin.castAdd 1 (Fin.natAdd N.factor.ordinaryCount j))

/-- The ordinary part of the factor center. -/
def centerO (l : Fin N.factor.ordinaryCount) : ℂ :=
  N.factor.center (Fin.castAdd 1 (Fin.castAdd N.profiles.count l))

/-- State and ordinary centers within the room radius of the factor center. -/
def centerSet : Set (ℝ × Space N.factor.ordinaryCount) :=
  {c | ‖(c.1 : ℂ) - N.factor.center (Fin.last _)‖ ≤ N.factor.radius ∧
    ∀ l, ‖(c.2 l : ℂ) - centerO N l‖ ≤ N.factor.radius}

theorem centerSet_isCompact : IsCompact (centerSet N) := by
  set R := N.factor.radius + ‖N.factor.center‖
  have hclosed : IsClosed (centerSet N) := by
    have h1 : IsClosed {c : ℝ × Space N.factor.ordinaryCount |
        ‖(c.1 : ℂ) - N.factor.center (Fin.last _)‖ ≤ N.factor.radius} :=
      isClosed_le ((Complex.continuous_ofReal.comp continuous_fst).sub continuous_const).norm
        continuous_const
    have h2 : IsClosed {c : ℝ × Space N.factor.ordinaryCount |
        ∀ l, ‖(c.2 l : ℂ) - centerO N l‖ ≤ N.factor.radius} := by
      simp only [setOf_forall]
      exact isClosed_iInter fun l => isClosed_le ((Complex.continuous_ofReal.comp
        ((continuous_apply l).comp continuous_snd)).sub continuous_const).norm continuous_const
    exact h1.inter h2
  refine Metric.isCompact_of_isClosed_isBounded hclosed ?_
  refine (Metric.isBounded_iff_subset_closedBall 0).mpr ⟨R, fun c hc => ?_⟩
  have hcn : ∀ i, ‖N.factor.center i‖ ≤ ‖N.factor.center‖ := fun i => norm_le_pi_norm _ i
  have hR0 : 0 ≤ R := by have := N.factor.radius_positive; positivity
  rw [mem_closedBall, dist_zero_right, Prod.norm_def]
  refine max_le ?_ ?_
  · have h1 := hc.1
    have : ‖c.1‖ = ‖(c.1 : ℂ)‖ := by simp
    rw [this]
    calc ‖(c.1 : ℂ)‖ ≤ ‖(c.1 : ℂ) - N.factor.center (Fin.last _)‖ +
          ‖N.factor.center (Fin.last _)‖ := norm_le_norm_sub_add _ _
      _ ≤ R := add_le_add h1 (hcn _)
  · refine (pi_norm_le_iff_of_nonneg hR0).mpr fun l => ?_
    have h2 := hc.2 l
    have : ‖c.2 l‖ = ‖(c.2 l : ℂ)‖ := by simp
    rw [this]
    calc ‖(c.2 l : ℂ)‖ ≤ ‖(c.2 l : ℂ) - centerO N l‖ + ‖centerO N l‖ := norm_le_norm_sub_add _ _
      _ ≤ R := add_le_add h2 (hcn _)

/-- The box layer data of an orientation at a center. -/
def boxLayerAt (hlam : N.clockPower ≠ 0) (σ : ℝ) (c : ℝ × Space N.factor.ordinaryCount)
    (hc : c ∈ centerSet N) (hX : ∀ j, ‖centerX N j‖ < 3 / 2 * N.factor.radius) :
    BoxLayerData N.profiles.count N.factor.ordinaryCount where
  weight := monoWeight N
  weight_pos := fun i => (monoWeight_spec N hlam i).1
  κ := (monoDen N : ℝ) * σ
  factor := N.factor.field
  Amax := N.factor.radius
  Amax_pos := N.factor.radius_positive
  stateCenter := c.1
  stateRadius := N.factor.radius / 8
  stateRadius_pos := by have := N.factor.radius_positive; positivity
  slack := N.factor.radius / 8
  slack_pos := by have := N.factor.radius_positive; positivity
  parameterCenter := c.2
  parameterRadius := N.factor.radius / 8
  parameterRadius_pos := by have := N.factor.radius_positive; positivity
  profileRadius := N.factor.radius / 4
  profileRadius_pos := by have := N.factor.radius_positive; positivity
  room := fun t z E H η _ hE hH hz hη =>
    boxLayer_room N.factor.field N.factor.center N.factor.radius N.factor.radius_positive
      N.factor.larger_room _ c.1 c.2 hc.1 hc.2 hX t z E H η hE hH hz hη

/-- Every box layer spec carries a library room above the library threshold. -/
theorem exists_room_lib {r k : ℕ} (L : BoxLayerData r k) :
    ∃ (M : LayerRoom L.spec) (hthr : 0 < M.thr), 1 < M.thr ∧
      Nonempty (RetestablePrimitiveLibrary (.layer L.spec (M.certificate hthr))) := by
  obtain ⟨θ, a', i', p', hθ, ha, hi, hp, hlib⟩ := layer_room_library L.spec
  have hsR : (0 : ℝ) < L.stateRadius / 2 := half_pos L.stateRadius_pos
  have hpR : (0 : ℝ) < L.parameterRadius / 2 := half_pos L.parameterRadius_pos
  obtain ⟨M, hMt, hMa, hMi, hMp⟩ := LayerRoom.exists_le L.spec L.spec_base_zero θ a'
    (min i' (L.stateRadius / 2)) (min p' (L.parameterRadius / 2)) (by linarith) ha
    (lt_min hi hsR) (lt_of_le_of_lt (min_le_right _ _) (half_lt_self L.stateRadius_pos))
    (lt_min hp hpR) (lt_of_le_of_lt (min_le_right _ _) (half_lt_self L.parameterRadius_pos))
  have hthr : 0 < M.thr := by rw [hMt]; linarith
  refine ⟨M, hthr, by rw [hMt]; exact hθ, ?_⟩
  exact hlib M hthr (le_of_eq hMt.symm) hMa (by rw [hMi]; exact min_le_left _ _)
    (by rw [hMp]; exact min_le_left _ _)

#print axioms boxLayerAt
#print axioms exists_room_lib
#print axioms centerSet_isCompact

end Hilbert16.BoxKernels
