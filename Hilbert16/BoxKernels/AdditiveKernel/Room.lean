import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveARoomData
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveARoomData2
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.BoxKernels.AdditiveKernel.Endpoint
import Hilbert16.BoxKernels.AdditiveKernel.Field
import Hilbert16.BoxKernels.AdditiveKernel.Layout
/-!
# Numerical rooms of the damped additive kernel

A room fixes a threshold `> 1` for the inner action, an amplitude for `δ`,
the slow amplitudes and the input state, and a parameter slack. The amplitude
is below an explicit fraction of the profile and state radii, depending only on
the room data of the spec (slow exponents and field bound over state radius):
then the profiles stay in a quarter of the profile room on the whole passage,
`|δ| < 1/4`, and the integrated forcing is below an eighth of the state
radius, so the damping keeps the passage in a quarter of the state disk.
Source: 06-additive.tex:28–61,129–170.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Set

/-- The exponent weight `E = ∑ (|e_j| + 1/|e_j|)` of a slow profile list. -/
def addExpSum (L : SlowProfileList) : ℝ :=
  ∑ j, (|(L.exponent j : ℝ)| + 1 / |(L.exponent j : ℝ)|)

theorem addExpSum_nonneg (L : SlowProfileList) : 0 ≤ addExpSum L :=
  Finset.sum_nonneg fun j _ => by positivity

/-- The explicit amplitude fraction of a damped additive model. -/
def addBudget (D : AdditiveARoomData) : ℝ :=
  1 / (16 * Real.exp (addExpSum D.slow) * (1 + |D.boundRatio| * addExpSum D.slow))

theorem addBudget_pos (D : AdditiveARoomData) : 0 < addBudget D := by
  unfold addBudget
  have := addExpSum_nonneg D.slow
  positivity

theorem addBudget_le (D : AdditiveARoomData) : addBudget D ≤ 1 / 16 := by
  unfold addBudget
  have hE := addExpSum_nonneg D.slow
  have h1 : 1 ≤ Real.exp (addExpSum D.slow) := Real.one_le_exp hE
  have h2 : 1 ≤ 1 + |D.boundRatio| * addExpSum D.slow := by
    have : 0 ≤ |D.boundRatio| * addExpSum D.slow := by positivity
    linarith
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith

/-- A numerical room of the damped additive kernel of a spec. -/
structure AddRoom (S : AdditiveASpec) where
  thr : ℝ
  amp : ℝ
  pSlack : ℝ
  thr_large : 1 < thr
  amp_pos : 0 < amp
  amp_le : amp ≤ addBudget (additiveARoomData S) * min (min 1 S.profileRadius) S.stateRadius
  pSlack_pos : 0 < pSlack
  pSlack_small : pSlack < S.parameterRadius

namespace AddRoom

variable {S : AdditiveASpec} (M : AddRoom S)

/-- The admitted domain of the room. -/
def domain : Set (APoint S) :=
  {x | M.thr < addInner x ∧ 4 * addInner x < addOuter x ∧ |addDelta x| < M.amp ∧
    ‖addAmp x‖ < M.amp ∧ |addInput x| < M.amp ∧ ‖addParam x - S.parameterCenter‖ < M.pSlack}

theorem amp_le_min : M.amp ≤ min (min 1 S.profileRadius) S.stateRadius / 16 := by
  have hm : 0 < min (min 1 S.profileRadius) S.stateRadius :=
    lt_min (lt_min one_pos S.profileRadius_positive) S.stateRadius_positive
  calc M.amp ≤ addBudget (additiveARoomData S) * min (min 1 S.profileRadius) S.stateRadius :=
        M.amp_le
    _ ≤ 1 / 16 * min (min 1 S.profileRadius) S.stateRadius :=
        mul_le_mul_of_nonneg_right (addBudget_le _) hm.le
    _ = _ := by ring

theorem amp_small : M.amp < min S.profileRadius (min S.stateRadius (1 / 4)) := by
  have h := M.amp_le_min
  have h1 : min (min 1 S.profileRadius) S.stateRadius ≤ 1 :=
    (min_le_left _ _).trans (min_le_left _ _)
  have h2 : min (min 1 S.profileRadius) S.stateRadius ≤ S.profileRadius :=
    (min_le_left _ _).trans (min_le_right _ _)
  have h3 : min (min 1 S.profileRadius) S.stateRadius ≤ S.stateRadius := min_le_right _ _
  have hm : 0 < min (min 1 S.profileRadius) S.stateRadius :=
    lt_min (lt_min one_pos S.profileRadius_positive) S.stateRadius_positive
  refine lt_min ?_ (lt_min ?_ ?_) <;> linarith

theorem domain_triple {x : APoint S} (hx : x ∈ M.domain) : addTriple S x ∈ endTriples := by
  obtain ⟨h1, h2, h3, -⟩ := hx
  have := M.thr_large
  have ha := M.amp_small
  refine ⟨by show 0 < addInner x; linarith, by show addInner x < addOuter x; linarith, ?_⟩
  show |addDelta x| < 1 / 4
  have : M.amp < 1 / 4 := lt_of_lt_of_le ha ((min_le_right _ _).trans (min_le_right _ _))
  linarith

theorem domain_open : IsOpen M.domain := by
  have c1 := (addInner_cont (s := S.slow.count) (p := S.ordinaryDimension))
  have c2 := (addOuter_cont (s := S.slow.count) (p := S.ordinaryDimension))
  have c3 := (addDelta_cont (s := S.slow.count) (p := S.ordinaryDimension))
  have c4 := (addAmp_cont (s := S.slow.count) (p := S.ordinaryDimension))
  have c5 := (addInput_cont (s := S.slow.count) (p := S.ordinaryDimension))
  have c6 := (addParam_cont (s := S.slow.count) (p := S.ordinaryDimension))
  exact (isOpen_lt continuous_const c1).inter ((isOpen_lt (continuous_const.mul c1) c2).inter
    ((isOpen_lt c3.abs continuous_const).inter ((isOpen_lt c4.norm continuous_const).inter
    ((isOpen_lt c5.abs continuous_const).inter
    (isOpen_lt (c6.sub continuous_const).norm continuous_const)))))

end AddRoom

end Hilbert16.BoxKernels
