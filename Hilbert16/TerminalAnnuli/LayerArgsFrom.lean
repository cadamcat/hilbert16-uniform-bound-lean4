import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.TerminalAnnuli.GenAtlas
import Hilbert16.TerminalAnnuli.LayerCoordinates
import Hilbert16.TerminalAnnuli.LayerField
import Hilbert16.TerminalAnnuli.LogLayerField
import Hilbert16.TerminalAnnuli.LogLayerSpec
import Hilbert16.TerminalAnnuli.LogRecovery
/-!
# Layer arguments of a one-rate logarithmic passage

For layer data, clock powers, field data `(ord, p, χ)` and a passage from
clock `θ_L` with state `v_L` to clock `θ_R`, the one-rate layer arguments are
the rate `(θ_R - θ_L) / D_a`, the fast left amplitudes at the start, the fast
right amplitudes after cancellation, zero input and the ordinary block of
`(ord, p, slow amplitudes at the start, κ p (θ_R - θ_L))`. The clock ratio is
written with the orientation sign rather than the absolute value, so every
coordinate is analytic; it equals `|p| (θ_R - θ_L)` wherever `κ` signs `p`.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Hilbert16.Blueprint Set

variable {nL nR ns r k : ℕ}

/-- Arguments of a one-rate logarithmic passage. -/
def layerArgsFrom (L : LogLayerData nL nR ns r k) (a : Fin r → ℚ)
    (ord : Space k) (p : ℝ) (χ : Space r) (θL vL θR : ℝ) : LayerPoint L.spec :=
  (layerEquiv nL nR (layerParDim k ns)).symm
    ((θR - θL) / (L.Da : ℝ),
     fun i => χ (L.I.τ (.inl i)) *
       Real.exp ((a (L.I.τ (.inl i)) : ℝ) * θL + ((L.I.β (L.I.τ (.inl i))) : ℝ) * vL),
     fun i => χ (L.I.τ (.inr (.inl i))) *
       Real.exp ((a (L.I.τ (.inr (.inl i))) : ℝ) * θR +
         ((L.I.β (L.I.τ (.inr (.inl i)))) : ℝ) * vL +
         ((L.I.β (L.I.τ (.inr (.inl i)))) : ℝ) * (p * (θR - θL))),
     0, layerPar ord p
       (fun s => χ (L.I.τ (.inr (.inr s))) *
         Real.exp ((a (L.I.τ (.inr (.inr s))) : ℝ) * θL +
           ((L.I.β (L.I.τ (.inr (.inr s)))) : ℝ) * vL))
       ((L.I.κ : ℝ) * p * (θR - θL)))

section Projections

variable (L : LogLayerData nL nR ns r k) (a : Fin r → ℚ)
  (ord : Space k) (p : ℝ) (χ : Space r) (θL vL θR : ℝ)

@[simp] theorem layerArgsFrom_rate :
    layerRate _ _ _ (layerArgsFrom L a ord p χ θL vL θR) = (θR - θL) / (L.Da : ℝ) := by
  show (layerEquiv nL nR (layerParDim k ns)
    ((layerEquiv nL nR (layerParDim k ns)).symm _)).1 = _
  rw [ContinuousLinearEquiv.apply_symm_apply]

@[simp] theorem layerArgsFrom_left :
    layerLeft _ _ _ (layerArgsFrom L a ord p χ θL vL θR) = fun i =>
      χ (L.I.τ (.inl i)) *
        Real.exp ((a (L.I.τ (.inl i)) : ℝ) * θL + ((L.I.β (L.I.τ (.inl i))) : ℝ) * vL) := by
  show (layerEquiv nL nR (layerParDim k ns)
    ((layerEquiv nL nR (layerParDim k ns)).symm _)).2.1 = _
  rw [ContinuousLinearEquiv.apply_symm_apply]

@[simp] theorem layerArgsFrom_right :
    layerRight _ _ _ (layerArgsFrom L a ord p χ θL vL θR) = fun i =>
      χ (L.I.τ (.inr (.inl i))) *
        Real.exp ((a (L.I.τ (.inr (.inl i))) : ℝ) * θR +
          ((L.I.β (L.I.τ (.inr (.inl i)))) : ℝ) * vL +
          ((L.I.β (L.I.τ (.inr (.inl i)))) : ℝ) * (p * (θR - θL))) := by
  show (layerEquiv nL nR (layerParDim k ns)
    ((layerEquiv nL nR (layerParDim k ns)).symm _)).2.2.1 = _
  rw [ContinuousLinearEquiv.apply_symm_apply]

@[simp] theorem layerArgsFrom_input :
    layerInput _ _ _ (layerArgsFrom L a ord p χ θL vL θR) = 0 := by
  show (layerEquiv nL nR (layerParDim k ns)
    ((layerEquiv nL nR (layerParDim k ns)).symm _)).2.2.2.1 = _
  rw [ContinuousLinearEquiv.apply_symm_apply]

@[simp] theorem layerArgsFrom_param :
    layerParam _ _ _ (layerArgsFrom L a ord p χ θL vL θR) = layerPar ord p
      (fun s => χ (L.I.τ (.inr (.inr s))) *
        Real.exp ((a (L.I.τ (.inr (.inr s))) : ℝ) * θL +
          ((L.I.β (L.I.τ (.inr (.inr s)))) : ℝ) * vL))
      ((L.I.κ : ℝ) * p * (θR - θL)) := by
  show (layerEquiv nL nR (layerParDim k ns)
    ((layerEquiv nL nR (layerParDim k ns)).symm _)).2.2.2.2 = _
  rw [ContinuousLinearEquiv.apply_symm_apply]

end Projections

/-- The signed clock ratio equals the absolute one wherever `κ` signs `p`. -/
theorem kappaW_eq (κ : ℚ) (p L : ℝ) (hκ : (κ : ℝ) * |p| = p) :
    (κ : ℝ) * p * L = |p| * L := by
  have h : (κ : ℝ) * p = |p| := by
    rcases eq_or_ne p 0 with rfl | hne
    · simp
    · have h1 : |p| ≠ 0 := abs_ne_zero.mpr hne
      have hκ' : (κ : ℝ) = p / |p| := (eq_div_iff h1).mpr hκ
      rw [hκ']
      field_simp
      rw [sq_abs]
  rw [h]

theorem layerArgsFrom_analytic (L : LogLayerData nL nR ns r k) (a : Fin r → ℚ)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ord : E → Space k} {p : E → ℝ} {χ : E → Space r}
    {θL vL θR : E → ℝ} {y : E} (hord : AnalyticAt ℝ ord y) (hp : AnalyticAt ℝ p y)
    (hχ : AnalyticAt ℝ χ y) (hθL : AnalyticAt ℝ θL y) (hvL : AnalyticAt ℝ vL y)
    (hθR : AnalyticAt ℝ θR y) :
    AnalyticAt ℝ (fun y => layerArgsFrom L a (ord y) (p y) (χ y) (θL y) (vL y) (θR y))
      y := by
  have hχc : ∀ j, AnalyticAt ℝ (fun y => χ y j) y := fun j => analyticAt_pi_iff.mp hχ j
  have hlen : AnalyticAt ℝ (fun y => θR y - θL y) y := hθR.sub hθL
  have hq : AnalyticAt ℝ (fun y => (θR y - θL y) / (L.Da : ℝ)) y := hlen.div_const
  have hE : AnalyticAt ℝ (fun y => fun i : Fin nL => χ y (L.I.τ (.inl i)) *
      Real.exp ((a (L.I.τ (.inl i)) : ℝ) * θL y + ((L.I.β (L.I.τ (.inl i))) : ℝ) * vL y)) y :=
    AnalyticAt.pi fun i => (hχc _).mul ((analyticAt_const.mul hθL).add
      (analyticAt_const.mul hvL)).rexp
  have hH : AnalyticAt ℝ (fun y => fun i : Fin nR => χ y (L.I.τ (.inr (.inl i))) *
      Real.exp ((a (L.I.τ (.inr (.inl i))) : ℝ) * θR y +
        ((L.I.β (L.I.τ (.inr (.inl i)))) : ℝ) * vL y +
        ((L.I.β (L.I.τ (.inr (.inl i)))) : ℝ) * (p y * (θR y - θL y)))) y :=
    AnalyticAt.pi fun i => (hχc _).mul ((((analyticAt_const.mul hθR).add
      (analyticAt_const.mul hvL)).add (analyticAt_const.mul (hp.mul hlen)))).rexp
  have hes : AnalyticAt ℝ (fun y => fun s : Fin ns => χ y (L.I.τ (.inr (.inr s))) *
      Real.exp ((a (L.I.τ (.inr (.inr s))) : ℝ) * θL y +
        ((L.I.β (L.I.τ (.inr (.inr s)))) : ℝ) * vL y)) y :=
    AnalyticAt.pi fun s => (hχc _).mul ((analyticAt_const.mul hθL).add
      (analyticAt_const.mul hvL)).rexp
  have hW : AnalyticAt ℝ (fun y => (L.I.κ : ℝ) * p y * (θR y - θL y)) y :=
    (analyticAt_const.mul hp).mul hlen
  have hsnoc1 : AnalyticAt ℝ (fun y => (Fin.snoc (α := fun _ => ℝ) (ord y) (p y) :
      Space (k + 1))) y := by
    refine AnalyticAt.pi fun idx => ?_
    refine Fin.lastCases ?_ (fun l => ?_) idx
    · simp only [Fin.snoc_last]; exact hp
    · simp only [Fin.snoc_castSucc]; exact analyticAt_pi_iff.mp hord l
  have happ : AnalyticAt ℝ (fun y => Fin.append (Fin.snoc (α := fun _ => ℝ) (ord y) (p y))
      (fun s : Fin ns => χ y (L.I.τ (.inr (.inr s))) *
        Real.exp ((a (L.I.τ (.inr (.inr s))) : ℝ) * θL y +
          ((L.I.β (L.I.τ (.inr (.inr s)))) : ℝ) * vL y))) y :=
    genAppend_analytic hsnoc1 hes
  have hpar : AnalyticAt ℝ (fun y => layerPar (ord y) (p y)
      (fun s : Fin ns => χ y (L.I.τ (.inr (.inr s))) *
        Real.exp ((a (L.I.τ (.inr (.inr s))) : ℝ) * θL y +
          ((L.I.β (L.I.τ (.inr (.inr s)))) : ℝ) * vL y))
      ((L.I.κ : ℝ) * p y * (θR y - θL y))) y := by
    unfold layerPar
    refine AnalyticAt.pi fun idx => ?_
    refine Fin.lastCases ?_ (fun l => ?_) idx
    · simp only [Fin.snoc_last]; exact hW
    · simp only [Fin.snoc_castSucc]; exact analyticAt_pi_iff.mp happ l
  have h0 : AnalyticAt ℝ (fun _ : E => (0 : ℝ)) y := analyticAt_const
  have htuple := hq.prod (hE.prod (hH.prod (h0.prod hpar)))
  exact ((layerEquiv nL nR (layerParDim k ns)).symm.toContinuousLinearMap.analyticAt _).comp
    htuple

#print axioms layerArgsFrom_analytic
#print axioms kappaW_eq

end Hilbert16.TerminalAnnuli
