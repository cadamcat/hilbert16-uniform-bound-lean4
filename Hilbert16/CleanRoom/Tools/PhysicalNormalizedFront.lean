import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.ExactInputs
import Hilbert16.CleanRoom.FormulaSelect
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.ReadFormula
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SectionEmbedding
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StoreCompare
import Hilbert16.CleanRoom.Tools.ImplicitWidthCurve
import Hilbert16.CleanRoom.Tools.PhysicalCurveDirections
import Hilbert16.CleanRoom.Tools.PhysicalFrontJets
import Hilbert16.CleanRoom.Tools.PhysicalStrictJets
import Hilbert16.CleanRoom.TrackPrefix
import Hilbert16.CleanRoom.TrackedRegime
/-! # The normalized fresh-coordinate jet on the actual lifted chart -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology ContDiff

variable {T : Type} {m k n e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X I E Y J D : Endpoint source} {C : Segment Y J D} {V : Segment X I E} {L : Layout C e r}

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 8000000 in
/-- The order-one thickness equation on the actual independent
chart and its comparison with the lower calculation give the
normalized derivative jet in the old transverse coordinate.
The remaining augmented inputs have vanishing jets on this scale. -/
theorem normalized_front_jet_with_width (R : LiftRequest X I L) (calculus : Packages.FormulaPacketClosure source)
    {ρ : ℕ → ℝ} {power order accuracy : ℕ} (compare : R.compareAt V D E ρ power order accuracy)
    (fresh : R.mode.fresh=1) (j : Fin E.n) (first : j.val=0) (large : 1 < accuracy)
    (positive : ∀ᶠ a in atTop, 0 < V.hitScale ρ a) (decay : Tendsto (V.hitScale ρ) atTop (𝓝 0))
    (width : Tendsto (fun a => R.width.current I (V.atStart (E.anchors.point a)) / V.hitScale ρ a) atTop (𝓝 1))
    (equation : ∀ x ∈ E.field.core.realDomain,
      V.atStart x R.augmented.transverseIndex = R.width.current I (V.atStart x) * x (Fin.castAdd E.k j)) :
    let g := fun a (τ : ℝ) => V.atStart (E.anchors.point a + τ • Pi.single (Fin.castAdd E.k j) 1)
    let h := fun a (τ : ℝ) => g a τ R.augmented.transverseIndex
    ∃ K : ℝ, 0 < K ∧
      (∀ᶠ a in atTop, ∀ q, 0 < q → q ≤ order →
        ‖iteratedDeriv q (g a) 0 - iteratedDeriv q (h a) 0 • Pi.single R.augmented.transverseIndex 1‖ ≤
          K * V.hitScale ρ a ^ accuracy) ∧
      ∀ q, 0 < q → q ≤ order →
      Tendsto (fun a => iteratedDeriv q (h a) 0 / V.hitScale ρ a) atTop (𝓝 (if q=1 then 1 else 0)) ∧
      Tendsto (fun a => (V.hitScale ρ a)⁻¹ • (iteratedDeriv q (g a) 0 -
        iteratedDeriv q (h a) 0 • Pi.single R.augmented.transverseIndex 1)) atTop (𝓝 0) ∧
      Tendsto (fun a => iteratedDeriv q (R.width.current I ∘ g a) 0 / V.hitScale ρ a) atTop (𝓝 0) := by
  dsimp only
  let σ := V.hitScale ρ
  let dir : Space (E.n+E.k) := Pi.single (Fin.castAdd E.k j) 1
  let transverse := R.augmented.transverseIndex
  let evec : Space (I.n+I.k) := Pi.single transverse 1
  let line (a : ℕ) (τ : ℝ) := E.anchors.point a + τ • dir
  let g (a : ℕ) := V.atStart ∘ line a
  let h (a : ℕ) (τ : ℝ) := g a τ transverse
  let f := R.width.current I
  let u (a : ℕ) := E.anchors.point a (Fin.castAdd E.k j)
  have here (a : ℕ) : g a 0 = V.atStart (E.anchors.point a) := by simp [g,line]
  have lineAn (a : ℕ) : AnalyticAt ℝ (line a) 0 := by
    have read : line a = fun τ => E.anchors.point a + ((ContinuousLinearMap.id ℝ ℝ).smulRight dir) τ := rfl
    rw [read]
    exact analyticAt_const.add (ContinuousLinearMap.analyticAt _ _)
  have gAn (a : ℕ) : AnalyticAt ℝ (g a) 0 := by
    have an := V.earlier.analytic_input _ (E.anchors.admissible a)
    have base : line a 0 = E.anchors.point a := by simp [line]
    rw [← base] at an
    exact an.comp (lineAn a)
  have gSmooth (a : ℕ) (q : ℕ) : ContDiffAt ℝ q (g a) 0 := (gAn a).contDiffAt
  have actualEq (a : ℕ) : h a =ᶠ[𝓝 0] fun τ => f (g a τ)*(u a+τ) := by
    have inside : ∀ᶠ τ in 𝓝 (0:ℝ), line a τ ∈ E.field.core.realDomain := by
      apply (lineAn a).continuousAt.tendsto.eventually
      apply E.field.core.realDomain_open.mem_nhds
      rw [show line a 0 = E.anchors.point a by simp [line]]
      exact E.anchors.admissible a
    filter_upwards [inside] with τ ha
    have read := equation (line a τ) ha
    change h a τ = f (g a τ) * _ at read
    simpa [line,dir,u] using read
  obtain ⟨proj,keep,K,hK,small⟩ := R.compareAt_front_jets V compare fresh positive j first
  let Lp := select proj.ordinary (Fin.cast proj.free.symm)
  let Lt : Space (I.n+I.k) →L[ℝ] ℝ := ContinuousLinearMap.proj transverse
  have projEq : proj.project = Lp := funext proj.project_eq_select
  have hDeriv (a q : ℕ) : iteratedDeriv q (h a) 0 = iteratedDeriv q (g a) 0 transverse :=
    iteratedDeriv_linear_postcomp (g a) Lt q (gSmooth a q)
  have smallOther : ∀ᶠ a in atTop, ∀ q, 0 < q → q ≤ order →
      ‖iteratedDeriv q (g a) 0 - iteratedDeriv q (h a) 0 • evec‖ ≤ K * σ a ^ accuracy := by
    filter_upwards [small] with a ha q hq le
    have read := proj.transverse_remainder_norm keep (iteratedDeriv q (g a) 0)
    change ‖iteratedDeriv q (g a) 0 - iteratedDeriv q (g a) 0 transverse • evec‖ ≤ _ at read
    rw [← hDeriv] at read
    have deriv : proj.project (iteratedDeriv q (g a) 0) =
        iteratedFDeriv ℝ q (proj.project ∘ V.atStart) (E.anchors.point a) (fun _ => dir) := by
      rw [projEq,← iteratedDeriv_linear_postcomp (g a) Lp q (gSmooth a q)]
      change iteratedDeriv q (fun τ : ℝ => (Lp ∘ V.atStart) (E.anchors.point a + τ • dir)) 0 = _
      have smooth := (Lp.analyticAt _).comp (V.earlier.analytic_input _ (E.anchors.admissible a))
      exact iteratedDeriv_directional _ _ _ _ smooth.contDiffAt
    exact read.trans (deriv.symm ▸ ha q hq le)
  have other (q : ℕ) (hq : 0 < q) (le : q ≤ order) :
      Tendsto (fun a => (σ a)⁻¹ • (iteratedDeriv q (g a) 0 - iteratedDeriv q (h a) 0 • evec)) atTop (𝓝 0) := by
    have lim : Tendsto (fun a => K * σ a ^ (accuracy-1)) atTop (𝓝 0) := by
      simpa only [zero_pow (show accuracy-1 ≠ 0 by omega),mul_zero] using (decay.pow (accuracy-1)).const_mul K
    refine squeeze_zero_norm' ?_ lim
    filter_upwards [smallOther,positive] with a ha hp
    have bound := ha q hq le
    rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hp]
    calc (σ a)⁻¹ * ‖iteratedDeriv q (g a) 0 - iteratedDeriv q (h a) 0 • evec‖
        ≤ (σ a)⁻¹ * (K * σ a ^ accuracy) := mul_le_mul_of_nonneg_left bound (inv_nonneg.mpr hp.le)
      _ = K * σ a ^ (accuracy-1) := by
        have eq : σ a ^ accuracy = σ a ^ (accuracy-1) * σ a := by
          rw [← pow_succ,show accuracy-1+1=accuracy by omega]
        have hp' : 0 < σ a := hp
        rw [eq]
        calc (σ a)⁻¹ * (K * (σ a ^ (accuracy-1) * σ a)) =
            (K * σ a ^ (accuracy-1)) * ((σ a)⁻¹ * σ a) := by ring
          _ = _ := by rw [inv_mul_cancel₀ hp'.ne',mul_one]
  have track := V.earlier.tracks_anchors
  have inside : ∀ᶠ a in atTop, V.atStart (E.anchors.point a) ∈ I.field.core.realDomain :=
    Eventually.of_forall fun a => V.earlier.inside _ (E.anchors.admissible a)
  have strictJets (q : ℕ) : Tendsto (fun a => iteratedFDeriv ℝ q f (g a 0)) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε he
    filter_upwards [R.regular.jets_tracking calculus track inside q (half_pos he)] with a ha
    rw [dist_zero_right,here]
    exact ha.2.trans_lt (half_lt_self he)
  have analytic := R.regular.jets_tracking calculus track inside order one_pos
  obtain ⟨N,hN⟩ := eventually_atTop.mp (positive.and analytic)
  have uLimit : Tendsto u atTop (𝓝 (E.b j)) := tendsto_pi_nhds.mp E.anchors.ordinary_converges j
  have shift : Tendsto (fun a : ℕ => a+N) atTop atTop := tendsto_add_atTop_nat N
  have jets := implicit_width_curve_jets f (fun a => g (a+N)) (fun a => h (a+N))
    (fun a => σ (a+N)) (fun a => u (a+N)) evec order
    (fun a => (hN _ (by omega)).1) (decay.comp shift) (E.b j) (uLimit.comp shift)
    (fun a => by rw [here]; exact (hN _ (by omega)).2.1.contDiffAt)
    (fun a => gSmooth (a+N) order) (fun a => actualEq (a+N))
    (by
      refine (width.comp shift).congr fun a => ?_
      change _ = f (g (a+N) 0) / σ (a+N)
      rw [here]
      rfl)
    (fun q _ _ => (strictJets q).comp shift) (fun q hq le => (other q hq le).comp shift)
  refine ⟨K,hK,smallOther,?_⟩
  intro q hq le
  exact ⟨(tendsto_add_atTop_iff_nat N).mp (jets q hq le).1,other q hq le,
    (tendsto_add_atTop_iff_nat N).mp (jets q hq le).2⟩

/-- The normalized transverse and other-coordinate jets. -/
theorem normalized_front_jet (R : LiftRequest X I L) (calculus : Packages.FormulaPacketClosure source)
    {ρ : ℕ → ℝ} {power order accuracy : ℕ} (compare : R.compareAt V D E ρ power order accuracy)
    (fresh : R.mode.fresh=1) (j : Fin E.n) (first : j.val=0) (large : 1 < accuracy)
    (positive : ∀ᶠ a in atTop, 0 < V.hitScale ρ a) (decay : Tendsto (V.hitScale ρ) atTop (𝓝 0))
    (width : Tendsto (fun a => R.width.current I (V.atStart (E.anchors.point a)) / V.hitScale ρ a) atTop (𝓝 1))
    (equation : ∀ x ∈ E.field.core.realDomain,
      V.atStart x R.augmented.transverseIndex = R.width.current I (V.atStart x) * x (Fin.castAdd E.k j)) :
    let g := fun a (τ : ℝ) => V.atStart (E.anchors.point a + τ • Pi.single (Fin.castAdd E.k j) 1)
    let h := fun a (τ : ℝ) => g a τ R.augmented.transverseIndex
    ∀ q, 0 < q → q ≤ order →
      Tendsto (fun a => iteratedDeriv q (h a) 0 / V.hitScale ρ a) atTop (𝓝 (if q=1 then 1 else 0)) ∧
      Tendsto (fun a => (V.hitScale ρ a)⁻¹ • (iteratedDeriv q (g a) 0 -
        iteratedDeriv q (h a) 0 • Pi.single R.augmented.transverseIndex 1)) atTop (𝓝 0) := by
  obtain ⟨K,hK,small,jets⟩ := R.normalized_front_jet_with_width calculus compare fresh j first large
    positive decay width equation
  exact fun q hq le => ⟨(jets q hq le).1,(jets q hq le).2.1⟩

#print axioms normalized_front_jet_with_width
#print axioms normalized_front_jet

end Hilbert16.CleanRoom.LiftRequest
