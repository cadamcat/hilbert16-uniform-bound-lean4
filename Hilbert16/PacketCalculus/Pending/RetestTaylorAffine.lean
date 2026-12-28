import Hilbert16.Blueprint.ComplexFiniteJet
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.Pending.RetestExtractionIdentity
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TaylorRetest
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.ArrayTransportAlgebra
import Hilbert16.Retest.ChartCalculus
import Hilbert16.Retest.CoefficientFiber
import Hilbert16.Retest.CoefficientTransport
import Hilbert16.Retest.FlagInsertion
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.InsertionTransport
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Retest.SupportAlgebra
/-! # Finite Taylor extraction after a fixed affine ordinary pullback -/

noncomputable section

namespace Hilbert16.PacketCalculus

open Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

private theorem affine_directionalDerivative_pullback
    {n n' : ℕ} {b : Space n} {b' : Space n'}
    (a : Space n) (G : Space n' →L[ℝ] Space n) (g : Space n' → Space n)
    (hg : ∀ t, g t = a + G t) (hga : AnalyticAt ℝ g b') (hgb : g b' = b)
    (v : Space n') (f : ComplexOrdinaryGerm b) :
    ComplexOrdinaryGerm.directionalDerivative v
        (ComplexOrdinaryGerm.pullback g hga hgb f) =
      ∑ j : Fin n,
        ComplexOrdinaryGerm.ofFun (fun _ : Space n' => ((G v) j : ℂ)) analyticAt_const *
          ComplexOrdinaryGerm.pullback g hga hgb
            (ComplexOrdinaryGerm.directionalDerivative (Pi.single j 1) f) := by
  classical
  apply Subtype.ext
  rw [ComplexOrdinaryGerm.directionalDerivative_pullback]
  have hf : ComplexOrdinaryGerm.ofFun (ComplexOrdinaryGerm.representative f)
      (ComplexOrdinaryGerm.analytic_representative f) = f :=
    ComplexOrdinaryGerm.ofFun_representative f
  have hdir (j : Fin n) :
      ComplexOrdinaryGerm.directionalDerivative (Pi.single j 1) f =
        ComplexOrdinaryGerm.directionalDerivative (Pi.single j 1)
          (ComplexOrdinaryGerm.ofFun (ComplexOrdinaryGerm.representative f)
            (ComplexOrdinaryGerm.analytic_representative f)) := by
    exact (congrArg (ComplexOrdinaryGerm.directionalDerivative (Pi.single j 1)) hf).symm
  have hrep (j : Fin n) :
      (ComplexOrdinaryGerm.pullback g hga hgb
        (ComplexOrdinaryGerm.directionalDerivative (Pi.single j 1) f)).val =
        ((fun z : Space n' =>
          fderiv ℝ (ComplexOrdinaryGerm.representative f) (g z) (Pi.single j 1)) :
            Germ (𝓝 b') ℂ) := by
    rw [hdir]
    change ((ComplexOrdinaryGerm.directionalDerivative (Pi.single j 1)
      (ComplexOrdinaryGerm.ofFun (ComplexOrdinaryGerm.representative f)
        (ComplexOrdinaryGerm.analytic_representative f))).val).compTendsto g
        (hgb ▸ hga.continuousAt) = _
    rw [ComplexOrdinaryGerm.directionalDerivative_ofFun, Germ.coe_compTendsto]
    rfl
  change ((fun z : Space n' =>
      fderiv ℝ (ComplexOrdinaryGerm.representative f) (g z)
        (fderiv ℝ g z v)) : Germ (𝓝 b') ℂ) =
    (complexAnalyticGermSubring b').subtype
      (∑ j : Fin n,
        ComplexOrdinaryGerm.ofFun (fun _ : Space n' => ((G v) j : ℂ)) analyticAt_const *
          ComplexOrdinaryGerm.pullback g hga hgb
            (ComplexOrdinaryGerm.directionalDerivative (Pi.single j 1) f))
  rw [map_sum]
  simp only [map_mul]
  change ((fun z : Space n' =>
      fderiv ℝ (ComplexOrdinaryGerm.representative f) (g z)
        (fderiv ℝ g z v)) : Germ (𝓝 b') ℂ) =
    ∑ j : Fin n,
      ((fun _ : Space n' => ((G v) j : ℂ)) : Germ (𝓝 b') ℂ) *
        (ComplexOrdinaryGerm.pullback g hga hgb
          (ComplexOrdinaryGerm.directionalDerivative (Pi.single j 1) f)).val
  simp_rw [hrep]
  simp_rw [← Germ.coe_mul]
  rw [← Germ.coe_sum]
  apply Germ.coe_eq.mpr
  have hgf : g = fun t => a + G t := funext hg
  have hderiv (z : Space n') : fderiv ℝ g z v = G v := by
    rw [hgf, fderiv_const_add]
    have hG : fderiv ℝ (G : Space n' → Space n) z = G :=
      (G.hasFDerivAt (x := z)).fderiv
    exact congrArg (fun L : Space n' →L[ℝ] Space n => L v) hG
  have hv : G v = ∑ j : Fin n, (G v) j • Pi.single j (1 : ℝ) := by
    funext k'
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single k']
    · simp
    · intro j _ hj
      have h0 : (Pi.single (M := fun _ : Fin n => ℝ) j (1 : ℝ)) k' = 0 := by
        simp [Ne.symm hj]
      simp [h0]
    · simp
  filter_upwards [] with z
  simp only [Pi.mul_apply, Finset.sum_apply]
  calc
    fderiv ℝ (ComplexOrdinaryGerm.representative f) (g z) (fderiv ℝ g z v) =
        fderiv ℝ (ComplexOrdinaryGerm.representative f) (g z) (G v) := by rw [hderiv z]
    _ = fderiv ℝ (ComplexOrdinaryGerm.representative f) (g z)
        (∑ j : Fin n, (G v) j • Pi.single j (1 : ℝ)) := by
          exact congrArg (fderiv ℝ (ComplexOrdinaryGerm.representative f) (g z)) hv
    _ = ∑ j : Fin n, ((G v) j : ℂ) *
        fderiv ℝ (ComplexOrdinaryGerm.representative f) (g z) (Pi.single j 1) := by
      simp only [map_sum, map_smul, RCLike.real_smul_eq_coe_mul (K := ℂ)]
      apply Finset.sum_congr rfl
      intro j hj
      rfl

private theorem coordinateDerivative_chartConstant_mul
    {Context : Type*} {c : Retest.OrdinaryChart Context} (i : Fin c.dimension)
    (z : ℂ) (f : ComplexChartGerm c) :
    ComplexChartGerm.coordinateDerivative i (chartConstant c z * f) =
      chartConstant c z * ComplexChartGerm.coordinateDerivative i f := by
  apply ComplexChartGerm.ext
  change ComplexOrdinaryGerm.directionalDerivative (Pi.single i 1)
      ((chartConstant c z).germ * f.germ) =
    (chartConstant c z).germ * ComplexOrdinaryGerm.directionalDerivative (Pi.single i 1) f.germ
  rw [ComplexOrdinaryGerm.directionalDerivative_mul]
  have hconst : ComplexOrdinaryGerm.directionalDerivative (Pi.single i 1)
      (chartConstant c z).germ = 0 := by
    change ComplexOrdinaryGerm.directionalDerivative (Pi.single i 1)
      (ComplexOrdinaryGerm.ofFun (fun _ : Space c.dimension => z) analyticAt_const) = 0
    apply Subtype.ext
    change ((fun y : Space c.dimension =>
      fderiv ℝ (fun _ : Space c.dimension => z) y (Pi.single i 1)) :
        Germ (𝓝 c.point) ℂ) = 0
    apply Germ.coe_eq.mpr
    filter_upwards [] with y
    simp [fderiv_const_apply]
  rw [hconst]
  simp

private theorem affine_coordinateDerivative_pullback
    {Context : Type*} {c d : Retest.OrdinaryChart Context}
    (a : Space d.dimension) (G : Space c.dimension →L[ℝ] Space d.dimension)
    (ψ : Retest.OrdinaryChartMap c d)
    (haffine : ∀ t, ψ.toFun t = a + G t) (i : Fin c.dimension)
    (f : ComplexChartGerm d) :
    ComplexChartGerm.coordinateDerivative i (ComplexChartMap.pullback ψ f) =
      ∑ j : Fin d.dimension,
        chartConstant c (Complex.ofReal (G (Pi.single i 1) j)) *
          ComplexChartMap.pullback ψ (ComplexChartGerm.coordinateDerivative j f) := by
  apply ComplexChartGerm.ext
  change ComplexOrdinaryGerm.directionalDerivative (Pi.single i 1)
      (ComplexOrdinaryGerm.pullback ψ.toFun ψ.analytic ψ.map_point f.germ) =
    ComplexChartGerm.ringEquiv c
      (∑ j : Fin d.dimension,
        chartConstant c (Complex.ofReal (G (Pi.single i 1) j)) *
          ComplexChartMap.pullback ψ (ComplexChartGerm.coordinateDerivative j f))
  rw [map_sum]
  simp only [map_mul]
  exact affine_directionalDerivative_pullback a G ψ.toFun haffine ψ.analytic ψ.map_point
    (Pi.single i 1) f.germ

private theorem chartConstant_mul {Context : Type*} (c : Retest.OrdinaryChart Context)
    (z w : ℂ) : chartConstant c z * chartConstant c w = chartConstant c (z * w) := by
  apply ComplexChartGerm.ext
  apply Subtype.ext
  change ((fun _ : Space c.dimension => z) : Germ (𝓝 c.point) ℂ) *
      ((fun _ : Space c.dimension => w) : Germ (𝓝 c.point) ℂ) =
    ((fun _ : Space c.dimension => z * w) : Germ (𝓝 c.point) ℂ)
  rw [← Germ.coe_mul]
  rfl

private theorem chartConstant_one {Context : Type*} (c : Retest.OrdinaryChart Context) :
    chartConstant c 1 = 1 := by
  apply ComplexChartGerm.ext
  apply Subtype.ext
  rfl

private def affineJetFactor {Context : Type*} (c : Retest.OrdinaryChart Context)
    {p k n : ℕ} (G : Space p →L[ℝ] Space n)
    (slots : Fin k → Fin p) (assignment : Fin k → Fin n) :
    ComplexChartGerm c :=
  chartConstant c (∏ i, Complex.ofReal (G (Pi.single (slots i) 1) (assignment i)))

private theorem affineJetFactor_cons {Context : Type*} (c : Retest.OrdinaryChart Context)
    {p k n : ℕ} (G : Space p →L[ℝ] Space n)
    (i : Fin p) (slots : Fin k → Fin p)
    (j : Fin n) (assignment : Fin k → Fin n) :
    affineJetFactor c G (Fin.cons i slots) (Fin.cons j assignment) =
      chartConstant c (Complex.ofReal (G (Pi.single i 1) j)) *
        affineJetFactor c G slots assignment := by
  simp [affineJetFactor, Fin.prod_univ_succ, chartConstant_mul]

private theorem affine_iteratedJet_pullback
    {Context : Type*} {c d : Retest.OrdinaryChart Context}
    (a : Space d.dimension) (G : Space c.dimension →L[ℝ] Space d.dimension)
    (ψ : Retest.OrdinaryChartMap c d)
    (haffine : ∀ t, ψ.toFun t = a + G t)
    (word : List (Fin c.dimension)) (f : ComplexChartGerm d) :
    ComplexChartGerm.iteratedJet word (ComplexChartMap.pullback ψ f) =
      ∑ assignment : Fin word.length → Fin d.dimension,
        affineJetFactor c G (fun i => word.get i) assignment *
          ComplexChartMap.pullback ψ
            (ComplexChartGerm.iteratedJet (List.ofFn assignment) f) := by
  classical
  induction word with
  | nil =>
      simp [ComplexChartGerm.iteratedJet, affineJetFactor, chartConstant_one]
  | cons i word ih =>
      change ComplexChartGerm.coordinateDerivativeHom i
        (ComplexChartGerm.iteratedJet word (ComplexChartMap.pullback ψ f)) = _
      rw [ih, map_sum]
      calc
        _ = ∑ assignment : Fin word.length → Fin d.dimension,
            affineJetFactor c G (fun q => word.get q) assignment *
              ComplexChartGerm.coordinateDerivative i
                (ComplexChartMap.pullback ψ
                  (ComplexChartGerm.iteratedJet (List.ofFn assignment) f)) := by
          apply Finset.sum_congr rfl
          intro assignment hassignment
          exact coordinateDerivative_chartConstant_mul i
            (∏ q, Complex.ofReal (G (Pi.single (word.get q) 1) (assignment q)))
            (ComplexChartMap.pullback ψ
              (ComplexChartGerm.iteratedJet (List.ofFn assignment) f))
        _ = ∑ assignment : Fin word.length → Fin d.dimension,
            ∑ j : Fin d.dimension,
              affineJetFactor c G (fun q => word.get q) assignment *
                (chartConstant c (Complex.ofReal (G (Pi.single i 1) j)) *
                  ComplexChartMap.pullback ψ
                    (ComplexChartGerm.coordinateDerivative j
                      (ComplexChartGerm.iteratedJet (List.ofFn assignment) f))) := by
          apply Finset.sum_congr rfl
          intro assignment hassignment
          rw [affine_coordinateDerivative_pullback a G ψ haffine i]
          rw [Finset.mul_sum]
        _ = ∑ assignment : Fin word.length → Fin d.dimension,
            ∑ j : Fin d.dimension,
              affineJetFactor c G (fun q => (i :: word).get q) (Fin.cons j assignment) *
                ComplexChartMap.pullback ψ
                  (ComplexChartGerm.iteratedJet
                    (List.ofFn (Fin.cons j assignment)) f) := by
          apply Finset.sum_congr rfl
          intro assignment hassignment
          apply Finset.sum_congr rfl
          intro j hj
          have hslots : (fun q : Fin (word.length + 1) => (i :: word).get q) =
              Fin.cons i (fun q => word.get q) := by
            funext q
            refine Fin.cases ?_ (fun q => ?_) q <;> simp
          have hfactor := congrArg
            (fun slots => affineJetFactor c G slots (Fin.cons j assignment)) hslots
          have hjet : ComplexChartMap.pullback ψ
              (ComplexChartGerm.coordinateDerivative j
                (ComplexChartGerm.iteratedJet (List.ofFn assignment) f)) =
              ComplexChartMap.pullback ψ
                (ComplexChartGerm.iteratedJet (List.ofFn (Fin.cons j assignment)) f) := by
            simp only [List.ofFn_cons, ComplexChartGerm.iteratedJet,
              AddMonoidHom.comp_apply, ComplexChartGerm.coordinateDerivativeHom]
            rfl
          have hcons := affineJetFactor_cons c G i (fun q => word.get q) j assignment
          calc
            _ = affineJetFactor c G (fun q => word.get q) assignment *
                (chartConstant c (Complex.ofReal (G (Pi.single i 1) j)) *
                  ComplexChartMap.pullback ψ
                    (ComplexChartGerm.iteratedJet
                    (List.ofFn (Fin.cons j assignment)) f)) := by
              exact congrArg
                (fun z => affineJetFactor c G (fun q => word.get q) assignment *
                  (chartConstant c (Complex.ofReal (G (Pi.single i 1) j)) * z)) hjet
            _ = (chartConstant c (Complex.ofReal (G (Pi.single i 1) j)) *
                affineJetFactor c G (fun q => word.get q) assignment) *
                ComplexChartMap.pullback ψ
                  (ComplexChartGerm.iteratedJet
                    (List.ofFn (Fin.cons j assignment)) f) := by ac_rfl
            _ = affineJetFactor c G (Fin.cons i (fun q => word.get q))
                (Fin.cons j assignment) *
                ComplexChartMap.pullback ψ
                  (ComplexChartGerm.iteratedJet
                    (List.ofFn (Fin.cons j assignment)) f) := by
              exact congrArg (fun z => z * ComplexChartMap.pullback ψ
                (ComplexChartGerm.iteratedJet
                  (List.ofFn (Fin.cons j assignment)) f)) hcons.symm
            _ = affineJetFactor c G (fun q => (i :: word).get q)
                (Fin.cons j assignment) *
                ComplexChartMap.pullback ψ
                  (ComplexChartGerm.iteratedJet
                    (List.ofFn (Fin.cons j assignment)) f) := by
              exact congrArg (fun z => z * ComplexChartMap.pullback ψ
                (ComplexChartGerm.iteratedJet
                  (List.ofFn (Fin.cons j assignment)) f)) hfactor.symm
        _ = ∑ p : Fin d.dimension × (Fin word.length → Fin d.dimension),
            affineJetFactor c G (fun q => (i :: word).get q) (Fin.cons p.1 p.2) *
              ComplexChartMap.pullback ψ
                (ComplexChartGerm.iteratedJet (List.ofFn (Fin.cons p.1 p.2)) f) := by
          rw [Finset.sum_comm, Fintype.sum_prod_type]
        _ = ∑ assignment : Fin (word.length + 1) → Fin d.dimension,
            affineJetFactor c G (fun q => (i :: word).get q) assignment *
              ComplexChartMap.pullback ψ
                (ComplexChartGerm.iteratedJet (List.ofFn assignment) f) := by
          apply Fintype.sum_equiv
            (Fin.consEquiv (fun _ : Fin (word.length + 1) => Fin d.dimension))
          intro p
          simp only [Fin.consEquiv, Equiv.coe_fn_mk]

private theorem complexChartPullback_comp
    {Context : Type*} {c d e : Retest.OrdinaryChart Context}
    (φ : Retest.OrdinaryChartMap c d) (ψ : Retest.OrdinaryChartMap d e)
    (θ : Retest.OrdinaryChartMap c e)
    (hcomp : θ.toFun = ψ.toFun ∘ φ.toFun) (f : ComplexChartGerm e) :
    ComplexChartMap.pullback φ (ComplexChartMap.pullback ψ f) =
      ComplexChartMap.pullback θ f := by
  apply ComplexChartGerm.ext
  let r := ComplexOrdinaryGerm.representative f.germ
  let hr := ComplexOrdinaryGerm.analytic_representative f.germ
  have hf : f.germ = ComplexOrdinaryGerm.ofFun r hr :=
    (ComplexOrdinaryGerm.ofFun_representative f.germ).symm
  change ComplexOrdinaryGerm.pullback φ.toFun φ.analytic φ.map_point
      (ComplexOrdinaryGerm.pullback ψ.toFun ψ.analytic ψ.map_point f.germ) =
    ComplexOrdinaryGerm.pullback θ.toFun θ.analytic θ.map_point f.germ
  rw [hf]
  simp only [ComplexOrdinaryGerm.pullback_ofFun]
  apply (ComplexOrdinaryGerm.ofFun_eq_iff _ _).2
  filter_upwards [] with x
  simp [Function.comp_def, hcomp]

private theorem complexChartPullback_chartConstant
    {Context : Type*} {c d : Retest.OrdinaryChart Context}
    (φ : Retest.OrdinaryChartMap c d) (z : ℂ) :
    ComplexChartMap.pullback φ (chartConstant d z) = chartConstant c z := by
  apply ComplexChartGerm.ext
  change ComplexOrdinaryGerm.pullback φ.toFun φ.analytic φ.map_point
      (ComplexOrdinaryGerm.ofFun (fun _ : Space d.dimension => z) analyticAt_const) =
    ComplexOrdinaryGerm.ofFun (fun _ : Space c.dimension => z) analyticAt_const
  rw [ComplexOrdinaryGerm.pullback_ofFun]
  apply (ComplexOrdinaryGerm.ofFun_eq_iff _ _).2
  filter_upwards [] with x
  rfl

private theorem prod_chartConstant {Context : Type*} {c : Retest.OrdinaryChart Context}
    {ι : Type*} [Fintype ι] [DecidableEq ι] (z : ι → ℂ) :
    (∏ i, chartConstant c (z i)) = chartConstant c (∏ i, z i) := by
  classical
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simp [chartConstant_one]
  | @insert i s hi ih => simp [hi, ih, chartConstant_mul]

private theorem affine_increment_product
    {Context : Type*} {c : Retest.OrdinaryChart Context} {m n n' : ℕ}
    (G : Space n' →L[ℝ] Space n)
    (increment : Fin n' → Retest.CoefficientArray m (ComplexChartGerm c))
    (incrementOld : Fin n → Retest.CoefficientArray m (ComplexChartGerm c))
    (hinc : ∀ j ν, (incrementOld j).coeff ν =
      ∑ l, chartConstant c (Complex.ofReal (G (Pi.single l 1) j)) *
        (increment l).coeff ν)
    (word : List (Retest.FlagExponent m))
    (assignmentOld : Fin word.length → Fin n) :
    ∏ i, (incrementOld (assignmentOld i)).coeff (word.get i) =
      ∑ assignment : Fin word.length → Fin n',
        affineJetFactor c G assignment assignmentOld *
          ∏ i, (increment (assignment i)).coeff (word.get i) := by
  classical
  calc
    ∏ i, (incrementOld (assignmentOld i)).coeff (word.get i) =
        ∏ i, ∑ l, chartConstant c (Complex.ofReal (G (Pi.single l 1) (assignmentOld i))) *
          (increment l).coeff (word.get i) := by
      apply Finset.prod_congr rfl
      intro i hi
      exact hinc (assignmentOld i) (word.get i)
    _ = ∑ assignment : Fin word.length → Fin n',
        ∏ i, chartConstant c (Complex.ofReal (G (Pi.single (assignment i) 1)
          (assignmentOld i))) * (increment (assignment i)).coeff (word.get i) := by
      rw [Fintype.prod_sum]
    _ = ∑ assignment : Fin word.length → Fin n',
        affineJetFactor c G assignment assignmentOld *
          ∏ i, (increment (assignment i)).coeff (word.get i) := by
      apply Finset.sum_congr rfl
      intro assignment hassignment
      calc
        ∏ i, chartConstant c (Complex.ofReal (G (Pi.single (assignment i) 1)
              (assignmentOld i))) * (increment (assignment i)).coeff (word.get i) =
            (∏ i, chartConstant c
                (Complex.ofReal (G (Pi.single (assignment i) 1) (assignmentOld i)))) *
              ∏ i, (increment (assignment i)).coeff (word.get i) := by
          rw [Finset.prod_mul_distrib]
        _ = affineJetFactor c G assignment assignmentOld *
              ∏ i, (increment (assignment i)).coeff (word.get i) := by
          rw [prod_chartConstant]
          rfl

private theorem affine_iteratedJet_pullback_ofFn
    {Context : Type*} {c d : Retest.OrdinaryChart Context}
    (a : Space d.dimension) (G : Space c.dimension →L[ℝ] Space d.dimension)
    (ψ : Retest.OrdinaryChartMap c d)
    (haffine : ∀ t, ψ.toFun t = a + G t)
    {k : ℕ} (slots : Fin k → Fin c.dimension) (f : ComplexChartGerm d) :
    ComplexChartGerm.iteratedJet (List.ofFn slots) (ComplexChartMap.pullback ψ f) =
      ∑ assignment : Fin k → Fin d.dimension,
        affineJetFactor c G slots assignment *
          ComplexChartMap.pullback ψ
            (ComplexChartGerm.iteratedJet (List.ofFn assignment) f) := by
  classical
  induction k with
  | zero =>
      simp [ComplexChartGerm.iteratedJet, affineJetFactor, chartConstant_one]
  | succ k ih =>
      let i := slots 0
      let tail : Fin k → Fin c.dimension := fun q => slots q.succ
      have hslots : slots = Fin.cons i tail := by
        funext q
        refine Fin.cases ?_ (fun q => ?_) q <;> rfl
      rw [hslots]
      simp only [List.ofFn_cons]
      change ComplexChartGerm.coordinateDerivativeHom i
        (ComplexChartGerm.iteratedJet (List.ofFn tail) (ComplexChartMap.pullback ψ f)) = _
      rw [ih tail, map_sum]
      calc
        _ = ∑ assignment : Fin k → Fin d.dimension,
            affineJetFactor c G tail assignment *
              ComplexChartGerm.coordinateDerivative i
                (ComplexChartMap.pullback ψ
                  (ComplexChartGerm.iteratedJet (List.ofFn assignment) f)) := by
          apply Finset.sum_congr rfl
          intro assignment hassignment
          exact coordinateDerivative_chartConstant_mul i
            (∏ q, Complex.ofReal (G (Pi.single (tail q) 1) (assignment q)))
            (ComplexChartMap.pullback ψ
              (ComplexChartGerm.iteratedJet (List.ofFn assignment) f))
        _ = ∑ assignment : Fin k → Fin d.dimension,
            ∑ j : Fin d.dimension,
              affineJetFactor c G tail assignment *
                (chartConstant c (Complex.ofReal (G (Pi.single i 1) j)) *
                  ComplexChartMap.pullback ψ
                    (ComplexChartGerm.coordinateDerivative j
                      (ComplexChartGerm.iteratedJet (List.ofFn assignment) f))) := by
          apply Finset.sum_congr rfl
          intro assignment hassignment
          rw [affine_coordinateDerivative_pullback a G ψ haffine i]
          rw [Finset.mul_sum]
        _ = ∑ assignment : Fin k → Fin d.dimension,
            ∑ j : Fin d.dimension,
              affineJetFactor c G (Fin.cons i tail) (Fin.cons j assignment) *
                ComplexChartMap.pullback ψ
                  (ComplexChartGerm.iteratedJet
                    (List.ofFn (Fin.cons j assignment)) f) := by
          apply Finset.sum_congr rfl
          intro assignment hassignment
          apply Finset.sum_congr rfl
          intro j hj
          have hjet : ComplexChartMap.pullback ψ
              (ComplexChartGerm.coordinateDerivative j
                (ComplexChartGerm.iteratedJet (List.ofFn assignment) f)) =
              ComplexChartMap.pullback ψ
                (ComplexChartGerm.iteratedJet (List.ofFn (Fin.cons j assignment)) f) := by
            simp only [List.ofFn_cons, ComplexChartGerm.iteratedJet,
              AddMonoidHom.comp_apply, ComplexChartGerm.coordinateDerivativeHom]
            rfl
          have hfactor := affineJetFactor_cons c G i tail j assignment
          calc
            _ = affineJetFactor c G tail assignment *
                (chartConstant c (Complex.ofReal (G (Pi.single i 1) j)) *
                  ComplexChartMap.pullback ψ
                    (ComplexChartGerm.iteratedJet
                      (List.ofFn (Fin.cons j assignment)) f)) := by
              exact congrArg
                (fun z => affineJetFactor c G tail assignment *
                  (chartConstant c (Complex.ofReal (G (Pi.single i 1) j)) * z)) hjet
            _ = (chartConstant c (Complex.ofReal (G (Pi.single i 1) j)) *
                affineJetFactor c G tail assignment) *
                ComplexChartMap.pullback ψ
                  (ComplexChartGerm.iteratedJet
                    (List.ofFn (Fin.cons j assignment)) f) := by ac_rfl
            _ = affineJetFactor c G (Fin.cons i tail) (Fin.cons j assignment) *
                ComplexChartMap.pullback ψ
                  (ComplexChartGerm.iteratedJet
                    (List.ofFn (Fin.cons j assignment)) f) := by
              exact congrArg (fun z => z * ComplexChartMap.pullback ψ
                (ComplexChartGerm.iteratedJet
                  (List.ofFn (Fin.cons j assignment)) f)) hfactor.symm
        _ = ∑ p : Fin d.dimension × (Fin k → Fin d.dimension),
            affineJetFactor c G (Fin.cons i tail) (Fin.cons p.1 p.2) *
              ComplexChartMap.pullback ψ
                (ComplexChartGerm.iteratedJet (List.ofFn (Fin.cons p.1 p.2)) f) := by
          rw [Finset.sum_comm, Fintype.sum_prod_type]
        _ = ∑ assignment : Fin (k + 1) → Fin d.dimension,
            affineJetFactor c G (Fin.cons i tail) assignment *
              ComplexChartMap.pullback ψ
                (ComplexChartGerm.iteratedJet (List.ofFn assignment) f) := by
          apply Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (k + 1) => Fin d.dimension))
          intro p
          simp only [Fin.consEquiv, Equiv.coe_fn_mk]

private theorem addMonoidHom_sum_apply {ι : Type*} {α β : Type*}
    [AddCommMonoid α] [AddCommMonoid β] (s : Finset ι)
    (f : ι → α →+ β) (x : α) : (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp [hi, ih]

private theorem coordinateTaylorJet_affinePullback
    {Context : Type*} {c d e : Retest.OrdinaryChart Context} {m : ℕ}
    (a : Space e.dimension) (G : Space d.dimension →L[ℝ] Space e.dimension)
    (ψ : Retest.OrdinaryChartMap d e)
    (haffine : ∀ t, ψ.toFun t = a + G t)
    (φ : Retest.OrdinaryChartMap c d) (θ : Retest.OrdinaryChartMap c e)
    (hcomp : θ.toFun = ψ.toFun ∘ φ.toFun)
    (increment : Fin d.dimension → Retest.CoefficientArray m (ComplexChartGerm c))
    (incrementOld : Fin e.dimension → Retest.CoefficientArray m (ComplexChartGerm c))
    (hinc : ∀ j ν, (incrementOld j).coeff ν =
      ∑ l, chartConstant c (Complex.ofReal (G (Pi.single l 1) j)) *
        (increment l).coeff ν)
    (word : List (Retest.FlagExponent m)) (f : ComplexChartGerm e) :
    coordinateTaylorJet φ increment word (ComplexChartMap.pullback ψ f) =
      coordinateTaylorJet θ incrementOld word f := by
  classical
  let normalization := chartConstant c ((word.length.factorial : ℂ)⁻¹)
  have hterm (slots : Fin word.length → Fin d.dimension) :
      (normalization * ∏ i, (increment (slots i)).coeff (word.get i)) *
          ComplexChartMap.pullback φ
            (ComplexChartGerm.iteratedJet (List.ofFn slots)
              (ComplexChartMap.pullback ψ f)) =
        ∑ oldSlots : Fin word.length → Fin e.dimension,
          (normalization * ∏ i, (increment (slots i)).coeff (word.get i)) *
            (affineJetFactor c G slots oldSlots *
              ComplexChartMap.pullback θ
                (ComplexChartGerm.iteratedJet (List.ofFn oldSlots) f)) := by
    rw [affine_iteratedJet_pullback_ofFn a G ψ haffine slots f]
    simp only [map_sum, map_mul, Finset.mul_sum, mul_assoc]
    apply Finset.sum_congr rfl
    intro oldSlots holdSlots
    have hfactor : ComplexChartMap.pullback φ (affineJetFactor d G slots oldSlots) =
        affineJetFactor c G slots oldSlots := by
      simp [affineJetFactor, complexChartPullback_chartConstant]
    rw [hfactor, complexChartPullback_comp φ ψ θ hcomp]
  unfold coordinateTaylorJet
  rw [addMonoidHom_sum_apply, addMonoidHom_sum_apply]
  simp only [ComplexChartMap.weightedJet]
  calc
    _ = ∑ slots : Fin word.length → Fin d.dimension,
          ∑ oldSlots : Fin word.length → Fin e.dimension,
            (normalization * ∏ i, (increment (slots i)).coeff (word.get i)) *
              (affineJetFactor c G slots oldSlots *
                ComplexChartMap.pullback θ
                  (ComplexChartGerm.iteratedJet (List.ofFn oldSlots) f)) := by
      apply Finset.sum_congr rfl
      intro slots hslots
      exact hterm slots
    _ = ∑ oldSlots : Fin word.length → Fin e.dimension,
          ∑ slots : Fin word.length → Fin d.dimension,
            (normalization * ∏ i, (increment (slots i)).coeff (word.get i)) *
              (affineJetFactor c G slots oldSlots *
                ComplexChartMap.pullback θ
                  (ComplexChartGerm.iteratedJet (List.ofFn oldSlots) f)) := by
      rw [Finset.sum_comm]
    _ = ∑ oldSlots : Fin word.length → Fin e.dimension,
          (normalization * ∏ i, (incrementOld (oldSlots i)).coeff (word.get i)) *
            ComplexChartMap.pullback θ
              (ComplexChartGerm.iteratedJet (List.ofFn oldSlots) f) := by
      apply Finset.sum_congr rfl
      intro oldSlots holdSlots
      have hprod := affine_increment_product G increment incrementOld hinc word oldSlots
      calc
        _ = (normalization *
              (∑ slots : Fin word.length → Fin d.dimension,
                affineJetFactor c G slots oldSlots *
                  ∏ i, (increment (slots i)).coeff (word.get i))) *
              ComplexChartMap.pullback θ
                (ComplexChartGerm.iteratedJet (List.ofFn oldSlots) f) := by
          calc
            _ = ∑ slots : Fin word.length → Fin d.dimension,
                  (normalization *
                    (affineJetFactor c G slots oldSlots *
                      ∏ i, (increment (slots i)).coeff (word.get i))) *
                    ComplexChartMap.pullback θ
                      (ComplexChartGerm.iteratedJet (List.ofFn oldSlots) f) := by
              apply Finset.sum_congr rfl
              intro slots hslots
              ring
            _ = (∑ slots : Fin word.length → Fin d.dimension,
                  normalization *
                    (affineJetFactor c G slots oldSlots *
                      ∏ i, (increment (slots i)).coeff (word.get i))) *
                  ComplexChartMap.pullback θ
                    (ComplexChartGerm.iteratedJet (List.ofFn oldSlots) f) := by
              rw [Finset.sum_mul]
            _ = _ := by rw [Finset.mul_sum]
        _ = (normalization * ∏ i, (incrementOld (oldSlots i)).coeff (word.get i)) *
              ComplexChartMap.pullback θ
                (ComplexChartGerm.iteratedJet (List.ofFn oldSlots) f) := by
          rw [← hprod]
    _ = _ := rfl

/- Sketch. source: `04-calculus.tex:1089–1118` (retests are finite Taylor
extractions of the already extracted leaves; a fixed analytic pullback of the
leaves is composed with the retest); `05-elimination.tex:1038–1051`.
idea: the chain rule for an affine map, word by word.
1. Build `E` as `retestTaylor` does (OneRateLayers/RetestTransport.lean:26–63):
   `insertion := T.insertion`, `ordinary := ⟨ord', hord'a, hord'b⟩`,
   `increment sign l := pairedArrayInChart () (inc' l) sign` (positivity from
   `hinc'`), `rawSupport` the support of the inserted series of `S'`
   (left finite as there). The first three clauses are `rfl`.
2. `E.apply = T.apply`: both are `Retest.coefficientTransport` of an inserted
   array (TaylorRetest.lean:58–64). Coefficientwise the inserted `S'` is the
   pullback along `g` of the inserted `S` (`harray`). Show, for each word `w`,
   `coordinateTaylorJet E.ordinary (E.increment sign) w (g^* f) =
    coordinateTaylorJet T.ordinary (T.increment sign) w f`
   (TaylorRetest.lean:34–41): `g` is affine (`hg`), so the weighted jet of
   `f ∘ g` along `ord'` in slots `l_1..l_r` is `Σ_{j_1..j_r} Π_i G(e_{l_i}) j_i`
   times the jet of `f` along `g ∘ ord'` in slots `j_1..j_r` (no second
   derivatives of `g`); regroup the slot sum with `hTinc`
   (`Finset.prod_univ_sum` / `Fintype.piFinset` regrouping). Then equal summands
   give equal transports; the two raw and increment support sets differ only
   by zero summands (Retest/ArrayTransportAlgebra.lean:28–73,
   `coefficientTransport_enlarge_raw`, `coefficientTransport_raw_independent`).
   Germs are compared through `ComplexChartGerm.ext` and `ComplexGerms.lean:102–135`
   (`pullback_ofFun`); the multilinear jet facts are in `Blueprint/ComplexFiniteJet.lean`
   and `Retest/TaylorMultilinear.lean`, `Retest/JetFrechet.lean`.
constants: none. -/

private theorem extractTaylorCoefficient_enlarge_increment_local {R : Type*}
    [AddCommMonoid R] {m : ℕ} {A B H : Set (Retest.FlagExponent m)}
    (hA : Retest.PrefixLeftFinite A) (hB : Retest.PrefixLeftFinite B)
    (hposB : ∀ b ∈ B, 0 < b) (hH : Retest.PrefixLeftFinite H)
    (hposH : ∀ b ∈ H, 0 < b) (hBH : B ⊆ H)
    (weight : Retest.FlagExponent m × List (Retest.FlagExponent m) → R)
    (hzero : ∀ p, ¬ (∀ b ∈ p.2, b ∈ B) → weight p = 0)
    (g : Retest.FlagExponent m) :
    Retest.extractTaylorCoefficient hA hB hposB weight g =
      Retest.extractTaylorCoefficient hA hH hposH weight g := by
  classical
  unfold Retest.extractTaylorCoefficient
  apply Finset.sum_subset
  · intro p hp
    have hp' : p ∈ Retest.taylorCoefficientFiber A B g := by simpa using hp
    have hpH : p ∈ Retest.taylorCoefficientFiber A H g :=
      ⟨hp'.1, fun b hb => hBH (hp'.2.1 b hb), hp'.2.2⟩
    simpa using hpH
  · intro p hp hnot
    have hp' : p ∈ Retest.taylorCoefficientFiber A H g := by simpa using hp
    apply hzero p
    intro hletters
    apply hnot
    have hpB : p ∈ Retest.taylorCoefficientFiber A B g :=
      ⟨hp'.1, hletters, hp'.2.2⟩
    simpa using hpB

set_option maxHeartbeats 0
/-- The finite Taylor extraction of a pulled-back array along a retest is the
extraction of the original array along the composed retest: if `S'` is the
pullback of `S` along an affine ordinary map `g = a + G`, an extraction `T` of
`S` with ordinary map `g ∘ ord'` and increments `G · inc'` gives an extraction
of `S'` with ordinary map `ord'`, increments `inc'`, the same insertion and the
same coefficients.
Source: `04-calculus.tex:1089–1118`; `05-elimination.tex:1038–1051`. -/
theorem exists_taylorRetest_affinePullback {m m' n n' o : ℕ} {b : Space n}
    {b' : Space n'} {pt : Space o} (S : PairedArray m n b) (S' : PairedArray m n' b')
    (a : Space n) (G : Space n' →L[ℝ] Space n) (g : Space n' → Space n)
    (hg : ∀ t, g t = a + G t) (hga : AnalyticAt ℝ g b') (hgb : g b' = b)
    (harray : ∀ sign ν, (S' sign).coeff ν =
      ComplexOrdinaryGerm.pullback g hga hgb ((S sign).coeff ν))
    (ord' : Space o → Space n') (hord'a : AnalyticAt ℝ ord' pt) (hord'b : ord' pt = b')
    (inc' : Fin n' → PairedArray m' o pt)
    (hinc' : ∀ l sign ν, ν ≤ 0 → ((inc' l) sign).coeff ν = 0)
    (T : TaylorRetest
      (c := ({context := (), dimension := o, point := pt} : Retest.OrdinaryChart Unit))
      (m' := m') (pairedArrayInChart () S))
    (hTord : T.ordinary.toFun = g ∘ ord')
    (hTinc : ∀ sign j ν, ((T.increment sign j).coeff ν).germ =
      ∑ l, realCoefficientGerm (fun _ : Space o => G (Pi.single l 1) j) analyticAt_const *
        ((inc' l) sign).coeff ν) :
    ∃ E : TaylorRetest
        (c := ({context := (), dimension := o, point := pt} : Retest.OrdinaryChart Unit))
        (m' := m') (pairedArrayInChart () S'),
      E.insertion = T.insertion ∧ E.ordinary.toFun = ord' ∧
      (∀ sign l ν, ((E.increment sign l).coeff ν).germ = ((inc' l) sign).coeff ν) ∧
      ∀ sign ν, E.apply sign ν = T.apply sign ν := by
  classical
  let c : Retest.OrdinaryChart Unit := { context := (), dimension := o, point := pt }
  let d : Retest.OrdinaryChart Unit := { context := (), dimension := n', point := b' }
  let e : Retest.OrdinaryChart Unit := { context := (), dimension := n, point := b }
  let φ : Retest.OrdinaryChartMap c d :=
    { toFun := ord', analytic := hord'a, map_point := hord'b }
  let ψ : Retest.OrdinaryChartMap d e :=
    { toFun := g, analytic := hga, map_point := hgb }
  have hcomp : T.ordinary.toFun = ψ.toFun ∘ φ.toFun := by
    simpa [ψ, φ] using hTord
  have hz : (0 : ComplexChartGerm c).germ = 0 :=
    map_zero (ComplexChartGerm.ringEquiv c)
  let E : TaylorRetest (c := c) (m' := m') (pairedArrayInChart () S') := by
    exact
      { insertion := T.insertion
        ordinary := φ
        increment := fun sign l => pairedArrayInChart () (inc' l) sign
        incrementSupport := fun sign =>
          ⋃ l ∈ (Set.univ : Set (Fin n')),
            Function.support (pairedArrayInChart () (inc' l) sign).coeff
        exact_increment_support := fun sign ν => by
          simp only [Set.mem_iUnion, Set.mem_univ, exists_true_left, Function.mem_support]
        increment_left_finite := fun sign =>
          Retest.PrefixLeftFinite.biUnion Set.finite_univ
            (fun l _ => (pairedArrayInChart () (inc' l) sign).prefixLeftFinite)
        increment_positive := fun sign ν hν => by
          simp only [Set.mem_iUnion, Set.mem_univ, exists_true_left, Function.mem_support] at hν
          obtain ⟨l, hl⟩ := hν
          refine not_le.mp fun hle => hl ?_
          apply ComplexChartGerm.ext
          change ((inc' l) sign).coeff ν = (0 : ComplexChartGerm c).germ
          rw [hinc' l sign ν hle, hz]
        rawSupport := fun sign =>
          Function.support (T.insertion.seriesRingHom
            (pairedArrayInChart () S' sign).toHahnSeries).coeff
        raw_left_finite := fun sign => by
          rw [← Retest.CoefficientArray.toHahnSeries_refine]
          exact ((pairedArrayInChart () S' sign).refine T.insertion).prefixLeftFinite
        retained_support := fun _ => subset_rfl }
  have hconst (l : Fin n') (j : Fin n) :
      realCoefficientGerm (fun _ : Space o => G (Pi.single l 1) j) analyticAt_const =
        (chartConstant c (Complex.ofReal (G (Pi.single l 1) j))).germ := by
    apply Subtype.ext
    rfl
  have hincChart (sign : Bool) (j : Fin n) (ν : Retest.FlagExponent m') :
      (T.increment sign j).coeff ν =
        ∑ l, chartConstant c (Complex.ofReal (G (Pi.single l 1) j)) *
          (pairedArrayInChart () (inc' l) sign).coeff ν := by
    apply ComplexChartGerm.ext
    change ((T.increment sign j).coeff ν).germ =
      ComplexChartGerm.ringEquiv c
        (∑ l, chartConstant c (Complex.ofReal (G (Pi.single l 1) j)) *
          (pairedArrayInChart () (inc' l) sign).coeff ν)
    rw [map_sum]
    simp only [map_mul]
    rw [hTinc sign j ν]
    apply Finset.sum_congr rfl
    intro l hl
    rw [hconst l j]
    rfl
  have hsource (sign : Bool) (μ : Retest.FlagExponent m') :
      (T.insertion.seriesRingHom (pairedArrayInChart () S' sign).toHahnSeries).coeff μ =
        ComplexChartMap.pullback ψ
          ((T.insertion.seriesRingHom (pairedArrayInChart () S sign).toHahnSeries).coeff μ) := by
    rw [Retest.FlagInsertion.coeff_seriesRingHom, Retest.FlagInsertion.coeff_seriesRingHom]
    change Function.extend T.insertion.map (pairedArrayInChart () S' sign).coeff 0 μ =
      ComplexChartMap.pullback ψ
        (Function.extend T.insertion.map (pairedArrayInChart () S sign).coeff 0 μ)
    by_cases hμ : ∃ ν, T.insertion.map ν = μ
    · obtain ⟨ν, rfl⟩ := hμ
      have hinj : Function.Injective T.insertion.map := T.insertion.orderEmbedding.injective
      rw [hinj.extend_apply, hinj.extend_apply]
      apply ComplexChartGerm.ext
      change ((pairedArrayInChart () S' sign).coeff ν).germ =
        ComplexOrdinaryGerm.pullback g hga hgb
          ((pairedArrayInChart () S sign).coeff ν).germ
      exact harray sign ν
    · rw [Function.extend_apply' (f := T.insertion.map) _ _ _ hμ,
        Function.extend_apply' (f := T.insertion.map) _ _ _ hμ]
      simp
  have hjet (sign : Bool) (p : Retest.FlagExponent m' × List (Retest.FlagExponent m'))
      (f : ComplexChartGerm e) :
      coordinateTaylorJet φ (fun l => pairedArrayInChart () (inc' l) sign) p.2
          (ComplexChartMap.pullback ψ f) =
        coordinateTaylorJet T.ordinary (T.increment sign) p.2 f := by
    exact coordinateTaylorJet_affinePullback a G ψ hg φ T.ordinary hcomp
      (fun l => pairedArrayInChart () (inc' l) sign) (T.increment sign)
      (hincChart sign) p.2 f
  refine ⟨E, rfl, rfl, ?_, ?_⟩
  · intro sign l ν
    rfl
  · intro sign ν
    let sourceE : Retest.FlagExponent m' → ComplexChartGerm d :=
      (T.insertion.seriesRingHom (pairedArrayInChart () S' sign).toHahnSeries).coeff
    let sourceT : Retest.FlagExponent m' → ComplexChartGerm e :=
      (T.insertion.seriesRingHom (pairedArrayInChart () S sign).toHahnSeries).coeff
    let jetE : Retest.FlagExponent m' × List (Retest.FlagExponent m') →
        ComplexChartGerm d →+ ComplexChartGerm c :=
      fun p => coordinateTaylorJet E.ordinary (E.increment sign) p.2
    let jetT : Retest.FlagExponent m' × List (Retest.FlagExponent m') →
        ComplexChartGerm e →+ ComplexChartGerm c :=
      fun p => coordinateTaylorJet T.ordinary (T.increment sign) p.2
    let weightE : Retest.FlagExponent m' × List (Retest.FlagExponent m') → ComplexChartGerm c :=
      fun p => jetE p (sourceE p.1)
    let weightT : Retest.FlagExponent m' × List (Retest.FlagExponent m') → ComplexChartGerm c :=
      fun p => jetT p (sourceT p.1)
    have hEsource : Function.support sourceE ⊆ E.rawSupport sign := by
      exact E.retained_support sign
    have hTsource : Function.support sourceT ⊆ T.rawSupport sign := by
      exact T.retained_support sign
    let raw : Set (Retest.FlagExponent m') := T.rawSupport sign ∪ E.rawSupport sign
    have hraw : Retest.PrefixLeftFinite raw := by
      dsimp [raw]
      exact (T.raw_left_finite sign).union (E.raw_left_finite sign)
    have hEsourceRaw : Function.support sourceE ⊆ raw :=
      Set.Subset.trans hEsource Set.subset_union_right
    have hTsourceRaw : Function.support sourceT ⊆ raw :=
      Set.Subset.trans hTsource Set.subset_union_left
    have hEraw :
        Retest.coefficientTransport (E.raw_left_finite sign)
            (E.increment_left_finite sign) (E.increment_positive sign) jetE sourceE =
          Retest.coefficientTransport hraw (E.increment_left_finite sign)
            (E.increment_positive sign) jetE sourceE :=
      Retest.coefficientTransport_raw_independent (E.raw_left_finite sign) hraw
        (E.increment_left_finite sign) (E.increment_positive sign) jetE sourceE
        hEsource hEsourceRaw
    have hTraw :
        Retest.coefficientTransport (T.raw_left_finite sign)
            (T.increment_left_finite sign) (T.increment_positive sign) jetT sourceT =
          Retest.coefficientTransport hraw (T.increment_left_finite sign)
            (T.increment_positive sign) jetT sourceT :=
      Retest.coefficientTransport_raw_independent (T.raw_left_finite sign) hraw
        (T.increment_left_finite sign) (T.increment_positive sign) jetT sourceT
        hTsource hTsourceRaw
    let alphabet : Set (Retest.FlagExponent m') :=
      E.incrementSupport sign ∪ T.incrementSupport sign
    have halphabet : Retest.PrefixLeftFinite alphabet := by
      dsimp [alphabet]
      exact (E.increment_left_finite sign).union (T.increment_left_finite sign)
    have hposAlphabet : ∀ ν ∈ alphabet, 0 < ν := by
      intro ν hν
      rcases hν with hE | hT
      · exact E.increment_positive sign ν hE
      · exact T.increment_positive sign ν hT
    let upperAlphabet := alphabet
    have hupper : Retest.PrefixLeftFinite upperAlphabet := halphabet
    have hposUpper : ∀ ν ∈ upperAlphabet, 0 < ν := hposAlphabet
    have hEupper : E.incrementSupport sign ⊆ upperAlphabet := Set.subset_union_left
    have hTupper : T.incrementSupport sign ⊆ upperAlphabet := Set.subset_union_right
    have hzeroE (p : Retest.FlagExponent m' × List (Retest.FlagExponent m'))
        (hnot : ¬ (∀ ν ∈ p.2, ν ∈ E.incrementSupport sign)) : weightE p = 0 := by
      rcases not_forall.mp hnot with ⟨ν, hν⟩
      rcases not_imp.mp hν with ⟨hmem, hnotSupport⟩
      have hcoeff (l : Fin n') : (E.increment sign l).coeff ν = 0 := by
        by_contra hne
        exact hnotSupport ((E.exact_increment_support sign ν).2 ⟨l, hne⟩)
      change coordinateTaylorJet E.ordinary (E.increment sign) p.2 (sourceE p.1) = 0
      unfold coordinateTaylorJet
      rw [addMonoidHom_sum_apply]
      apply Finset.sum_eq_zero
      intro slots hslots
      have hprod :
          ∏ i, (E.increment sign (slots i)).coeff (p.2.get i) = 0 := by
        obtain ⟨i, hi⟩ := List.mem_iff_get.mp hmem
        apply Finset.prod_eq_zero (Finset.mem_univ i)
        rw [hi]
        exact hcoeff _
      change (chartConstant c ((p.2.length.factorial : ℂ)⁻¹) *
          ∏ i, (E.increment sign (slots i)).coeff (p.2.get i)) *
        ComplexChartMap.pullback E.ordinary
          (ComplexChartGerm.iteratedJet (List.ofFn slots) (sourceE p.1)) = 0
      rw [hprod, mul_zero]
      exact zero_mul _
    have hzeroT (p : Retest.FlagExponent m' × List (Retest.FlagExponent m'))
        (hnot : ¬ (∀ ν ∈ p.2, ν ∈ T.incrementSupport sign)) : weightT p = 0 := by
      rcases not_forall.mp hnot with ⟨ν, hν⟩
      rcases not_imp.mp hν with ⟨hmem, hnotSupport⟩
      have hcoeff (l : Fin n) : (T.increment sign l).coeff ν = 0 := by
        by_contra hne
        exact hnotSupport ((T.exact_increment_support sign ν).2 ⟨l, hne⟩)
      change coordinateTaylorJet T.ordinary (T.increment sign) p.2 (sourceT p.1) = 0
      unfold coordinateTaylorJet
      rw [addMonoidHom_sum_apply]
      apply Finset.sum_eq_zero
      intro slots hslots
      have hprod :
          ∏ i, (T.increment sign (slots i)).coeff (p.2.get i) = 0 := by
        obtain ⟨i, hi⟩ := List.mem_iff_get.mp hmem
        apply Finset.prod_eq_zero (Finset.mem_univ i)
        rw [hi]
        exact hcoeff _
      change (chartConstant c ((p.2.length.factorial : ℂ)⁻¹) *
          ∏ i, (T.increment sign (slots i)).coeff (p.2.get i)) *
        ComplexChartMap.pullback T.ordinary
          (ComplexChartGerm.iteratedJet (List.ofFn slots) (sourceT p.1)) = 0
      rw [hprod, mul_zero]
      exact zero_mul _
    have hEupperExtract :
        Retest.extractTaylorCoefficient hraw (E.increment_left_finite sign)
            (E.increment_positive sign) weightE ν =
          Retest.extractTaylorCoefficient hraw hupper hposUpper weightE ν :=
      extractTaylorCoefficient_enlarge_increment_local hraw (E.increment_left_finite sign)
        (E.increment_positive sign) hupper hposUpper hEupper weightE hzeroE ν
    have hTupperExtract :
        Retest.extractTaylorCoefficient hraw (T.increment_left_finite sign)
            (T.increment_positive sign) weightT ν =
          Retest.extractTaylorCoefficient hraw hupper hposUpper weightT ν :=
      extractTaylorCoefficient_enlarge_increment_local hraw (T.increment_left_finite sign)
        (T.increment_positive sign) hupper hposUpper hTupper weightT hzeroT ν
    have hsourceJet (p : Retest.FlagExponent m' × List (Retest.FlagExponent m')) :
        weightE p = weightT p := by
      change (jetE p) (sourceE p.1) = (jetT p) (sourceT p.1)
      calc
        (jetE p) (sourceE p.1) =
            (jetE p) (ComplexChartMap.pullback ψ (sourceT p.1)) :=
          congrArg (jetE p) (hsource sign p.1)
        _ = (jetT p) (sourceT p.1) := hjet sign p (sourceT p.1)
    have hupperEq :
        Retest.extractTaylorCoefficient hraw hupper hposUpper weightE ν =
          Retest.extractTaylorCoefficient hraw hupper hposUpper weightT ν := by
      unfold Retest.extractTaylorCoefficient
      apply Finset.sum_congr rfl
      intro p hp
      exact hsourceJet p
    change
      (Retest.coefficientTransport (E.raw_left_finite sign)
        (E.increment_left_finite sign) (E.increment_positive sign) jetE sourceE) ν =
      (Retest.coefficientTransport (T.raw_left_finite sign)
        (T.increment_left_finite sign) (T.increment_positive sign) jetT sourceT) ν
    calc
      _ = (Retest.coefficientTransport hraw (E.increment_left_finite sign)
            (E.increment_positive sign) jetE sourceE) ν := congrFun hEraw ν
      _ = Retest.extractTaylorCoefficient hraw (E.increment_left_finite sign)
            (E.increment_positive sign) weightE ν := rfl
      _ = Retest.extractTaylorCoefficient hraw hupper hposUpper weightE ν := hEupperExtract
      _ = Retest.extractTaylorCoefficient hraw hupper hposUpper weightT ν := hupperEq
      _ = Retest.extractTaylorCoefficient hraw (T.increment_left_finite sign)
            (T.increment_positive sign) weightT ν := hTupperExtract.symm
      _ = (Retest.coefficientTransport hraw (T.increment_left_finite sign)
            (T.increment_positive sign) jetT sourceT) ν := rfl
      _ = _ := (congrFun hTraw ν).symm

end Hilbert16.PacketCalculus
